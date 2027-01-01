(* ========================================================================= *)
(* Unit ns_p55_p53: Proposition 5.3 of the paper (coefficient induction and  *)
(* finite residual), NS_PROP_5_3, from the statements of Lemmas 5.1 and 5.2. *)
(* Helpers are prefixed NS_P55P53_ and new constants ns_p55p53_.             *)
(* Fragment f0: header and generic lemmas copied (renamed NS_P55_ to         *)
(* NS_P55P53_, otherwise verbatim) from the assembly unit ns_p55_asm.ml,     *)
(* which cannot be loaded here (it loads this unit).                         *)
(* ========================================================================= *)

needs "src/ns_p55_base.ml";;
needs "src/ns_prop42.ml";;
needs "src/ns_p55_l51.ml";;
needs "src/ns_p55_l52.ml";;
needs "src/ns_p55_l51u.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Copied from ns_p55_asm.ml.                                                *)
(* ------------------------------------------------------------------------- *)

let NS_P55P53_SMOOTH_UNION = prove
 (`!s1 s2 (f:real^M->real^N).
     open s1 /\ open s2 /\ smooth_map_on s1 f /\ smooth_map_on s2 f
     ==> smooth_map_on (s1 UNION s2) f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
  ASM_SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_LOCAL_OPEN; OPEN_UNION] THEN
  X_GEN_TAC `x:real^M` THEN REWRITE_TAC[IN_UNION] THEN STRIP_TAC THENL
   [EXISTS_TAC `s1:real^M->bool`; EXISTS_TAC `s2:real^M->bool`] THEN
  ASM_REWRITE_TAC[SUBSET_UNION] THEN ASM_MESON_TAC[smooth_map_on]);;

let NS_P55P53_COMPACT_JET = prove
 (`!(f:real^M->real^N) t K.
     open t /\ smooth_map_on t f /\ compact K /\ K SUBSET t
     ==> !l. ?M. !x. x IN K ==> norm(iterated_partial l f x) <= M`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `bounded(IMAGE (iterated_partial l (f:real^M->real^N)) K)` MP_TAC THENL
   [MATCH_MP_TAC COMPACT_IMP_BOUNDED THEN MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `t:real^M->bool` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL];
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN MESON_TAC[]]);;

let NS_P55P53_JET_FROM_LISTS = prove
 (`!s (f:real^M->real^N).
     (!l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l
          ==> ?M. !x. x IN s ==> norm(iterated_partial l f x) <= M)
     ==> !m. ?A. ns_jet_bound m s f A`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!l. ?M. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l
                        ==> !x. x IN s ==> norm(iterated_partial l (f:real^M->real^N) x) <= M`
  MP_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `Mb:(num)list->real`)] THEN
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

let NS_P55P53_PROD_LISTS = prove
 (`!s (f:real^M->real^1) (g:real^M->real^N).
     open s /\ smooth_map_on s f /\ smooth_map_on s g /\
     (!l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l
          ==> ?M. !x. x IN s ==> norm(iterated_partial l f x) <= M) /\
     (!l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l
          ==> ?M. !x. x IN s ==> norm(iterated_partial l g x) <= M)
     ==> !l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l
             ==> ?M. !x. x IN s ==> norm(iterated_partial l (\x. drop(f x) % g x) x) <= M`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `f:real^M->real^1`] NS_P55P53_JET_FROM_LISTS) THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `g:real^M->real^N`] NS_P55P53_JET_FROM_LISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:real` o SPEC `LENGTH(l:num list)`) THEN
  DISCH_THEN(X_CHOOSE_TAC `A:real` o SPEC `LENGTH(l:num list)`) THEN
  MP_TAC(ISPECL [`LENGTH(l:num list)`; `s:real^M->bool`; `f:real^M->real^1`;
                 `g:real^M->real^N`; `A:real`; `B:real`] NS_JET_BOUND_MUL) THEN
  ASM_REWRITE_TAC[ns_jet_bound] THEN DISCH_TAC THEN
  EXISTS_TAC `&2 pow LENGTH(l:num list) * A * B` THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[LE_REFL]);;

let NS_P55P53_OPEN_STRIP2 = prove
 (`!c r. open {x:real^2 | c < x$1 /\ abs(x$2) < r}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `{x:real^2 | c < x$1 /\ abs(x$2) < r} =
                {x | x$1 > c} INTER {x | x$2 < r} INTER {x | x$2 > --r}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN GEN_TAC THEN REAL_ARITH_TAC;
    REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
    REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; OPEN_HALFSPACE_COMPONENT_GT]]);;

let NS_P55P53_STRIP_STAR = prove
 (`!d. &0 < d
       ==> !w s. w IN {w:real^2 | --d < w$1 /\ abs(w$2) < &1} /\ s IN real_interval[&0,&1]
                 ==> vector[s * w$1; w$2]:real^2 IN {w:real^2 | --d < w$1 /\ abs(w$2) < &1}`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[IN_ELIM_THM; VECTOR_2; IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `&0 <= (w:real^2)$1` THENL
   [MP_TAC(SPECL [`s:real`; `(w:real^2)$1`] REAL_LE_MUL) THEN ASM_REAL_ARITH_TAC;
    MP_TAC(SPECL [`&1 - s`; `--((w:real^2)$1)`] REAL_LE_MUL) THEN ASM_REAL_ARITH_TAC]);;

let NS_P55P53_VEC2_ETA = prove
 (`!w:real^2. vector[w$1; w$2] = w`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2]);;

let NS_P55P53_SMOOTH2_TAC =
  REPEAT(FIRST
   [MATCH_ACCEPT_TAC SMOOTH_MAP_ON_CONST;
    MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COORDINATE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_SIM_SMOOTH_DROP THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_SIM_SMOOTH_ADD THEN ASM_REWRITE_TAC[] THEN TRY CONJ_TAC;
    MATCH_MP_TAC NS_SIM_SMOOTH_SUB THEN ASM_REWRITE_TAC[] THEN TRY CONJ_TAC;
    MATCH_MP_TAC NS_SIM_SMOOTH_MUL THEN ASM_REWRITE_TAC[] THEN TRY CONJ_TAC;
    MATCH_MP_TAC NS_SIM_SMOOTH_POW THEN ASM_REWRITE_TAC[]]);;

let NS_P55P53_STRIP_AVG_SMOOTH = prove
 (`!d h n (u:real^2->real^1).
     &0 < d /\ &0 < h /\ h < &1 / &2 /\
     smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} u
     ==> smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} (ns_p55_avgm u) /\
         smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} (ns_p55_V0Xm h n u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `d:real` NS_P55P53_STRIP_STAR) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `S = {w:real^2 | --d < w$1 /\ abs(w$2) < &1}` THEN
  SUBGOAL_THEN `open (S:real^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[NS_P55P53_OPEN_STRIP2]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on S (\w:real^2. lift(ns_avg u (w$1) (w$2))) /\
                smooth_map_on S (\w:real^2. lift(ns_avg_eta u (w$1) (w$2)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NS_AVG_SMOOTH THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_AVG_ETA_SMOOTH THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `ns_p55_avgm (u:real^2->real^1) = (\w:real^2. lift(ns_avg u (w$1) (w$2)))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_p55_avgm]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_p55_V0Xm h n (u:real^2->real^1) =
    (\w:real^2. lift((&2 * w$2 * drop(u w) -
                      &2 * w$2 * ((&1 / &2 - h) + ns_p55_lam h n) * ns_avg u (w$1) (w$2) -
                      (&1 - w$2 pow 2) * ns_avg_eta u (w$1) (w$2)) /
                     (&1 - &2 * h * w$2 pow 2)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_p55_V0Xm; ns_p55_V0X; ns_pv; ns_dd; ns_Lh; NS_P55P53_VEC2_ETA];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_SIM_SMOOTH_DIV THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [NS_P55P53_SMOOTH2_TAC;
    NS_P55P53_SMOOTH2_TAC;
    EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(w:real^2)$2 pow 2 < &1` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ABS_SQUARE_LT_1]; ALL_TAC] THEN
    SUBGOAL_THEN `h * (w:real^2)$2 pow 2 <= h * &1` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]]);;

let NS_P55P53_LH_POS2 = prove
 (`!h x. &0 < h /\ h < &1 / &8 /\ abs x < &2 ==> &0 < &1 - &2 * h * x pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `x pow 2 < &4` ASSUME_TAC THENL
   [MP_TAC(SPECL [`x:real`; `&2`] REAL_LT_SQUARE_ABS) THEN
    ASM_REWRITE_TAC[REAL_ABS_NUM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `h * x pow 2 <= h * &4` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]);;

let NS_P55P53_ITERATED_PARTIAL_CMUL = prove
 (`!l s c (f:real^M->real^N).
      open s /\ smooth_map_on s f
      ==> !x. x IN s ==> iterated_partial l (\x. c % f x) x = c % iterated_partial l f x`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial] THEN
  MAP_EVERY X_GEN_TAC [`s:real^M->bool`; `c:real`; `f:real^M->real^N`] THEN
  STRIP_TAC THEN X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `partial_derivative h (\y. c % iterated_partial t (f:real^M->real^N) y) (x:real^M)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `s:real^M->bool` THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`s:real^M->bool`; `c:real`; `f:real^M->real^N`]) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC PARTIAL_DERIVATIVE_CMUL THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `s:real^M->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL]]);;

let NS_P55P53_ITERATED_PARTIAL_VSUM = prove
 (`!l s (FF:num->real^M->real^N) n.
     open s /\ (!j. j IN 1..n ==> smooth_map_on s (FF j))
     ==> !x. x IN s
             ==> iterated_partial l (\x. vsum(1..n) (\j. FF j x)) x =
                 vsum(1..n) (\j. iterated_partial l (FF j) x)`,
  LIST_INDUCT_TAC THENL [REWRITE_TAC[iterated_partial]; ALL_TAC] THEN
  REWRITE_TAC[iterated_partial] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`s:real^M->bool`; `FF:num->real^M->real^N`; `n:num`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `partial_derivative h (\x. vsum(1..n) (\j. iterated_partial t ((FF:num->real^M->real^N) j) x)) x` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `s:real^M->bool` THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`h:num`; `\j. iterated_partial t ((FF:num->real^M->real^N) j)`; `1..n`; `x:real^M`]
           PARTIAL_DERIVATIVE_VSUM) THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL]]);;

let NS_P55P53_CURL_ADD = prove
 (`!(f:real^(3,1)finite_sum->real^3) g z.
     f differentiable at z /\ g differentiable at z
     ==> ns_curl (\z. f z + g z) z = ns_curl f z + ns_curl g z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_curl] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_ADD; VECTOR_ADD_COMPONENT] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_P55P53_CURL_VSUM = prove
 (`!(FF:num->real^(3,1)finite_sum->real^3) n z.
     (!j. j IN 1..n ==> FF j differentiable at z)
     ==> ns_curl (\z. vsum(1..n) (\j. FF j z)) z = vsum(1..n) (\j. ns_curl (FF j) z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_curl] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_VSUM; FINITE_NUMSEG; ETA_AX] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VSUM_COMPONENT] THEN
  SIMP_TAC[SUM_SUB; FINITE_NUMSEG]);;

let NS_P55P53_STRESS_DIV_AXIS = prove
 (`!(Tt:real^(3,1)finite_sum->real^1) (Tw:real^(3,1)finite_sum->real^1) z.
     fstcart z$1 pow 2 + fstcart z$2 pow 2 = &0 ==> ns_stress_div Tt Tw z = vec 0`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_stress_div; ns_radial_d; SQRT_0; real_div; REAL_INV_0;
                  REAL_MUL_RZERO; REAL_ADD_LID; REAL_MUL_LZERO; REAL_NEG_0;
                  VECTOR_MUL_LZERO; VECTOR_SUB_RZERO]);;

let NS_P55P53_FSLOW_IDENTITY = prove
 (`!(AA:real^(3,1)finite_sum->real^3) (BB:real^(3,1)finite_sum->real^3)
    (pp:real^(3,1)finite_sum->real^1) (Tt:real^(3,1)finite_sum->real^1)
    (Tw:real^(3,1)finite_sum->real^1) z.
     ns_residual (&1) (\z. ns_curl AA z + BB z) pp z =
     ns_stress_div Tt Tw z + ns_p55_Fslow AA BB pp Tt Tw z /\
     (fstcart z$1 pow 2 + fstcart z$2 pow 2 = &0
      ==> ns_residual (&1) (\z. ns_curl AA z + BB z) pp z = ns_p55_Fslow AA BB pp Tt Tw z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_p55_Fslow] THEN
  CONJ_TAC THENL [VECTOR_ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[NS_P55P53_STRESS_DIV_AXIS; VECTOR_SUB_RZERO]);;

let NS_P55P53_FSLOW_LOCAL = prove
 (`!s (AA:real^(3,1)finite_sum->real^3) AA' (BB:real^(3,1)finite_sum->real^3) BB'
    (pp:real^(3,1)finite_sum->real^1) pp' (Tt:real^(3,1)finite_sum->real^1) Tt'
    (Tw:real^(3,1)finite_sum->real^1) Tw' z.
     open s /\ z IN s /\
     (!y. y IN s ==> AA y = AA' y /\ BB y = BB' y /\ pp y = pp' y /\
                     Tt y = Tt' y /\ Tw y = Tw' y)
     ==> ns_p55_Fslow AA BB pp Tt Tw z = ns_p55_Fslow AA' BB' pp' Tt' Tw' z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55_Fslow] THEN BINOP_TAC THENL
   [MP_TAC(ISPECL [`&1`; `\z:real^(3,1)finite_sum. ns_curl AA z + BB z`; `pp:real^(3,1)finite_sum->real^1`;
                   `\z:real^(3,1)finite_sum. ns_curl AA' z + BB' z`; `pp':real^(3,1)finite_sum->real^1`;
                   `s:real^(3,1)finite_sum->bool`; `z:real^(3,1)finite_sum`] NS_RESIDUAL_LOCAL) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:real^(3,1)finite_sum` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC NS_CURL_LOCAL THEN EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
    ASM_SIMP_TAC[];
    SUBGOAL_THEN `!i. partial_derivative i (Tt:real^(3,1)finite_sum->real^1) z =
                      partial_derivative i Tt' z /\
                      partial_derivative i (Tw:real^(3,1)finite_sum->real^1) z =
                      partial_derivative i Tw' z`
    ASSUME_TAC THENL
     [GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
      EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[ns_stress_div; ns_radial_d]]]);;

let NS_P55P53_LAM_0 = prove
 (`!h. ns_p55_lam h 0 = &0`,
  REWRITE_TAC[ns_p55_lam] THEN REAL_ARITH_TAC);;

let NS_P55P53_V0X_0 = prove
 (`!h (u:real^2->real^1) X eta. ns_p55_V0X h 0 u X eta = ns_profV0X h u X eta`,
  REWRITE_TAC[ns_p55_V0X; ns_profV0X; NS_P55P53_LAM_0; REAL_ADD_RID; real_div] THEN
  REAL_ARITH_TAC);;

let NS_P55P53_LP_BASIC = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> &0 < h /\ h < &1 / &100 /\ &0 < Xa /\ Xa < Xan /\ Xan < Xb /\
         Xa < Xv /\ Xv < Xb /\ Xa < p1 /\ p1 < p2 /\ p2 < m1 /\ m1 < m2 /\ m2 < Xv`,
  REWRITE_TAC[ns_leading_profiles] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let NS_P55P53_LP_T0SUPP = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> !X eta. &0 < X /\ abs eta < &1 /\ (X <= Xa \/ Xb <= X)
                 ==> ns_profT0th h Fp U X eta = &0 /\ ns_profT0z h Fp U Pi X eta = &0`,
  REWRITE_TAC[ns_leading_profiles] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

let NS_P55P53_LP_STRIP = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> ?d0. &0 < d0 /\
              smooth_map_on {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1} Fp /\
              smooth_map_on {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1} U /\
              smooth_map_on {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1} Pi`,
  REWRITE_TAC[ns_leading_profiles] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `d0:real` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
  ASM_REWRITE_TAC[]);;

let NS_P55P53_LP_SMOOTH = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> ?V. open V /\ {w:real^2 | &0 <= w$1 /\ abs(w$2) < &1} SUBSET V /\
             smooth_map_on V Fp /\ smooth_map_on V U /\ smooth_map_on V Pi /\
             smooth_map_on V (\w. lift(ns_profV0X h U (w$1) (w$2)))`,
  REWRITE_TAC[ns_leading_profiles] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC `{w:real^2 | --d0 < w$1 /\ abs(w$2) < &1}` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC);;

let NS_P55P53_DELTA_PROPS = prove
 (`!Xa Xb X. &0 < Xa /\ Xa < X /\ X < Xb
             ==> &0 < min (&1) (min (log(X / Xa)) (log(Xb / X))) /\
                 min (&1) (min (log(X / Xa)) (log(Xb / X))) <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < log(X / Xa) /\ &0 < log(Xb / X)` MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC LOG_POS_LT THENL
     [MP_TAC(SPECL [`&1`; `X:real`; `Xa:real`] REAL_LT_RDIV_EQ);
      MP_TAC(SPECL [`&1`; `Xb:real`; `X:real`] REAL_LT_RDIV_EQ)] THEN
    ANTS_TAC THEN TRY ASM_REAL_ARITH_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

let NS_P55P53_RPOW_NEG_GE1 = prove
 (`!d N. &0 < d /\ d <= &1 ==> &1 <= d rpow (--(&N))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`&0`; `--(&N)`; `d:real`] RPOW_MONO_INV) THEN
  ASM_REWRITE_TAC[RPOW_0; REAL_NEG_LE0; REAL_POS]);;

let NS_P55P53_OPEN_PREIMAGE = prove
 (`!(f:real^(3,1)finite_sum->real^1) t.
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} f /\ open t
     ==> open {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ f z IN t}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^(3,1)finite_sum->real^1`;
                 `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`; `t:real^1->bool`]
         CONTINUOUS_OPEN_PREIMAGE) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON; NS_QSCALE_OPEN_TIME; IN_ELIM_THM]);;

let NS_P55P53_OPEN_XX_GT = prove
 (`!h c. &0 < h /\ h < &1 / &2
         ==> open {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ c < ns_XX h z}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z:real^(3,1)finite_sum. lift(ns_XX h z)`; `{y:real^1 | y$1 > c}`]
         NS_P55P53_OPEN_PREIMAGE) THEN
  ASM_SIMP_TAC[NS_SIM_XX_SMOOTH; OPEN_HALFSPACE_COMPONENT_GT; IN_ELIM_THM] THEN
  REWRITE_TAC[GSYM drop; LIFT_DROP; real_gt]);;

let NS_P55P53_OPEN_XX_LT = prove
 (`!h c. &0 < h /\ h < &1 / &2
         ==> open {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ns_XX h z < c}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z:real^(3,1)finite_sum. lift(ns_XX h z)`; `{y:real^1 | y$1 < c}`]
         NS_P55P53_OPEN_PREIMAGE) THEN
  ASM_SIMP_TAC[NS_SIM_XX_SMOOTH; OPEN_HALFSPACE_COMPONENT_LT; IN_ELIM_THM] THEN
  REWRITE_TAC[GSYM drop; LIFT_DROP]);;

let NS_P55P53_AZI_LINEAR = prove
 (`linear (\z:real^(3,1)finite_sum. vector[--(fstcart z$2); fstcart z$1; &0]:real^3)`,
  REWRITE_TAC[linear; FSTCART_ADD; FSTCART_CMUL; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3;
              VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_P55P53_SMOOTH_SQRT = prove
 (`!s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> &0 < f x)
     ==> smooth_map_on s (\x. lift(sqrt(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`]
         SMOOTH_MAP_ON_LIFT_SQRT) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NS_P55P53_SMOOTH_TAC =
  REPEAT(FIRST
   [MATCH_ACCEPT_TAC SMOOTH_MAP_ON_CONST;
    MATCH_MP_TAC NS_SIM_SPACE_COORD_SMOOTH THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_SIM_SMOOTH_PD THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_SIM_SMOOTH_DROP THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_SIM_SMOOTH_ADD THEN ASM_REWRITE_TAC[] THEN TRY CONJ_TAC;
    MATCH_MP_TAC NS_SIM_SMOOTH_SUB THEN ASM_REWRITE_TAC[] THEN TRY CONJ_TAC;
    MATCH_MP_TAC NS_SIM_SMOOTH_MUL THEN ASM_REWRITE_TAC[] THEN TRY CONJ_TAC;
    MATCH_MP_TAC NS_SIM_SMOOTH_DIV THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC;
    MATCH_MP_TAC NS_P55P53_SMOOTH_SQRT THEN ASM_REWRITE_TAC[] THEN TRY CONJ_TAC;
    MATCH_MP_TAC NS_SIM_SMOOTH_POW THEN ASM_REWRITE_TAC[]]);;

let NS_P55P53_STRESS_DIV_SMOOTH = prove
 (`!s (Tt:real^(3,1)finite_sum->real^1) (Tw:real^(3,1)finite_sum->real^1).
     open s /\ (!z. z IN s ==> &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2) /\
     smooth_map_on s Tt /\ smooth_map_on s Tw
     ==> smooth_map_on s (ns_stress_div Tt Tw)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!z:real^(3,1)finite_sum.
                  z IN s ==> &0 < sqrt(fstcart z$1 pow 2 + fstcart z$2 pow 2)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:real^(3,1)finite_sum.
                  z IN s ==> ~(sqrt(fstcart z$1 pow 2 + fstcart z$2 pow 2) = &0)`
  ASSUME_TAC THENL [ASM_MESON_TAC[REAL_LT_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_stress_div Tt Tw =
     (\z. drop((\z. lift(--((ns_radial_d Tt z + &2 / sqrt(fstcart z$1 pow 2 + fstcart z$2 pow 2) *
                             drop(Tt z)) / sqrt(fstcart z$1 pow 2 + fstcart z$2 pow 2)))) z) %
          (\z:real^(3,1)finite_sum. vector[--(fstcart z$2); fstcart z$1; &0]:real^3) z -
          drop((\z. lift(ns_radial_d Tw z + &1 / sqrt(fstcart z$1 pow 2 + fstcart z$2 pow 2) *
                          drop(Tw z))) z) %
          (\z:real^(3,1)finite_sum. vector[&0; &0; &1]:real^3) z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_stress_div; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
  TRY(CONJ_TAC THENL
       [ALL_TAC;
        ASM_SIMP_TAC[smooth_map_on; CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN;
                     NS_P55P53_AZI_LINEAR]]) THEN
  REWRITE_TAC[ns_radial_d; REAL_ARITH `!x. --x = &0 - x`] THEN
  NS_P55P53_SMOOTH_TAC THEN ASM_SIMP_TAC[]);;

let NS_P55P53_STRESS_DIV_LOCAL_ZERO = prove
 (`!s (Tt:real^(3,1)finite_sum->real^1) (Tw:real^(3,1)finite_sum->real^1) z.
     open s /\ z IN s /\ (!y. y IN s ==> Tt y = vec 0 /\ Tw y = vec 0)
     ==> ns_stress_div Tt Tw z = vec 0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. partial_derivative i (Tt:real^(3,1)finite_sum->real^1) z = vec 0 /\
                    partial_derivative i (Tw:real^(3,1)finite_sum->real^1) z = vec 0`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`[i:num]`; `s:real^(3,1)finite_sum->bool`;
                     `Tt:real^(3,1)finite_sum->real^1`; `z:real^(3,1)finite_sum`]
             TEXT_ITERATED_PARTIAL_ZERO_OPEN);
      MP_TAC(ISPECL [`[i:num]`; `s:real^(3,1)finite_sum->bool`;
                     `Tw:real^(3,1)finite_sum->real^1`; `z:real^(3,1)finite_sum`]
             TEXT_ITERATED_PARTIAL_ZERO_OPEN)] THEN
    ASM_SIMP_TAC[iterated_partial];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ns_stress_div; ns_radial_d; DROP_VEC; REAL_MUL_RZERO; REAL_ADD_LID;
               real_div; REAL_MUL_LZERO; REAL_NEG_0; VECTOR_MUL_LZERO; VECTOR_SUB_RZERO]);;

let NS_P55P53_OPEN_RR2_POS = prove
 (`open {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\
                                  &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2}`,
  MP_TAC(ISPECL [`\z:real^(3,1)finite_sum. lift(ns_rr2 z)`; `{y:real^1 | y$1 > &0}`]
         NS_P55P53_OPEN_PREIMAGE) THEN
  SIMP_TAC[NS_SIM_RR2_SMOOTH; NS_QSCALE_OPEN_TIME; OPEN_HALFSPACE_COMPONENT_GT] THEN
  REWRITE_TAC[IN_ELIM_THM; GSYM drop; LIFT_DROP; real_gt; ns_rr2]);;

let NS_P55P53_RESIDUAL_SMOOTH = prove
 (`!nu s (u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1).
     open s /\ smooth_map_on s u /\ smooth_map_on s p
     ==> smooth_map_on s (ns_residual nu u p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_residual nu u p = (\z. ns_residual nu u p z)` SUBST1_TAC THENL
   [REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  REWRITE_TAC[ns_residual] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
   [ALL_TAC;
    SUBGOAL_THEN `ns_grad p = (\z. (lambda k. drop(partial_derivative k p z)):real^3)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_grad]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LAMBDA THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX]] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`;
                   `\j z. (u:real^(3,1)finite_sum->real^3) z$j % partial_derivative j u z`;
                   `1..3`] SMOOTH_MAP_ON_VSUM_OPEN) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`;
                   `\z. lift((u:real^(3,1)finite_sum->real^3) z$j)`;
                   `partial_derivative j (u:real^(3,1)finite_sum->real^3)`]
           SMOOTH_MAP_ON_MUL_DROP_OPEN) THEN
    ASM_SIMP_TAC[LIFT_DROP; SMOOTH_MAP_ON_LIFT_COMPONENT; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE;
                 ETA_AX];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN
  SUBGOAL_THEN `ns_laplacian (u:real^(3,1)finite_sum->real^3) =
                (\z. vsum(1..3) (\j. partial_derivative j (partial_derivative j u) z))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_laplacian]; ALL_TAC] THEN
  MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`;
                 `\j. partial_derivative j (partial_derivative j (u:real^(3,1)finite_sum->real^3))`;
                 `1..3`] SMOOTH_MAP_ON_VSUM_OPEN) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]);;

let NS_P55P53_ETA_SQ_LT = prove
 (`!eta. abs eta < &1 ==> eta pow 2 < &1`,
  REWRITE_TAC[ABS_SQUARE_LT_1]);;


(* ========================================================================= *)
(* Fragment f1: admissible profiles.  A profile g of w = (X, eta) is         *)
(* admissible when it is smooth on a strip X > -d, |eta| < 1 and all its    *)
(* iterated partials are bounded on every strip 0 <= X <= R, |eta| < 1.     *)
(* These are the profile coefficients of the physical fields; the class is  *)
(* closed under sums, products, partials, T_b, Z_b and radial averages.     *)
(* ========================================================================= *)

let ns_p55p53_adm = new_definition
 `ns_p55p53_adm (g:real^2->real^1) <=>
    (?d. &0 < d /\ smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} g) /\
    (!R l. ALL (\i. 1 <= i /\ i <= 2) l
           ==> ?M. !w:real^2. &0 <= w$1 /\ w$1 <= R /\ abs(w$2) < &1
                              ==> norm(iterated_partial l g w) <= M)`;;

(* A bound on the open part 0 < X < R of a strip extends to X = 0.          *)
let NS_P55P53_STRIP_CLOSURE_BOUND = prove
 (`!(f:real^2->real^N) d R M w.
     &0 < d /\ f continuous_on {y:real^2 | --d < y$1 /\ abs(y$2) < &1} /\
     (!y:real^2. &0 < y$1 /\ y$1 < R /\ abs(y$2) < &1 ==> norm(f y) <= M) /\
     &0 <= w$1 /\ w$1 < R /\ abs(w$2) < &1
     ==> norm(f w) <= M`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?e. &0 < e /\ e <= d / &2 /\ e <= (R - (w:real^2)$1) / &2 /\
                    e <= (&1 - abs(w$2)) / &2`
  STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `min (d / &2) (min ((R - (w:real^2)$1) / &2) ((&1 - abs(w$2)) / &2))` THEN
    REWRITE_TAC[REAL_LT_MIN; REAL_MIN_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y:real^2. dist(w,y) <= e
               ==> abs((w:real^2)$1 - y$1) <= e /\ abs(w$2 - y$2) <= e`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`w - y:real^2`; `1`] COMPONENT_LE_NORM) THEN
    MP_TAC(ISPECL [`w - y:real^2`; `2`] COMPONENT_LE_NORM) THEN
    REWRITE_TAC[DIMINDEX_2; ARITH; VECTOR_SUB_COMPONENT; GSYM dist] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_CLOSURE_NORM_LE THEN
  EXISTS_TAC `{y:real^2 | &0 < y$1 /\ y IN ball(w,e)}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `{y:real^2 | --d < y$1 /\ abs(y$2) < &1}` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `cball(w:real^2,e)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CLOSURE_MINIMAL THEN REWRITE_TAC[CLOSED_CBALL] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_BALL; IN_CBALL] THEN MESON_TAC[REAL_LT_IMP_LE];
      REWRITE_TAC[SUBSET; IN_CBALL; IN_ELIM_THM] THEN X_GEN_TAC `y:real^2` THEN
      DISCH_THEN(fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THEN
      ASM_REAL_ARITH_TAC];
    REWRITE_TAC[IN_ELIM_THM; IN_BALL] THEN X_GEN_TAC `y:real^2` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:real^2`) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[REAL_LT_IMP_LE]; ASM_REAL_ARITH_TAC];
    REWRITE_TAC[CLOSURE_APPROACHABLE; IN_ELIM_THM; IN_BALL] THEN
    X_GEN_TAC `k:real` THEN DISCH_TAC THEN
    EXISTS_TAC `w + (min k e / &2) % basis 1:real^2` THEN
    SUBGOAL_THEN `&0 < min k e / &2 /\ min k e / &2 < k /\ min k e / &2 < e`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_LT_MIN] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; BASIS_COMPONENT;
             DIMINDEX_2; ARITH] THEN
    REWRITE_TAC[NORM_ARITH `dist(w + x:real^2,w) = norm x /\ dist(w,w + x) = norm x`] THEN
    SIMP_TAC[NORM_MUL; NORM_BASIS; DIMINDEX_2; ARITH] THEN
    ASM_REAL_ARITH_TAC]);;

(* Admissibility from bounds on the open parts 0 < X < R of the strips.      *)
let NS_P55P53_ADM_FROM_OPEN = prove
 (`!g:real^2->real^1.
     (?d. &0 < d /\ smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} g) /\
     (!R l. ALL (\i. 1 <= i /\ i <= 2) l
            ==> ?M. !w:real^2. &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1
                               ==> norm(iterated_partial l g w) <= M)
     ==> ns_p55p53_adm g`,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC ASSUME_TAC) THEN
  REWRITE_TAC[ns_p55p53_adm] THEN CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`R:real`; `l:num list`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`abs R + &1`; `l:num list`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `M:real`) THEN
  EXISTS_TAC `M:real` THEN X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_P55P53_STRIP_CLOSURE_BOUND THEN
  MAP_EVERY EXISTS_TAC [`d:real`; `abs R + &1`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_ITERATED_PARTIAL THEN
    ASM_REWRITE_TAC[NS_P55P53_OPEN_STRIP2];
    ASM_REAL_ARITH_TAC]);;

let NS_P55P53_ADM_SMOOTH = prove
 (`!g:real^2->real^1.
     ns_p55p53_adm g
     ==> ?d. &0 < d /\ smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} g`,
  SIMP_TAC[ns_p55p53_adm]);;

let NS_P55P53_ADM_BOUND = prove
 (`!g:real^2->real^1 R l.
     ns_p55p53_adm g /\ ALL (\i. 1 <= i /\ i <= 2) l
     ==> ?M. !w:real^2. &0 <= w$1 /\ w$1 <= R /\ abs(w$2) < &1
                        ==> norm(iterated_partial l g w) <= M`,
  SIMP_TAC[ns_p55p53_adm]);;

(* Smoothness on a smaller strip.                                            *)
let NS_P55P53_STRIP_MONO = prove
 (`!d e (g:real^2->real^N).
     &0 < e /\ e <= d /\ smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} g
     ==> smooth_map_on {w:real^2 | --e < w$1 /\ abs(w$2) < &1} g`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
  EXISTS_TAC `{w:real^2 | --d < w$1 /\ abs(w$2) < &1}` THEN
  ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC);;

(* Two admissible profiles are smooth on a common strip.                     *)
let NS_P55P53_ADM_COMMON = prove
 (`!(f:real^2->real^1) (g:real^2->real^1).
     ns_p55p53_adm f /\ ns_p55p53_adm g
     ==> ?d. &0 < d /\ smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} f /\
             smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_p55p53_adm] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (X_CHOOSE_TAC `d1:real`) ASSUME_TAC)
    (CONJUNCTS_THEN2 (X_CHOOSE_TAC `d2:real`) ASSUME_TAC)) THEN
  EXISTS_TAC `min d1 d2` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[REAL_LT_MIN]; ALL_TAC] THEN CONJ_TAC THEN
  MATCH_MP_TAC NS_P55P53_STRIP_MONO THENL
   [EXISTS_TAC `d1:real`; EXISTS_TAC `d2:real`] THEN
  ASM_REWRITE_TAC[REAL_LT_MIN] THEN REAL_ARITH_TAC);;

(* Partial derivatives.                                                      *)
let NS_P55P53_ADM_PD = prove
 (`!(g:real^2->real^1) i.
     ns_p55p53_adm g /\ (i = 1 \/ i = 2) ==> ns_p55p53_adm (partial_derivative i g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_p55p53_adm] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (X_CHOOSE_TAC `d:real`) ASSUME_TAC)
                             ASSUME_TAC) THEN
  CONJ_TAC THENL
   [EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN
    ASM_REWRITE_TAC[NS_P55P53_OPEN_STRIP2];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`R:real`; `l:num list`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`R:real`; `APPEND l [i:num]`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ALL_APPEND; ALL] THEN ASM_ARITH_TAC;
    REWRITE_TAC[ITERATED_PARTIAL_APPEND; iterated_partial]]);;

let NS_P55P53_OPEN_ETA2 = prove
 (`!r. open {w:real^2 | abs(w$2) < r}`,
  GEN_TAC THEN
  SUBGOAL_THEN `{w:real^2 | abs(w$2) < r} = {w | w$2 > --r} INTER {w | w$2 < r}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC OPEN_INTER THEN
    REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT]]);;

(* Profiles smooth on |eta| < 2 are admissible (compactness).                *)
let NS_P55P53_ADM_GLOBAL = prove
 (`!g:real^2->real^1.
     smooth_map_on {w:real^2 | abs(w$2) < &2} g ==> ns_p55p53_adm g`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55p53_adm] THEN CONJ_TAC THENL
   [EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{w:real^2 | abs(w$2) < &2}` THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`R:real`; `l:num list`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`g:real^2->real^1`; `{w:real^2 | abs(w$2) < &2}`;
                 `interval[vector[&0; --(&1)]:real^2, vector[R; &1]]`]
         NS_P55P53_COMPACT_JET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[COMPACT_INTERVAL; NS_P55P53_OPEN_ETA2] THEN
    REWRITE_TAC[SUBSET; IN_INTERVAL; IN_ELIM_THM; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
    REAL_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_TAC `M:real` o SPEC `l:num list`) THEN
    EXISTS_TAC `M:real` THEN X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[IN_INTERVAL; DIMINDEX_2; FORALL_2; VECTOR_2] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Algebra of admissible profiles.                                           *)
(* ------------------------------------------------------------------------- *)

let NS_P55P53_ADM_ADD = prove
 (`!(f:real^2->real^1) g.
     ns_p55p53_adm f /\ ns_p55p53_adm g ==> ns_p55p53_adm (\w. f w + g w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^2->real^1`; `g:real^2->real^1`] NS_P55P53_ADM_COMMON) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[ns_p55p53_adm] THEN CONJ_TAC THENL
   [EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[NS_P55P53_OPEN_STRIP2];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`R:real`; `l:num list`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:real^2->real^1`; `R:real`; `l:num list`] NS_P55P53_ADM_BOUND) THEN
  MP_TAC(ISPECL [`g:real^2->real^1`; `R:real`; `l:num list`] NS_P55P53_ADM_BOUND) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `M2:real`) THEN DISCH_THEN(X_CHOOSE_TAC `M1:real`) THEN
  EXISTS_TAC `M1 + M2:real` THEN X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `{w:real^2 | --d < w$1 /\ abs(w$2) < &1}`;
                 `f:real^2->real^1`; `g:real^2->real^1`] NS_JET_ITERATED_PARTIAL_ADD) THEN
  ASM_REWRITE_TAC[NS_P55P53_OPEN_STRIP2] THEN
  DISCH_THEN(MP_TAC o SPEC `w:real^2`) THEN
  ANTS_TAC THENL [REWRITE_TAC[IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC(NORM_ARITH
    `norm(a:real^1) <= M1 /\ norm(b:real^1) <= M2 ==> norm(a + b) <= M1 + M2`) THEN
  ASM_SIMP_TAC[]);;

let NS_P55P53_ADM_CMUL = prove
 (`!(f:real^2->real^1) c. ns_p55p53_adm f ==> ns_p55p53_adm (\w. c % f w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_p55p53_adm] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `d:real`) ASSUME_TAC) THEN CONJ_TAC THENL
   [EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[NS_P55P53_OPEN_STRIP2; ETA_AX];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`R:real`; `l:num list`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`R:real`; `l:num list`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `M:real`) THEN EXISTS_TAC `abs c * M` THEN
  X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `{w:real^2 | --d < w$1 /\ abs(w$2) < &1}`; `c:real`;
                 `f:real^2->real^1`] NS_P55P53_ITERATED_PARTIAL_CMUL) THEN
  ASM_REWRITE_TAC[NS_P55P53_OPEN_STRIP2] THEN DISCH_THEN(MP_TAC o SPEC `w:real^2`) THEN
  ANTS_TAC THENL [REWRITE_TAC[IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[NORM_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[REAL_ABS_POS]);;

let NS_P55P53_ADM_MUL = prove
 (`!(f:real^2->real^1) (g:real^2->real^1).
     ns_p55p53_adm f /\ ns_p55p53_adm g ==> ns_p55p53_adm (\w. drop(f w) % g w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^2->real^1`; `g:real^2->real^1`] NS_P55P53_ADM_COMMON) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN MATCH_MP_TAC NS_P55P53_ADM_FROM_OPEN THEN
  CONJ_TAC THENL
   [EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[NS_P55P53_OPEN_STRIP2];
    ALL_TAC] THEN
  X_GEN_TAC `R:real` THEN
  ABBREV_TAC `S = {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}` THEN
  SUBGOAL_THEN `open (S:real^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN
    SUBGOAL_THEN `{w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} =
                  {w | &0 < w$1 /\ abs(w$2) < &1} INTER {w | w$1 < R}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN MESON_TAC[];
      MATCH_MP_TAC OPEN_INTER THEN
      REWRITE_TAC[NS_P55P53_OPEN_STRIP2; OPEN_HALFSPACE_COMPONENT_LT]];
    ALL_TAC] THEN
  SUBGOAL_THEN `S SUBSET {w:real^2 | --d < w$1 /\ abs(w$2) < &1}` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[IMP_CONJ] THEN
  SUBGOAL_THEN
   `!l. ALL (\i. 1 <= i /\ i <= dimindex(:2)) l
        ==> ?M. !x. x IN S ==> norm(iterated_partial l (\w. drop((f:real^2->real^1) w) % (g:real^2->real^1) w) x) <= M`
  MP_TAC THENL
   [MATCH_MP_TAC NS_P55P53_PROD_LISTS THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[SMOOTH_MAP_ON_SUBSET];
      ASM_MESON_TAC[SMOOTH_MAP_ON_SUBSET];
      REWRITE_TAC[DIMINDEX_2] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`f:real^2->real^1`; `R:real`; `l:num list`] NS_P55P53_ADM_BOUND) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
      DISCH_TAC THEN EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[DIMINDEX_2] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`g:real^2->real^1`; `R:real`; `l:num list`] NS_P55P53_ADM_BOUND) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
      DISCH_TAC THEN EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    REWRITE_TAC[DIMINDEX_2] THEN DISCH_TAC THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN DISCH_TAC THEN
    X_GEN_TAC `w:real^2` THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXPAND_TAC "S" THEN ASM_REWRITE_TAC[IN_ELIM_THM]]);;

(* Lifted real forms.                                                        *)
let NS_P55P53_ADM_CONST = prove
 (`!c:real^1. ns_p55p53_adm (\w:real^2. c)`,
  GEN_TAC THEN MATCH_MP_TAC NS_P55P53_ADM_GLOBAL THEN REWRITE_TAC[SMOOTH_MAP_ON_CONST]);;

let NS_P55P53_ADM_COORD = prove
 (`!k. ns_p55p53_adm (\w:real^2. lift(w$k))`,
  GEN_TAC THEN MATCH_MP_TAC NS_P55P53_ADM_GLOBAL THEN
  SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE; NS_P55P53_OPEN_ETA2]);;

let NS_P55P53_ADM_DROP = prove
 (`!g:real^2->real^1. ns_p55p53_adm g ==> ns_p55p53_adm (\w. lift(drop(g w)))`,
  REWRITE_TAC[LIFT_DROP; ETA_AX]);;

let NS_P55P53_ADM_PD_R = prove
 (`!(g:real^2->real^1) i.
     ns_p55p53_adm g /\ (i = 1 \/ i = 2)
     ==> ns_p55p53_adm (\w. lift(drop(partial_derivative i g w)))`,
  REWRITE_TAC[LIFT_DROP; ETA_AX; NS_P55P53_ADM_PD]);;

let NS_P55P53_ADM_ADD_R = prove
 (`!(f:real^2->real) g.
     ns_p55p53_adm (\w. lift(f w)) /\ ns_p55p53_adm (\w. lift(g w))
     ==> ns_p55p53_adm (\w. lift(f w + g w))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_ADD] THEN
  MATCH_MP_TAC(REWRITE_RULE[] (ISPECL [`\w:real^2. lift((f:real^2->real) w)`;
                                      `\w:real^2. lift((g:real^2->real) w)`] NS_P55P53_ADM_ADD)) THEN
  ASM_REWRITE_TAC[]);;

let NS_P55P53_ADM_CMUL_R = prove
 (`!(f:real^2->real) c.
     ns_p55p53_adm (\w. lift(f w)) ==> ns_p55p53_adm (\w. lift(c * f w))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_CMUL] THEN
  MP_TAC(ISPECL [`\w:real^2. lift((f:real^2->real) w)`; `c:real`] NS_P55P53_ADM_CMUL) THEN
  ASM_REWRITE_TAC[]);;

let NS_P55P53_ADM_NEG_R = prove
 (`!(f:real^2->real).
     ns_p55p53_adm (\w. lift(f w)) ==> ns_p55p53_adm (\w. lift(--(f w)))`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[REAL_ARITH `--x = --(&1) * x`] THEN
  MATCH_MP_TAC NS_P55P53_ADM_CMUL_R THEN ASM_REWRITE_TAC[]);;

let NS_P55P53_ADM_SUB_R = prove
 (`!(f:real^2->real) g.
     ns_p55p53_adm (\w. lift(f w)) /\ ns_p55p53_adm (\w. lift(g w))
     ==> ns_p55p53_adm (\w. lift(f w - g w))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_sub] THEN
  MATCH_MP_TAC NS_P55P53_ADM_ADD_R THEN ASM_SIMP_TAC[NS_P55P53_ADM_NEG_R]);;

let NS_P55P53_ADM_MUL_R = prove
 (`!(f:real^2->real) g.
     ns_p55p53_adm (\w. lift(f w)) /\ ns_p55p53_adm (\w. lift(g w))
     ==> ns_p55p53_adm (\w. lift(f w * g w))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\w:real^2. lift((f:real^2->real) w)`;
                 `\w:real^2. lift((g:real^2->real) w)`] NS_P55P53_ADM_MUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP; GSYM LIFT_CMUL]);;

let NS_P55P53_ADM_CONST_R = prove
 (`!c. ns_p55p53_adm (\w:real^2. lift c)`,
  REWRITE_TAC[NS_P55P53_ADM_CONST]);;

let NS_P55P53_ADM_POW_R = prove
 (`!(f:real^2->real) n.
     ns_p55p53_adm (\w. lift(f w)) ==> ns_p55p53_adm (\w. lift(f w pow n))`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[real_pow; NS_P55P53_ADM_CONST_R] THEN
  DISCH_TAC THEN MATCH_MP_TAC NS_P55P53_ADM_MUL_R THEN ASM_SIMP_TAC[]);;

let NS_P55P53_ADM_INVL = prove
 (`!h. &0 < h /\ h < &1 / &8
       ==> ns_p55p53_adm (\w:real^2. lift(inv(&1 - &2 * h * w$2 pow 2)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55P53_ADM_GLOBAL THEN
  MP_TAC(ISPECL [`{w:real^2 | abs(w$2) < &2}`;
                 `\w:real^2. lift(&1 - &2 * h * w$2 pow 2)`] SMOOTH_MAP_ON_LIFT_INV) THEN
  REWRITE_TAC[LIFT_DROP; NS_P55P53_OPEN_ETA2] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [ASSUME_TAC(SPEC `&2` NS_P55P53_OPEN_ETA2) THEN NS_P55P53_SMOOTH2_TAC;
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
    MATCH_MP_TAC NS_P55P53_LH_POS2 THEN ASM_REWRITE_TAC[]]);;

(* A tactic for admissibility of lifted real expressions.                    *)
let NS_P55P53_ADM_TAC =
  REPEAT(FIRST
   [MATCH_ACCEPT_TAC NS_P55P53_ADM_CONST_R;
    MATCH_ACCEPT_TAC NS_P55P53_ADM_COORD;
    FIRST_ASSUM MATCH_ACCEPT_TAC;
    MATCH_MP_TAC NS_P55P53_ADM_PD_R THEN ASM_REWRITE_TAC[] THEN NO_TAC;
    MATCH_MP_TAC NS_P55P53_ADM_DROP THEN REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_P55P53_ADM_ADD_R THEN CONJ_TAC;
    MATCH_MP_TAC NS_P55P53_ADM_SUB_R THEN CONJ_TAC;
    MATCH_MP_TAC NS_P55P53_ADM_MUL_R THEN CONJ_TAC;
    MATCH_MP_TAC NS_P55P53_ADM_NEG_R;
    MATCH_MP_TAC NS_P55P53_ADM_POW_R]);;

(* The operators T_b, Z_b and Z^[2] of (4.2) preserve admissibility.         *)
let NS_P55P53_ADM_TB = prove
 (`!h b (g:real^2->real^1).
     &0 < h /\ h < &1 / &8 /\ ns_p55p53_adm g
     ==> ns_p55p53_adm (\w. lift(ns_Tb h b g w))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_Tb; real_div] THEN
  MATCH_MP_TAC NS_P55P53_ADM_MUL_R THEN CONJ_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[NS_P55P53_ADM_INVL]] THEN
  NS_P55P53_ADM_TAC);;

let NS_P55P53_ADM_ZB = prove
 (`!h b (g:real^2->real^1).
     &0 < h /\ h < &1 / &8 /\ ns_p55p53_adm g
     ==> ns_p55p53_adm (\w. lift(ns_Zb h b g w))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_Zb; real_div] THEN
  MATCH_MP_TAC NS_P55P53_ADM_MUL_R THEN CONJ_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[NS_P55P53_ADM_INVL]] THEN
  NS_P55P53_ADM_TAC);;

let NS_P55P53_ADM_Z2 = prove
 (`!h a (g:real^2->real^1).
     &0 < h /\ h < &1 / &8 /\ ns_p55p53_adm g
     ==> ns_p55p53_adm (\w. lift(ns_p55_Z2 h a g w))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55_Z2] THEN
  MATCH_MP_TAC NS_P55P53_ADM_ZB THEN ASM_SIMP_TAC[NS_P55P53_ADM_ZB]);;

(* ------------------------------------------------------------------------- *)
(* Weighted radial averages int_0^1 s^k U(s X, eta) ds.                       *)
(* ------------------------------------------------------------------------- *)

let ns_p55p53_avgpow = new_definition
 `ns_p55p53_avgpow k (U:real^2->real^1) (w:real^2) =
    lift(real_integral (real_interval[&0,&1]) (\s. s pow k * ns_pv U (s * w$1) (w$2)))`;;

let NS_P55P53_AVGPOW_SMOOTH = prove
 (`!d k (U:real^2->real^1).
     &0 < d /\ smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} U
     ==> smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} (ns_p55p53_avgpow k U) /\
         !w. w IN {w:real^2 | --d < w$1 /\ abs(w$2) < &1}
             ==> partial_derivative 1 (ns_p55p53_avgpow k U) w =
                 ns_p55p53_avgpow (k + 1) (partial_derivative 1 U) w /\
                 partial_derivative 2 (ns_p55p53_avgpow k U) w =
                 ns_p55p53_avgpow k (partial_derivative 2 U) w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`{w:real^2 | --d < w$1 /\ abs(w$2) < &1}`; `U:real^2->real^1`; `k:num`]
         NS_AVG_POW_SMOOTH) THEN
  ASM_SIMP_TAC[NS_P55P53_OPEN_STRIP2; NS_P55P53_STRIP_STAR] THEN
  SUBGOAL_THEN
   `ns_p55p53_avgpow k (U:real^2->real^1) =
    (\w. lift(real_integral (real_interval[&0,&1]) (\s. s pow k * ns_pv U (s * w$1) (w$2))))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_p55p53_avgpow]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM DROP_EQ; ns_p55p53_avgpow; LIFT_DROP] THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[ns_pX; ns_peta; ns_pv]);;

let NS_P55P53_AVGPOW_ITER = prove
 (`!l d. &0 < d /\ ALL (\i. 1 <= i /\ i <= 2) l
         ==> !k (U:real^2->real^1).
               smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} U
               ==> ?k'. !w. w IN {w:real^2 | --d < w$1 /\ abs(w$2) < &1}
                            ==> iterated_partial l (ns_p55p53_avgpow k U) w =
                                ns_p55p53_avgpow k' (iterated_partial l U) w`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial; ALL] THENL
   [MESON_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `d:real` THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `U:real^2->real^1`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `d:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`k:num`; `U:real^2->real^1`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `k1:num`) THEN
  SUBGOAL_THEN
   `smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1}
                  (iterated_partial t (U:real^2->real^1))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_ITERATED_PARTIAL THEN
    ASM_REWRITE_TAC[NS_P55P53_OPEN_STRIP2];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`d:real`; `k1:num`; `iterated_partial t (U:real^2->real^1)`]
         NS_P55P53_AVGPOW_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!w. w IN {w:real^2 | --d < w$1 /\ abs(w$2) < &1}
        ==> partial_derivative h (iterated_partial t (ns_p55p53_avgpow k (U:real^2->real^1))) w =
            partial_derivative h (ns_p55p53_avgpow k1 (iterated_partial t U)) w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `{w:real^2 | --d < w$1 /\ abs(w$2) < &1}` THEN
    ASM_SIMP_TAC[NS_P55P53_OPEN_STRIP2];
    ALL_TAC] THEN
  SUBGOAL_THEN `h = 1 \/ h = 2` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;
    EXISTS_TAC `k1 + 1` THEN ASM_SIMP_TAC[];
    EXISTS_TAC `k1:num` THEN ASM_SIMP_TAC[]]);;

let NS_P55P53_AVGPOW_BOUND = prove
 (`!(G:real^2->real^1) d k M (w:real^2).
     &0 < d /\ smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} G /\
     (!s. &0 <= s /\ s <= &1 ==> norm(G(vector[s * w$1; w$2])) <= M) /\
     &0 <= w$1 /\ abs(w$2) < &1
     ==> norm(ns_p55p53_avgpow k G w) <= M`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55p53_avgpow; NORM_LIFT] THEN
  SUBGOAL_THEN `&0 <= M` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `norm((G:real^2->real^1)(vector[&0 * (w:real^2)$1; w$2]))` THEN
    REWRITE_TAC[NORM_POS_LE] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\s. s pow k * ns_pv (G:real^2->real^1) (s * (w:real^2)$1) (w$2))
      real_integrable_on real_interval[&0,&1]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN
    SIMP_TAC[REAL_CONTINUOUS_ON_POW; REAL_CONTINUOUS_ON_ID] THEN
    REWRITE_TAC[ns_pv] THEN MATCH_MP_TAC NSPA_RAY_CONTINUOUS THEN
    EXISTS_TAC `{w:real^2 | --d < w$1 /\ abs(w$2) < &1}` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON] THEN
    REWRITE_TAC[IN_REAL_INTERVAL; IN_ELIM_THM; VECTOR_2] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`s:real`; `(w:real^2)$1`] REAL_LE_MUL) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\s. s pow k * ns_pv (G:real^2->real^1) (s * (w:real^2)$1) (w$2)`; `&0`; `&1`;
                 `real_integral (real_interval[&0,&1])
                    (\s. s pow k * ns_pv (G:real^2->real^1) (s * (w:real^2)$1) (w$2))`; `M:real`]
         HAS_REAL_INTEGRAL_BOUND) THEN
  ASM_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL; REAL_POS; REAL_SUB_RZERO;
                  REAL_MUL_RID] THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
  X_GEN_TAC `s:real` THEN STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN SIMP_TAC[REAL_ABS_POS; REAL_POW_LE] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[ns_pv; GSYM NORM_1] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[]]);;

let NS_P55P53_ADM_AVGPOW = prove
 (`!k (U:real^2->real^1). ns_p55p53_adm U ==> ns_p55p53_adm (ns_p55p53_avgpow k U)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC o MATCH_MP NS_P55P53_ADM_SMOOTH) THEN
  REWRITE_TAC[ns_p55p53_adm] THEN CONJ_TAC THENL
   [EXISTS_TAC `d:real` THEN ASM_SIMP_TAC[NS_P55P53_AVGPOW_SMOOTH]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`R:real`; `l:num list`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `d:real`] NS_P55P53_AVGPOW_ITER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`k:num`; `U:real^2->real^1`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `k1:num`) THEN
  MP_TAC(ISPECL [`U:real^2->real^1`; `R:real`; `l:num list`] NS_P55P53_ADM_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `M:real`) THEN
  EXISTS_TAC `M:real` THEN X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
  SUBGOAL_THEN `w IN {w:real^2 | --d < w$1 /\ abs(w$2) < &1}` ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC NS_P55P53_AVGPOW_BOUND THEN
  EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_ITERATED_PARTIAL THEN
    ASM_REWRITE_TAC[NS_P55P53_OPEN_STRIP2];
    X_GEN_TAC `s:real` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[VECTOR_2] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      TRANS_TAC REAL_LE_TRANS `&1 * (w:real^2)$1` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC]]]);;

(* ========================================================================= *)
(* Fragment f2: physical fields of similarity form and their derivatives,  *)
(* the derivative scaling (5.26).  A term is the scalar field                *)
(*   q^b x1^a1 x2^a2 g(X, eta)                                              *)
(* with g admissible; its weight is b + (a1 + a2) / 2, since |x_i| is at     *)
(* most sqrt(2 q X).  The class ns_p55p53_cl h e consists of the finite sums *)
(* of terms of weight >= e, as maps on T1 = {t < 1}.  Each physical partial *)
(* derivative maps the class of weight e into the class of weight e - 1.    *)
(* ========================================================================= *)

let ns_p55p53_term = new_definition
 `ns_p55p53_term h b a1 a2 (g:real^2->real^1) (z:real^(3,1)finite_sum) =
    lift(ns_qq h z rpow b * (fstcart z$1 pow a1 * fstcart z$2 pow a2) *
         drop(g(ns_sim_map h z)))`;;

let ns_p55p53_cl_RULES,ns_p55p53_cl_INDUCT,ns_p55p53_cl_CASES = new_inductive_definition
 `(!b a1 a2 (g:real^2->real^1) (Fd:real^(3,1)finite_sum->real^1).
     ns_p55p53_adm g /\ e <= b + (&a1 + &a2) / &2 /\
     (!z. drop(sndcart z) < &1 ==> Fd z = ns_p55p53_term h b a1 a2 g z)
     ==> ns_p55p53_cl h e Fd) /\
  (!(Fd:real^(3,1)finite_sum->real^1) F1 F2.
     ns_p55p53_cl h e F1 /\ ns_p55p53_cl h e F2 /\
     (!z. drop(sndcart z) < &1 ==> Fd z = F1 z + F2 z)
     ==> ns_p55p53_cl h e Fd)`;;

let NS_P55P53_CL_RULE1 = prove
 (`!h e b a1 a2 (g:real^2->real^1) (Fd:real^(3,1)finite_sum->real^1).
     ns_p55p53_adm g /\ e <= b + (&a1 + &a2) / &2 /\
     (!z. drop(sndcart z) < &1 ==> Fd z = ns_p55p53_term h b a1 a2 g z)
     ==> ns_p55p53_cl h e Fd`,
  MESON_TAC[ns_p55p53_cl_RULES]);;

let NS_P55P53_CL_RULE2 = prove
 (`!h e (Fd:real^(3,1)finite_sum->real^1) F1 F2.
     ns_p55p53_cl h e F1 /\ ns_p55p53_cl h e F2 /\
     (!z. drop(sndcart z) < &1 ==> Fd z = F1 z + F2 z)
     ==> ns_p55p53_cl h e Fd`,
  MESON_TAC[ns_p55p53_cl_RULES]);;

let NS_P55P53_T1_OPEN = prove
 (`open {z:real^(3,1)finite_sum | drop(sndcart z) < &1}`,
  MP_TAC(ISPECL [`&1 / &4`; `(:real^2)`] NS_SIM_OPEN_DOMAIN) THEN
  ANTS_TAC THENL [REWRITE_TAC[OPEN_UNIV] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[IN_UNIV]);;

(* Profiles on the image of T1.                                              *)
let NS_P55P53_SIM_IN_STRIP = prove
 (`!h d (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ &0 < d /\ drop(sndcart z) < &1
     ==> ns_sim_map h z IN {w:real^2 | --d < w$1 /\ abs(w$2) < &1} /\
         &0 <= (ns_sim_map h z)$1 /\ abs((ns_sim_map h z)$2) < &1 /\
         ns_sim_map h z = vector[ns_XX h z; ns_eta h z]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_SIM_ETA_X_BOUNDS) THEN
  ASM_REWRITE_TAC[ns_sim_map; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC);;

let NS_P55P53_MONO_SMOOTH = prove
 (`!s a1 a2. open s
             ==> smooth_map_on s (\z:real^(3,1)finite_sum.
                                    lift(fstcart z$1 pow a1 * fstcart z$2 pow a2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`; `1`] NS_SIM_SPACE_COORD_SMOOTH) THEN
  MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`; `2`] NS_SIM_SPACE_COORD_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC NS_SIM_SMOOTH_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC NS_SIM_SMOOTH_POW THEN ASM_REWRITE_TAC[]);;

let NS_P55P53_TERM_EQ = prove
 (`!h b a1 a2 (g:real^2->real^1).
     ns_p55p53_term h b a1 a2 g =
     (\z. drop(lift(fstcart z$1 pow a1 * fstcart z$2 pow a2)) %
          lift(ns_qq h z rpow b * drop(g(ns_sim_map h z))))`,
  REWRITE_TAC[FUN_EQ_THM; ns_p55p53_term; LIFT_DROP; GSYM LIFT_CMUL] THEN
  REPEAT GEN_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

let NS_P55P53_PROF_SMOOTH = prove
 (`!h b (g:real^2->real^1).
     &0 < h /\ h < &1 / &2 /\ ns_p55p53_adm g
     ==> smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1}
                       (\z. lift(ns_qq h z rpow b * drop(g(ns_sim_map h z))))`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC o MATCH_MP NS_P55P53_ADM_SMOOTH) THEN
  MP_TAC(ISPECL [`h:real`; `b:real`; `{w:real^2 | --d < w$1 /\ abs(w$2) < &1}`;
                 `g:real^2->real^1`] NS_SIM_PROFILE_SMOOTH) THEN
  ASM_REWRITE_TAC[NS_P55P53_OPEN_STRIP2] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN
  EQ_TAC THEN SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `d:real`; `z:real^(3,1)finite_sum`] NS_P55P53_SIM_IN_STRIP) THEN
  ASM_SIMP_TAC[IN_ELIM_THM]);;

let NS_P55P53_TERM_SMOOTH = prove
 (`!h b a1 a2 (g:real^2->real^1).
     &0 < h /\ h < &1 / &2 /\ ns_p55p53_adm g
     ==> smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1}
                       (ns_p55p53_term h b a1 a2 g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_P55P53_TERM_EQ] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
  ASM_SIMP_TAC[NS_P55P53_T1_OPEN; NS_P55P53_MONO_SMOOTH; NS_P55P53_PROF_SMOOTH]);;

(* ------------------------------------------------------------------------- *)
(* Basic closure properties of the class.                                    *)
(* ------------------------------------------------------------------------- *)

let NS_P55P53_CL_SMOOTH = prove
 (`!h e. &0 < h /\ h < &1 / &2
         ==> !Fd:real^(3,1)finite_sum->real^1.
               ns_p55p53_cl h e Fd
               ==> smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} Fd`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC ns_p55p53_cl_INDUCT THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `ns_p55p53_term h b a1 a2 (g:real^2->real^1)` THEN
    ASM_SIMP_TAC[NS_P55P53_T1_OPEN; NS_P55P53_TERM_SMOOTH; IN_ELIM_THM];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `\z. (F1:real^(3,1)finite_sum->real^1) z + F2 z` THEN
    ASM_SIMP_TAC[NS_P55P53_T1_OPEN; IN_ELIM_THM] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[NS_P55P53_T1_OPEN]]);;

let NS_P55P53_CL_ADD = prove
 (`!h e (F1:real^(3,1)finite_sum->real^1) F2.
     ns_p55p53_cl h e F1 /\ ns_p55p53_cl h e F2
     ==> ns_p55p53_cl h e (\z. F1 z + F2 z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55P53_CL_RULE2 THEN
  MAP_EVERY EXISTS_TAC [`F1:real^(3,1)finite_sum->real^1`; `F2:real^(3,1)finite_sum->real^1`] THEN
  ASM_REWRITE_TAC[]);;

let NS_P55P53_CL_TERM = prove
 (`!h e b a1 a2 (g:real^2->real^1).
     ns_p55p53_adm g /\ e <= b + (&a1 + &a2) / &2
     ==> ns_p55p53_cl h e (ns_p55p53_term h b a1 a2 g)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55P53_CL_RULE1 THEN
  MAP_EVERY EXISTS_TAC [`b:real`; `a1:num`; `a2:num`; `g:real^2->real^1`] THEN
  ASM_REWRITE_TAC[]);;

let NS_P55P53_CL_EQ = prove
 (`!h e (Fd:real^(3,1)finite_sum->real^1) G.
     ns_p55p53_cl h e Fd /\ (!z. drop(sndcart z) < &1 ==> G z = Fd z)
     ==> ns_p55p53_cl h e G`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
  ONCE_REWRITE_TAC[ns_p55p53_cl_CASES] THEN STRIP_TAC THENL
   [DISJ1_TAC THEN
    MAP_EVERY EXISTS_TAC [`b:real`; `a1:num`; `a2:num`; `g:real^2->real^1`] THEN
    ASM_SIMP_TAC[];
    DISJ2_TAC THEN
    MAP_EVERY EXISTS_TAC [`F1:real^(3,1)finite_sum->real^1`;
                          `F2:real^(3,1)finite_sum->real^1`] THEN
    ASM_SIMP_TAC[]]);;

let NS_P55P53_CL_MONO = prove
 (`!h e e'. e' <= e
            ==> !Fd:real^(3,1)finite_sum->real^1.
                  ns_p55p53_cl h e Fd ==> ns_p55p53_cl h e' Fd`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC ns_p55p53_cl_INDUCT THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55P53_CL_RULE1 THEN
    MAP_EVERY EXISTS_TAC [`b:real`; `a1:num`; `a2:num`; `g:real^2->real^1`] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55P53_CL_RULE2 THEN
    MAP_EVERY EXISTS_TAC [`F1:real^(3,1)finite_sum->real^1`;
                          `F2:real^(3,1)finite_sum->real^1`] THEN
    ASM_SIMP_TAC[]]);;

let NS_P55P53_CL_CMUL = prove
 (`!h e c. !Fd:real^(3,1)finite_sum->real^1.
             ns_p55p53_cl h e Fd ==> ns_p55p53_cl h e (\z. c % Fd z)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC ns_p55p53_cl_INDUCT THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55P53_CL_RULE1 THEN
    MAP_EVERY EXISTS_TAC [`b:real`; `a1:num`; `a2:num`; `\w:real^2. c % (g:real^2->real^1) w`] THEN
    ASM_SIMP_TAC[NS_P55P53_ADM_CMUL; ns_p55p53_term] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[DROP_CMUL; GSYM LIFT_CMUL] THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55P53_CL_RULE2 THEN
    MAP_EVERY EXISTS_TAC [`\z. c % (F1:real^(3,1)finite_sum->real^1) z`;
                          `\z. c % (F2:real^(3,1)finite_sum->real^1) z`] THEN
    ASM_SIMP_TAC[VECTOR_ADD_LDISTRIB]]);;

let NS_P55P53_CL_ZERO = prove
 (`!h e. ns_p55p53_cl h e (\z:real^(3,1)finite_sum. vec 0)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC NS_P55P53_CL_RULE1 THEN
  MAP_EVERY EXISTS_TAC [`e:real`; `0`; `0`; `\w:real^2. vec 0:real^1`] THEN
  REWRITE_TAC[NS_P55P53_ADM_CONST; ns_p55p53_term; DROP_VEC; REAL_MUL_RZERO; LIFT_NUM] THEN
  REAL_ARITH_TAC);;

let NS_P55P53_CL_NEG = prove
 (`!h e (Fd:real^(3,1)finite_sum->real^1).
     ns_p55p53_cl h e Fd ==> ns_p55p53_cl h e (\z. --(Fd z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `e:real`; `--(&1)`; `Fd:real^(3,1)finite_sum->real^1`]
         NS_P55P53_CL_CMUL) THEN
  ASM_REWRITE_TAC[VECTOR_ARITH `--(&1) % x = --x:real^N`]);;

let NS_P55P53_CL_SUB = prove
 (`!h e (F1:real^(3,1)finite_sum->real^1) F2.
     ns_p55p53_cl h e F1 /\ ns_p55p53_cl h e F2
     ==> ns_p55p53_cl h e (\z. F1 z - F2 z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[VECTOR_SUB] THEN
  MP_TAC(ISPECL [`h:real`; `e:real`; `F1:real^(3,1)finite_sum->real^1`;
                 `\z. --((F2:real^(3,1)finite_sum->real^1) z)`] NS_P55P53_CL_ADD) THEN
  ASM_SIMP_TAC[NS_P55P53_CL_NEG]);;

let NS_P55P53_CL_VSUM = prove
 (`!h e (Fd:A->real^(3,1)finite_sum->real^1) s.
     FINITE s /\ (!k. k IN s ==> ns_p55p53_cl h e (Fd k))
     ==> ns_p55p53_cl h e (\z. vsum s (\k. Fd k z))`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  SIMP_TAC[VSUM_CLAUSES; NS_P55P53_CL_ZERO; FORALL_IN_INSERT] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `e:real`; `(Fd:A->real^(3,1)finite_sum->real^1) x`;
                 `\z. vsum s (\k. (Fd:A->real^(3,1)finite_sum->real^1) k z)`]
         NS_P55P53_CL_ADD) THEN
  ASM_SIMP_TAC[ETA_AX]);;

let NS_P55P53_MONO_PD = prove
 (`!a1 a2 i (z:real^(3,1)finite_sum).
     1 <= i /\ i <= 4
     ==> partial_derivative i (\z. lift(fstcart z$1 pow a1 * fstcart z$2 pow a2)) z =
         lift(if i = 1 then &a1 * fstcart z$1 pow (a1 - 1) * fstcart z$2 pow a2
              else if i = 2 then &a2 * fstcart z$1 pow a1 * fstcart z$2 pow (a2 - 1)
              else &0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_SIM_PD_LINE THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
    SIMP_TAC[NS_P55P53_MONO_SMOOTH; OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[LIFT_DROP] THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3 \/ i = 4` MP_TAC THENL
   [ASM_ARITH_TAC; STRIP_TAC] THEN
  ASM_SIMP_TAC[NS_SIM_LINE_SPACE; NS_SIM_LINE_TIME; ARITH; REAL_ADD_RID] THEN
  REAL_DIFF_TAC THEN REWRITE_TAC[REAL_ADD_RID; REAL_ADD_LID] THEN CONV_TAC REAL_RING);;

let NS_P55P53_TERM_PD = prove
 (`!h b a1 a2 (g:real^2->real^1) (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ ns_p55p53_adm g /\ drop(sndcart z) < &1
     ==> partial_derivative 1 (ns_p55p53_term h b a1 a2 g) z =
         ns_p55p53_term h (b - &1) (a1 + 1) a2 (partial_derivative 1 g) z +
         ns_p55p53_term h b (a1 - 1) a2 (\w. &a1 % g w) z /\
         partial_derivative 2 (ns_p55p53_term h b a1 a2 g) z =
         ns_p55p53_term h (b - &1) a1 (a2 + 1) (partial_derivative 1 g) z +
         ns_p55p53_term h b a1 (a2 - 1) (\w. &a2 % g w) z /\
         partial_derivative 3 (ns_p55p53_term h b a1 a2 g) z =
         ns_p55p53_term h (b - (&1 / &2 - h)) a1 a2 (\w. lift(ns_Zb h b g w)) z /\
         partial_derivative 4 (ns_p55p53_term h b a1 a2 g) z =
         ns_p55p53_term h (b - &1) a1 a2 (\w. lift(ns_Tb h b g w)) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC o MATCH_MP NS_P55P53_ADM_SMOOTH) THEN
  MP_TAC(SPECL [`h:real`; `d:real`; `z:real^(3,1)finite_sum`] NS_P55P53_SIM_IN_STRIP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. partial_derivative i (ns_p55p53_term h b a1 a2 (g:real^2->real^1)) z =
        drop(lift(fstcart z$1 pow a1 * fstcart z$2 pow a2)) %
        partial_derivative i (\z. lift(ns_qq h z rpow b * drop(g(ns_sim_map h z)))) z +
        drop(partial_derivative i (\z. lift(fstcart z$1 pow a1 * fstcart z$2 pow a2)) z) %
        lift(ns_qq h z rpow b * drop(g(ns_sim_map h z)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[NS_P55P53_TERM_EQ] THEN
    MATCH_MP_TAC PARTIAL_DERIVATIVE_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
    ASM_SIMP_TAC[NS_P55P53_T1_OPEN; IN_ELIM_THM; NS_P55P53_MONO_SMOOTH;
                 NS_P55P53_PROF_SMOOTH];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[NS_P55P53_MONO_PD; ARITH] THEN
  MP_TAC(ISPECL [`h:real`; `b:real`; `{w:real^2 | --d < w$1 /\ abs(w$2) < &1}`;
                 `g:real^2->real^1`; `z:real^(3,1)finite_sum`] NS_SIM_PROFILE_DX) THEN
  MP_TAC(ISPECL [`h:real`; `b:real`; `{w:real^2 | --d < w$1 /\ abs(w$2) < &1}`;
                 `g:real^2->real^1`; `z:real^(3,1)finite_sum`] NS_SIM_PROFILE_DZ) THEN
  MP_TAC(ISPECL [`h:real`; `b:real`; `{w:real^2 | --d < w$1 /\ abs(w$2) < &1}`;
                 `g:real^2->real^1`; `z:real^(3,1)finite_sum`] NS_SIM_PROFILE_DT) THEN
  ASM_REWRITE_TAC[NS_P55P53_OPEN_STRIP2] THEN
  REPEAT DISCH_TAC THEN ASM_SIMP_TAC[ARITH] THEN
  REWRITE_TAC[ns_p55p53_term; GSYM DROP_EQ; DROP_ADD; DROP_CMUL; LIFT_DROP; ADD1] THEN
  REWRITE_TAC[GSYM ADD1; real_pow; ns_sim_map] THEN CONV_TAC REAL_RING);;

let NS_P55P53_NUM_SUB1 = prove
 (`!n. &n - &1 <= &(n - 1)`,
  GEN_TAC THEN REWRITE_TAC[REAL_ARITH `x - &1 <= y <=> x <= y + &1`] THEN
  REWRITE_TAC[REAL_OF_NUM_ADD; REAL_OF_NUM_LE] THEN ARITH_TAC);;

(* The derivative scaling: each partial lowers the weight by at most one.    *)
let NS_P55P53_CL_PD = prove
 (`!h e. &0 < h /\ h < &1 / &8
         ==> !Fd:real^(3,1)finite_sum->real^1.
               ns_p55p53_cl h e Fd
               ==> smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} Fd /\
                   !i. 1 <= i /\ i <= 4
                       ==> ns_p55p53_cl h (e - &1) (partial_derivative i Fd)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < h /\ h < &1 / &2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC ns_p55p53_cl_INDUCT THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
      EXISTS_TAC `ns_p55p53_term h b a1 a2 (g:real^2->real^1)` THEN
      ASM_SIMP_TAC[NS_P55P53_T1_OPEN; NS_P55P53_TERM_SMOOTH; IN_ELIM_THM];
      ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN MATCH_MP_TAC NS_P55P53_CL_EQ THEN
    EXISTS_TAC `partial_derivative i (ns_p55p53_term h b a1 a2 (g:real^2->real^1))` THEN
    CONJ_TAC THENL
     [ALL_TAC;
      X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
      MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
      EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
      ASM_SIMP_TAC[NS_P55P53_T1_OPEN; IN_ELIM_THM]] THEN
    SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3 \/ i = 4` MP_TAC THENL
     [ASM_ARITH_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC NS_P55P53_CL_RULE2 THEN
      MAP_EVERY EXISTS_TAC
       [`ns_p55p53_term h (b - &1) (a1 + 1) a2 (partial_derivative 1 (g:real^2->real^1))`;
        `ns_p55p53_term h b (a1 - 1) a2 (\w. &a1 % (g:real^2->real^1) w)`] THEN
      ASM_SIMP_TAC[NS_P55P53_TERM_PD] THEN CONJ_TAC THEN MATCH_MP_TAC NS_P55P53_CL_TERM THEN
      ASM_SIMP_TAC[NS_P55P53_ADM_PD; NS_P55P53_ADM_CMUL] THEN
      MP_TAC(SPEC `a1:num` NS_P55P53_NUM_SUB1) THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC NS_P55P53_CL_RULE2 THEN
      MAP_EVERY EXISTS_TAC
       [`ns_p55p53_term h (b - &1) a1 (a2 + 1) (partial_derivative 1 (g:real^2->real^1))`;
        `ns_p55p53_term h b a1 (a2 - 1) (\w. &a2 % (g:real^2->real^1) w)`] THEN
      ASM_SIMP_TAC[NS_P55P53_TERM_PD] THEN CONJ_TAC THEN MATCH_MP_TAC NS_P55P53_CL_TERM THEN
      ASM_SIMP_TAC[NS_P55P53_ADM_PD; NS_P55P53_ADM_CMUL] THEN
      MP_TAC(SPEC `a2:num` NS_P55P53_NUM_SUB1) THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC NS_P55P53_CL_EQ THEN
      EXISTS_TAC `ns_p55p53_term h (b - (&1 / &2 - h)) a1 a2
                    (\w. lift(ns_Zb h b (g:real^2->real^1) w))` THEN
      ASM_SIMP_TAC[NS_P55P53_TERM_PD] THEN MATCH_MP_TAC NS_P55P53_CL_TERM THEN
      ASM_SIMP_TAC[NS_P55P53_ADM_ZB] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC NS_P55P53_CL_EQ THEN
      EXISTS_TAC `ns_p55p53_term h (b - &1) a1 a2
                    (\w. lift(ns_Tb h b (g:real^2->real^1) w))` THEN
      ASM_SIMP_TAC[NS_P55P53_TERM_PD] THEN MATCH_MP_TAC NS_P55P53_CL_TERM THEN
      ASM_SIMP_TAC[NS_P55P53_ADM_TB] THEN ASM_REAL_ARITH_TAC];
    REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
      EXISTS_TAC `\z. (F1:real^(3,1)finite_sum->real^1) z + F2 z` THEN
      ASM_SIMP_TAC[NS_P55P53_T1_OPEN; IN_ELIM_THM] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[NS_P55P53_T1_OPEN];
      ALL_TAC] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN MATCH_MP_TAC NS_P55P53_CL_RULE2 THEN
    MAP_EVERY EXISTS_TAC [`partial_derivative i (F1:real^(3,1)finite_sum->real^1)`;
                          `partial_derivative i (F2:real^(3,1)finite_sum->real^1)`] THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS `partial_derivative i (\z. (F1:real^(3,1)finite_sum->real^1) z + F2 z) z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
      EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
      ASM_SIMP_TAC[NS_P55P53_T1_OPEN; IN_ELIM_THM];
      MATCH_MP_TAC PARTIAL_DERIVATIVE_ADD THEN CONJ_TAC THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
      ASM_SIMP_TAC[NS_P55P53_T1_OPEN; IN_ELIM_THM]]]);;

let NS_P55P53_CL_ITER = prove
 (`!h. &0 < h /\ h < &1 / &8
       ==> !l. ALL (\i. 1 <= i /\ i <= 4) l
               ==> !e (Fd:real^(3,1)finite_sum->real^1).
                     ns_p55p53_cl h e Fd
                     ==> ns_p55p53_cl h (e - &(LENGTH l)) (iterated_partial l Fd)`,
  GEN_TAC THEN DISCH_TAC THEN LIST_INDUCT_TAC THEN
  REWRITE_TAC[ALL; LENGTH; iterated_partial; REAL_SUB_RZERO] THEN
  STRIP_TAC THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_SUC; REAL_ARITH `e - (x + &1) = (e - x) - &1`] THEN
  MP_TAC(SPECL [`h:real`; `e - &(LENGTH(t:num list))`] NS_P55P53_CL_PD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `iterated_partial t (Fd:real^(3,1)finite_sum->real^1)`) THEN
  ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Pointwise bounds of the class: q^e on q <= 1, X <= R; and bounded on      *)
(* compact x-sets with c <= q <= c'.                                          *)
(* ------------------------------------------------------------------------- *)

let NS_P55P53_X_BOUND = prove
 (`!h (z:real^(3,1)finite_sum) R.
     &0 < h /\ h < &1 / &2 /\ drop(sndcart z) < &1 /\ ns_XX h z <= R
     ==> abs(fstcart z$1) <= sqrt(&2 * abs R) * sqrt(ns_qq h z) /\
         abs(fstcart z$2) <= sqrt(&2 * abs R) * sqrt(ns_qq h z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_SIM_QQ_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `fstcart(z:real^(3,1)finite_sum)$1 pow 2 + fstcart z$2 pow 2 =
                &2 * ns_qq h z * ns_XX h z` ASSUME_TAC THENL
   [REWRITE_TAC[ns_XX; ns_rr2] THEN UNDISCH_TAC `&0 < ns_qq h z` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_XX h z` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_SIM_XX_POS]; ALL_TAC] THEN
  REWRITE_TAC[GSYM SQRT_MUL] THEN CONJ_TAC THEN
  MATCH_MP_TAC REAL_LE_RSQRT THEN REWRITE_TAC[REAL_POW2_ABS] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `fstcart(z:real^(3,1)finite_sum)$1 pow 2 + fstcart z$2 pow 2` THEN
  (CONJ_TAC THENL [REWRITE_TAC[REAL_LE_ADDR; REAL_LE_ADDL; REAL_LE_POW_2]; ALL_TAC]) THEN
  ASM_REWRITE_TAC[] THEN
  (SUBGOAL_THEN `ns_qq h z * ns_XX h z <= ns_qq h z * abs R` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]));;

let NS_P55P53_TERM_BOUND_Q = prove
 (`!h b a1 a2 (g:real^2->real^1) e R.
     &0 < h /\ h < &1 / &2 /\ ns_p55p53_adm g /\ e <= b + (&a1 + &a2) / &2
     ==> ?C. !z. drop(sndcart z) < &1 /\ ns_qq h z <= &1 /\ ns_XX h z <= R
                 ==> norm(ns_p55p53_term h b a1 a2 g z) <= C * ns_qq h z rpow e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real^2->real^1`; `R:real`; `[]:num list`] NS_P55P53_ADM_BOUND) THEN
  ASM_REWRITE_TAC[ALL; iterated_partial] THEN DISCH_THEN(X_CHOOSE_TAC `M:real`) THEN
  EXISTS_TAC `sqrt(&2 * abs R) pow (a1 + a2) * abs M` THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_SIM_QQ_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `z:real^(3,1)finite_sum`; `R:real`] NS_P55P53_X_BOUND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs(drop((g:real^2->real^1)(ns_sim_map h z))) <= abs M` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NORM_1] THEN MATCH_MP_TAC(REAL_ARITH `x <= m ==> x <= abs m`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC(SPECL [`h:real`; `&1`; `z:real^(3,1)finite_sum`] NS_P55P53_SIM_IN_STRIP) THEN
    ASM_REWRITE_TAC[REAL_LT_01] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[VECTOR_2];
    ALL_TAC] THEN
  ABBREV_TAC `q = ns_qq h z` THEN ABBREV_TAC `S = sqrt(&2 * abs R)` THEN
  SUBGOAL_THEN `&0 <= S` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC SQRT_POS_LE THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `sqrt q pow (a1 + a2) = q rpow ((&a1 + &a2) / &2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_SQRT; REAL_LT_IMP_LE; GSYM RPOW_POW; RPOW_RPOW;
                 GSYM REAL_OF_NUM_ADD] THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_p55p53_term; NORM_LIFT; REAL_ABS_MUL; REAL_ABS_POW] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`; RPOW_POS_LT] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `q rpow b * ((S * sqrt q) pow a1 * (S * sqrt q) pow a2) * abs M` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[RPOW_POS_LT; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
    SIMP_TAC[REAL_LE_MUL; REAL_POW_LE; REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN SIMP_TAC[REAL_POW_LE; REAL_ABS_POS] THEN
    CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_MUL; GSYM REAL_POW_ADD] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_ARITH `qb * (Sn * qn) * M = (Sn * M) * (qb * qn)`] THEN
  ASM_SIMP_TAC[GSYM RPOW_ADD] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  SIMP_TAC[REAL_LE_MUL; REAL_POW_LE; REAL_ABS_POS; ASSUME `&0 <= S`] THEN
  MATCH_MP_TAC RPOW_MONO_INV THEN ASM_REWRITE_TAC[]);;

let NS_P55P53_QPOW_BETWEEN = prove
 (`!q b c c'. &0 < c /\ c <= q /\ q <= c' ==> q rpow b <= c rpow b + c' rpow b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < q /\ &0 < c'` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `&0 <= b` THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ y <= z ==> y <= x + z`) THEN
    ASM_SIMP_TAC[RPOW_POS_LT; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH `&0 <= z /\ y <= x ==> y <= x + z`) THEN
    ASM_SIMP_TAC[RPOW_POS_LT; REAL_LT_IMP_LE] THEN
    SUBGOAL_THEN `!x. x rpow b = inv(x rpow (--b))` (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[GSYM RPOW_NEG; REAL_NEG_NEG]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_SIMP_TAC[RPOW_POS_LT] THEN
    MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC]);;

let NS_P55P53_TERM_BOUND_COMPACT = prove
 (`!h b a1 a2 (g:real^2->real^1) K0 c c'.
     &0 < h /\ h < &1 / &2 /\ ns_p55p53_adm g /\ compact K0 /\ &0 < c
     ==> ?M. !z. drop(sndcart z) < &1 /\ fstcart z IN K0 /\
                 c <= ns_qq h z /\ ns_qq h z <= c'
                 ==> norm(ns_p55p53_term h b a1 a2 g z) <= M`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS] THEN DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`g:real^2->real^1`; `B pow 2 / (&2 * c)`; `[]:num list`]
         NS_P55P53_ADM_BOUND) THEN
  ASM_REWRITE_TAC[ALL; iterated_partial] THEN DISCH_THEN(X_CHOOSE_TAC `M:real`) THEN
  EXISTS_TAC `(c rpow b + c' rpow b) * (B pow a1 * B pow a2) * abs M` THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_SIM_QQ_POS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `abs(fstcart(z:real^(3,1)finite_sum)$1) <= B /\ abs(fstcart z$2) <= B`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `norm(fstcart(z:real^(3,1)finite_sum))` THEN
    ASM_SIMP_TAC[COMPONENT_LE_NORM; DIMINDEX_3; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_XX h z <= B pow 2 / (&2 * c)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_XX; ns_rr2] THEN
    TRANS_TAC REAL_LE_TRANS
     `(fstcart(z:real^(3,1)finite_sum)$1 pow 2 + fstcart z$2 pow 2) / (&2 * c)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      SIMP_TAC[REAL_LE_ADD; REAL_LE_POW_2] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
      ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_ARITH `&0 < c ==> &0 < &2 * c`] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `norm(fstcart(z:real^(3,1)finite_sum)) pow 2` THEN CONJ_TAC THENL
       [REWRITE_TAC[NORM_POW_2; DOT_3] THEN
        MP_TAC(SPEC `fstcart(z:real^(3,1)finite_sum)$3` REAL_LE_SQUARE) THEN
        REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[NORM_POS_LE]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(drop((g:real^2->real^1)(ns_sim_map h z))) <= abs M` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NORM_1] THEN MATCH_MP_TAC(REAL_ARITH `x <= m ==> x <= abs m`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MP_TAC(SPECL [`h:real`; `&1`; `z:real^(3,1)finite_sum`] NS_P55P53_SIM_IN_STRIP) THEN
    ASM_REWRITE_TAC[REAL_LT_01] THEN STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_2] THEN
    ASM_MESON_TAC[NS_SIM_XX_POS];
    ALL_TAC] THEN
  REWRITE_TAC[ns_p55p53_term; NORM_LIFT; REAL_ABS_MUL; REAL_ABS_POW] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`; RPOW_POS_LT] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[RPOW_POS_LT; REAL_LT_IMP_LE] THEN
  ASM_SIMP_TAC[NS_P55P53_QPOW_BETWEEN] THEN
  CONJ_TAC THENL [SIMP_TAC[REAL_LE_MUL; REAL_POW_LE; REAL_ABS_POS]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
  SIMP_TAC[REAL_LE_MUL; REAL_POW_LE; REAL_ABS_POS] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN SIMP_TAC[REAL_POW_LE; REAL_ABS_POS] THEN
  CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS]);;

let NS_P55P53_CL_BOUND_Q = prove
 (`!h e. &0 < h /\ h < &1 / &2
         ==> !Fd:real^(3,1)finite_sum->real^1.
               ns_p55p53_cl h e Fd
               ==> !R. ?C. !z. drop(sndcart z) < &1 /\ ns_qq h z <= &1 /\ ns_XX h z <= R
                               ==> norm(Fd z) <= C * ns_qq h z rpow e`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC ns_p55p53_cl_INDUCT THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real`; `b:real`; `a1:num`; `a2:num`; `g:real^2->real^1`;
                   `e:real`; `R:real`] NS_P55P53_TERM_BOUND_Q) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    DISCH_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `C2:real` o SPEC `R:real`) THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `C1:real` o SPEC `R:real`) THEN
    EXISTS_TAC `C1 + C2:real` THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[REAL_ADD_RDISTRIB] THEN
    MATCH_MP_TAC(NORM_ARITH
     `norm(a:real^1) <= x /\ norm(b:real^1) <= y ==> norm(a + b) <= x + y`) THEN
    ASM_SIMP_TAC[]]);;

let NS_P55P53_CL_BOUND_COMPACT = prove
 (`!h e. &0 < h /\ h < &1 / &2
         ==> !Fd:real^(3,1)finite_sum->real^1.
               ns_p55p53_cl h e Fd
               ==> !K0 c c'. compact K0 /\ &0 < c
                             ==> ?M. !z. drop(sndcart z) < &1 /\ fstcart z IN K0 /\
                                         c <= ns_qq h z /\ ns_qq h z <= c'
                                         ==> norm(Fd z) <= M`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC ns_p55p53_cl_INDUCT THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real`; `b:real`; `a1:num`; `a2:num`; `g:real^2->real^1`;
                   `K0:real^3->bool`; `c:real`; `c':real`] NS_P55P53_TERM_BOUND_COMPACT) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    DISCH_TAC THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`K0:real^3->bool`; `c:real`; `c':real`]) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`K0:real^3->bool`; `c:real`; `c':real`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `M1:real`) THEN DISCH_THEN(X_CHOOSE_TAC `M2:real`) THEN
    EXISTS_TAC `M1 + M2:real` THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC(NORM_ARITH
     `norm(a:real^1) <= x /\ norm(b:real^1) <= y ==> norm(a + b) <= x + y`) THEN
    ASM_SIMP_TAC[]]);;

(* Derivative bounds of a field of the class, from (5.26).                   *)
let NS_P55P53_CL_DERIV_BOUND_Q = prove
 (`!h e (Fd:real^(3,1)finite_sum->real^1) l R.
     &0 < h /\ h < &1 / &8 /\ ns_p55p53_cl h e Fd /\ ALL (\i. 1 <= i /\ i <= 4) l
     ==> ?C. !z. drop(sndcart z) < &1 /\ ns_qq h z <= &1 /\ ns_XX h z <= R
                 ==> norm(iterated_partial l Fd z) <= C * ns_qq h z rpow (e - &(LENGTH l))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `h:real` NS_P55P53_CL_ITER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`e:real`; `Fd:real^(3,1)finite_sum->real^1`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `e - &(LENGTH(l:num list))`] NS_P55P53_CL_BOUND_Q) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `iterated_partial l (Fd:real^(3,1)finite_sum->real^1)`) THEN
  ASM_SIMP_TAC[]);;

let NS_P55P53_CL_DERIV_BOUND_COMPACT = prove
 (`!h e (Fd:real^(3,1)finite_sum->real^1) l K0 c c'.
     &0 < h /\ h < &1 / &8 /\ ns_p55p53_cl h e Fd /\ ALL (\i. 1 <= i /\ i <= 4) l /\
     compact K0 /\ &0 < c
     ==> ?M. !z. drop(sndcart z) < &1 /\ fstcart z IN K0 /\
                 c <= ns_qq h z /\ ns_qq h z <= c'
                 ==> norm(iterated_partial l Fd z) <= M`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `h:real` NS_P55P53_CL_ITER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`e:real`; `Fd:real^(3,1)finite_sum->real^1`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `e - &(LENGTH(l:num list))`] NS_P55P53_CL_BOUND_COMPACT) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `iterated_partial l (Fd:real^(3,1)finite_sum->real^1)`) THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* Fragment f3: the coefficient induction of Proposition 5.3, Step 1.       *)
(* The order-n conditions ns_p55_final and ns_p55_fstress only depend on    *)
(* the entries 0..n of the sequences (congruence lemmas), so the orders     *)
(* produced one at a time by Lemma 5.2 (from the inner hierarchy of Lemma   *)
(* 5.1) assemble into one sequence satisfying them for every n >= 1.        *)
(* ========================================================================= *)

let NS_P55P53_SUM0_CONG = prove
 (`!f g n. (!i. i <= n ==> f i = g i) ==> sum(0..n) f = sum(0..n) g`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN ASM_SIMP_TAC[]);;

let NS_P55P53_RTH_CONG = prove
 (`!h (Fs:num->real^2->real^1) (Us:num->real^2->real^1) Fs' Us' n.
     (!k. k <= n ==> Fs k = Fs' k /\ Us k = Us' k)
     ==> ns_p55_rth h Fs Us n = ns_p55_rth h Fs' Us' n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN REWRITE_TAC[ns_p55_rth] THEN
  SUBGOAL_THEN `!k. k <= n ==> (Fs:num->real^2->real^1) k = Fs' k` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!k. k <= n ==> (Us:num->real^2->real^1) k = Us' k` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[LE_REFL; ARITH_RULE `(n:num) - 1 <= n`; ARITH_RULE `(n:num) - i <= n`] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC NS_P55P53_SUM0_CONG THEN ASM_SIMP_TAC[]);;

let NS_P55P53_RZ_CONG = prove
 (`!h (Us:num->real^2->real^1) (Ps:num->real^2->real^1) Us' Ps' n.
     (!k. k <= n ==> Us k = Us' k /\ Ps k = Ps' k)
     ==> ns_p55_rz h Us Ps n = ns_p55_rz h Us' Ps' n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN REWRITE_TAC[ns_p55_rz] THEN
  SUBGOAL_THEN `!k. k <= n ==> (Ps:num->real^2->real^1) k = Ps' k` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!k. k <= n ==> (Us:num->real^2->real^1) k = Us' k` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[LE_REFL; ARITH_RULE `(n:num) - 1 <= n`; ARITH_RULE `(n:num) - i <= n`] THEN
  MATCH_MP_TAC(REAL_ARITH `!a s s' z v w. s = s' ==> a + s + z - v - w = a + s' + z - v - w`) THEN
  MATCH_MP_TAC NS_P55P53_SUM0_CONG THEN ASM_SIMP_TAC[]);;

let NS_P55P53_OMEGA_CONG = prove
 (`!h (Us:num->real^2->real^1) Us' k.
     (!j. j <= k ==> Us j = Us' j)
     ==> ns_p55_omega h Us k = ns_p55_omega h Us' k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN REWRITE_TAC[ns_p55_omega] THEN
  ASM_SIMP_TAC[LE_REFL; ARITH_RULE `(k:num) - 1 <= k`; ARITH_RULE `(k:num) - i <= k`] THEN
  MATCH_MP_TAC(REAL_ARITH `!a s s' v w. s = s' ==> a + s - v - w = a + s' - v - w`) THEN
  MATCH_MP_TAC NS_P55P53_SUM0_CONG THEN ASM_SIMP_TAC[]);;

let NS_P55P53_PRHS_CONG = prove
 (`!h (Fs:num->real^2->real^1) (Us:num->real^2->real^1) Fs' Us' n.
     (!k. k <= n ==> Fs k = Fs' k /\ Us k = Us' k)
     ==> ns_p55_prhs h Fs Us n = ns_p55_prhs h Fs' Us' n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN REWRITE_TAC[ns_p55_prhs] THEN
  SUBGOAL_THEN `!k. k <= n ==> (Fs:num->real^2->real^1) k = Fs' k` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_p55_omega h (Us:num->real^2->real^1) (n - 1) = ns_p55_omega h Us' (n - 1)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_P55P53_OMEGA_CONG THEN
    ASM_MESON_TAC[ARITH_RULE `(j:num) <= n - 1 ==> j <= n`];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `!s s' w. s = s' ==> s - w = s' - w`) THEN
  MATCH_MP_TAC NS_P55P53_SUM0_CONG THEN ASM_SIMP_TAC[ARITH_RULE `(n:num) - i <= n`]);;

let NS_P55P53_MOM4_CONG = prove
 (`!(Fs:num->real^2->real^1) (Us:num->real^2->real^1) Fs' Us' n.
     (!k. k <= n ==> Fs k = Fs' k /\ Us k = Us' k)
     ==> ns_p55_mom4 Fs Us n = ns_p55_mom4 Fs' Us' n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `eta:real` THEN
  REWRITE_TAC[ns_p55_mom4] THEN AP_TERM_TAC THEN ABS_TAC THEN
  MATCH_MP_TAC NS_P55P53_SUM0_CONG THEN
  ASM_SIMP_TAC[ARITH_RULE `(n:num) - i <= n`]);;

let NS_P55P53_MOM5_CONG = prove
 (`!(Us:num->real^2->real^1) (Ps:num->real^2->real^1) Us' Ps' n.
     (!k. k <= n ==> Us k = Us' k /\ Ps k = Ps' k)
     ==> ns_p55_mom5 Us Ps n = ns_p55_mom5 Us' Ps' n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `eta:real` THEN
  REWRITE_TAC[ns_p55_mom5] THEN AP_TERM_TAC THEN ABS_TAC THEN
  SUBGOAL_THEN `(Ps:num->real^2->real^1) n = Ps' n` SUBST1_TAC THENL
   [ASM_MESON_TAC[LE_REFL]; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `!s s' w. s = s' ==> s - w = s' - w`) THEN
  MATCH_MP_TAC NS_P55P53_SUM0_CONG THEN
  ASM_SIMP_TAC[ARITH_RULE `(n:num) - i <= n`]);;

let NS_P55P53_TSTRESS_CONG = prove
 (`!h (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1)
    Fs' Us' Ps' n.
     (!k. k <= n ==> Fs k = Fs' k /\ Us k = Us' k /\ Ps k = Ps' k)
     ==> ns_p55_Tth h Fs Us n = ns_p55_Tth h Fs' Us' n /\
         ns_p55_Tz h Us Ps n = ns_p55_Tz h Us' Ps' n /\
         ns_p55_Tthm h Fs Us n = ns_p55_Tthm h Fs' Us' n /\
         ns_p55_Tzm h Us Ps n = ns_p55_Tzm h Us' Ps' n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_p55_rth h (Fs:num->real^2->real^1) Us n = ns_p55_rth h Fs' Us' n /\
                ns_p55_rz h (Us:num->real^2->real^1) Ps n = ns_p55_rz h Us' Ps' n`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55P53_RTH_CONG; MATCH_MP_TAC NS_P55P53_RZ_CONG] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_p55_Tth h (Fs:num->real^2->real^1) Us n = ns_p55_Tth h Fs' Us' n /\
                ns_p55_Tz h (Us:num->real^2->real^1) Ps n = ns_p55_Tz h Us' Ps' n`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_p55_Tth; ns_p55_Tz] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[FUN_EQ_THM; ns_p55_Tthm; ns_p55_Tzm]);;

let NS_P55P53_FINAL_CONG = prove
 (`!h p2 Xm Xp (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1)
    Fs' Us' Ps' n.
     (!k. k <= n ==> Fs k = Fs' k /\ Us k = Us' k /\ Ps k = Ps' k)
     ==> (ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps n <=>
          ns_p55_final h p2 Xm Xp Fi Ui Pin Fs' Us' Ps' n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ns_p55_prhs h (Fs:num->real^2->real^1) Us n = ns_p55_prhs h Fs' Us' n /\
    ns_p55_mom4 (Fs:num->real^2->real^1) Us n = ns_p55_mom4 Fs' Us' n /\
    ns_p55_mom5 (Us:num->real^2->real^1) Ps n = ns_p55_mom5 Us' Ps' n`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55P53_PRHS_CONG; MATCH_MP_TAC NS_P55P53_MOM4_CONG;
      MATCH_MP_TAC NS_P55P53_MOM5_CONG] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Fs:num->real^2->real^1) n = Fs' n /\ (Us:num->real^2->real^1) n = Us' n /\
                (Ps:num->real^2->real^1) n = Ps' n`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[LE_REFL]; ALL_TAC] THEN
  REWRITE_TAC[ns_p55_final; ns_p55_mom1; ns_p55_mom2; ns_p55_mom3] THEN
  ASM_REWRITE_TAC[]);;

let NS_P55P53_FSTRESS_CONG = prove
 (`!h Xa Xb (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) Xm Xp
    (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1)
    Fs' Us' Ps' n.
     (!k. k <= n ==> Fs k = Fs' k /\ Us k = Us' k /\ Ps k = Ps' k)
     ==> (ns_p55_fstress h Xa Xb Fp U Pi Xm Xp Fs Us Ps n <=>
          ns_p55_fstress h Xa Xb Fp U Pi Xm Xp Fs' Us' Ps' n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `h:real` o MATCH_MP NS_P55P53_TSTRESS_CONG) THEN
  ASM_REWRITE_TAC[ns_p55_fstress]);;

let NS_P55P53_INDUCTIVE_CHOICE = prove
 (`!(Pf:num->(num->real^2->real^1)->(num->real^2->real^1)->(num->real^2->real^1)->bool)
    (F0:real^2->real^1) (U0:real^2->real^1) (P0:real^2->real^1) CF CU CP.
     (!n Fs Us Ps Fs' Us' Ps'.
        (!k. k <= n ==> Fs k = Fs' k /\ Us k = Us' k /\ Ps k = Ps' k)
        ==> (Pf n Fs Us Ps <=> Pf n Fs' Us' Ps')) /\
     (!n Fs Us Ps.
        1 <= n /\ Fs 0 = F0 /\ Us 0 = U0 /\ Ps 0 = P0 /\
        (!j. 1 <= j /\ j < n ==> Pf j Fs Us Ps)
        ==> Pf n (\k. if k = n then CF n Fs Us Ps else Fs k)
                 (\k. if k = n then CU n Fs Us Ps else Us k)
                 (\k. if k = n then CP n Fs Us Ps else Ps k))
     ==> ?Fs Us Ps. Fs 0 = F0 /\ Us 0 = U0 /\ Ps 0 = P0 /\
                    !n. 1 <= n ==> Pf n Fs Us Ps`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "cong") (LABEL_TAC "step")) THEN
  SUBGOAL_THEN
   `?(FG:num->num->real^2->real^1) (UG:num->num->real^2->real^1)
     (PG:num->num->real^2->real^1).
      FG 0 0 = F0 /\ UG 0 0 = U0 /\ PG 0 0 = P0 /\
      !n. FG (SUC n) = (\k. if k = SUC n then CF (SUC n) (FG n) (UG n) (PG n) else FG n k) /\
          UG (SUC n) = (\k. if k = SUC n then CU (SUC n) (FG n) (UG n) (PG n) else UG n k) /\
          PG (SUC n) = (\k. if k = SUC n then CP (SUC n) (FG n) (UG n) (PG n) else PG n k)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`((\k:num. F0:real^2->real^1),(\k:num. U0:real^2->real^1),(\k:num. P0:real^2->real^1))`;
      `\(S:(num->real^2->real^1)#(num->real^2->real^1)#(num->real^2->real^1)) (n:num).
         ((\k. if k = SUC n then CF (SUC n) (FST S) (FST(SND S)) (SND(SND S)) else FST S k),
          (\k. if k = SUC n then CU (SUC n) (FST S) (FST(SND S)) (SND(SND S))
               else FST(SND S) k),
          (\k. if k = SUC n then CP (SUC n) (FST S) (FST(SND S)) (SND(SND S))
               else SND(SND S) k))`]
     num_RECURSION) THEN
    DISCH_THEN(X_CHOOSE_THEN
      `G:num->(num->real^2->real^1)#(num->real^2->real^1)#(num->real^2->real^1)`
      (CONJUNCTS_THEN2 ASSUME_TAC (ASSUME_TAC o BETA_RULE))) THEN
    MAP_EVERY EXISTS_TAC
     [`\n. FST((G:num->(num->real^2->real^1)#(num->real^2->real^1)#(num->real^2->real^1)) n)`;
      `\n. FST(SND((G:num->(num->real^2->real^1)#(num->real^2->real^1)#(num->real^2->real^1)) n))`;
      `\n. SND(SND((G:num->(num->real^2->real^1)#(num->real^2->real^1)#(num->real^2->real^1)) n))`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. (FG:num->num->real^2->real^1) n 0 = F0 /\
                    (UG:num->num->real^2->real^1) n 0 = U0 /\
                    (PG:num->num->real^2->real^1) n 0 = P0`
  (LABEL_TAC "base") THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[NOT_SUC; ARITH_RULE `~(0 = SUC n)`]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m n. n <= m
          ==> !k. k <= n
                  ==> (FG:num->num->real^2->real^1) m k = FG n k /\
                      (UG:num->num->real^2->real^1) m k = UG n k /\
                      (PG:num->num->real^2->real^1) m k = PG n k`
  (LABEL_TAC "stable") THENL
   [INDUCT_TAC THENL
     [SIMP_TAC[LE];
      X_GEN_TAC `n:num` THEN ASM_CASES_TAC `n = SUC m` THEN ASM_REWRITE_TAC[] THEN
      DISCH_TAC THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(k = SUC m) /\ n <= m` STRIP_ASSUME_TAC THENL
       [MAP_EVERY UNDISCH_TAC [`~(n = SUC m)`; `n <= SUC m`; `(k:num) <= n`] THEN ARITH_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n j. 1 <= j /\ j <= n
          ==> Pf j ((FG:num->num->real^2->real^1) n) ((UG:num->num->real^2->real^1) n)
                   ((PG:num->num->real^2->real^1) n)`
  (LABEL_TAC "stage") THENL
   [INDUCT_TAC THENL [REWRITE_TAC[ARITH_RULE `~(1 <= j /\ j <= 0)`]; ALL_TAC] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN ASM_CASES_TAC `j = SUC n` THENL
     [FIRST_X_ASSUM SUBST_ALL_TAC THEN ASM_REWRITE_TAC[] THEN
      REMOVE_THEN "step" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY UNDISCH_TAC [`1 <= i`; `i < SUC n`] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(j:num) <= n` ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`j <= SUC n`; `~(j = SUC n)`] THEN ARITH_TAC; ALL_TAC] THEN
    USE_THEN "cong" (fun th ->
      MP_TAC(ISPECL [`j:num`; `(FG:num->num->real^2->real^1) (SUC n)`;
                     `(UG:num->num->real^2->real^1) (SUC n)`;
                     `(PG:num->num->real^2->real^1) (SUC n)`;
                     `(FG:num->num->real^2->real^1) n`; `(UG:num->num->real^2->real^1) n`;
                     `(PG:num->num->real^2->real^1) n`] th)) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      USE_THEN "stable" (MP_TAC o SPECL [`SUC n`; `n:num`]) THEN
      ANTS_TAC THENL [ARITH_TAC; DISCH_THEN(MP_TAC o SPEC `k:num`)] THEN
      ANTS_TAC THENL [MAP_EVERY UNDISCH_TAC [`(k:num) <= j`; `(j:num) <= n`] THEN ARITH_TAC; SIMP_TAC[]];
      DISCH_THEN SUBST1_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`\k. (FG:num->num->real^2->real^1) k k`;
                        `\k. (UG:num->num->real^2->real^1) k k`;
                        `\k. (PG:num->num->real^2->real^1) k k`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  USE_THEN "cong" (fun th ->
    MP_TAC(ISPECL [`n:num`; `\k. (FG:num->num->real^2->real^1) k k`;
                   `\k. (UG:num->num->real^2->real^1) k k`;
                   `\k. (PG:num->num->real^2->real^1) k k`;
                   `(FG:num->num->real^2->real^1) n`; `(UG:num->num->real^2->real^1) n`;
                   `(PG:num->num->real^2->real^1) n`] th)) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN BETA_TAC THEN
    USE_THEN "stable" (MP_TAC o SPECL [`n:num`; `k:num`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(MP_TAC o SPEC `k:num`)] THEN
    REWRITE_TAC[LE_REFL] THEN SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "stage" MATCH_MP_TAC THEN ASM_REWRITE_TAC[LE_REFL]);;

let NS_P55P53_SEQUENCE = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\
     ns_p55_uniform_collar h Xan Fp U Pi /\ ns_p55_terminal h Xa Xb cinf Fp U Pi
     ==> ?Xm Xp a (Fi:num->real^2->real^1) (Ui:num->real^2->real^1)
          (Pin:num->real^2->real^1) (Fs:num->real^2->real^1)
          (Us:num->real^2->real^1) (Ps:num->real^2->real^1).
           Fi 0 = Fp /\ Ui 0 = U /\ Pin 0 = Pi /\ ns_p55_inner h Xa Xan a Fi Ui Pin /\
           Xa < Xm /\ Xm < a pow 2 /\ Xv <= Xp /\ Xp < Xb /\
           Fs 0 = Fp /\ Us 0 = U /\ Ps 0 = Pi /\
           (!n. 1 <= n
                ==> ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps n /\
                    ns_p55_fstress h Xa Xb Fp U Pi Xm Xp Fs Us Ps n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NS_LEMMA_5_1_UNIF) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:real` (X_CHOOSE_THEN `Fi:num->real^2->real^1`
    (X_CHOOSE_THEN `Ui:num->real^2->real^1` (X_CHOOSE_THEN `Pin:num->real^2->real^1`
     STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL [`h:real`; `lam:real`; `Xa:real`; `Xb:real`; `Xan:real`; `Xv:real`; `cinf:real`;
                `cpatch:real`; `p1:real`; `p2:real`; `m1:real`; `m2:real`;
                `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`; `a:real`;
                `Fi:num->real^2->real^1`; `Ui:num->real^2->real^1`; `Pin:num->real^2->real^1`]
         NS_P55L52_LEMMA_5_2_UNIF) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Xm:real` (X_CHOOSE_THEN `Xp:real`
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]))))))) THEN
  DISCH_THEN(X_CHOOSE_THEN `CF:num->(num->real^2->real^1)->(num->real^2->real^1)->(num->real^2->real^1)->real^2->real^1`
   (X_CHOOSE_THEN `CU:num->(num->real^2->real^1)->(num->real^2->real^1)->(num->real^2->real^1)->real^2->real^1`
    (X_CHOOSE_THEN `CP:num->(num->real^2->real^1)->(num->real^2->real^1)->(num->real^2->real^1)->real^2->real^1`
     (LABEL_TAC "step")))) THEN
  MP_TAC(ISPECL
   [`\n (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1).
       ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps n /\
       ns_p55_fstress h Xa Xb Fp U Pi Xm Xp Fs Us Ps n`;
    `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`;
    `CF:num->(num->real^2->real^1)->(num->real^2->real^1)->(num->real^2->real^1)->real^2->real^1`;
    `CU:num->(num->real^2->real^1)->(num->real^2->real^1)->(num->real^2->real^1)->real^2->real^1`;
    `CP:num->(num->real^2->real^1)->(num->real^2->real^1)->(num->real^2->real^1)->real^2->real^1`]
   NS_P55P53_INDUCTIVE_CHOICE) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_TAC THEN BINOP_TAC THENL
       [MATCH_MP_TAC NS_P55P53_FINAL_CONG; MATCH_MP_TAC NS_P55P53_FSTRESS_CONG] THEN
      ASM_REWRITE_TAC[];
      REPEAT GEN_TAC THEN STRIP_TAC THEN REMOVE_THEN "step" MATCH_MP_TAC THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Fs:num->real^2->real^1` (X_CHOOSE_THEN `Us:num->real^2->real^1`
    (X_CHOOSE_THEN `Ps:num->real^2->real^1` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`Xm:real`; `Xp:real`; `a:real`; `Fi:num->real^2->real^1`;
                        `Ui:num->real^2->real^1`; `Pin:num->real^2->real^1`;
                        `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                        `Ps:num->real^2->real^1`] THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* Fragment f4: admissibility of the coefficient profiles of all orders,    *)
(* and the profile combinations of the order-n system (5.3)-(5.6).          *)
(* ========================================================================= *)

let NS_P55P53_LP_STRIP4 = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> ?d0. &0 < d0 /\
              smooth_map_on {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1} Fp /\
              smooth_map_on {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1} U /\
              smooth_map_on {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1} Pi /\
              smooth_map_on {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1}
                            (\w. lift(ns_profV0X h U (w$1) (w$2)))`,
  REWRITE_TAC[ns_leading_profiles] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  EXISTS_TAC `d0:real` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
  ASM_REWRITE_TAC[]);;

let NS_P55P53_LP_BOUNDS = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> !R l. ALL (\i. 1 <= i /\ i <= 2) l
               ==> ?M. !w. w IN ns_strip (&0) R
                           ==> norm(iterated_partial l Fp w) <= M /\
                               norm(iterated_partial l U w) <= M /\
                               norm(iterated_partial l Pi w) <= M /\
                               norm(iterated_partial l
                                      (\w. lift(ns_profV0X h U (w$1) (w$2))) w) <= M`,
  REWRITE_TAC[ns_leading_profiles] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM ACCEPT_TAC);;

let NS_P55P53_LP_ADM = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> ns_p55p53_adm Fp /\ ns_p55p53_adm U /\ ns_p55p53_adm Pi /\
         ns_p55p53_adm (\w. lift(ns_profV0X h U (w$1) (w$2)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d0:real` STRIP_ASSUME_TAC o MATCH_MP NS_P55P53_LP_STRIP4) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_P55P53_LP_BOUNDS) THEN
  REWRITE_TAC[ns_p55p53_adm] THEN REPEAT CONJ_TAC THEN
  TRY(EXISTS_TAC `d0:real` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  MAP_EVERY X_GEN_TAC [`R:real`; `l:num list`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`R:real`; `l:num list`]) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  REWRITE_TAC[ns_strip; IN_ELIM_THM] THEN MESON_TAC[]);;

(* The averages of an admissible profile.                                    *)
let NS_P55P53_AVGM_EQ = prove
 (`!u:real^2->real^1. ns_p55_avgm u = ns_p55p53_avgpow 0 u`,
  REWRITE_TAC[FUN_EQ_THM; ns_p55_avgm; ns_p55p53_avgpow; ns_avg; real_pow; REAL_MUL_LID]);;

let NS_P55P53_ADM_AVGM = prove
 (`!u:real^2->real^1. ns_p55p53_adm u ==> ns_p55p53_adm (ns_p55_avgm u)`,
  SIMP_TAC[NS_P55P53_AVGM_EQ; NS_P55P53_ADM_AVGPOW]);;

let NS_P55P53_ADM_AVG_ETA = prove
 (`!u:real^2->real^1. ns_p55p53_adm u
                      ==> ns_p55p53_adm (\w. lift(ns_avg_eta u (w$1) (w$2)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_AVG_ETA_EQ] THEN
  SUBGOAL_THEN `(\w:real^2. lift(ns_avg (partial_derivative 2 (u:real^2->real^1)) (w$1) (w$2))) =
                ns_p55_avgm (partial_derivative 2 u)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_p55_avgm]; ALL_TAC] THEN
  MATCH_MP_TAC NS_P55P53_ADM_AVGM THEN ASM_SIMP_TAC[NS_P55P53_ADM_PD; ARITH]);;

let NS_P55P53_ADM_V0XM = prove
 (`!h n u:real^2->real^1.
     &0 < h /\ h < &1 / &8 /\ ns_p55p53_adm u ==> ns_p55p53_adm (ns_p55_V0Xm h n u)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_p55_V0Xm h n (u:real^2->real^1) =
    (\w:real^2. lift((&2 * w$2 * drop(u w) -
                      &2 * w$2 * ((&1 / &2 - h) + ns_p55_lam h n) * drop(ns_p55_avgm u w) -
                      (&1 - w$2 pow 2) * ns_avg_eta u (w$1) (w$2)) *
                     inv(&1 - &2 * h * w$2 pow 2)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_p55_V0Xm; ns_p55_V0X; ns_pv; ns_dd; ns_Lh;
                ns_p55_avgm; LIFT_DROP; real_div; NS_P55P53_VEC2_ETA];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_P55P53_ADM_MUL_R THEN ASM_SIMP_TAC[NS_P55P53_ADM_INVL] THEN
  ASSUME_TAC(SPEC `u:real^2->real^1` NS_P55P53_ADM_AVG_ETA) THEN
  ASSUME_TAC(SPEC `u:real^2->real^1` NS_P55P53_ADM_AVGM) THEN
  NS_P55P53_ADM_TAC THEN ASM_SIMP_TAC[]);;

(* The orders n >= 1 of Lemma 5.2.                                           *)
let NS_P55P53_FINAL_ADM = prove
 (`!h p2 Xm Xp (Fi:num->real^2->real^1) (Ui:num->real^2->real^1)
    (Pin:num->real^2->real^1) (Fs:num->real^2->real^1) (Us:num->real^2->real^1)
    (Ps:num->real^2->real^1) n.
     ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps n
     ==> ns_p55p53_adm (Fs n) /\ ns_p55p53_adm (Us n) /\ ns_p55p53_adm (Ps n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_p55_final] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_p55p53_adm] THEN REPEAT CONJ_TAC THEN
  TRY(EXISTS_TAC `d0:real` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  MAP_EVERY X_GEN_TAC [`R:real`; `l:num list`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN MESON_TAC[]);;

let NS_P55P53_ALL_ADM = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) Xm Xp
    (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\
     Fs 0 = Fp /\ Us 0 = U /\ Ps 0 = Pi /\
     (!n. 1 <= n ==> ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps n)
     ==> !n. ns_p55p53_adm (Fs n) /\ ns_p55p53_adm (Us n) /\ ns_p55p53_adm (Ps n) /\
             ns_p55p53_adm (ns_p55_V0Xm h n (Us n)) /\ ns_p55p53_adm (ns_p55_avgm (Us n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  SUBGOAL_THEN `&0 < h /\ h < &1 / &8` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL NS_P55P53_LP_BASIC) THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_p55p53_adm ((Fs:num->real^2->real^1) n) /\
                ns_p55p53_adm ((Us:num->real^2->real^1) n) /\
                ns_p55p53_adm ((Ps:num->real^2->real^1) n)`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `n = 0` THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC_ALL NS_P55P53_LP_ADM) THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_P55P53_FINAL_ADM THEN
      MAP_EVERY EXISTS_TAC [`h:real`; `p2:real`; `Xm:real`; `Xp:real`;
                            `Fi:num->real^2->real^1`; `Ui:num->real^2->real^1`;
                            `Pin:num->real^2->real^1`] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_P55P53_ADM_V0XM; NS_P55P53_ADM_AVGM]);;

(* ------------------------------------------------------------------------- *)
(* Profile values at w = vector[w$1; w$2] = w, and admissibility of the      *)
(* combinations of the order-n system.                                       *)
(* ------------------------------------------------------------------------- *)

let NS_P55P53_FOLDS = prove
 (`!(f:real^2->real^1) h n (w:real^2).
     ns_pv f (w$1) (w$2) = drop(f w) /\
     ns_pX f (w$1) (w$2) = drop(partial_derivative 1 f w) /\
     ns_peta f (w$1) (w$2) = drop(partial_derivative 2 f w) /\
     ns_p55_pXX f (w$1) (w$2) = drop(partial_derivative 1 (partial_derivative 1 f) w) /\
     ns_p55_V0X h n f (w$1) (w$2) = drop(ns_p55_V0Xm h n f w) /\
     vector[w$1; w$2] = w`,
  REWRITE_TAC[ns_pv; ns_pX; ns_peta; ns_p55_pXX; ns_p55_V0Xm; LIFT_DROP;
              NS_P55P53_VEC2_ETA]);;

let NS_P55P53_ADM_SUM_R = prove
 (`!(f:num->real^2->real) n.
     (!i. i <= n ==> ns_p55p53_adm (\w. lift(f i w)))
     ==> ns_p55p53_adm (\w. lift(sum(0..n) (\i. f i w)))`,
  GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[SUM_CLAUSES_NUMSEG; LE_0] THENL
   [SIMP_TAC[LE_REFL]; ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC NS_P55P53_ADM_ADD_R THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]);;

let NS_P55P53_ADM_VM = prove
 (`!h n (u:real^2->real^1).
     &0 < h /\ h < &1 / &8 /\ ns_p55p53_adm u ==> ns_p55p53_adm (ns_p55_Vm h n u)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_p55_Vm h n (u:real^2->real^1) =
                (\w:real^2. lift(w$1 * drop(ns_p55_V0Xm h n u w)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_p55_Vm; ns_p55_V0Xm; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC NS_P55P53_ADM_MUL_R THEN REWRITE_TAC[NS_P55P53_ADM_COORD] THEN
  MATCH_MP_TAC NS_P55P53_ADM_DROP THEN ASM_SIMP_TAC[NS_P55P53_ADM_V0XM; ETA_AX]);;

(* A tactic for the order-n combinations; leaves are closed from the         *)
(* assumptions !i. i <= n ==> adm(...) by ASM_SIMP_TAC.                       *)
let NS_P55P53_ADM_LEAF_TAC =
  ASM_SIMP_TAC[LE_REFL; ARITH_RULE `(n:num) - i <= n`; ARITH_RULE `(n:num) - 1 <= n`;
               ARITH_RULE `(k:num) - i <= k`; ARITH_RULE `(n:num) - 1 - i <= n - 1`] THEN NO_TAC;;

let NS_P55P53_ADM_COND_R = prove
 (`!b (f:real^2->real) g.
     (b ==> ns_p55p53_adm (\w. lift(f w))) /\ (~b ==> ns_p55p53_adm (\w. lift(g w)))
     ==> ns_p55p53_adm (\w. lift(if b then f w else g w))`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `b:bool` THEN ASM_REWRITE_TAC[ETA_AX]);;

let NS_P55P53_ADM_DIVC_R = prove
 (`!(f:real^2->real) c.
     ns_p55p53_adm (\w. lift(f w)) ==> ns_p55p53_adm (\w. lift(f w / c))`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[REAL_ARITH `x / c = inv c * x`] THEN
  MATCH_MP_TAC NS_P55P53_ADM_CMUL_R THEN ASM_REWRITE_TAC[]);;

let NS_P55P53_ADM2_TAC =
  REPEAT(FIRST
   [MATCH_ACCEPT_TAC NS_P55P53_ADM_CONST_R;
    MATCH_ACCEPT_TAC NS_P55P53_ADM_COORD;
    FIRST_ASSUM MATCH_ACCEPT_TAC;
    MATCH_MP_TAC NS_P55P53_ADM_COND_R THEN CONJ_TAC THEN DISCH_TAC;
    MATCH_MP_TAC NS_P55P53_ADM_TB THEN NS_P55P53_ADM_LEAF_TAC;
    MATCH_MP_TAC NS_P55P53_ADM_ZB THEN NS_P55P53_ADM_LEAF_TAC;
    MATCH_MP_TAC NS_P55P53_ADM_Z2 THEN NS_P55P53_ADM_LEAF_TAC;
    MATCH_MP_TAC NS_P55P53_ADM_PD_R THEN CONJ_TAC THENL
     [NS_P55P53_ADM_LEAF_TAC; ARITH_TAC];
    MATCH_MP_TAC NS_P55P53_ADM_PD_R THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55P53_ADM_PD THEN CONJ_TAC THENL
       [NS_P55P53_ADM_LEAF_TAC; ARITH_TAC];
      ARITH_TAC];
    MATCH_MP_TAC NS_P55P53_ADM_DROP THEN REWRITE_TAC[ETA_AX] THEN NS_P55P53_ADM_LEAF_TAC;
    MATCH_MP_TAC NS_P55P53_ADM_SUM_R THEN GEN_TAC THEN DISCH_TAC THEN BETA_TAC;
    MATCH_MP_TAC NS_P55P53_ADM_ADD_R THEN CONJ_TAC;
    MATCH_MP_TAC NS_P55P53_ADM_SUB_R THEN CONJ_TAC;
    MATCH_MP_TAC NS_P55P53_ADM_MUL_R THEN CONJ_TAC;
    MATCH_MP_TAC NS_P55P53_ADM_NEG_R;
    MATCH_MP_TAC NS_P55P53_ADM_POW_R;
    MATCH_MP_TAC NS_P55P53_ADM_DIVC_R;
    MATCH_MP_TAC NS_P55P53_ADM_CMUL_R]);;

let NS_P55P53_RTH_ADM = prove
 (`!h (Fs:num->real^2->real^1) (Us:num->real^2->real^1) n.
     &0 < h /\ h < &1 / &8 /\
     (!i. i <= n ==> ns_p55p53_adm (Fs i) /\ ns_p55p53_adm (Us i))
     ==> ns_p55p53_adm (\w. lift(ns_p55_rth h Fs Us n (w$1) (w$2)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55_rth; NS_P55P53_FOLDS] THEN
  SUBGOAL_THEN `!i. i <= n ==> ns_p55p53_adm (ns_p55_V0Xm h i ((Us:num->real^2->real^1) i))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[NS_P55P53_ADM_V0XM]; ALL_TAC] THEN
  NS_P55P53_ADM2_TAC);;

let NS_P55P53_RZ_ADM = prove
 (`!h (Us:num->real^2->real^1) (Ps:num->real^2->real^1) n.
     &0 < h /\ h < &1 / &8 /\
     (!i. i <= n ==> ns_p55p53_adm (Us i) /\ ns_p55p53_adm (Ps i))
     ==> ns_p55p53_adm (\w. lift(ns_p55_rz h Us Ps n (w$1) (w$2)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55_rz; NS_P55P53_FOLDS] THEN
  SUBGOAL_THEN `!i. i <= n ==> ns_p55p53_adm (ns_p55_V0Xm h i ((Us:num->real^2->real^1) i))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[NS_P55P53_ADM_V0XM]; ALL_TAC] THEN
  NS_P55P53_ADM2_TAC);;

let NS_P55P53_OMEGA_ADM = prove
 (`!h (Us:num->real^2->real^1) k.
     &0 < h /\ h < &1 / &8 /\ (!i. i <= k ==> ns_p55p53_adm (Us i))
     ==> ns_p55p53_adm (\w. lift(ns_p55_omega h Us k (w$1) (w$2)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55_omega; NS_P55P53_FOLDS] THEN
  SUBGOAL_THEN `!i. i <= k ==> ns_p55p53_adm (ns_p55_V0Xm h i ((Us:num->real^2->real^1) i)) /\
                               ns_p55p53_adm (ns_p55_Vm h i ((Us:num->real^2->real^1) i))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[NS_P55P53_ADM_V0XM; NS_P55P53_ADM_VM]; ALL_TAC] THEN
  NS_P55P53_ADM2_TAC);;

let NS_P55P53_PRHS_ADM = prove
 (`!h (Fs:num->real^2->real^1) (Us:num->real^2->real^1) n.
     &0 < h /\ h < &1 / &8 /\
     (!i. i <= n ==> ns_p55p53_adm (Fs i) /\ ns_p55p53_adm (Us i))
     ==> ns_p55p53_adm (\w. lift(ns_p55_prhs h Fs Us n (w$1) (w$2)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55_prhs; NS_P55P53_FOLDS] THEN
  NS_P55P53_ADM2_TAC THEN
  MP_TAC(SPECL [`h:real`; `Us:num->real^2->real^1`; `n - 1`] NS_P55P53_OMEGA_ADM) THEN
  ASM_SIMP_TAC[ARITH_RULE `(i:num) <= n - 1 ==> i <= n`]);;

(* ========================================================================= *)
(* Fragment f5: the order-zero stress (Proposition 4.2 in the form of        *)
(* (5.9) at n = 0) and one-variable tools: the order-zero stress primitives  *)
(* ns_p55_Tth / ns_p55_Tz equal T0 of (4.11) for X > 0; flatness of the     *)
(* edge weight zeta of Theorem 4.6(iv).                                     *)
(* ========================================================================= *)

(* Copied from ns_p55_asm.ml, renamed.                                       *)
let NS_P55P53_PD1_REAL = prove
 (`!(f:real->real) d u.
     (f has_real_derivative d) (atreal (drop u))
     ==> partial_derivative 1 (lift o f o drop) u = lift d`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`1`; `lift o (f:real->real) o drop`; `\h:real^1. d % h`; `u:real^1`]
    PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `(f has_real_derivative d) (atreal (drop u))` THEN
    REWRITE_TAC[HAS_REAL_FRECHET_DERIVATIVE_AT; LIFT_DROP];
    DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[TEXT_BASIS_1_LIFT; GSYM LIFT_CMUL; REAL_MUL_RID]]);;

let NS_P55P53_SMOOTH1_DERIV = prove
 (`!(f:real->real) x.
     smooth_map_on (:real^1) (lift o f o drop)
     ==> (f has_real_derivative drop(partial_derivative 1 (lift o f o drop) (lift x))) (atreal x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(lift o (f:real->real) o drop) differentiable at (lift x)` MP_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^1)` THEN
    ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[differentiable] THEN DISCH_THEN(X_CHOOSE_TAC `f':real^1->real^1`) THEN
  SUBGOAL_THEN `linear(f':real^1->real^1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[has_derivative]; ALL_TAC] THEN
  SUBGOAL_THEN `f' = (\h:real^1. drop((f':real^1->real^1)(lift(&1))) % h)` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `h:real^1` THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM LIFT_DROP] THEN
    SUBGOAL_THEN `lift(drop(h:real^1)) = drop h % lift(&1)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM LIFT_CMUL; REAL_MUL_RID]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP LINEAR_CMUL th]) THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_1; FORALL_1; VECTOR_MUL_COMPONENT; GSYM drop] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `partial_derivative 1 (lift o (f:real->real) o drop) (lift x) =
                (f':real^1->real^1)(basis 1)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[HAS_REAL_FRECHET_DERIVATIVE_AT; TEXT_BASIS_1_LIFT] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(ONCE_REWRITE_RULE[th]
      (ASSUME `(lift o (f:real->real) o drop has_derivative f') (at (lift x))`))) THEN
  REWRITE_TAC[]);;

let NS_P55P53_CONST_DERIV = prove
 (`!(f:real->real) s x c.
     smooth_map_on (:real^1) (lift o f o drop) /\ real_open s /\ x IN s /\
     (!y. y IN s ==> f y = c)
     ==> drop(partial_derivative 1 (lift o f o drop) (lift x)) = &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `partial_derivative 1 (lift o (f:real->real) o drop) (lift x) =
                partial_derivative 1 (\y:real^1. lift c) (lift x)` SUBST1_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `IMAGE lift s` THEN
    ASM_REWRITE_TAC[GSYM REAL_OPEN] THEN REWRITE_TAC[FORALL_IN_IMAGE; o_THM; LIFT_DROP] THEN
    ASM_SIMP_TAC[FUN_IN_IMAGE];
    REWRITE_TAC[PARTIAL_DERIVATIVE_CONST; DROP_VEC]]);;

let NS_P55P53_DERIV_CONST_RIGHT = prove
 (`!(f:real->real) c d.
     smooth_map_on (:real^1) (lift o f o drop) /\ (!x. c <= x ==> f x = d)
     ==> !x. c <= x ==> drop(partial_derivative 1 (lift o f o drop) (lift x)) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. c < x ==> drop(partial_derivative 1 (lift o (f:real->real) o drop) (lift x)) = &0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55P53_CONST_DERIV THEN
    MAP_EVERY EXISTS_TAC [`{t:real | t > c}`; `d:real`] THEN
    ASM_SIMP_TAC[REAL_OPEN_HALFSPACE_GT; IN_ELIM_THM; real_gt; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  ASM_CASES_TAC `c < x` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:real) = c` SUBST_ALL_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `partial_derivative 1 (lift o (f:real->real) o drop) continuous at (lift c)` MP_TAC THENL
   [MATCH_MP_TAC DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^1)` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[continuous_at] THEN
  ABBREV_TAC `v = drop(partial_derivative 1 (lift o (f:real->real) o drop) (lift c))` THEN
  DISCH_THEN(MP_TAC o SPEC `abs v`) THEN
  ASM_CASES_TAC `v = &0` THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[REAL_ARITH `&0 < abs v <=> ~(v = &0)`] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `lift(c + e / &2)`) THEN
  REWRITE_TAC[DIST_LIFT; NOT_IMP] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[dist; NORM_1; DROP_SUB] THEN
  SUBGOAL_THEN `drop(partial_derivative 1 (lift o (f:real->real) o drop) (lift(c + e / &2))) = &0`
    (fun th -> ASM_REWRITE_TAC[th]) THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]);;

let NS_P55P53_DERIV_CONST_LEFT = prove
 (`!(f:real->real) c d.
     smooth_map_on (:real^1) (lift o f o drop) /\ (!x. x <= c ==> f x = d)
     ==> !x. x <= c ==> drop(partial_derivative 1 (lift o f o drop) (lift x)) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. x < c ==> drop(partial_derivative 1 (lift o (f:real->real) o drop) (lift x)) = &0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55P53_CONST_DERIV THEN
    MAP_EVERY EXISTS_TAC [`{t:real | t < c}`; `d:real`] THEN
    ASM_SIMP_TAC[REAL_OPEN_HALFSPACE_LT; IN_ELIM_THM; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  ASM_CASES_TAC `x < c` THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(x:real) = c` SUBST_ALL_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `partial_derivative 1 (lift o (f:real->real) o drop) continuous at (lift c)` MP_TAC THENL
   [MATCH_MP_TAC DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^1)` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[continuous_at] THEN
  ABBREV_TAC `v = drop(partial_derivative 1 (lift o (f:real->real) o drop) (lift c))` THEN
  DISCH_THEN(MP_TAC o SPEC `abs v`) THEN
  ASM_CASES_TAC `v = &0` THEN ASM_REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[REAL_ARITH `&0 < abs v <=> ~(v = &0)`] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `lift(c - e / &2)`) THEN
  REWRITE_TAC[DIST_LIFT; NOT_IMP] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[dist; NORM_1; DROP_SUB] THEN
  SUBGOAL_THEN `drop(partial_derivative 1 (lift o (f:real->real) o drop) (lift(c - e / &2))) = &0`
    (fun th -> ASM_REWRITE_TAC[th]) THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]);;


let NS_P55P53_RTH0_ALG = prove
 (`!h (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Fp:real^2->real^1)
    (U:real^2->real^1) X eta.
     Fs 0 = Fp /\ Us 0 = U /\ ~(ns_pv Fp X eta = &0) /\ ~(ns_Lh h eta = &0)
     ==> ns_p55_rth h Fs Us 0 X eta =
         --(ns_pv Fp X eta * ns_profSq h Fp U X eta) / ns_Lh h eta -
         &2 * (X * ns_p55_pXX Fp X eta + &2 * ns_pX Fp X eta)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_p55_rth; SUM_SING_NUMSEG; SUB_REFL; NS_P55P53_LAM_0;
                  NS_P55P53_V0X_0; REAL_ADD_RID] THEN
  REWRITE_TAC[ns_Tb; ns_Zb; VECTOR_2; ns_profSq; ns_profW; ns_profl; ns_profHc;
              ns_profV0X] THEN
  REWRITE_TAC[GSYM ns_pv; GSYM ns_pX; GSYM ns_peta] THEN
  REWRITE_TAC[ns_pv; ns_pX; ns_peta] THEN
  UNDISCH_TAC `~(ns_Lh h eta = &0)` THEN UNDISCH_TAC `~(ns_pv Fp X eta = &0)` THEN
  REWRITE_TAC[ns_pv; ns_Lh; ns_dd] THEN CONV_TAC REAL_FIELD);;

let NS_P55P53_RZ0_ALG = prove
 (`!h (Us:num->real^2->real^1) (Ps:num->real^2->real^1) (U:real^2->real^1)
    (Pi:real^2->real^1) X eta.
     Us 0 = U /\ Ps 0 = Pi /\ ~(ns_Lh h eta = &0)
     ==> ns_p55_rz h Us Ps 0 X eta =
         --(ns_profSn h U Pi X eta) / ns_Lh h eta -
         &2 * (X * ns_p55_pXX U X eta + ns_pX U X eta)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_p55_rz; SUM_SING_NUMSEG; SUB_REFL; NS_P55P53_LAM_0;
                  NS_P55P53_V0X_0; REAL_ADD_RID] THEN
  REWRITE_TAC[ns_Tb; ns_Zb; VECTOR_2; ns_profSn; ns_profW; ns_profHc; ns_profV0X] THEN
  UNDISCH_TAC `~(ns_Lh h eta = &0)` THEN
  REWRITE_TAC[ns_pv; ns_pX; ns_peta; ns_Lh; ns_dd] THEN CONV_TAC REAL_FIELD);;

let NS_P55P53_FTC_PX = prove
 (`!(f:real^2->real^1) d k X eta.
     &0 < d /\ smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} f /\
     &0 <= X /\ abs eta < &1
     ==> ((\x. x pow k * ((&k + &1) * ns_pX f x eta + x * ns_p55_pXX f x eta))
          has_real_integral (X pow (k + 1) * ns_pX f X eta)) (real_interval[&0,X])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x. x pow (k + 1) * ns_pX (f:real^2->real^1) x eta`;
                 `\x. x pow k * ((&k + &1) * ns_pX (f:real^2->real^1) x eta +
                                 x * ns_p55_pXX f x eta)`;
                 `&0`; `X:real`] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  REWRITE_TAC[] THEN
  SIMP_TAC[REAL_POW_ZERO; ADD_EQ_0; ARITH_EQ; REAL_MUL_LZERO; REAL_SUB_RZERO] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
  X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
  MP_TAC(ISPECL [`{w:real^2 | --d < w$1 /\ abs(w$2) < &1}`; `f:real^2->real^1`;
                 `x:real`; `eta:real`] NS_P42_PX_DERIV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NS_P55P53_OPEN_STRIP2; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `((\x:real. x pow (k + 1)) has_real_derivative (&(k + 1) * x pow k)) (atreal x)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\x:real. x`; `&1`; `x:real`; `k + 1`] HAS_REAL_DERIVATIVE_POW_ATREAL) THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_ID; ADD_SUB; REAL_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x:real. x pow (k + 1)`; `&(k + 1) * x pow k`;
                 `\x. ns_pX (f:real^2->real^1) x eta`;
                 `ns_pX (partial_derivative 1 (f:real^2->real^1)) x eta`; `x:real`]
         HAS_REAL_DERIVATIVE_MUL_ATREAL) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[ns_p55_pXX; ns_pX; GSYM REAL_OF_NUM_ADD] THEN
  REWRITE_TAC[GSYM ADD1; real_pow] THEN CONV_TAC REAL_RING);;

let NS_P55P53_T0_PROFILE = prove
 (`!h d0 (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1)
    (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1) X eta.
     &0 < h /\ h < &1 / &8 /\ &0 < d0 /\
     smooth_map_on {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1} Fp /\
     smooth_map_on {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1} U /\
     smooth_map_on {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1} Pi /\
     (!x e. &0 <= x /\ abs e < &1 ==> &0 < ns_pv Fp x e) /\
     Fs 0 = Fp /\ Us 0 = U /\ Ps 0 = Pi /\ &0 < X /\ abs eta < &1
     ==> ns_p55_Tth h Fs Us 0 X eta = ns_profT0th h Fp U X eta /\
         ns_p55_Tz h Us Ps 0 X eta = ns_profT0z h Fp U Pi X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1} /\
                (!w s. w IN {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1} /\ s IN real_interval[&0,&1]
                       ==> vector[s * w$1; w$2]:real^2 IN {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1}) /\
                {w:real^2 | &0 <= w$1 /\ w$1 < X + &1 /\ abs(w$2) < &1} SUBSET
                {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1}`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_P55P53_OPEN_STRIP2; NS_P55P53_STRIP_STAR] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `S = {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1}` THEN
  SUBGOAL_THEN `~(ns_Lh h eta = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_Lh] THEN MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
    MATCH_MP_TAC NS_P55P53_LH_POS2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`X + &1`; `S:real^2->bool`; `S:real^2->bool`; `Fp:real^2->real^1`;
                 `U:real^2->real^1`; `Pi:real^2->real^1`] NS_P42_OM1) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_AVG_SMOOTH; NS_AVG_ETA_SMOOTH] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `Om1 = {w:real^2 | w IN S /\ w IN S /\ abs(w$2) < &1 /\
                                &0 < drop((Fp:real^2->real^1) w)}` THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Om1:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                 `Pi:real^2->real^1`] NS_P42_PROF_SMOOTH) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Om1:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                 `Pi:real^2->real^1`; `X:real`; `eta:real`] NS_P42_INTEGRANDS_CONT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_ARITH `x <= X ==> x < X + &1`];
    STRIP_TAC] THEN
  SUBGOAL_THEN `~(ns_pv (Fp:real^2->real^1) X eta = &0)` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`h:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `X:real`; `eta:real`]
           NS_P42_T0TH_FORM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`Fp:real^2->real^1`; `d0:real`; `1`; `X:real`; `eta:real`]
           NS_P55P53_FTC_PX) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    MP_TAC(ISPECL [`\x. x * ns_pv (Fp:real^2->real^1) x eta * ns_profSq h Fp U x eta`;
                   `real_integral (real_interval[&0,X])
                      (\x. x * ns_pv (Fp:real^2->real^1) x eta * ns_profSq h Fp U x eta)`;
                   `real_interval[&0,X]`; `--inv(ns_Lh h eta)`] HAS_REAL_INTEGRAL_LMUL) THEN
    ASM_SIMP_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL; REAL_INTEGRABLE_CONTINUOUS] THEN
    DISCH_TAC THEN
    MP_TAC(ISPECL [`\x. x pow 1 * ((&1 + &1) * ns_pX (Fp:real^2->real^1) x eta +
                                   x * ns_p55_pXX Fp x eta)`;
                   `X pow (1 + 1) * ns_pX (Fp:real^2->real^1) X eta`;
                   `real_interval[&0,X]`; `&2`] HAS_REAL_INTEGRAL_LMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL
     [`\x. --inv(ns_Lh h eta) * (x * ns_pv (Fp:real^2->real^1) x eta * ns_profSq h Fp U x eta)`;
      `\x. &2 * (x pow 1 * ((&1 + &1) * ns_pX (Fp:real^2->real^1) x eta +
                            x * ns_p55_pXX Fp x eta))`;
      `--inv(ns_Lh h eta) * real_integral (real_interval[&0,X])
                      (\x. x * ns_pv (Fp:real^2->real^1) x eta * ns_profSq h Fp U x eta)`;
      `&2 * (X pow (1 + 1) * ns_pX (Fp:real^2->real^1) X eta)`;
      `real_interval[&0,X]`] HAS_REAL_INTEGRAL_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `real_integral (real_interval[&0,X]) (\x. x * ns_p55_rth h Fs Us 0 x eta) =
      --inv(ns_Lh h eta) * real_integral (real_interval[&0,X])
                      (\x. x * ns_pv (Fp:real^2->real^1) x eta * ns_profSq h Fp U x eta) -
      &2 * (X pow (1 + 1) * ns_pX (Fp:real^2->real^1) X eta)`
    (fun th -> REWRITE_TAC[ns_p55_Tth; th]) THENL
     [MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] (ONCE_REWRITE_RULE[CONJ_SYM] HAS_REAL_INTEGRAL_EQ))) THEN
      REWRITE_TAC[IN_REAL_INTERVAL] THEN X_GEN_TAC `x:real` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`h:real`; `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                     `Fp:real^2->real^1`; `U:real^2->real^1`; `x:real`; `eta:real`]
             NS_P55P53_RTH0_ALG) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      UNDISCH_TAC `~(ns_Lh h eta = &0)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    UNDISCH_TAC `~(ns_Lh h eta = &0)` THEN UNDISCH_TAC `&0 < X` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`;
                 `X:real`; `eta:real`] NS_P42_T0Z_FORM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`U:real^2->real^1`; `d0:real`; `0`; `X:real`; `eta:real`]
         NS_P55P53_FTC_PX) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`\x. ns_profSn h (U:real^2->real^1) (Pi:real^2->real^1) x eta`;
                 `real_integral (real_interval[&0,X])
                    (\x. ns_profSn h (U:real^2->real^1) (Pi:real^2->real^1) x eta)`;
                 `real_interval[&0,X]`; `--inv(ns_Lh h eta)`] HAS_REAL_INTEGRAL_LMUL) THEN
  ASM_SIMP_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL; REAL_INTEGRABLE_CONTINUOUS] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`\x. x pow 0 * ((&0 + &1) * ns_pX (U:real^2->real^1) x eta +
                                 x * ns_p55_pXX U x eta)`;
                 `X pow (0 + 1) * ns_pX (U:real^2->real^1) X eta`;
                 `real_interval[&0,X]`; `&2`] HAS_REAL_INTEGRAL_LMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\x. --inv(ns_Lh h eta) * ns_profSn h (U:real^2->real^1) (Pi:real^2->real^1) x eta`;
    `\x. &2 * (x pow 0 * ((&0 + &1) * ns_pX (U:real^2->real^1) x eta +
                          x * ns_p55_pXX U x eta))`;
    `--inv(ns_Lh h eta) * real_integral (real_interval[&0,X])
                    (\x. ns_profSn h (U:real^2->real^1) (Pi:real^2->real^1) x eta)`;
    `&2 * (X pow (0 + 1) * ns_pX (U:real^2->real^1) X eta)`;
    `real_interval[&0,X]`] HAS_REAL_INTEGRAL_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `real_integral (real_interval[&0,X]) (\x. ns_p55_rz h Us Ps 0 x eta) =
    --inv(ns_Lh h eta) * real_integral (real_interval[&0,X])
                    (\x. ns_profSn h (U:real^2->real^1) (Pi:real^2->real^1) x eta) -
    &2 * (X pow (0 + 1) * ns_pX (U:real^2->real^1) X eta)`
  (fun th -> REWRITE_TAC[ns_p55_Tz; th]) THENL
   [MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] (ONCE_REWRITE_RULE[CONJ_SYM] HAS_REAL_INTEGRAL_EQ))) THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real`; `Us:num->real^2->real^1`; `Ps:num->real^2->real^1`;
                   `U:real^2->real^1`; `Pi:real^2->real^1`; `x:real`; `eta:real`]
           NS_P55P53_RZ0_ALG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    UNDISCH_TAC `~(ns_Lh h eta = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  UNDISCH_TAC `~(ns_Lh h eta = &0)` THEN CONV_TAC REAL_FIELD);;

let NS_P55P53_T0_IDENTITY = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1)
    (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\
     Fs 0 = Fp /\ Us 0 = U /\ Ps 0 = Pi
     ==> !X eta. &0 < X /\ abs eta < &1
                 ==> ns_p55_Tth h Fs Us 0 X eta = ns_profT0th h Fp U X eta /\
                     ns_p55_Tz h Us Ps 0 X eta = ns_profT0z h Fp U Pi X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d0:real` STRIP_ASSUME_TAC o MATCH_MP NS_P55P53_LP_STRIP4) THEN
  MP_TAC(SPEC_ALL NS_P55P53_LP_BASIC) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_P55P53_T0_PROFILE THEN EXISTS_TAC `d0:real` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi` THEN
  REWRITE_TAC[ns_leading_profiles] THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* Flatness of the edge weight zeta (smooth, zero outside (Xa, Xb)).        *)
let NS_P55P53_LOG_GE = prove
 (`!y. &0 < y ==> &1 - inv y <= log y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `inv y - &1` LOG_LE_STRONG) THEN
  ASM_SIMP_TAC[REAL_ARITH `&1 + (x - &1) = x`; REAL_LT_INV_EQ; LOG_INV] THEN
  REAL_ARITH_TAC);;

(* The derivative sequence of a smooth function of one variable.            *)
let NS_P55P53_DSEQ = prove
 (`!f:real->real.
     smooth_map_on (:real^1) (lift o f o drop)
     ==> ?phi. phi 0 = f /\
               (!k. smooth_map_on (:real^1) (lift o phi k o drop)) /\
               (!k x. (phi k has_real_derivative phi (SUC k) x) (atreal x)) /\
               (!k x. phi (SUC k) x =
                      drop(partial_derivative 1 (lift o phi k o drop) (lift x)))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `\k x. drop(iterated_partial (REPLICATE k 1) (lift o (f:real->real) o drop)
                                          (lift x))` THEN
  SUBGOAL_THEN
   `!k. lift o (\x. drop(iterated_partial (REPLICATE k 1) (lift o (f:real->real) o drop)
                                           (lift x))) o drop =
        iterated_partial (REPLICATE k 1) (lift o f o drop)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REPLICATE; iterated_partial; o_THM; LIFT_DROP; ETA_AX] THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_ITERATED_PARTIAL THEN
    ASM_REWRITE_TAC[OPEN_UNIV];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`\x. drop(iterated_partial (REPLICATE k 1) (lift o (f:real->real) o drop)
                                           (lift x))`; `x:real`] NS_P55P53_SMOOTH1_DERIV) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_ITERATED_PARTIAL THEN ASM_REWRITE_TAC[OPEN_UNIV];
    SIMP_TAC[]]);;

let NS_P55P53_FLAT_EDGE = prove
 (`!f:real->real a b.
     a < b /\ smooth_map_on (:real^1) (lift o f o drop) /\
     (!x. b <= x ==> f x = &0) /\ (!x. x <= a ==> f x = &0)
     ==> !n. ?C. !x. a <= x /\ x <= b
                     ==> abs(f x) <= C * (b - x) pow (n + 1) /\
                         abs(f x) <= C * (x - a) pow (n + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `phi:num->real->real` STRIP_ASSUME_TAC o
              MATCH_MP NS_P55P53_DSEQ) THEN
  SUBGOAL_THEN `!k x. b <= x \/ x <= a ==> (phi:num->real->real) k x = &0` ASSUME_TAC THENL
   [INDUCT_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
     [MP_TAC(ISPECL [`(phi:num->real->real) k`; `b:real`; `&0`] NS_P55P53_DERIV_CONST_RIGHT);
      MP_TAC(ISPECL [`(phi:num->real->real) k`; `a:real`; `&0`] NS_P55P53_DERIV_CONST_LEFT)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`lift o (phi:num->real->real) (n + 1) o drop`; `(:real^1)`;
                 `interval[lift a, lift b]`] NS_P55P53_COMPACT_JET) THEN
  ASM_REWRITE_TAC[OPEN_UNIV; COMPACT_INTERVAL; SUBSET_UNIV] THEN
  DISCH_THEN(MP_TAC o SPEC `[]:num list`) THEN REWRITE_TAC[iterated_partial] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:real`) THEN
  EXISTS_TAC `abs B / &(FACT(n + 1))` THEN X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`phi:num->real->real`; `n:num`; `real_interval[a,b]`; `abs B`] REAL_TAYLOR) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IS_REALINTERVAL_INTERVAL] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      REWRITE_TAC[GSYM ADD1] THEN ASM_MESON_TAC[];
      X_GEN_TAC `y:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `abs x <= B ==> abs x <= abs B`) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `lift y`) THEN
      REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP; o_THM; NORM_LIFT] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`b:real`; `x:real`]);
    FIRST_X_ASSUM(MP_TAC o SPECL [`a:real`; `x:real`])] THEN
  ASM_SIMP_TAC[IN_REAL_INTERVAL; REAL_LE_REFL; REAL_LT_IMP_LE] THEN
  REWRITE_TAC[REAL_MUL_LZERO; real_div; SUM_0; REAL_SUB_RZERO] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[REAL_ARITH `x <= b ==> abs(x - b) = b - x`;
               REAL_ARITH `a <= x ==> abs(x - a) = x - a`] THEN
  REWRITE_TAC[REAL_MUL_AC]);;

let NS_P55P53_FLAT_ARITH = prove
 (`!z c t l K D N.
     &0 <= t /\ &0 < l /\ t <= K * l /\ &0 <= K /\ abs z <= c * t pow (N + 1) /\ t <= D
     ==> abs z * inv(l pow N) <= abs c * K pow N * D`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < l pow N` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `abs z <= abs c * t pow (N + 1)` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `c * t pow (N + 1)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_ABS_LE; REAL_POW_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `t pow (N + 1) <= (K pow N * l pow N) * D` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_ADD; REAL_POW_1] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[REAL_POW_LE; GSYM REAL_POW_MUL] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs z <= (abs c * K pow N * D) * l pow N` MP_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `abs c * t pow (N + 1)` THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `abs c * (K pow N * l pow N) * D` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ]);;

let NS_P55P53_ZETA_FLAT = prove
 (`!zeta Xa Xb.
     &0 < Xa /\ Xa < Xb /\ smooth_map_on (:real^1) (lift o zeta o drop) /\
     (!X. X <= Xa \/ Xb <= X ==> zeta X = &0)
     ==> !N. ?C. !X. Xa < X /\ X < Xb
                     ==> abs(zeta X) *
                         min (&1) (min (log(X / Xa)) (log(Xb / X))) rpow (--(&N)) <= C`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  MP_TAC(ISPECL [`zeta:real->real`; `Xa:real`; `Xb:real`] NS_P55P53_FLAT_EDGE) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `C:real` o SPEC `N:num`) THEN
  EXISTS_TAC `abs C * (Xb - Xa) pow N * (Xb - Xa) + &2 * (abs C * Xb pow N * (Xb - Xa))` THEN
  X_GEN_TAC `X:real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `X:real`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log(X / Xa) /\ &0 < log(Xb / X)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC LOG_POS_LT THEN
    ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_LT_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `X - Xa <= Xb * log(X / Xa) /\ Xb - X <= Xb * log(Xb / X)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPEC `X / Xa` NS_P55P53_LOG_GE) THEN
      ANTS_TAC THENL [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[REAL_INV_DIV] THEN DISCH_TAC THEN
      TRANS_TAC REAL_LE_TRANS `X * log(X / Xa)` THEN CONJ_TAC THENL
       [TRANS_TAC REAL_LE_TRANS `X * (&1 - Xa / X)` THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD;
          MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
      MP_TAC(SPEC `Xb / X` NS_P55P53_LOG_GE) THEN
      ANTS_TAC THENL [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[REAL_INV_DIV] THEN DISCH_TAC THEN
      TRANS_TAC REAL_LE_TRANS `Xb * (&1 - X / Xb)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `Xa < Xb` THEN UNDISCH_TAC `&0 < Xa` THEN
        CONV_TAC REAL_FIELD;
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  ABBREV_TAC `l1 = log(X / Xa)` THEN ABBREV_TAC `l2 = log(Xb / X)` THEN
  SUBGOAL_THEN `&0 <= abs C * (Xb - Xa) pow N * (Xb - Xa) /\
                &0 <= abs C * Xb pow N * (Xb - Xa)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    REWRITE_TAC[REAL_ABS_POS] THEN TRY(MATCH_MP_TAC REAL_POW_LE) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[RPOW_NEG; RPOW_POW] THEN
  SUBGOAL_THEN `min (&1) (min l1 l2) = &1 \/ min (&1) (min l1 l2) = l1 \/
                min (&1) (min l1 l2) = l2` MP_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC(REAL_ARITH `x <= a /\ &0 <= b ==> x <= a + &2 * b`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_P55P53_FLAT_ARITH THEN
    EXISTS_TAC `Xb - X` THEN ASM_REWRITE_TAC[REAL_LT_01] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH `x <= b /\ &0 <= a /\ &0 <= b ==> x <= a + &2 * b`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_P55P53_FLAT_ARITH THEN
    EXISTS_TAC `X - Xa` THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH `x <= b /\ &0 <= a /\ &0 <= b ==> x <= a + &2 * b`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_P55P53_FLAT_ARITH THEN
    EXISTS_TAC `Xb - X` THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f6: the stress profiles T_n = (Tth_n, Tz_n) of (5.9): vanishing  *)
(* for X <= 0, smoothness for X > 0, the identities                         *)
(*   d_X Tth_n + Tth_n / X = -rth_n,  (2X d_X Tz_n + Tz_n) / sqrt(2X) = -rz_n *)
(* ((d_R + 2/R) T_th = -r_th, (d_R + 1/R) T_z = -r_z of Prop 5.3, Step 1), *)
(* and admissibility of the stress profiles of every order.                 *)
(* ========================================================================= *)

let NS_P55P53_ITERATED_PARTIAL_COMPONENT = prove
 (`!l s (f:real^M->real^N) k x.
     open s /\ smooth_map_on s f /\ x IN s
     ==> iterated_partial l (\x. lift(f x$k)) x = lift(iterated_partial l f x$k)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `partial_derivative h (\y. lift(iterated_partial t (f:real^M->real^N) y$k)) x` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `s:real^M->bool` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real^M` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `s:real^M->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC PARTIAL_DERIVATIVE_COMPONENT THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `s:real^M->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL]]);;

let NS_P55P53_ITERATED_PARTIAL_ZERO = prove
 (`!l. iterated_partial l (\x:real^M. vec 0:real^N) = (\x. vec 0)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[iterated_partial] THEN
  REWRITE_TAC[FUN_EQ_THM; PARTIAL_DERIVATIVE_CONST]);;

(* Iterated partials vanish where the map vanishes on an open set.            *)
let NS_P55P53_ITERATED_PARTIAL_LOCAL_ZERO = prove
 (`!l t (f:real^M->real^N) x.
     open t /\ x IN t /\ (!y. y IN t ==> f y = vec 0)
     ==> iterated_partial l f x = vec 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `t:real^M->bool`; `f:real^M->real^N`;
                 `\x:real^M. vec 0:real^N`] NS_JET_ITERATED_PARTIAL_LOCAL_OPEN) THEN
  ASM_SIMP_TAC[NS_P55P53_ITERATED_PARTIAL_ZERO]);;

let NS_P55P53_CLOSURE_ZERO = prove
 (`!(f:real^M->real^N) U t w e.
     open U /\ f continuous_on U /\ &0 < e /\ cball(w,e) SUBSET U /\
     (!y. y IN t ==> f y = vec 0) /\ w IN closure(t INTER ball(w,e))
     ==> f w = vec 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NORM_LE_0] THEN
  MATCH_MP_TAC CONTINUOUS_ON_CLOSURE_NORM_LE THEN
  EXISTS_TAC `t INTER ball(w:real^M,e)` THEN ASM_SIMP_TAC[IN_INTER; NORM_0; REAL_LE_REFL] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `U:real^M->bool` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `cball(w:real^M,e)` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CLOSURE_MINIMAL THEN
  REWRITE_TAC[CLOSED_CBALL] THEN MATCH_MP_TAC SUBSET_TRANS THEN
  EXISTS_TAC `ball(w:real^M,e)` THEN REWRITE_TAC[INTER_SUBSET; BALL_SUBSET_CBALL]);;

(* The stress primitives vanish for X <= 0.                                   *)
let NS_P55P53_TSTRESS_NONPOS = prove
 (`!h (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1) n X eta.
     X <= &0
     ==> ns_p55_Tth h Fs Us n X eta = &0 /\ ns_p55_Tz h Us Ps n X eta = &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  ASM_CASES_TAC `X = &0` THENL
   [ASM_REWRITE_TAC[ns_p55_Tth; ns_p55_Tz; real_div; REAL_INV_0; REAL_MUL_RZERO;
                    REAL_MUL_LZERO; SQRT_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `real_interval[&0,X] = {}` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_INTERVAL_EQ_EMPTY] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_p55_Tth; ns_p55_Tz; REAL_INTEGRAL_EMPTY; REAL_NEG_0; real_div;
                  REAL_MUL_LZERO]);;

let NS_P55P53_TSTRESS_SMOOTH_POS = prove
 (`!h (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1) n.
     ns_p55p53_adm (\w. lift(ns_p55_rth h Fs Us n (w$1) (w$2))) /\
     ns_p55p53_adm (\w. lift(ns_p55_rz h Us Ps n (w$1) (w$2)))
     ==> smooth_map_on {w:real^2 | &0 < w$1 /\ abs(w$2) < &1} (ns_p55_Tthm h Fs Us n) /\
         smooth_map_on {w:real^2 | &0 < w$1 /\ abs(w$2) < &1} (ns_p55_Tzm h Us Ps n)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC o MATCH_MP NS_P55P53_ADM_SMOOTH)
   (X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC o MATCH_MP NS_P55P53_ADM_SMOOTH)) THEN
  ABBREV_TAC `P = {w:real^2 | &0 < w$1 /\ abs(w$2) < &1}` THEN
  SUBGOAL_THEN `open (P:real^2->bool) /\ (!w:real^2. w IN P ==> &0 < w$1)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN SIMP_TAC[NS_P55P53_OPEN_STRIP2; IN_ELIM_THM]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`{w:real^2 | --d1 < w$1 /\ abs(w$2) < &1}`;
                   `\w:real^2. lift(w$1 * ns_p55_rth h Fs Us n (w$1) (w$2))`] NS_MOM_SMOOTH_POS) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[NS_P55P53_OPEN_STRIP2; NS_P55P53_STRIP_STAR] THEN
      MATCH_MP_TAC NS_SIM_SMOOTH_MUL THEN
      ASM_SIMP_TAC[NS_P55P53_OPEN_STRIP2; SMOOTH_MAP_ON_LIFT_COORDINATE];
      DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
    REWRITE_TAC[ns_pv; VECTOR_2; LIFT_DROP] THEN DISCH_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `\w:real^2. lift(--(drop(lift(real_integral (real_interval[&0,w$1])
                  (\x. x * ns_p55_rth h Fs Us n x (w$2))))) / w$1)` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[ns_p55_Tthm; ns_p55_Tth; LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC NS_SIM_SMOOTH_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE] THEN
    MATCH_MP_TAC NS_P42_SMOOTH_NEG THEN ASM_REWRITE_TAC[LIFT_DROP] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{w:real^2 | --d1 < w$1 /\ abs(w$2) < &1} INTER {w | &0 < w$1}` THEN
    ASM_REWRITE_TAC[ETA_AX] THEN EXPAND_TAC "P" THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`{w:real^2 | --d2 < w$1 /\ abs(w$2) < &1}`;
                 `\w:real^2. lift(ns_p55_rz h Us Ps n (w$1) (w$2))`] NS_MOM_SMOOTH_POS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_P55P53_OPEN_STRIP2; NS_P55P53_STRIP_STAR]; DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
  REWRITE_TAC[ns_pv; VECTOR_2; LIFT_DROP] THEN DISCH_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC `\w:real^2. lift(--(drop(lift(real_integral (real_interval[&0,w$1])
                (\x. ns_p55_rz h Us Ps n x (w$2))))) / sqrt(&2 * w$1))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[ns_p55_Tzm; ns_p55_Tz; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC NS_SIM_SMOOTH_DIV THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_P42_SMOOTH_NEG THEN ASM_REWRITE_TAC[LIFT_DROP] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{w:real^2 | --d2 < w$1 /\ abs(w$2) < &1} INTER {w | &0 < w$1}` THEN
    ASM_REWRITE_TAC[ETA_AX] THEN EXPAND_TAC "P" THEN
    REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC NS_P55P53_SMOOTH_SQRT THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_SIM_SMOOTH_MUL THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_CONST;
                                                     SMOOTH_MAP_ON_LIFT_COORDINATE];
      ASM_SIMP_TAC[REAL_LT_MUL; REAL_OF_NUM_LT; ARITH]];
    ASM_SIMP_TAC[SQRT_EQ_0; REAL_ENTIRE; REAL_OF_NUM_EQ; ARITH; REAL_LT_IMP_NZ]]);;

let NS_P55P53_TSTRESS_FTC = prove
 (`!h (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1) n X eta.
     ns_p55p53_adm (\w. lift(ns_p55_rth h Fs Us n (w$1) (w$2))) /\
     ns_p55p53_adm (\w. lift(ns_p55_rz h Us Ps n (w$1) (w$2))) /\
     &0 < X /\ abs eta < &1
     ==> ns_pX (ns_p55_Tthm h Fs Us n) X eta + ns_p55_Tth h Fs Us n X eta / X =
         --(ns_p55_rth h Fs Us n X eta) /\
         (&2 * X * ns_pX (ns_p55_Tzm h Us Ps n) X eta + ns_p55_Tz h Us Ps n X eta) /
         sqrt(&2 * X) = --(ns_p55_rz h Us Ps n X eta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                `Ps:num->real^2->real^1`; `n:num`] NS_P55P53_TSTRESS_SMOOTH_POS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC o MATCH_MP NS_P55P53_ADM_SMOOTH o
    check (fun th -> can (find_term ((=) `ns_p55_rth`)) (concl th) && is_comb(concl th) &&
                     fst(dest_const(fst(strip_comb(concl th)))) = "ns_p55p53_adm")) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC o MATCH_MP NS_P55P53_ADM_SMOOTH o
    check (fun th -> can (find_term ((=) `ns_p55_rz`)) (concl th) && is_comb(concl th) &&
                     fst(dest_const(fst(strip_comb(concl th)))) = "ns_p55p53_adm")) THEN
  SUBGOAL_THEN `vector[X; eta]:real^2 IN {w:real^2 | &0 < w$1 /\ abs(w$2) < &1}`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM; VECTOR_2]; ALL_TAC] THEN
  SUBGOAL_THEN `(\x. x * ns_p55_rth h Fs Us n x eta) real_continuous_on real_interval[&0,X + &1] /\
                (\x. ns_p55_rz h Us Ps n x eta) real_continuous_on real_interval[&0,X + &1]`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN REWRITE_TAC[REAL_CONTINUOUS_ON_ID] THEN
      MP_TAC(ISPECL [`\w:real^2. lift(ns_p55_rth h Fs Us n (w$1) (w$2))`;
                     `{w:real^2 | --d1 < w$1 /\ abs(w$2) < &1}`; `&0`; `X + &1`; `eta:real`]
             NS_P42_SECTION_CONTINUOUS);
      MP_TAC(ISPECL [`\w:real^2. lift(ns_p55_rz h Us Ps n (w$1) (w$2))`;
                     `{w:real^2 | --d2 < w$1 /\ abs(w$2) < &1}`; `&0`; `X + &1`; `eta:real`]
             NS_P42_SECTION_CONTINUOUS)] THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON; IN_ELIM_THM; VECTOR_2; LIFT_DROP; ETA_AX] THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`ns_p55_Tthm h Fs Us n`; `X:real`; `eta:real`] NS_P42_SECTION_DERIV) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1}` THEN
      ASM_REWRITE_TAC[NS_P55P53_OPEN_STRIP2];
      ALL_TAC] THEN
    REWRITE_TAC[ns_p55_Tthm; LIFT_DROP; VECTOR_2; GSYM ns_pX] THEN
    REWRITE_TAC[ns_p55_Tth] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\x. x * ns_p55_rth h Fs Us n x eta`; `&0`; `X + &1`; `X:real`]
           NS_P42_FTC) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    FIRST_X_ASSUM(ASSUME_TAC o BETA_RULE o MATCH_MP HAS_REAL_DERIVATIVE_NEG) THEN
    MP_TAC(ISPECL [`\u. --(real_integral (real_interval[&0,u]) (\x. x * ns_p55_rth h Fs Us n x eta))`;
                   `--(X * ns_p55_rth h Fs Us n X eta)`; `\u:real. u`; `&1`; `X:real`]
           HAS_REAL_DERIVATIVE_DIV_ATREAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_ID] THEN ASM_REAL_ARITH_TAC;
      DISCH_THEN(ASSUME_TAC o BETA_RULE)] THEN
    SUBGOAL_THEN
     `ns_pX (ns_p55_Tthm h Fs Us n) X eta =
      (--(X * ns_p55_rth h Fs Us n X eta) * X -
       --(real_integral (real_interval[&0,X]) (\x. x * ns_p55_rth h Fs Us n x eta)) * &1) /
      X pow 2`
    SUBST1_TAC THENL
     [MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
      EXISTS_TAC `\y. --(real_integral (real_interval[&0,y])
                          (\x. x * ns_p55_rth h Fs Us n x eta)) / y` THEN
      EXISTS_TAC `X:real` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_p55_Tzm h Us Ps n`; `X:real`; `eta:real`] NS_P42_SECTION_DERIV) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1}` THEN
    ASM_REWRITE_TAC[NS_P55P53_OPEN_STRIP2];
    ALL_TAC] THEN
  REWRITE_TAC[ns_p55_Tzm; LIFT_DROP; VECTOR_2; GSYM ns_pX] THEN
  REWRITE_TAC[ns_p55_Tz] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\x. ns_p55_rz h Us Ps n x eta`; `&0`; `X + &1`; `X:real`] NS_P42_FTC) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  FIRST_X_ASSUM(ASSUME_TAC o BETA_RULE o MATCH_MP HAS_REAL_DERIVATIVE_NEG) THEN
  SUBGOAL_THEN `&0 < sqrt(&2 * X)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`\u. --(real_integral (real_interval[&0,u]) (\x. ns_p55_rz h Us Ps n x eta))`;
                 `--(ns_p55_rz h Us Ps n X eta)`; `\u:real. sqrt(&2 * u)`;
                 `inv(sqrt(&2 * X))`; `X:real`]
         HAS_REAL_DERIVATIVE_DIV_ATREAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_P42_SQRT2X_DERIV] THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN(ASSUME_TAC o BETA_RULE)] THEN
  SUBGOAL_THEN
   `ns_pX (ns_p55_Tzm h Us Ps n) X eta =
    (--(ns_p55_rz h Us Ps n X eta) * sqrt(&2 * X) -
     --(real_integral (real_interval[&0,X]) (\x. ns_p55_rz h Us Ps n x eta)) *
     inv(sqrt(&2 * X))) / sqrt(&2 * X) pow 2`
  SUBST1_TAC THENL
   [MATCH_MP_TAC REAL_DERIVATIVE_UNIQUE_ATREAL THEN
    EXISTS_TAC `\y. --(real_integral (real_interval[&0,y])
                        (\x. ns_p55_rz h Us Ps n x eta)) / sqrt(&2 * y)` THEN
    EXISTS_TAC `X:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(&2 * X) pow 2 = &2 * X` SUBST1_TAC THENL
   [MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(&2 * X) * sqrt(&2 * X) = &2 * X` MP_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_2] THEN MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `&0 < sqrt(&2 * X)` THEN UNDISCH_TAC `&0 < X` THEN
  CONV_TAC REAL_FIELD);;

let NS_P55P53_EDGE_ZERO_R = prove
 (`!(f:real^2->real^N) U c w l.
     open U /\ smooth_map_on U f /\ w IN U /\ w$1 = c /\
     (!y. y IN U /\ c < y$1 ==> f y = vec 0)
     ==> iterated_partial l f w = vec 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `w:real^2` (REWRITE_RULE[OPEN_CONTAINS_CBALL] (ASSUME `open(U:real^2->bool)`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC NS_P55P53_CLOSURE_ZERO THEN
  MAP_EVERY EXISTS_TAC [`U:real^2->bool`; `{y:real^2 | y IN U /\ c < y$1}`; `e:real`] THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON; SMOOTH_MAP_ON_ITERATED_PARTIAL] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NS_P55P53_ITERATED_PARTIAL_LOCAL_ZERO THEN
    EXISTS_TAC `{y:real^2 | y IN U /\ c < y$1}` THEN ASM_SIMP_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN `{y:real^2 | y IN U /\ c < y$1} = U INTER {y | y$1 > c}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt];
      MATCH_MP_TAC OPEN_INTER THEN ASM_REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT]];
    ALL_TAC] THEN
  REWRITE_TAC[CLOSURE_APPROACHABLE; IN_INTER; IN_ELIM_THM; IN_BALL] THEN
  X_GEN_TAC `k:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < min k e / &2 /\ min k e / &2 < k /\ min k e / &2 < e`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[REAL_LT_MIN] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `w + (min k e / &2) % basis 1:real^2` THEN
  SIMP_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN
  REWRITE_TAC[NORM_ARITH `dist(w + x:real^2,w) = norm x /\ dist(w,w + x) = norm x`] THEN
  SIMP_TAC[NORM_MUL; NORM_BASIS; DIMINDEX_2; ARITH] THEN
  ASM_REWRITE_TAC[REAL_MUL_RID] THEN
  REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
  MATCH_MP_TAC(REWRITE_RULE[SUBSET] (ASSUME `cball(w:real^2,e) SUBSET U`)) THEN
  REWRITE_TAC[IN_CBALL; NORM_ARITH `dist(w,w + x:real^2) = norm x`] THEN
  SIMP_TAC[NORM_MUL; NORM_BASIS; DIMINDEX_2; ARITH] THEN ASM_REAL_ARITH_TAC);;

let NS_P55P53_EDGE_ZERO_L = prove
 (`!(f:real^2->real^N) U c w l.
     open U /\ smooth_map_on U f /\ w IN U /\ w$1 = c /\
     (!y. y IN U /\ y$1 < c ==> f y = vec 0)
     ==> iterated_partial l f w = vec 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `w:real^2` (REWRITE_RULE[OPEN_CONTAINS_CBALL] (ASSUME `open(U:real^2->bool)`))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC NS_P55P53_CLOSURE_ZERO THEN
  MAP_EVERY EXISTS_TAC [`U:real^2->bool`; `{y:real^2 | y IN U /\ y$1 < c}`; `e:real`] THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON; SMOOTH_MAP_ON_ITERATED_PARTIAL] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NS_P55P53_ITERATED_PARTIAL_LOCAL_ZERO THEN
    EXISTS_TAC `{y:real^2 | y IN U /\ y$1 < c}` THEN ASM_SIMP_TAC[IN_ELIM_THM] THEN
    SUBGOAL_THEN `{y:real^2 | y IN U /\ y$1 < c} = U INTER {y | y$1 < c}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM];
      MATCH_MP_TAC OPEN_INTER THEN ASM_REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT]];
    ALL_TAC] THEN
  REWRITE_TAC[CLOSURE_APPROACHABLE; IN_INTER; IN_ELIM_THM; IN_BALL] THEN
  X_GEN_TAC `k:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < min k e / &2 /\ min k e / &2 < k /\ min k e / &2 < e`
  STRIP_ASSUME_TAC THENL [REWRITE_TAC[REAL_LT_MIN] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `w - (min k e / &2) % basis 1:real^2` THEN
  SIMP_TAC[VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT; BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN
  REWRITE_TAC[NORM_ARITH `dist(w - x:real^2,w) = norm x /\ dist(w,w - x) = norm x`] THEN
  SIMP_TAC[NORM_MUL; NORM_BASIS; DIMINDEX_2; ARITH] THEN
  ASM_REWRITE_TAC[REAL_MUL_RID] THEN
  REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC THEN NO_TAC) THEN
  MATCH_MP_TAC(REWRITE_RULE[SUBSET] (ASSUME `cball(w:real^2,e) SUBSET U`)) THEN
  REWRITE_TAC[IN_CBALL; NORM_ARITH `dist(w,w - x:real^2) = norm x`] THEN
  SIMP_TAC[NORM_MUL; NORM_BASIS; DIMINDEX_2; ARITH] THEN ASM_REAL_ARITH_TAC);;

let NS_P55P53_LP_ZETA = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> ?zeta c.
           &0 < c /\ smooth_map_on (:real^1) (lift o zeta o drop) /\
           (!X. Xa < X /\ X < Xb ==> &0 < zeta X) /\ (!X. X <= Xa \/ Xb <= X ==> zeta X = &0) /\
           (!X eta. Xa < X /\ X < Xb /\ abs eta < &1
                    ==> c * zeta X <= sqrt(ns_profT0th h Fp U X eta pow 2 +
                                           ns_profT0z h Fp U Pi X eta pow 2)) /\
           (!l. ALL (\i. 1 <= i /\ i <= 2) l
                ==> ?C m. !X eta. Xa < X /\ X < Xb /\ abs eta < &1
                          ==> norm(iterated_partial l
                                     (\w:real^2. vector[ns_profT0th h Fp U (w$1) (w$2);
                                                 ns_profT0z h Fp U Pi (w$1) (w$2)]:real^2)
                                     (vector[X; eta]))
                              <= C * zeta X * min (&1) (min (log(X / Xa)) (log(Xb / X))) rpow (--(&m)))`,
  REWRITE_TAC[ns_leading_profiles] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`zeta:real->real`; `c':real`] THEN ASM_REWRITE_TAC[]);;

let NS_P55P53_T0_BOUND = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> !l N. ALL (\i. 1 <= i /\ i <= 2) l
               ==> ?C. !X eta. Xa < X /\ X < Xb /\ abs eta < &1
                       ==> norm(iterated_partial l
                                  (\w:real^2. vector[ns_profT0th h Fp U (w$1) (w$2);
                                              ns_profT0z h Fp U Pi (w$1) (w$2)]:real^2)
                                  (vector[X; eta])) *
                           min (&1) (min (log(X / Xa)) (log(Xb / X))) rpow (--(&N)) <= C`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55P53_LP_ZETA) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (X_CHOOSE_TAC `m:num`)) THEN
  MP_TAC(SPEC_ALL NS_P55P53_LP_BASIC) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`zeta:real->real`; `Xa:real`; `Xb:real`] NS_P55P53_ZETA_FLAT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `C1:real` o SPEC `m + N:num`) THEN
  EXISTS_TAC `abs C0 * C1` THEN REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`Xa:real`; `Xb:real`; `X:real`] NS_P55P53_DELTA_PROPS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `X:real` o check (fun th -> is_forall(concl th) &&
     length(fst(strip_forall(concl th))) = 1 && can (find_term ((=) `C1:real`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`X:real`; `eta:real`] o check (fun th ->
     can (find_term ((=) `C0:real`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `d = min (&1) (min (log(X / Xa)) (log(Xb / X)))` THEN
  SUBGOAL_THEN `&0 < d rpow (--(&N)) /\ &0 < d rpow (--(&m))` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `d rpow (--(&m)) * d rpow (--(&N)) = d rpow (--(&(m + N)))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD; GSYM REAL_OF_NUM_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(C0 * (zeta:real->real) (X:real) * d rpow (--(&m))) * d rpow (--(&N))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `abs C0 * (abs((zeta:real->real) (X:real)) * d rpow (--(&(m + N))))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_ARITH `(C0 * z * a) * b = (C0 * z) * (a * b)`] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_ARITH `a * b * c:real = (a * b) * c`; GSYM REAL_ABS_MUL] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
    ASM_SIMP_TAC[RPOW_POS_LT; REAL_LT_IMP_LE];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]]);;

let NS_P55P53_STRESS_PROFILE_ADM = prove
 (`!(Tf:real^2->real^1) Xa Xb.
     &0 < Xa /\ Xa < Xb /\
     smooth_map_on {w:real^2 | &0 < w$1 /\ abs(w$2) < &1} Tf /\
     (!w:real^2. w$1 < Xa /\ abs(w$2) < &1 ==> Tf w = vec 0) /\
     (!w:real^2. Xb < w$1 /\ abs(w$2) < &1 ==> Tf w = vec 0) /\
     (!l. ALL (\i. 1 <= i /\ i <= 2) l
          ==> ?M. !w:real^2. Xa < w$1 /\ w$1 < Xb /\ abs(w$2) < &1
                             ==> norm(iterated_partial l Tf w) <= M)
     ==> ns_p55p53_adm Tf`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_p55p53_adm] THEN
  SUBGOAL_THEN `open {w:real^2 | w$1 < Xa /\ abs(w$2) < &1} /\
                open {w:real^2 | Xb < w$1 /\ abs(w$2) < &1} /\
                open {w:real^2 | &0 < w$1 /\ abs(w$2) < &1}`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_P55P53_OPEN_STRIP2] THEN
    SUBGOAL_THEN `{w:real^2 | w$1 < Xa /\ abs(w$2) < &1} =
                  {w | w$1 < Xa} INTER {w | abs(w$2) < &1}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM];
      MATCH_MP_TAC OPEN_INTER THEN
      REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; NS_P55P53_OPEN_ETA2]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1} UNION
                {w:real^2 | w$1 < Xa /\ abs(w$2) < &1}` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_UNION; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_P55P53_SMOOTH_UNION THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN EXISTS_TAC `\w:real^2. vec 0:real^1` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONST; IN_ELIM_THM];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`R:real`; `l:num list`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `M:real`) THEN EXISTS_TAC `abs M` THEN
  X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
  SUBGOAL_THEN `w$1 < Xa \/ w$1 = Xa \/ (Xa < w$1 /\ w$1 < Xb) \/ w$1 = Xb \/ Xb < (w:real^2)$1`
  MP_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN STRIP_TAC THENL
   [MP_TAC(ISPECL [`l:num list`; `{w:real^2 | w$1 < Xa /\ abs(w$2) < &1}`;
                   `Tf:real^2->real^1`; `w:real^2`] NS_P55P53_ITERATED_PARTIAL_LOCAL_ZERO) THEN
    ASM_SIMP_TAC[IN_ELIM_THM; NORM_0; REAL_ABS_POS];
    MP_TAC(ISPECL [`Tf:real^2->real^1`; `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1}`; `Xa:real`;
                   `w:real^2`; `l:num list`] NS_P55P53_EDGE_ZERO_L) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
      SIMP_TAC[NORM_0; REAL_ABS_POS]];
    MATCH_MP_TAC(REAL_ARITH `x <= M ==> x <= abs M`) THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`Tf:real^2->real^1`; `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1}`; `Xb:real`;
                   `w:real^2`; `l:num list`] NS_P55P53_EDGE_ZERO_R) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM] THEN ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
      SIMP_TAC[NORM_0; REAL_ABS_POS]];
    MP_TAC(ISPECL [`l:num list`; `{w:real^2 | Xb < w$1 /\ abs(w$2) < &1}`;
                   `Tf:real^2->real^1`; `w:real^2`] NS_P55P53_ITERATED_PARTIAL_LOCAL_ZERO) THEN
    ASM_SIMP_TAC[IN_ELIM_THM; NORM_0; REAL_ABS_POS]]);;

let NS_P55P53_NORM_VEC2 = prove
 (`!a b. norm(vector[a; b]:real^2) = sqrt(a pow 2 + b pow 2)`,
  REWRITE_TAC[vector_norm; DOT_2; VECTOR_2; REAL_POW_2]);;

let NS_P55P53_STRESS_ARITH = prove
 (`!a b C S D C2.
     &0 <= a /\ &0 <= b /\ &0 <= S /\ &0 <= D /\ a + b <= C * S * D /\ S * D <= C2
     ==> a <= abs C * abs C2 /\ b <= abs C * abs C2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `C * S * D <= abs C * abs C2` MP_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `abs C * (S * D)` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_MUL_ASSOC] THEN ONCE_REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_ABS_LE; REAL_LE_MUL];
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC]);;

let NS_P55P53_FSTRESS_ADM = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 (Fp:real^2->real^1) (U:real^2->real^1)
    (Pi:real^2->real^1) Xm Xp (Fs:num->real^2->real^1) (Us:num->real^2->real^1)
    (Ps:num->real^2->real^1) n.
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\ Xa < Xm /\
     ns_p55_fstress h Xa Xb Fp U Pi Xm Xp Fs Us Ps n
     ==> ns_p55p53_adm (ns_p55_Tthm h Fs Us n) /\ ns_p55p53_adm (ns_p55_Tzm h Us Ps n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NS_P55P53_LP_BASIC) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_P55P53_T0_BOUND) THEN
  UNDISCH_TAC `ns_p55_fstress h Xa Xb Fp U Pi Xm Xp Fs Us Ps n` THEN
  REWRITE_TAC[ns_p55_fstress] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!w:real^2. abs(w$2) < &1 /\ (w$1 < Xa \/ Xb < w$1)
               ==> ns_p55_Tthm h Fs Us n w = vec 0 /\ ns_p55_Tzm h Us Ps n w = vec 0`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
    REWRITE_TAC[ns_p55_Tthm; ns_p55_Tzm; GSYM LIFT_NUM; LIFT_EQ] THEN
    (ASM_CASES_TAC `(w:real^2)$1 <= &0` THENL
      [ASM_SIMP_TAC[NS_P55P53_TSTRESS_NONPOS]; ALL_TAC]) THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`(w:real^2)$1`; `(w:real^2)$2`] o
      check (fun th -> can (find_term ((=) `Xm:real`)) (concl th) &&
                       not(can (find_term ((=) `2 <= n`)) (concl th)))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THEN (MATCH_MP_TAC NS_P55P53_STRESS_PROFILE_ADM THEN
  MAP_EVERY EXISTS_TAC [`Xa:real`; `Xb:real`] THEN ASM_SIMP_TAC[] THEN
  (CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list` o check (fun th ->
    can (find_term ((=) `rpow`)) (concl th) && can (find_term ((=) `ns_p55_Tthm`)) (concl th) &&
    not(can (find_term ((=) `2 <= n`)) (concl th)))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_TAC `N:num`)) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`[]:num list`; `N:num`] o check (fun th ->
    can (find_term ((=) `ns_profT0z`)) (concl th) && is_forall(concl th))) THEN
  REWRITE_TAC[ALL; iterated_partial; NS_P55P53_NORM_VEC2] THEN
  DISCH_THEN(X_CHOOSE_TAC `C2:real`) THEN
  EXISTS_TAC `abs C * abs C2` THEN X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`(w:real^2)$1`; `(w:real^2)$2`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`(w:real^2)$1`; `(w:real^2)$2`]) THEN
  ASM_REWRITE_TAC[NS_P55P53_VEC2_ETA] THEN
  MP_TAC(SPECL [`Xa:real`; `Xb:real`; `(w:real^2)$1`] NS_P55P53_DELTA_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= sqrt(ns_profT0th h Fp U ((w:real^2)$1) (w$2) pow 2 +
                            ns_profT0z h Fp U Pi (w$1) (w$2) pow 2) /\
                &0 <= min (&1) (min (log((w:real^2)$1 / Xa)) (log(Xb / w$1))) rpow --(&N)`
  MP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LE THEN SIMP_TAC[REAL_LE_ADD; REAL_LE_POW_2];
      ASM_SIMP_TAC[RPOW_POS_LT; REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  SPEC_TAC(`min (&1) (min (log((w:real^2)$1 / Xa)) (log(Xb / w$1))) rpow --(&N)`, `D:real`) THEN
  SPEC_TAC(`sqrt(ns_profT0th h Fp U ((w:real^2)$1) (w$2) pow 2 +
                 ns_profT0z h Fp U Pi (w$1) (w$2) pow 2)`, `S:real`) THEN
  REPEAT GEN_TAC THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`norm(iterated_partial l (ns_p55_Tthm h Fs Us n) (w:real^2))`;
                 `norm(iterated_partial l (ns_p55_Tzm h Us Ps n) (w:real^2))`;
                 `C:real`; `S:real`; `D:real`; `C2:real`] NS_P55P53_STRESS_ARITH) THEN
  ASM_SIMP_TAC[NORM_POS_LE]));;

let NS_P55P53_STRESS0_ADM = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 (Fp:real^2->real^1) (U:real^2->real^1)
    (Pi:real^2->real^1) (Fs:num->real^2->real^1) (Us:num->real^2->real^1)
    (Ps:num->real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\
     Fs 0 = Fp /\ Us 0 = U /\ Ps 0 = Pi
     ==> ns_p55p53_adm (ns_p55_Tthm h Fs Us 0) /\ ns_p55p53_adm (ns_p55_Tzm h Us Ps 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NS_P55P53_LP_BASIC) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NS_P55P53_LP_ADM) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < h /\ h < &1 / &8` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_p55p53_adm (\w. lift(ns_p55_rth h Fs Us 0 (w$1) (w$2))) /\
                ns_p55p53_adm (\w. lift(ns_p55_rz h Us Ps 0 (w$1) (w$2)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC NS_P55P53_RTH_ADM; MATCH_MP_TAC NS_P55P53_RZ_ADM] THEN
    ASM_SIMP_TAC[LE; FORALL_UNWIND_THM2] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                `Ps:num->real^2->real^1`; `0`] NS_P55P53_TSTRESS_SMOOTH_POS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NS_P55P53_T0_IDENTITY) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC_ALL NS_P55P53_LP_T0SUPP) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_P55P53_T0_BOUND) THEN
  ABBREV_TAC `P = {w:real^2 | &0 < w$1 /\ abs(w$2) < &1}` THEN
  SUBGOAL_THEN `open (P:real^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN REWRITE_TAC[NS_P55P53_OPEN_STRIP2]; ALL_TAC] THEN
  ABBREV_TAC `V = \w:real^2. vector[ns_profT0th h Fp U (w$1) (w$2);
                                    ns_profT0z h Fp U Pi (w$1) (w$2)]:real^2` THEN
  SUBGOAL_THEN `!w:real^2. w IN P
                ==> ns_p55_Tthm h Fs Us 0 w = lift((V:real^2->real^2) w$1) /\
                    ns_p55_Tzm h Us Ps 0 w = lift(V w$2)` ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN EXPAND_TAC "P" THEN REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ns_p55_Tthm; ns_p55_Tzm];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on P (V:real^2->real^2)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`P:real^2->bool`; `V:real^2->real^2`] SMOOTH_MAP_ON_COMPONENTWISE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[DIMINDEX_2; FORALL_2] THEN CONJ_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THENL
     [EXISTS_TAC `ns_p55_Tthm h Fs Us 0`; EXISTS_TAC `ns_p55_Tzm h Us Ps 0`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:real^2. abs(w$2) < &1 /\ (w$1 < Xa \/ Xb < w$1)
               ==> ns_p55_Tthm h Fs Us 0 w = vec 0 /\ ns_p55_Tzm h Us Ps 0 w = vec 0`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:real^2` THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
    REWRITE_TAC[ns_p55_Tthm; ns_p55_Tzm; GSYM LIFT_NUM; LIFT_EQ] THEN
    (ASM_CASES_TAC `(w:real^2)$1 <= &0` THENL
      [ASM_SIMP_TAC[NS_P55P53_TSTRESS_NONPOS]; ALL_TAC]) THEN
    SUBGOAL_THEN `&0 < (w:real^2)$1` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `ns_profT0z`)) (concl th) && is_forall(concl th) &&
      not(can (find_term ((=) `ns_p55_Tz`)) (concl th)) &&
      not(can (find_term ((=) `rpow`)) (concl th)))) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. ALL (\i. 1 <= i /\ i <= 2) l
        ==> ?M. !w:real^2. Xa < w$1 /\ w$1 < Xb /\ abs(w$2) < &1
                           ==> norm(iterated_partial l (ns_p55_Tthm h Fs Us 0) w) <= M /\
                               norm(iterated_partial l (ns_p55_Tzm h Us Ps 0) w) <= M`
  ASSUME_TAC THENL
   [X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`l:num list`; `0`] o check (fun th ->
      can (find_term ((=) `rpow`)) (concl th) && is_forall(concl th))) THEN
    ASM_REWRITE_TAC[REAL_NEG_0; RPOW_0; REAL_MUL_RID] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `M:real` THEN DISCH_TAC THEN
    X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(w:real^2) IN P` ASSUME_TAC THENL
     [EXPAND_TAC "P" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`(w:real^2)$1`; `(w:real^2)$2`]) THEN
    ASM_REWRITE_TAC[NS_P55P53_VEC2_ETA] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `iterated_partial l (ns_p55_Tthm h Fs Us 0) w =
      lift((iterated_partial l (V:real^2->real^2) w)$1) /\
      iterated_partial l (ns_p55_Tzm h Us Ps 0) w =
      lift((iterated_partial l (V:real^2->real^2) w)$2)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [TRANS_TAC EQ_TRANS `iterated_partial l (\y. lift((V:real^2->real^2) y$1)) w`;
        TRANS_TAC EQ_TRANS `iterated_partial l (\y. lift((V:real^2->real^2) y$2)) w`] THEN
      (CONJ_TAC THENL
        [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN EXISTS_TAC `P:real^2->bool` THEN
         ASM_SIMP_TAC[];
         MATCH_MP_TAC NS_P55P53_ITERATED_PARTIAL_COMPONENT THEN
         EXISTS_TAC `P:real^2->bool` THEN ASM_REWRITE_TAC[]]);
      ALL_TAC] THEN
    ASM_REWRITE_TAC[NORM_LIFT] THEN CONJ_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `norm(iterated_partial l (V:real^2->real^2) w)` THEN
    ASM_REWRITE_TAC[COMPONENT_LE_NORM];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC NS_P55P53_STRESS_PROFILE_ADM THEN
  MAP_EVERY EXISTS_TAC [`Xa:real`; `Xb:real`] THEN
  (REPEAT CONJ_TAC THENL
    [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[];
     ASM_MESON_TAC[]; ASM_MESON_TAC[];
     X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
     FIRST_X_ASSUM(MP_TAC o SPEC `l:num list` o check (fun th ->
       can (find_term ((=) `M:real`)) (concl th))) THEN
     ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN MESON_TAC[]]));;

(* ========================================================================= *)
(* Fragment f7: the physical coefficient fields A_n, B_n, p_n, Sth_n, Sz_n   *)
(* of (5.1), (5.27) as members of the similarity classes; smoothness (P1),  *)
(* the increment bounds (P3), the base bounds (P4) and the local bounds     *)
(* (P7) of NS_PROP_5_3.                                                       *)
(* ========================================================================= *)

(* Copied from ns_p55_asm.ml, renamed.                                       *)
let NS_P55P53_VEC3_ZERO = prove
 (`vector[&0; &0; &0]:real^3 = vec 0`,
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VEC_COMPONENT]);;

let NS_P55P53_FINAL_XP = prove
 (`!h p2 Xm Xp (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1) n
    (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps n /\
     drop(sndcart z) < &1 /\ Xp <= ns_XX h z
     ==> ns_p55_A h Us n z = vec 0 /\ ns_p55_B h Fs n z = vec 0 /\
         ns_p55_p h Ps n z = vec 0 /\ ns_p55_umer h Us n z = vec 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_p55_final] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_SIM_ETA_X_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`ns_XX h z`; `ns_eta h z`] o
    check (fun th -> can (find_term ((=) `Xp:real`)) (concl th) &&
                     can (find_term ((=) `ns_p55_V0X`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_p55_A; ns_p55_B; ns_p55_p; ns_p55_umer; ns_sim_map] THEN
  REWRITE_TAC[GSYM ns_pv] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_MUL_RZERO; VECTOR_MUL_LZERO; LIFT_NUM; NS_P55P53_VEC3_ZERO]);;

let NS_P55P53_FSTRESS_SUPP = prove
 (`!h Xa Xb (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) Xm Xp
    (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1) n
    (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ ns_p55_fstress h Xa Xb Fp U Pi Xm Xp Fs Us Ps n /\
     drop(sndcart z) < &1 /\ (ns_XX h z <= Xm \/ Xb <= ns_XX h z \/ (2 <= n /\ Xp <= ns_XX h z))
     ==> ns_p55_Sth h Fs Us n z = vec 0 /\ ns_p55_Sz h Us Ps n z = vec 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_p55_fstress] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_SIM_ETA_X_BOUNDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_p55_Sth; ns_p55_Sz] THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`ns_XX h z`; `ns_eta h z`] o
      check (fun th -> can (find_term ((=) `Xm:real`)) (concl th)));
    FIRST_X_ASSUM(MP_TAC o SPECL [`ns_XX h z`; `ns_eta h z`] o
      check (fun th -> can (find_term ((=) `Xm:real`)) (concl th)));
    FIRST_X_ASSUM(MP_TAC o SPECL [`ns_XX h z`; `ns_eta h z`] o
      check (fun th -> can (find_term ((=) `Xp:real`)) (concl th)) o
      MATCH_MP (ASSUME `2 <= n ==> !X eta. Xp <= X /\ abs eta < &1
                        ==> ns_p55_Tth h Fs Us n X eta = &0 /\
                            ns_p55_Tz h Us Ps n X eta = &0`))] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO; LIFT_NUM]);;


let NS_P55P53_SIMV = prove
 (`!h (z:real^(3,1)finite_sum).
     (ns_sim_map h z)$1 = ns_XX h z /\ (ns_sim_map h z)$2 = ns_eta h z`,
  REWRITE_TAC[ns_sim_map; VECTOR_2]);;

let NS_P55P53_A_CL = prove
 (`!h (Us:num->real^2->real^1) n.
     ns_p55p53_adm (ns_p55_avgm (Us n))
     ==> ns_p55p53_cl h (ns_p55_lam h n - h) (\z. lift(ns_p55_A h Us n z$1)) /\
         ns_p55p53_cl h (ns_p55_lam h n - h) (\z. lift(ns_p55_A h Us n z$2)) /\
         ns_p55p53_cl h (ns_p55_lam h n - h) (\z. lift(ns_p55_A h Us n z$3))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55P53_CL_RULE1 THENL
   [MAP_EVERY EXISTS_TAC [`--(&1 / &2 + h) + ns_p55_lam h n`; `0`; `1`;
      `\w:real^2. lift(--(&1 / &2) * drop(ns_p55_avgm ((Us:num->real^2->real^1) n) w))`];
    MAP_EVERY EXISTS_TAC [`--(&1 / &2 + h) + ns_p55_lam h n`; `1`; `0`;
      `\w:real^2. lift(&1 / &2 * drop(ns_p55_avgm ((Us:num->real^2->real^1) n) w))`];
    MAP_EVERY EXISTS_TAC [`ns_p55_lam h n - h`; `0`; `0`; `\w:real^2. vec 0:real^1`]] THEN
  ASM_SIMP_TAC[NS_P55P53_ADM_CMUL_R; NS_P55P53_ADM_DROP; NS_P55P53_ADM_CONST; ETA_AX] THEN
  REWRITE_TAC[ns_p55_A; ns_p55p53_term; VECTOR_MUL_COMPONENT; VECTOR_3; ns_p55_avgm;
              LIFT_DROP; NS_P55P53_SIMV; DROP_VEC] THEN
  REWRITE_TAC[real_pow; REAL_POW_1; REAL_ADD_LID; REAL_ADD_RID] THEN
  (CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC]) THEN
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

let NS_P55P53_B_CL = prove
 (`!h (Fs:num->real^2->real^1) n.
     ns_p55p53_adm (Fs n)
     ==> ns_p55p53_cl h (ns_p55_lam h n - (&1 / &2 + h)) (\z. lift(ns_p55_B h Fs n z$1)) /\
         ns_p55p53_cl h (ns_p55_lam h n - (&1 / &2 + h)) (\z. lift(ns_p55_B h Fs n z$2)) /\
         ns_p55p53_cl h (ns_p55_lam h n - (&1 / &2 + h)) (\z. lift(ns_p55_B h Fs n z$3))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55P53_CL_RULE1 THENL
   [MAP_EVERY EXISTS_TAC [`--(&1 + h) + ns_p55_lam h n`; `0`; `1`;
      `\w:real^2. lift(--(&1) * drop((Fs:num->real^2->real^1) n w))`];
    MAP_EVERY EXISTS_TAC [`--(&1 + h) + ns_p55_lam h n`; `1`; `0`;
      `\w:real^2. lift(&1 * drop((Fs:num->real^2->real^1) n w))`];
    MAP_EVERY EXISTS_TAC [`ns_p55_lam h n - (&1 / &2 + h)`; `0`; `0`; `\w:real^2. vec 0:real^1`]] THEN
  ASM_SIMP_TAC[NS_P55P53_ADM_CMUL_R; NS_P55P53_ADM_DROP; NS_P55P53_ADM_CONST; ETA_AX] THEN
  REWRITE_TAC[ns_p55_B; ns_p55p53_term; VECTOR_MUL_COMPONENT; VECTOR_3;
              LIFT_DROP; DROP_VEC] THEN
  REWRITE_TAC[real_pow; REAL_POW_1; REAL_ADD_LID; REAL_ADD_RID] THEN
  (CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC]) THEN
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

let NS_P55P53_P_CL = prove
 (`!h (Ps:num->real^2->real^1) n.
     ns_p55p53_adm (Ps n)
     ==> ns_p55p53_cl h (ns_p55_lam h n - (&1 + &2 * h)) (ns_p55_p h Ps n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55P53_CL_RULE1 THEN
  MAP_EVERY EXISTS_TAC [`--(&1 + &2 * h) + ns_p55_lam h n`; `0`; `0`;
                        `(Ps:num->real^2->real^1) n`] THEN
  ASM_REWRITE_TAC[ns_p55_p; ns_p55p53_term; real_pow; REAL_MUL_LID] THEN
  REAL_ARITH_TAC);;

let NS_P55P53_S_CL = prove
 (`!h (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1) n.
     ns_p55p53_adm (ns_p55_Tthm h Fs Us n) /\ ns_p55p53_adm (ns_p55_Tzm h Us Ps n)
     ==> ns_p55p53_cl h (ns_p55_lam h n - (&1 + h)) (ns_p55_Sth h Fs Us n) /\
         ns_p55p53_cl h (ns_p55_lam h n - (&1 + h)) (ns_p55_Sz h Us Ps n)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55P53_CL_RULE1 THENL
   [MAP_EVERY EXISTS_TAC [`--(&1 + h) + ns_p55_lam h n`; `0`; `0`;
                          `ns_p55_Tthm h Fs Us n`];
    MAP_EVERY EXISTS_TAC [`--(&1 + h) + ns_p55_lam h n`; `0`; `0`;
                          `ns_p55_Tzm h Us Ps n`]] THEN
  ASM_REWRITE_TAC[ns_p55_Sth; ns_p55_Sz; ns_p55p53_term; real_pow; REAL_MUL_LID;
                  ns_p55_Tthm; ns_p55_Tzm; LIFT_DROP; NS_P55P53_SIMV] THEN
  REAL_ARITH_TAC);;

let NS_P55P53_ALL_PROFILE_ADM = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) Xm Xp
    (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\ Xa < Xm /\
     Fs 0 = Fp /\ Us 0 = U /\ Ps 0 = Pi /\
     (!n. 1 <= n ==> ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps n /\
                     ns_p55_fstress h Xa Xb Fp U Pi Xm Xp Fs Us Ps n)
     ==> !n. ns_p55p53_adm (Fs n) /\ ns_p55p53_adm (Us n) /\ ns_p55p53_adm (Ps n) /\
             ns_p55p53_adm (ns_p55_V0Xm h n (Us n)) /\ ns_p55p53_adm (ns_p55_avgm (Us n)) /\
             ns_p55p53_adm (ns_p55_Tthm h Fs Us n) /\ ns_p55p53_adm (ns_p55_Tzm h Us Ps n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  MP_TAC(SPEC_ALL NS_P55P53_ALL_ADM) THEN ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  ASM_CASES_TAC `n = 0` THENL
   [ASM_REWRITE_TAC[] THEN MP_TAC(SPEC_ALL NS_P55P53_STRESS0_ADM) THEN ASM_SIMP_TAC[];
    MP_TAC(SPEC_ALL NS_P55P53_FSTRESS_ADM) THEN ASM_SIMP_TAC[LE_1]]);;

let NS_P55P53_CL_SMOOTH_ALT = prove
 (`!h e (Fd:real^(3,1)finite_sum->real^1).
     &0 < h /\ h < &1 / &2 /\ ns_p55p53_cl h e Fd
     ==> smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} Fd`,
  MESON_TAC[NS_P55P53_CL_SMOOTH]);;

let NS_P55P53_VEC3_SMOOTH_CL = prove
 (`!h (Fd:real^(3,1)finite_sum->real^3) e1 e2 e3.
     &0 < h /\ h < &1 / &2 /\
     ns_p55p53_cl h e1 (\z. lift(Fd z$1)) /\ ns_p55p53_cl h e2 (\z. lift(Fd z$2)) /\
     ns_p55p53_cl h e3 (\z. lift(Fd z$3))
     ==> smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} Fd`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`;
                 `Fd:real^(3,1)finite_sum->real^3`] SMOOTH_MAP_ON_COMPONENTWISE) THEN
  REWRITE_TAC[NS_P55P53_T1_OPEN] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIMINDEX_3; FORALL_3] THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC NS_P55P53_CL_SMOOTH_ALT THEN ASM_MESON_TAC[]);;

let NS_P55P53_VEC3_DERIV_BOUND = prove
 (`!(Fd:real^(3,1)finite_sum->real^3) l z B.
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} Fd /\
     drop(sndcart z) < &1 /\
     (!k. 1 <= k /\ k <= 3 ==> norm(iterated_partial l (\z. lift(Fd z$k)) z) <= B)
     ==> norm(iterated_partial l Fd z) <= &3 * B`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum(1..dimindex(:3)) (\i. abs(iterated_partial l (Fd:real^(3,1)finite_sum->real^3) z$i))` THEN
  REWRITE_TAC[NORM_LE_L1] THEN REWRITE_TAC[DIMINDEX_3] THEN
  SUBGOAL_THEN `!k. 1 <= k /\ k <= 3
                    ==> abs(iterated_partial l (Fd:real^(3,1)finite_sum->real^3) z$k) <= B`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:num list`; `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`;
                   `Fd:real^(3,1)finite_sum->real^3`; `k:num`; `z:real^(3,1)finite_sum`]
           NS_P55P53_ITERATED_PARTIAL_COMPONENT) THEN
    ASM_REWRITE_TAC[NS_P55P53_T1_OPEN; IN_ELIM_THM] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[NORM_LIFT];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_3] THEN
  MP_TAC(SPEC `1` (ASSUME `!k. 1 <= k /\ k <= 3
                    ==> abs(iterated_partial l (Fd:real^(3,1)finite_sum->real^3) z$k) <= B`)) THEN
  MP_TAC(SPEC `2` (ASSUME `!k. 1 <= k /\ k <= 3
                    ==> abs(iterated_partial l (Fd:real^(3,1)finite_sum->real^3) z$k) <= B`)) THEN
  MP_TAC(SPEC `3` (ASSUME `!k. 1 <= k /\ k <= 3
                    ==> abs(iterated_partial l (Fd:real^(3,1)finite_sum->real^3) z$k) <= B`)) THEN
  REWRITE_TAC[ARITH] THEN REAL_ARITH_TAC);;

let NS_P55P53_CL_MONO_ALT = prove
 (`!h e e' (Fd:real^(3,1)finite_sum->real^1).
     ns_p55p53_cl h e Fd /\ e' <= e ==> ns_p55p53_cl h e' Fd`,
  MESON_TAC[NS_P55P53_CL_MONO]);;

let NS_P55P53_FIELD_CL = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) Xm Xp
    (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\ Xa < Xm /\
     Fs 0 = Fp /\ Us 0 = U /\ Ps 0 = Pi /\
     (!n. 1 <= n ==> ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps n /\
                     ns_p55_fstress h Xa Xb Fp U Pi Xm Xp Fs Us Ps n)
     ==> !n. (!k. 1 <= k /\ k <= 3
                  ==> ns_p55p53_cl h (ns_p55_lam h n - (&1 + &2 * h))
                                   (\z. lift(ns_p55_A h Us n z$k)) /\
                      ns_p55p53_cl h (ns_p55_lam h n - (&1 + &2 * h))
                                   (\z. lift(ns_p55_B h Fs n z$k))) /\
             ns_p55p53_cl h (ns_p55_lam h n - (&1 + &2 * h)) (ns_p55_p h Ps n) /\
             ns_p55p53_cl h (ns_p55_lam h n - (&1 + &2 * h)) (ns_p55_Sth h Fs Us n) /\
             ns_p55p53_cl h (ns_p55_lam h n - (&1 + &2 * h)) (ns_p55_Sz h Us Ps n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o MATCH_MP NS_P55P53_ALL_PROFILE_ADM) THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NS_P55P53_LP_BASIC) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Us:num->real^2->real^1`; `n:num`] NS_P55P53_A_CL) THEN
  MP_TAC(SPECL [`h:real`; `Fs:num->real^2->real^1`; `n:num`] NS_P55P53_B_CL) THEN
  MP_TAC(SPECL [`h:real`; `Ps:num->real^2->real^1`; `n:num`] NS_P55P53_P_CL) THEN
  MP_TAC(SPECL [`h:real`; `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                `Ps:num->real^2->real^1`; `n:num`] NS_P55P53_S_CL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `ns_p55_lam h n - (&1 + &2 * h) <= ns_p55_lam h n - h /\
                ns_p55_lam h n - (&1 + &2 * h) <= ns_p55_lam h n - (&1 / &2 + h) /\
                ns_p55_lam h n - (&1 + &2 * h) <= ns_p55_lam h n - (&1 + &2 * h) /\
                ns_p55_lam h n - (&1 + &2 * h) <= ns_p55_lam h n - (&1 + h)`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[FORALL_3] THEN REPEAT CONJ_TAC THEN ASM_MESON_TAC[NS_P55P53_CL_MONO_ALT]);;

let NS_P55P53_VEC3_REGION_BOUND = prove
 (`!(Fd:real^(3,1)finite_sum->real^3) l (S:real^(3,1)finite_sum->bool)
    (G:real^(3,1)finite_sum->real).
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} Fd /\
     (!z. z IN S ==> drop(sndcart z) < &1 /\ &0 <= G z) /\
     (!k. 1 <= k /\ k <= 3
          ==> ?C. !z. z IN S ==> norm(iterated_partial l (\z. lift(Fd z$k)) z) <= C * G z)
     ==> ?C. !z. z IN S ==> norm(iterated_partial l Fd z) <= C * G z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `1`) THEN FIRST_ASSUM(MP_TAC o SPEC `2`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `3`) THEN REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_TAC `C3:real`) THEN DISCH_THEN(X_CHOOSE_TAC `C2:real`) THEN
  DISCH_THEN(X_CHOOSE_TAC `C1:real`) THEN
  EXISTS_TAC `&3 * (abs C1 + abs C2 + abs C3)` THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `drop(sndcart(z:real^(3,1)finite_sum)) < &1 /\ &0 <= G z` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC NS_P55P53_VEC3_DERIV_BOUND THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FORALL_3] THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THENL
   [EXISTS_TAC `C1 * (G:real^(3,1)finite_sum->real) z`;
    EXISTS_TAC `C2 * (G:real^(3,1)finite_sum->real) z`;
    EXISTS_TAC `C3 * (G:real^(3,1)finite_sum->real) z`] THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[REAL_ADD_RDISTRIB] THEN
  MP_TAC(SPECL [`abs C1`; `G(z:real^(3,1)finite_sum):real`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`abs C2`; `G(z:real^(3,1)finite_sum):real`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`abs C3`; `G(z:real^(3,1)finite_sum):real`] REAL_LE_MUL) THEN
  ASM_REWRITE_TAC[REAL_ABS_POS] THEN
  MP_TAC(SPECL [`C1:real`; `abs C1`; `G(z:real^(3,1)finite_sum):real`] REAL_LE_RMUL) THEN
  MP_TAC(SPECL [`C2:real`; `abs C2`; `G(z:real^(3,1)finite_sum):real`] REAL_LE_RMUL) THEN
  MP_TAC(SPECL [`C3:real`; `abs C3`; `G(z:real^(3,1)finite_sum):real`] REAL_LE_RMUL) THEN
  ASM_REWRITE_TAC[REAL_ABS_LE] THEN REAL_ARITH_TAC);;

let NS_P55P53_SCALAR_GLOBAL_BOUND = prove
 (`!h e (Fd:real^(3,1)finite_sum->real^1) l R.
     &0 < h /\ h < &1 / &8 /\ ns_p55p53_cl h e Fd /\ ALL (\i. 1 <= i /\ i <= 4) l /\
     (!z. drop(sndcart z) < &1 /\ R < ns_XX h z ==> Fd z = vec 0)
     ==> ?C. !z. drop(sndcart z) < &1 /\ ns_qq h z <= &1
                 ==> norm(iterated_partial l Fd z) <= C * ns_qq h z rpow (e - &(LENGTH l))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `e:real`; `Fd:real^(3,1)finite_sum->real^1`; `l:num list`;
                 `R + &1`] NS_P55P53_CL_DERIV_BOUND_Q) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN
  EXISTS_TAC `abs C` THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_qq h z rpow (e - &(LENGTH(l:num list)))` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN MATCH_MP_TAC NS_SIM_QQ_POS THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `ns_XX h z <= R + &1` THENL
   [TRANS_TAC REAL_LE_TRANS `C * ns_qq h z rpow (e - &(LENGTH(l:num list)))` THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_ABS_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:num list`; `{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ R < ns_XX h z}`;
                 `Fd:real^(3,1)finite_sum->real^1`; `z:real^(3,1)finite_sum`]
         NS_P55P53_ITERATED_PARTIAL_LOCAL_ZERO) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_P55P53_OPEN_XX_GT; IN_ELIM_THM; REAL_ARITH `h < &1 / &8 ==> h < &1 / &2`] THEN
    ASM_REAL_ARITH_TAC;
    SIMP_TAC[NORM_0] THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_ABS_POS; REAL_LT_IMP_LE]]);;

let NS_P55P53_FIVE_BOUNDS = prove
 (`!(P1:A->real) P2 P3 P4 P5 S G.
     (!z. z IN S ==> &0 <= G z) /\
     (?C. !z. z IN S ==> P1 z <= C * G z) /\ (?C. !z. z IN S ==> P2 z <= C * G z) /\
     (?C. !z. z IN S ==> P3 z <= C * G z) /\ (?C. !z. z IN S ==> P4 z <= C * G z) /\
     (?C. !z. z IN S ==> P5 z <= C * G z)
     ==> ?C. !z. z IN S ==> P1 z <= C * G z /\ P2 z <= C * G z /\ P3 z <= C * G z /\
                            P4 z <= C * G z /\ P5 z <= C * G z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `C1:real`) (CONJUNCTS_THEN2 (X_CHOOSE_TAC `C2:real`)
    (CONJUNCTS_THEN2 (X_CHOOSE_TAC `C3:real`) (CONJUNCTS_THEN2 (X_CHOOSE_TAC `C4:real`)
     (X_CHOOSE_TAC `C5:real`)))))) THEN
  EXISTS_TAC `abs C1 + abs C2 + abs C3 + abs C4 + abs C5` THEN
  X_GEN_TAC `z:A` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= (G:A->real) z` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!c. abs c <= abs C1 + abs C2 + abs C3 + abs C4 + abs C5
        ==> c * (G:A->real) z <= (abs C1 + abs C2 + abs C3 + abs C4 + abs C5) * G z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THENL
   [EXISTS_TAC `C1 * (G:A->real) z`; EXISTS_TAC `C2 * (G:A->real) z`;
    EXISTS_TAC `C3 * (G:A->real) z`; EXISTS_TAC `C4 * (G:A->real) z`;
    EXISTS_TAC `C5 * (G:A->real) z`] THEN
  ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN REAL_ARITH_TAC);;

(* The hypotheses of the analysis part (after the construction).             *)
let NS_P55P53_P1_SMOOTH = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) Xm Xp
    (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\ Xa < Xm /\
     Fs 0 = Fp /\ Us 0 = U /\ Ps 0 = Pi /\
     (!n. 1 <= n ==> ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps n /\
                     ns_p55_fstress h Xa Xb Fp U Pi Xm Xp Fs Us Ps n)
     ==> !n. smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_A h Us n) /\
             smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_B h Fs n) /\
             smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_p h Ps n) /\
             smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_Sth h Fs Us n) /\
             smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_Sz h Us Ps n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN GEN_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `n:num` o MATCH_MP NS_P55P53_FIELD_CL) THEN
  REWRITE_TAC[FORALL_3] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < h /\ h < &1 / &2` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL NS_P55P53_LP_BASIC) THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55P53_VEC3_SMOOTH_CL THEN ASM_MESON_TAC[];
    MATCH_MP_TAC NS_P55P53_VEC3_SMOOTH_CL THEN ASM_MESON_TAC[];
    MATCH_MP_TAC NS_P55P53_CL_SMOOTH_ALT THEN ASM_MESON_TAC[];
    MATCH_MP_TAC NS_P55P53_CL_SMOOTH_ALT THEN ASM_MESON_TAC[];
    MATCH_MP_TAC NS_P55P53_CL_SMOOTH_ALT THEN ASM_MESON_TAC[]]);;

let NS_P55P53_P3_INCREMENTS = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) Xm Xp
    (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\ Xa < Xm /\
     Xp < Xb /\ Fs 0 = Fp /\ Us 0 = U /\ Ps 0 = Pi /\
     (!n. 1 <= n ==> ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps n /\
                     ns_p55_fstress h Xa Xb Fp U Pi Xm Xp Fs Us Ps n)
     ==> !n l. 1 <= n /\ ALL (\i. 1 <= i /\ i <= 4) l
               ==> ?C. !z:real^(3,1)finite_sum.
                         drop(sndcart z) < &1 /\ ns_qq h z < &1
                         ==> norm(iterated_partial l (ns_p55_A h Us n) z) <=
                             C * ns_qq h z rpow (ns_p55_lam h n - (&1 + &2 * h + &(LENGTH l))) /\
                             norm(iterated_partial l (ns_p55_B h Fs n) z) <=
                             C * ns_qq h z rpow (ns_p55_lam h n - (&1 + &2 * h + &(LENGTH l))) /\
                             norm(iterated_partial l (ns_p55_p h Ps n) z) <=
                             C * ns_qq h z rpow (ns_p55_lam h n - (&1 + &2 * h + &(LENGTH l))) /\
                             norm(iterated_partial l (ns_p55_Sth h Fs Us n) z) <=
                             C * ns_qq h z rpow (ns_p55_lam h n - (&1 + &2 * h + &(LENGTH l))) /\
                             norm(iterated_partial l (ns_p55_Sz h Us Ps n) z) <=
                             C * ns_qq h z rpow (ns_p55_lam h n - (&1 + &2 * h + &(LENGTH l)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NS_P55P53_LP_BASIC) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < h /\ h < &1 / &8 /\ h < &1 / &2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL NS_P55P53_FIELD_CL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[FORALL_3] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NS_P55P53_P1_SMOOTH) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o SPEC `n:num`) THEN
  SUBGOAL_THEN `ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps n /\
                ns_p55_fstress h Xa Xb Fp U Pi Xm Xp Fs Us Ps n` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:real^(3,1)finite_sum. drop(sndcart z) < &1 /\ Xb < ns_XX h z
        ==> ns_p55_A h Us n z = vec 0 /\ ns_p55_B h Fs n z = vec 0 /\
            ns_p55_p h Ps n z = vec 0 /\ ns_p55_Sth h Fs Us n z = vec 0 /\
            ns_p55_Sz h Us Ps n z = vec 0`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`h:real`; `p2:real`; `Xm:real`; `Xp:real`; `Fi:num->real^2->real^1`;
                  `Ui:num->real^2->real^1`; `Pin:num->real^2->real^1`;
                  `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                  `Ps:num->real^2->real^1`; `n:num`; `z:real^(3,1)finite_sum`]
           NS_P55P53_FINAL_XP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    MP_TAC(SPECL [`h:real`; `Xa:real`; `Xb:real`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                  `Pi:real^2->real^1`; `Xm:real`; `Xp:real`;
                  `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                  `Ps:num->real^2->real^1`; `n:num`; `z:real^(3,1)finite_sum`]
           NS_P55P53_FSTRESS_SUPP) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `lam - (&1 + &2 * h + L) = (lam - (&1 + &2 * h)) - L`] THEN
  MP_TAC(ISPECL
   [`\z. norm(iterated_partial l (ns_p55_A h Us n) (z:real^(3,1)finite_sum))`;
    `\z. norm(iterated_partial l (ns_p55_B h Fs n) (z:real^(3,1)finite_sum))`;
    `\z. norm(iterated_partial l (ns_p55_p h Ps n) (z:real^(3,1)finite_sum))`;
    `\z. norm(iterated_partial l (ns_p55_Sth h Fs Us n) (z:real^(3,1)finite_sum))`;
    `\z. norm(iterated_partial l (ns_p55_Sz h Us Ps n) (z:real^(3,1)finite_sum))`;
    `{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ns_qq h z < &1}`;
    `\z:real^(3,1)finite_sum. ns_qq h z rpow
        ((ns_p55_lam h n - (&1 + &2 * h)) - &(LENGTH(l:num list)))`]
   NS_P55P53_FIVE_BOUNDS) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL [ALL_TAC; MATCH_MP_TAC MONO_EXISTS THEN MESON_TAC[]] THEN
  SUBGOAL_THEN
   `!Fd:real^(3,1)finite_sum->real^1.
      ns_p55p53_cl h (ns_p55_lam h n - (&1 + &2 * h)) Fd /\
      (!z. drop(sndcart z) < &1 /\ Xb < ns_XX h z ==> Fd z = vec 0)
      ==> ?C. !z. drop(sndcart z) < &1 /\ ns_qq h z < &1
                  ==> norm(iterated_partial l Fd z) <=
                      C * ns_qq h z rpow ((ns_p55_lam h n - (&1 + &2 * h)) - &(LENGTH l))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real`; `ns_p55_lam h n - (&1 + &2 * h)`;
                   `Fd:real^(3,1)finite_sum->real^1`; `l:num list`; `Xb:real`]
           NS_P55P53_SCALAR_GLOBAL_BOUND) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    MESON_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RPOW_POS_LE THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
    MATCH_MP_TAC NS_SIM_QQ_POS THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`ns_p55_A h Us n`; `l:num list`;
                   `{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ns_qq h z < &1}`;
                   `\z:real^(3,1)finite_sum. ns_qq h z rpow
                       ((ns_p55_lam h n - (&1 + &2 * h)) - &(LENGTH(l:num list)))`]
           NS_P55P53_VEC3_REGION_BOUND) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RPOW_POS_LE THEN
      MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC NS_SIM_QQ_POS THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FORALL_3] THEN REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[VEC_COMPONENT; LIFT_NUM]];
    MP_TAC(ISPECL [`ns_p55_B h Fs n`; `l:num list`;
                   `{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ns_qq h z < &1}`;
                   `\z:real^(3,1)finite_sum. ns_qq h z rpow
                       ((ns_p55_lam h n - (&1 + &2 * h)) - &(LENGTH(l:num list)))`]
           NS_P55P53_VEC3_REGION_BOUND) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RPOW_POS_LE THEN
      MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC NS_SIM_QQ_POS THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FORALL_3] THEN REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_SIMP_TAC[VEC_COMPONENT; LIFT_NUM]];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;


let NS_P55P53_P4_BASE = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) Xm Xp
    (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\ Xa < Xm /\
     Fs 0 = Fp /\ Us 0 = U /\ Ps 0 = Pi /\
     (!n. 1 <= n ==> ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps n /\
                     ns_p55_fstress h Xa Xb Fp U Pi Xm Xp Fs Us Ps n)
     ==> !Xmax l. ALL (\i. 1 <= i /\ i <= 4) l
                  ==> ?C K. !z:real^(3,1)finite_sum.
                              drop(sndcart z) < &1 /\ ns_qq h z < &1 /\ ns_XX h z < Xmax
                              ==> norm(iterated_partial l (ns_p55_A h Us 0) z) <=
                                  C * ns_qq h z rpow (--K) /\
                                  norm(iterated_partial l (ns_p55_B h Fs 0) z) <=
                                  C * ns_qq h z rpow (--K) /\
                                  norm(iterated_partial l (ns_p55_p h Ps 0) z) <=
                                  C * ns_qq h z rpow (--K) /\
                                  norm(iterated_partial l (ns_p55_Sth h Fs Us 0) z) <=
                                  C * ns_qq h z rpow (--K) /\
                                  norm(iterated_partial l (ns_p55_Sz h Us Ps 0) z) <=
                                  C * ns_qq h z rpow (--K)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NS_P55P53_LP_BASIC) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < h /\ h < &1 / &8 /\ h < &1 / &2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL NS_P55P53_FIELD_CL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[FORALL_3; NS_P55P53_LAM_0] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NS_P55P53_P1_SMOOTH) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o SPEC `0`) THEN
  ONCE_REWRITE_TAC[SWAP_EXISTS_THM] THEN EXISTS_TAC `&1 + &2 * h + &(LENGTH(l:num list))` THEN
  REWRITE_TAC[REAL_ARITH `--(&1 + &2 * h + L) = (&0 - (&1 + &2 * h)) - L`] THEN
  SUBGOAL_THEN
   `!Fd:real^(3,1)finite_sum->real^1.
      ns_p55p53_cl h (&0 - (&1 + &2 * h)) Fd
      ==> ?C. !z. drop(sndcart z) < &1 /\ ns_qq h z < &1 /\ ns_XX h z < Xmax
                  ==> norm(iterated_partial l Fd z) <=
                      C * ns_qq h z rpow ((&0 - (&1 + &2 * h)) - &(LENGTH l))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real`; `&0 - (&1 + &2 * h)`; `Fd:real^(3,1)finite_sum->real^1`;
                   `l:num list`; `Xmax:real`] NS_P55P53_CL_DERIV_BOUND_Q) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    MESON_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z. norm(iterated_partial l (ns_p55_A h Us 0) (z:real^(3,1)finite_sum))`;
    `\z. norm(iterated_partial l (ns_p55_B h Fs 0) (z:real^(3,1)finite_sum))`;
    `\z. norm(iterated_partial l (ns_p55_p h Ps 0) (z:real^(3,1)finite_sum))`;
    `\z. norm(iterated_partial l (ns_p55_Sth h Fs Us 0) (z:real^(3,1)finite_sum))`;
    `\z. norm(iterated_partial l (ns_p55_Sz h Us Ps 0) (z:real^(3,1)finite_sum))`;
    `{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ns_qq h z < &1 /\ ns_XX h z < Xmax}`;
    `\z:real^(3,1)finite_sum. ns_qq h z rpow ((&0 - (&1 + &2 * h)) - &(LENGTH(l:num list)))`]
   NS_P55P53_FIVE_BOUNDS) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  ANTS_TAC THENL [ALL_TAC; MATCH_MP_TAC MONO_EXISTS THEN MESON_TAC[]] THEN
  REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC RPOW_POS_LE THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
    MATCH_MP_TAC NS_SIM_QQ_POS THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`ns_p55_A h Us 0`; `l:num list`;
                   `{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ns_qq h z < &1 /\
                                              ns_XX h z < Xmax}`;
                   `\z:real^(3,1)finite_sum. ns_qq h z rpow
                       ((&0 - (&1 + &2 * h)) - &(LENGTH(l:num list)))`]
           NS_P55P53_VEC3_REGION_BOUND) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RPOW_POS_LE THEN
      MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC NS_SIM_QQ_POS THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FORALL_3] THEN REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL [`ns_p55_B h Fs 0`; `l:num list`;
                   `{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ns_qq h z < &1 /\
                                              ns_XX h z < Xmax}`;
                   `\z:real^(3,1)finite_sum. ns_qq h z rpow
                       ((&0 - (&1 + &2 * h)) - &(LENGTH(l:num list)))`]
           NS_P55P53_VEC3_REGION_BOUND) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RPOW_POS_LE THEN
      MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC NS_SIM_QQ_POS THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[FORALL_3] THEN REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[]];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let NS_P55P53_P7_LOCAL = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) Xm Xp
    (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
    (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\ Xa < Xm /\
     Fs 0 = Fp /\ Us 0 = U /\ Ps 0 = Pi /\
     (!n. 1 <= n ==> ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps n /\
                     ns_p55_fstress h Xa Xb Fp U Pi Xm Xp Fs Us Ps n)
     ==> !n K0 c c' l.
           compact K0 /\ &0 < c /\ c <= c' /\ ALL (\i. 1 <= i /\ i <= 4) l
           ==> ?M. !z:real^(3,1)finite_sum.
                     drop(sndcart z) < &1 /\ fstcart z IN K0 /\
                     c <= ns_qq h z /\ ns_qq h z <= c'
                     ==> norm(iterated_partial l (ns_p55_A h Us n) z) <= M /\
                         norm(iterated_partial l (ns_p55_B h Fs n) z) <= M /\
                         norm(iterated_partial l (ns_p55_p h Ps n) z) <= M /\
                         norm(iterated_partial l (ns_p55_Sth h Fs Us n) z) <= M /\
                         norm(iterated_partial l (ns_p55_Sz h Us Ps n) z) <= M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NS_P55P53_LP_BASIC) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < h /\ h < &1 / &8 /\ h < &1 / &2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC_ALL NS_P55P53_FIELD_CL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[FORALL_3] THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NS_P55P53_P1_SMOOTH) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o SPEC `n:num`) THEN
  SUBGOAL_THEN
   `!Fd:real^(3,1)finite_sum->real^1.
      ns_p55p53_cl h (ns_p55_lam h n - (&1 + &2 * h)) Fd
      ==> ?C. !z. drop(sndcart z) < &1 /\ fstcart z IN K0 /\
                  c <= ns_qq h z /\ ns_qq h z <= c'
                  ==> norm(iterated_partial l Fd z) <= C`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real`; `ns_p55_lam h n - (&1 + &2 * h)`;
                   `Fd:real^(3,1)finite_sum->real^1`; `l:num list`; `K0:real^3->bool`;
                   `c:real`; `c':real`] NS_P55P53_CL_DERIV_BOUND_COMPACT) THEN
    ASM_REWRITE_TAC[REAL_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z. norm(iterated_partial l (ns_p55_A h Us n) (z:real^(3,1)finite_sum))`;
    `\z. norm(iterated_partial l (ns_p55_B h Fs n) (z:real^(3,1)finite_sum))`;
    `\z. norm(iterated_partial l (ns_p55_p h Ps n) (z:real^(3,1)finite_sum))`;
    `\z. norm(iterated_partial l (ns_p55_Sth h Fs Us n) (z:real^(3,1)finite_sum))`;
    `\z. norm(iterated_partial l (ns_p55_Sz h Us Ps n) (z:real^(3,1)finite_sum))`;
    `{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ fstcart z IN K0 /\
                               c <= ns_qq h z /\ ns_qq h z <= c'}`;
    `\z:real^(3,1)finite_sum. &1`]
   NS_P55P53_FIVE_BOUNDS) THEN
  REWRITE_TAC[IN_ELIM_THM; REAL_MUL_RID] THEN
  ANTS_TAC THENL [ALL_TAC; MATCH_MP_TAC MONO_EXISTS THEN MESON_TAC[]] THEN
  REWRITE_TAC[REAL_POS] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`ns_p55_A h Us n`; `l:num list`;
                   `{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ fstcart z IN K0 /\
                                              c <= ns_qq h z /\ ns_qq h z <= c'}`;
                   `\z:real^(3,1)finite_sum. &1`]
           NS_P55P53_VEC3_REGION_BOUND) THEN
    REWRITE_TAC[IN_ELIM_THM; REAL_MUL_RID; REAL_POS] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[FORALL_3] THEN REPEAT CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`ns_p55_B h Fs n`; `l:num list`;
                   `{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ fstcart z IN K0 /\
                                              c <= ns_qq h z /\ ns_qq h z <= c'}`;
                   `\z:real^(3,1)finite_sum. &1`]
           NS_P55P53_VEC3_REGION_BOUND) THEN
    REWRITE_TAC[IN_ELIM_THM; REAL_MUL_RID; REAL_POS] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[FORALL_3] THEN REPEAT CONJ_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Fragment f8: the curl identity (P2) A_n -> u_r,n e_r + u_z,n e_z ((5.27) *)
(* with (5.2)), and the second z-derivative of the w-space profile maps.    *)
(* ========================================================================= *)

let NS_P55P53_CURL_AZI = prove
 (`!z:real^(3,1)finite_sum.
     ns_curl (\z:real^(3,1)finite_sum. vector[--(fstcart z$2); fstcart z$1; &0]:real^3) z =
     vector[&0; &0; &2]`,
  GEN_TAC THEN REWRITE_TAC[ns_curl] THEN
  SIMP_TAC[PARTIAL_DERIVATIVE_LINEAR; NS_P55P53_AZI_LINEAR] THEN
  SIMP_TAC[NS_SIM_BASIS_SPACE; ARITH; VECTOR_3; BASIS_COMPONENT; DIMINDEX_3] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let NS_P55P53_AZI_SMOOTH = prove
 (`!s. open s
       ==> smooth_map_on s (\z:real^(3,1)finite_sum. vector[--(fstcart z$2); fstcart z$1; &0]:real^3)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\z:real^(3,1)finite_sum. vector[--(fstcart z$2); fstcart z$1; &0]:real^3) =
                (\z:real^(3,1)finite_sum. vector[--(fstcart z$2); fstcart z$1; &0]:real^3) o
                (\x:real^(3,1)finite_sum. x)` SUBST1_TAC THENL
   [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_LINEAR_O THEN
  ASM_REWRITE_TAC[NS_P55P53_AZI_LINEAR; SMOOTH_MAP_ON_ID]);;

let NS_P55P53_P2_CURL = prove
 (`!h (Us:num->real^2->real^1) n d.
     &0 < h /\ h < &1 / &2 /\ &0 < d /\
     smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} (Us n)
     ==> !z. drop(sndcart z) < &1 ==> ns_curl (ns_p55_A h Us n) z = ns_p55_umer h Us n z`,
  (REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC) THEN
  (SUBGOAL_THEN `open {w:real^2 | --d < w$1 /\ abs(w$2) < &1} /\
                (!w s. w IN {w:real^2 | --d < w$1 /\ abs(w$2) < &1} /\ s IN real_interval[&0,&1]
                       ==> vector[s * w$1; w$2]:real^2 IN {w:real^2 | --d < w$1 /\ abs(w$2) < &1}) /\
                ns_sim_map h z IN {w:real^2 | --d < w$1 /\ abs(w$2) < &1}`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_P55P53_OPEN_STRIP2; NS_P55P53_STRIP_STAR] THEN
    MP_TAC(SPECL [`h:real`; `d:real`; `z:real^(3,1)finite_sum`] NS_P55P53_SIM_IN_STRIP) THEN
    ASM_SIMP_TAC[];
    ALL_TAC]) THEN
  (ABBREV_TAC `S = {w:real^2 | --d < w$1 /\ abs(w$2) < &1}`) THEN
  (ABBREV_TAC `av = \w:real^2. lift(ns_avg ((Us:num->real^2->real^1) n) (w$1) (w$2))`) THEN
  (SUBGOAL_THEN `smooth_map_on S (av:real^2->real^1)` ASSUME_TAC THENL
   [EXPAND_TAC "av" THEN MATCH_MP_TAC NS_AVG_SMOOTH THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  (ABBREV_TAC `b = --(&1 / &2 + h) + ns_p55_lam h n`) THEN
  (SUBGOAL_THEN `ns_p55_A h Us n =
     (\z. drop((&1 / &2) % lift(ns_qq h z rpow b * drop((av:real^2->real^1)(ns_sim_map h z)))) %
          vector[--(fstcart z$2); fstcart z$1; &0])`
  SUBST1_TAC THENL
   [EXPAND_TAC "av" THEN EXPAND_TAC "b" THEN
    REWRITE_TAC[FUN_EQ_THM; ns_p55_A; DROP_CMUL; LIFT_DROP; NS_P55P53_SIMV];
    ALL_TAC]) THEN
  (ABBREV_TAC `W = {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ns_sim_map h z IN S}`) THEN
  (SUBGOAL_THEN `open (W:real^(3,1)finite_sum->bool) /\ z IN W /\
                smooth_map_on W (\z. lift(ns_qq h z rpow b * drop((av:real^2->real^1)(ns_sim_map h z))))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN ASM_SIMP_TAC[NS_SIM_OPEN_DOMAIN; IN_ELIM_THM; NS_SIM_PROFILE_SMOOTH];
    ALL_TAC]) THEN
  (MP_TAC(BETA_RULE(ISPECL [`W:real^(3,1)finite_sum->bool`;
                 `\z:real^(3,1)finite_sum. (&1 / &2) % lift(ns_qq h z rpow b * drop((av:real^2->real^1)(ns_sim_map h z)))`;
                 `\z:real^(3,1)finite_sum. vector[--(fstcart z$2); fstcart z$1; &0]:real^3`;
                 `z:real^(3,1)finite_sum`] NS_CURL_MUL))) THEN
  (ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_P55P53_AZI_SMOOTH] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC]) THEN
  (REWRITE_TAC[NS_P55P53_CURL_AZI]) THEN
  (MP_TAC(ISPECL [`h:real`; `b:real`; `S:real^2->bool`; `av:real^2->real^1`; `z:real^(3,1)finite_sum`; `1`] NS_SIM_PROFILE_DX) THEN
  MP_TAC(ISPECL [`h:real`; `b:real`; `S:real^2->bool`; `av:real^2->real^1`; `z:real^(3,1)finite_sum`; `2`] NS_SIM_PROFILE_DX) THEN
  MP_TAC(ISPECL [`h:real`; `b:real`; `S:real^2->bool`; `av:real^2->real^1`; `z:real^(3,1)finite_sum`] NS_SIM_PROFILE_DZ) THEN
  ASM_REWRITE_TAC[ARITH] THEN REPEAT DISCH_TAC) THEN
  (SUBGOAL_THEN `(\z:real^(3,1)finite_sum. lift(ns_qq h z rpow b * drop((av:real^2->real^1)(ns_sim_map h z)))) differentiable at z` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `W:real^(3,1)finite_sum->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (REWRITE_TAC[ns_grad; cross; CART_EQ; DIMINDEX_3; FORALL_3] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_3; ARITH; VECTOR_3; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT]) THEN
  (ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CMUL; DROP_CMUL; LIFT_DROP]) THEN
  (SUBGOAL_THEN `&0 < ns_qq h z /\ abs(ns_eta h z) < &1 /\ &0 <= ns_XX h z` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_SIM_QQ_POS; NS_SIM_ETA_X_BOUNDS]; ALL_TAC]) THEN
  (SUBGOAL_THEN `ns_XX h z * drop(partial_derivative 1 (av:real^2->real^1) (ns_sim_map h z)) =
                drop((Us:num->real^2->real^1) n (ns_sim_map h z)) - drop(av (ns_sim_map h z)) /\
                drop(partial_derivative 2 (av:real^2->real^1) (ns_sim_map h z)) =
                ns_avg_eta (Us n) (ns_XX h z) (ns_eta h z) /\
                drop(av(ns_sim_map h z)) = ns_avg (Us n) (ns_XX h z) (ns_eta h z)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`S:real^2->bool`; `(Us:num->real^2->real^1) n`; `ns_sim_map h z`]
           NS_AVG_PARTIALS) THEN
    ASM_REWRITE_TAC[NS_P55P53_SIMV] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`S:real^2->bool`; `(Us:num->real^2->real^1) n`; `ns_XX h z`; `ns_eta h z`]
           NSPA_RAY_IDENTITY) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:real` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`ns_sim_map h z`; `s:real`] o check (fun th ->
        can (find_term ((=) `real_interval`)) (concl th) && is_forall(concl th))) THEN
      ASM_REWRITE_TAC[NS_P55P53_SIMV];
      ALL_TAC] THEN
    EXPAND_TAC "av" THEN REWRITE_TAC[LIFT_DROP; NS_P55P53_SIMV; ns_avg] THEN
    ASM_REWRITE_TAC[GSYM ns_avg] THEN
    REWRITE_TAC[ns_pv; ns_sim_map] THEN REAL_ARITH_TAC;
    ALL_TAC]) THEN
  (SUBGOAL_THEN `ns_qq h z rpow (b - (&1 / &2 - h)) = ns_qq h z rpow (ns_p55_lam h n - &1) /\
                ns_qq h z rpow b = ns_qq h z rpow (b - &1) * ns_qq h z /\
                fstcart(z:real^(3,1)finite_sum)$1 pow 2 + fstcart z$2 pow 2 = &2 * ns_qq h z * ns_XX h z /\
                ~(&1 - &2 * h * ns_eta h z pow 2 = &0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [AP_TERM_TAC THEN EXPAND_TAC "b" THEN REAL_ARITH_TAC;
      ASM_MESON_TAC[NS_SIM_RPOW_SUC];
      REWRITE_TAC[ns_XX; ns_rr2] THEN UNDISCH_TAC `&0 < ns_qq h z` THEN CONV_TAC REAL_FIELD;
      MP_TAC(SPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_SIM_ETA_SQ_LT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
      SUBGOAL_THEN `h * ns_eta h z pow 2 <= h * &1` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]];
    ALL_TAC]) THEN
  (REWRITE_TAC[ns_p55_umer; ns_Zb; ns_p55_V0X; ns_pv; ns_dd; ns_Lh; VECTOR_3; NS_P55P53_SIMV] THEN
  ASM_REWRITE_TAC[]) THEN
  (MAP_EVERY UNDISCH_TAC
   [`ns_XX h z * drop(partial_derivative 1 (av:real^2->real^1) (ns_sim_map h z)) =
     drop((Us:num->real^2->real^1) n (ns_sim_map h z)) - drop(av (ns_sim_map h z))`;
    `drop((av:real^2->real^1)(ns_sim_map h z)) = ns_avg ((Us:num->real^2->real^1) n) (ns_XX h z) (ns_eta h z)`;
    `fstcart(z:real^(3,1)finite_sum)$1 pow 2 + fstcart z$2 pow 2 = &2 * ns_qq h z * ns_XX h z`;
    `~(&1 - &2 * h * ns_eta h z pow 2 = &0)`;
    `--(&1 / &2 + h) + ns_p55_lam h n = b`] THEN
  REWRITE_TAC[ns_sim_map] THEN CONV_TAC REAL_FIELD));;

let NS_P55P53_CYL_LINE3 = prove
 (`!(z:real^(3,1)finite_sum) s.
     ns_cyl_map (z + s % basis 3) = ns_cyl_map z + s % basis 2`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; NS_CYL_MAP_COMPONENTS] THEN
  SIMP_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN
  SIMP_TAC[NS_SIM_LINE_SPACE; ARITH; NS_CYL_MAP_COMPONENTS] THEN
  SIMP_TAC[SNDCART_ADD; SNDCART_CMUL; NS_SIM_BASIS_SPACE; ARITH; VECTOR_MUL_RZERO;
           VECTOR_ADD_RID] THEN
  REAL_ARITH_TAC);;

let NS_P55P53_WPROF_PD22 = prove
 (`!h b V (f:real^2->real^1) (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ open V /\ smooth_map_on V f /\
     (!w:real^2. w IN V ==> abs(w$2) < &1) /\
     drop(sndcart z) < &1 /\ ns_sim_map h z IN V
     ==> ns_pd 2 (partial_derivative 2
                    (\w. lift(ns_w_q h w rpow b * drop(ns_w_prof h f w)))) (ns_cyl_map z) =
         ns_qq h z rpow ((b - (&1 / &2 - h)) - (&1 / &2 - h)) * ns_p55_Z2 h b f (ns_sim_map h z)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `Zf = \v:real^2. lift(ns_Zb h b (f:real^2->real^1) v)` THEN
  SUBGOAL_THEN `smooth_map_on V (Zf:real^2->real^1)` ASSUME_TAC THENL
   [EXPAND_TAC "Zf" THEN MATCH_MP_TAC NS_SIM_ZB_SMOOTH THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN MATCH_MP_TAC NS_SIM_LW_POS THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `WD = {w:real^3 | w$3 < &1 /\ vector[ns_w_X h w; ns_w_eta h w] IN (V:real^2->bool)}` THEN
  SUBGOAL_THEN `open (WD:real^3->bool) /\ ns_cyl_map z IN WD` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "WD" THEN ASM_SIMP_TAC[NS_P42_WDOM_OPEN; NS_P42_CYL_IN_WDOM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on WD (\w. lift(ns_w_q h w rpow b * drop(ns_w_prof h (f:real^2->real^1) w))) /\
    smooth_map_on WD (\w. lift(ns_w_q h w rpow (b - (&1 / &2 - h)) *
                                 drop(ns_w_prof h (Zf:real^2->real^1) w)))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "WD" THEN CONJ_TAC THEN MATCH_MP_TAC NS_P42_WPROF_SMOOTH THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pd] THEN
  SUBGOAL_THEN
   `partial_derivative 2 (partial_derivative 2
       (\w. lift(ns_w_q h w rpow b * drop(ns_w_prof h (f:real^2->real^1) w)))) (ns_cyl_map z) =
    partial_derivative 2
       (\w. lift(ns_w_q h w rpow (b - (&1 / &2 - h)) * drop(ns_w_prof h (Zf:real^2->real^1) w)))
       (ns_cyl_map z)`
  SUBST1_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL [`h:real`; `b - (&1 / &2 - h)`; `V:real^2->bool`; `Zf:real^2->real^1`;
                   `z:real^(3,1)finite_sum`] NS_P42_WPROF_AT_CYL) THEN
    ASM_REWRITE_TAC[ns_pd] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "Zf" THEN REWRITE_TAC[ns_p55_Z2]] THEN
  ONCE_REWRITE_TAC[GSYM LIFT_DROP] THEN REWRITE_TAC[LIFT_DROP] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM LIFT_DROP] THEN
  MATCH_MP_TAC NS_SIM_PD_LINE THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `WD:real^3->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
  EXISTS_TAC `\s. drop((\w. lift(ns_w_q h w rpow (b - (&1 / &2 - h)) *
                               drop(ns_w_prof h (Zf:real^2->real^1) w))) (ns_cyl_map z + s % basis 2))` THEN
  MP_TAC(ISPECL [`h:real`; `V:real^2->bool`] NS_SIM_OPEN_DOMAIN) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[OPEN_CONTAINS_BALL] THEN
  DISCH_THEN(MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `dl:real` STRIP_ASSUME_TAC) THEN EXISTS_TAC `dl:real` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN CONJ_TAC THENL
   [X_GEN_TAC `s:real` THEN REWRITE_TAC[REAL_SUB_RZERO] THEN DISCH_TAC THEN
    SUBGOAL_THEN `drop(sndcart(z + s % basis 3:real^(3,1)finite_sum)) < &1 /\
                  ns_sim_map h (z + s % basis 3) IN V`
    STRIP_ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `z + s % basis 3:real^(3,1)finite_sum` o
        REWRITE_RULE[SUBSET]) THEN
      REWRITE_TAC[IN_BALL; IN_ELIM_THM; NORM_ARITH `dist(z,z + x:real^N) = norm x`] THEN
      SIMP_TAC[NORM_MUL; NORM_BASIS; DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_1; ARITH] THEN
      ASM_REWRITE_TAC[REAL_MUL_RID];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM NS_P55P53_CYL_LINE3] THEN
    MP_TAC(ISPECL [`h:real`; `b:real`; `V:real^2->bool`; `f:real^2->real^1`;
                   `z + s % basis 3:real^(3,1)finite_sum`] NS_P42_WPROF_PD23) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:real`; `b - (&1 / &2 - h)`; `V:real^2->bool`; `Zf:real^2->real^1`;
                   `z + s % basis 3:real^(3,1)finite_sum`] NS_P42_WPROF_AT_CYL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[LIFT_DROP] THEN
    EXPAND_TAC "Zf" THEN REWRITE_TAC[LIFT_DROP];
    MP_TAC(BETA_RULE(ISPECL
      [`\w. lift(ns_w_q h w rpow (b - (&1 / &2 - h)) * drop(ns_w_prof h (Zf:real^2->real^1) w))`;
       `ns_cyl_map z`; `basis 2:real^3`] NS_SIM_LINE_HAS_DERIVATIVE)) THEN
    REWRITE_TAC[GSYM partial_derivative] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `WD:real^3->bool` THEN
    ASM_REWRITE_TAC[]]);;

let NS_P55P53_PD_VSUM_CMUL = prove
 (`!i (g:num->real^3->real^1) c N W w.
     open W /\ (!n. n <= N ==> smooth_map_on W (g n)) /\ w IN W
     ==> partial_derivative i (\w. vsum(0..N) (\n. c % g n w)) w =
         vsum(0..N) (\n. c % partial_derivative i (g n) w)`,
  REPEAT STRIP_TAC THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PARTIAL_DERIVATIVE_VSUM o lhand o snd) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC DIFFERENTIABLE_CMUL THEN REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `W:real^3->bool` THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
  BETA_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_CMUL THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `W:real^3->bool` THEN
  ASM_SIMP_TAC[]);;

let ns_p55p53_wsum = new_definition
 `ns_p55p53_wsum h c (e:num->real) (f:num->real^2->real^1) N (w:real^3) =
    vsum(0..N) (\n. c % lift(ns_w_q h w rpow (e n) * drop(ns_w_prof h (f n) w)))`;;

let NS_P55P53_WSUM_FACTS = prove
 (`!h c (e:num->real) (f:num->real^2->real^1) N V (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ open V /\ (!n. n <= N ==> smooth_map_on V (f n)) /\
     (!w:real^2. w IN V ==> abs(w$2) < &1) /\
     drop(sndcart z) < &1 /\ ns_sim_map h z IN V
     ==> smooth_map_on {w:real^3 | w$3 < &1 /\ vector[ns_w_X h w; ns_w_eta h w] IN V}
                       (ns_p55p53_wsum h c e f N) /\
         drop(ns_p55p53_wsum h c e f N (ns_cyl_map z)) =
         sum(0..N) (\n. c * (ns_qq h z rpow (e n) * drop(f n (ns_sim_map h z)))) /\
         ns_pd 1 (ns_p55p53_wsum h c e f N) (ns_cyl_map z) =
         sum(0..N) (\n. c * (ns_qq h z rpow (e n - &1) *
                             drop(partial_derivative 1 (f n) (ns_sim_map h z)) / &2)) /\
         ns_pd 2 (ns_p55p53_wsum h c e f N) (ns_cyl_map z) =
         sum(0..N) (\n. c * (ns_qq h z rpow (e n - (&1 / &2 - h)) *
                             ns_Zb h (e n) (f n) (ns_sim_map h z))) /\
         ns_pd 3 (ns_p55p53_wsum h c e f N) (ns_cyl_map z) =
         sum(0..N) (\n. c * (ns_qq h z rpow (e n - &1) * ns_Tb h (e n) (f n) (ns_sim_map h z))) /\
         ns_pd 1 (partial_derivative 1 (ns_p55p53_wsum h c e f N)) (ns_cyl_map z) =
         sum(0..N) (\n. c * (ns_qq h z rpow (e n - &2) *
                             drop(partial_derivative 1 (partial_derivative 1 (f n))
                                    (ns_sim_map h z)) / &4)) /\
         ns_pd 2 (partial_derivative 2 (ns_p55p53_wsum h c e f N)) (ns_cyl_map z) =
         sum(0..N) (\n. c * (ns_qq h z rpow ((e n - (&1 / &2 - h)) - (&1 / &2 - h)) *
                             ns_p55_Z2 h (e n) (f n) (ns_sim_map h z)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `WD = {w:real^3 | w$3 < &1 /\ vector[ns_w_X h w; ns_w_eta h w] IN (V:real^2->bool)}` THEN
  SUBGOAL_THEN `open (WD:real^3->bool) /\ ns_cyl_map z IN WD` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "WD" THEN ASM_SIMP_TAC[NS_P42_WDOM_OPEN; NS_P42_CYL_IN_WDOM]; ALL_TAC] THEN
  ABBREV_TAC `g = \n w. lift(ns_w_q h w rpow (e n) * drop(ns_w_prof h ((f:num->real^2->real^1) n) w))` THEN
  SUBGOAL_THEN `ns_p55p53_wsum h c e (f:num->real^2->real^1) N = (\w. vsum(0..N) (\n. c % (g:num->real^3->real^1) n w))`
  SUBST1_TAC THENL
   [EXPAND_TAC "g" THEN REWRITE_TAC[FUN_EQ_THM; ns_p55p53_wsum]; ALL_TAC] THEN
  SUBGOAL_THEN `!n. n <= N ==> smooth_map_on WD ((g:num->real^3->real^1) n)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "g" THEN EXPAND_TAC "WD" THEN BETA_TAC THEN
    MATCH_MP_TAC NS_P42_WPROF_SMOOTH THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. n <= N ==> smooth_map_on WD (partial_derivative 1 ((g:num->real^3->real^1) n)) /\
                               smooth_map_on WD (partial_derivative 2 ((g:num->real^3->real^1) n))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. (!w. w IN WD ==> partial_derivative i (\w. vsum(0..N) (\n. c % (g:num->real^3->real^1) n w)) w =
                         vsum(0..N) (\n. c % partial_derivative i (g n) w))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55P53_PD_VSUM_CMUL THEN
    EXISTS_TAC `WD:real^3->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. n <= N
        ==> drop((g:num->real^3->real^1) n (ns_cyl_map z)) =
              ns_qq h z rpow (e n) * drop((f:num->real^2->real^1) n (ns_sim_map h z)) /\
            ns_pd 1 (g n) (ns_cyl_map z) =
              ns_qq h z rpow (e n - &1) * drop(partial_derivative 1 (f n) (ns_sim_map h z)) / &2 /\
            ns_pd 2 (g n) (ns_cyl_map z) =
              ns_qq h z rpow (e n - (&1 / &2 - h)) * ns_Zb h (e n) (f n) (ns_sim_map h z) /\
            ns_pd 3 (g n) (ns_cyl_map z) =
              ns_qq h z rpow (e n - &1) * ns_Tb h (e n) (f n) (ns_sim_map h z) /\
            ns_pd 1 (partial_derivative 1 (g n)) (ns_cyl_map z) =
              ns_qq h z rpow (e n - &2) *
              drop(partial_derivative 1 (partial_derivative 1 (f n)) (ns_sim_map h z)) / &4 /\
            ns_pd 2 (partial_derivative 2 (g n)) (ns_cyl_map z) =
              ns_qq h z rpow ((e n - (&1 / &2 - h)) - (&1 / &2 - h)) *
              ns_p55_Z2 h (e n) (f n) (ns_sim_map h z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN EXPAND_TAC "g" THEN BETA_TAC THEN
    MP_TAC(ISPECL [`h:real`; `(e:num->real) n`; `V:real^2->bool`; `(f:num->real^2->real^1) n`;
                   `z:real^(3,1)finite_sum`] NS_P42_WPROF_AT_CYL) THEN
    MP_TAC(ISPECL [`h:real`; `(e:num->real) n`; `V:real^2->bool`; `(f:num->real^2->real^1) n`;
                   `z:real^(3,1)finite_sum`] NS_P55P53_WPROF_PD22) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. (!w. w IN WD ==> partial_derivative i (partial_derivative i
                (\w. vsum(0..N) (\n. c % (g:num->real^3->real^1) n w))) w =
              vsum(0..N) (\n. c % partial_derivative i (partial_derivative i (g n)) w))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `partial_derivative i (\w. vsum(0..N) (\n. c % partial_derivative i ((g:num->real^3->real^1) n) w)) w` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `WD:real^3->bool` THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`i:num`; `\n. partial_derivative i ((g:num->real^3->real^1) n)`;
                     `c:real`; `N:num`; `WD:real^3->bool`; `w:real^3`] NS_P55P53_PD_VSUM_CMUL) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pd] THEN ASM_SIMP_TAC[DROP_VSUM; FINITE_NUMSEG; DROP_CMUL; o_DEF] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN BETA_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:num` o check (fun th ->
    can (find_term ((=) `ns_p55_Z2`)) (concl th) && is_forall(concl th))) THEN
  ASM_REWRITE_TAC[ns_pd] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Finite residual, part A: the weighted sums S, the tail double sums H and *)
(* the Cauchy product split, as pure real algebra.                          *)
(* ------------------------------------------------------------------------- *)

let ns_p55p53_Ss = new_definition
 `ns_p55p53_Ss Q N (a:num->real) = sum(0..N) (\n. Q pow n * a n)`;;

let ns_p55p53_Hs = new_definition
 `ns_p55p53_Hs Q N (a:num->real) (b:num->real) =
    sum(0..N) (\i. sum(0..N) (\j. if N < i + j then Q pow (i + j) * a i * b j else &0))`;;

let NS_P55P53_TRI = prove
 (`!(c:num->num->real) N.
     sum(0..N) (\n. sum(0..n) (\i. c i (n - i))) =
     sum(0..N) (\i. sum(0..N - i) (\j. c i j))`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[SUM_SUM_PRODUCT; FINITE_NUMSEG] THEN
  MATCH_MP_TAC SUM_EQ_GENERAL_INVERSES THEN
  EXISTS_TAC `(\(x,y). y,x - y):num#num->num#num` THEN
  EXISTS_TAC `(\(x,y). x + y,x):num#num->num#num` THEN
  REWRITE_TAC[FORALL_IN_GSPEC] THEN REWRITE_TAC[IN_ELIM_PAIR_THM] THEN
  REWRITE_TAC[PAIR_EQ; IN_NUMSEG; LE_0] THEN
  REPEAT STRIP_TAC THEN TRY(AP_TERM_TAC) THEN ASM_ARITH_TAC);;
let NS_P55P53_CAUCHY = prove
 (`!Q N (a:num->real) (b:num->real).
     ns_p55p53_Ss Q N a * ns_p55p53_Ss Q N b =
     ns_p55p53_Ss Q N (\n. sum(0..n) (\i. a i * b(n - i))) + ns_p55p53_Hs Q N a b`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_p55p53_Ss; ns_p55p53_Hs; REAL_MUL_SUM_NUMSEG] THEN
  SUBGOAL_THEN
   `sum(0..N) (\n. Q pow n * sum(0..n) (\i. (a:num->real) i * b(n - i))) =
    sum(0..N) (\i. sum(0..N) (\j. if i + j <= N then Q pow (i + j) * a i * b j else &0))`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM SUM_LMUL] THEN
    TRANS_TAC EQ_TRANS
     `sum(0..N) (\n. sum(0..n) (\i. Q pow (i + (n - i)) * (a:num->real) i * b (n - i)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN BETA_TAC THEN
      MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN BETA_TAC THEN
      ASM_SIMP_TAC[ARITH_RULE `(i:num) <= n ==> i + n - i = n`] THEN REAL_ARITH_TAC;
      MP_TAC(ISPECL [`\i j. Q pow (i + j) * (a:num->real) i * b j`; `N:num`] NS_P55P53_TRI) THEN
      REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN BETA_TAC THEN
      REWRITE_TAC[GSYM SUM_RESTRICT_SET] THEN
      AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_NUMSEG] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM SUM_ADD_NUMSEG] THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN BETA_TAC THEN
  REWRITE_TAC[GSYM SUM_ADD_NUMSEG] THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN BETA_TAC THEN
  REWRITE_TAC[REAL_POW_ADD] THEN
  ASM_CASES_TAC `i + j <= (N:num)` THENL
   [SUBGOAL_THEN `~(N < i + (j:num))` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    SUBGOAL_THEN `N < i + (j:num)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

let NS_P55P53_SHIFT = prove
 (`!Q N (c:num->real).
     Q * ns_p55p53_Ss Q N c =
     ns_p55p53_Ss Q N (\n. if n = 0 then &0 else c(n - 1)) + Q pow (N + 1) * c N`,
  GEN_TAC THEN INDUCT_TAC THEN GEN_TAC THEN
  REWRITE_TAC[ns_p55p53_Ss; SUM_CLAUSES_NUMSEG; LE_0] THENL
   [REWRITE_TAC[real_pow; ADD_CLAUSES] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `c:num->real`) THEN REWRITE_TAC[ns_p55p53_Ss] THEN
  DISCH_TAC THEN REWRITE_TAC[NOT_SUC; SUC_SUB1; REAL_ADD_LDISTRIB] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ADD1; REAL_POW_ADD] THEN REAL_ARITH_TAC);;
let NS_P55P53_SS_LIN = prove
 (`(!Q N (a:num->real) b.
      ns_p55p53_Ss Q N (\n. a n + b n) = ns_p55p53_Ss Q N a + ns_p55p53_Ss Q N b) /\
   (!Q N (a:num->real) b.
      ns_p55p53_Ss Q N (\n. a n - b n) = ns_p55p53_Ss Q N a - ns_p55p53_Ss Q N b) /\
   (!Q N (a:num->real) c.
      ns_p55p53_Ss Q N (\n. c * a n) = c * ns_p55p53_Ss Q N a) /\
   (!Q N (a:num->real).
      ns_p55p53_Ss Q N (\n. --(a n)) = --(ns_p55p53_Ss Q N a))`,
  REWRITE_TAC[ns_p55p53_Ss; GSYM SUM_ADD_NUMSEG; GSYM SUM_SUB_NUMSEG; GSYM SUM_LMUL;
              GSYM SUM_NEG] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
  REPEAT STRIP_TAC THEN BETA_TAC THEN REAL_ARITH_TAC);;

let NS_P55P53_SS_EQ = prove
 (`!Q N (a:num->real) b.
     (!n. n <= N ==> a n = b n) ==> ns_p55p53_Ss Q N a = ns_p55p53_Ss Q N b`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55p53_Ss] THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
  ASM_SIMP_TAC[]);;

let NS_P55P53_ALG_T = prove
 (`!Q X N (tb:num->real) f0 f1 f2 v u zf z2.
     ns_p55p53_Ss Q N tb +
     ns_p55p53_Ss Q N v * (ns_p55p53_Ss Q N f0 + X * ns_p55p53_Ss Q N f1) +
     ns_p55p53_Ss Q N u * ns_p55p53_Ss Q N zf -
     &4 * ns_p55p53_Ss Q N f1 - &2 * X * ns_p55p53_Ss Q N f2 - Q * ns_p55p53_Ss Q N z2 =
     ns_p55p53_Ss Q N
       (\n. tb n + sum(0..n) (\i. v i * (X * f1(n - i) + f0(n - i)) + u i * zf(n - i)) -
            &2 * (X * f2 n + &2 * f1 n) - (if n = 0 then &0 else z2(n - 1))) +
     ns_p55p53_Hs Q N v (\j. X * f1 j + f0 j) + ns_p55p53_Hs Q N u zf -
     Q pow (N + 1) * z2 N`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `ns_p55p53_Ss Q N f0 + X * ns_p55p53_Ss Q N f1 =
                ns_p55p53_Ss Q N (\j. X * f1 j + f0 j)` SUBST1_TAC THENL
   [REWRITE_TAC[NS_P55P53_SS_LIN; ETA_AX] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[NS_P55P53_CAUCHY; NS_P55P53_SHIFT] THEN
  REWRITE_TAC[SUM_ADD_NUMSEG; NS_P55P53_SS_LIN; ETA_AX] THEN
  REAL_ARITH_TAC);;

let NS_P55P53_ALG_Z = prove
 (`!Q X N (tb:num->real) u1 u2 v u zu zp z2.
     ns_p55p53_Ss Q N tb + ns_p55p53_Ss Q N v * (X * ns_p55p53_Ss Q N u1) +
     ns_p55p53_Ss Q N u * ns_p55p53_Ss Q N zu + ns_p55p53_Ss Q N zp -
     &2 * ns_p55p53_Ss Q N u1 - &2 * X * ns_p55p53_Ss Q N u2 - Q * ns_p55p53_Ss Q N z2 =
     ns_p55p53_Ss Q N
       (\n. tb n + sum(0..n) (\i. v i * X * u1(n - i) + u i * zu(n - i)) + zp n -
            &2 * (X * u2 n + u1 n) - (if n = 0 then &0 else z2(n - 1))) +
     ns_p55p53_Hs Q N v (\j. X * u1 j) + ns_p55p53_Hs Q N u zu -
     Q pow (N + 1) * z2 N`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `X * ns_p55p53_Ss Q N u1 = ns_p55p53_Ss Q N (\j. X * u1 j)` SUBST1_TAC THENL
   [REWRITE_TAC[NS_P55P53_SS_LIN; ETA_AX]; ALL_TAC] THEN
  REWRITE_TAC[NS_P55P53_CAUCHY; NS_P55P53_SHIFT] THEN
  REWRITE_TAC[SUM_ADD_NUMSEG; NS_P55P53_SS_LIN; ETA_AX] THEN
  REAL_ARITH_TAC);;
let NS_P55P53_ALG_R = prove
 (`!Q X N (f:num->real) p1 om tbv v v1 v2 vx vxx u zv z2v.
     (!n. n <= N
          ==> p1 n = sum(0..n) (\i. f i * f(n - i)) -
                     (if n = 0 then &0 else om(n - 1) / &2)) /\
     (!n. n <= N
          ==> om n = tbv n +
                     sum(0..n) (\i. v i * (vx(n - i) - v(n - i) / &2) + u i * zv(n - i)) -
                     &2 * vxx n - (if n = 0 then &0 else z2v(n - 1))) /\
     (!n. n <= N ==> vx n = v n + X * v1 n /\ vxx n = &2 * v1 n + X * v2 n)
     ==> --(ns_p55p53_Ss Q N f * ns_p55p53_Ss Q N f) + ns_p55p53_Ss Q N p1 +
         &1 / &2 * Q *
         (ns_p55p53_Ss Q N tbv +
          ns_p55p53_Ss Q N v * (ns_p55p53_Ss Q N v / &2 + X * ns_p55p53_Ss Q N v1) +
          ns_p55p53_Ss Q N u * ns_p55p53_Ss Q N zv -
          &4 * ns_p55p53_Ss Q N v1 - &2 * X * ns_p55p53_Ss Q N v2 -
          Q * ns_p55p53_Ss Q N z2v) =
         --(ns_p55p53_Hs Q N f f) + &1 / &2 * Q pow (N + 1) * om N +
         &1 / &2 * Q * ns_p55p53_Hs Q N v (\j. vx j - v j / &2) +
         &1 / &2 * Q * ns_p55p53_Hs Q N u zv - &1 / &2 * Q pow (N + 2) * z2v N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_p55p53_Ss Q N p1 =
    ns_p55p53_Ss Q N (\n. sum(0..n) (\i. f i * f(n - i))) -
    &1 / &2 * ns_p55p53_Ss Q N (\n. if n = 0 then &0 else om(n - 1))`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ns_p55p53_Ss Q N (\n. sum(0..n) (\i. f i * f(n - i)) -
                            &1 / &2 * (if n = 0 then &0 else om(n - 1)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55P53_SS_EQ THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      COND_CASES_TAC THEN REAL_ARITH_TAC;
      REWRITE_TAC[NS_P55P53_SS_LIN]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_p55p53_Ss Q N om =
    ns_p55p53_Ss Q N tbv +
    ns_p55p53_Ss Q N (\n. sum(0..n) (\i. v i * (vx(n - i) - v(n - i) / &2))) +
    ns_p55p53_Ss Q N (\n. sum(0..n) (\i. u i * zv(n - i))) -
    &2 * ns_p55p53_Ss Q N vxx -
    ns_p55p53_Ss Q N (\n. if n = 0 then &0 else z2v(n - 1))`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ns_p55p53_Ss Q N
        (\n. tbv n + sum(0..n) (\i. v i * (vx(n - i) - v(n - i) / &2) + u i * zv(n - i)) -
             &2 * vxx n - (if n = 0 then &0 else z2v(n - 1)))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55P53_SS_EQ THEN ASM_SIMP_TAC[];
      REWRITE_TAC[SUM_ADD_NUMSEG; NS_P55P53_SS_LIN; ETA_AX] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_p55p53_Ss Q N vxx = &2 * ns_p55p53_Ss Q N v1 + X * ns_p55p53_Ss Q N v2`
  ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `ns_p55p53_Ss Q N (\n. &2 * v1 n + X * v2 n)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55P53_SS_EQ THEN ASM_SIMP_TAC[];
      REWRITE_TAC[NS_P55P53_SS_LIN; ETA_AX] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_p55p53_Ss Q N v / &2 + X * ns_p55p53_Ss Q N v1 =
    ns_p55p53_Ss Q N (\j. vx j - v j / &2)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS `ns_p55p53_Ss Q N (\j. &1 / &2 * v j + X * v1 j)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[NS_P55P53_SS_LIN; ETA_AX] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC NS_P55P53_SS_EQ THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[NS_P55P53_CAUCHY] THEN
  MP_TAC(ISPECL [`Q:real`; `N:num`; `om:num->real`] NS_P55P53_SHIFT) THEN
  MP_TAC(ISPECL [`Q:real`; `N:num`; `z2v:num->real`] NS_P55P53_SHIFT) THEN
  SUBGOAL_THEN `Q pow (N + 2) = Q * Q pow (N + 1)` SUBST1_TAC THENL
   [REWRITE_TAC[ARITH_RULE `N + 2 = SUC(N + 1)`; real_pow]; ALL_TAC] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN
  SPEC_TAC(`ns_p55p53_Ss Q N om`, `som:real`) THEN
  SPEC_TAC(`ns_p55p53_Ss Q N vxx`, `svxx:real`) THEN
  SPEC_TAC(`ns_p55p53_Ss Q N (\n. if n = 0 then &0 else z2v(n - 1))`, `sz:real`) THEN
  SPEC_TAC(`ns_p55p53_Ss Q N (\n. if n = 0 then &0 else om(n - 1))`, `so:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o check (is_forall o concl)) THEN DISCH_THEN(K ALL_TAC)) THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_RING);;
(* q^(c + lambda_n) = q^c Q^n with Q = q^(2h).                              *)
let NS_P55P53_RPOW_LAM = prove
 (`!h q c n. &0 < q
             ==> q rpow (c + ns_p55_lam h n) = q rpow c * (q rpow (&2 * h)) pow n`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RPOW_ADD] THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM RPOW_POW] THEN ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE] THEN
  AP_TERM_TAC THEN REWRITE_TAC[ns_p55_lam] THEN REAL_ARITH_TAC);;

let NS_P55P53_RPOW_LAM2 = prove
 (`!h q c d n. &0 < q
               ==> q rpow ((c + ns_p55_lam h n) - d) =
                   q rpow (c - d) * (q rpow (&2 * h)) pow n`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[REAL_ARITH `(c + l) - d = (c - d) + l`] THEN
  ASM_SIMP_TAC[NS_P55P53_RPOW_LAM]);;

let NS_P55P53_RPOW_LAM3 = prove
 (`!h q c d d' n. &0 < q
                  ==> q rpow (((c + ns_p55_lam h n) - d) - d') =
                      q rpow ((c - d) - d') * (q rpow (&2 * h)) pow n`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[REAL_ARITH `((c + l) - d) - d' = ((c - d) - d') + l`] THEN
  ASM_SIMP_TAC[NS_P55P53_RPOW_LAM]);;

(* The w-space sum fields in normalized form: values and the derivatives   *)
(* used by NS_AXISYM_RESIDUAL, as q-powers times weighted sums S.           *)
let NS_P55P53_WSUM_NORM = prove
 (`!h c c0 (e:num->real) (f:num->real^2->real^1) N V (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ open V /\ (!n. n <= N ==> smooth_map_on V (f n)) /\
     (!w. w IN V ==> abs(w$2) < &1) /\ drop(sndcart z) < &1 /\ ns_sim_map h z IN V /\
     (!n. e n = c0 + ns_p55_lam h n)
     ==> smooth_map_on {w:real^3 | w$3 < &1 /\ vector[ns_w_X h w; ns_w_eta h w] IN V}
                       (ns_p55p53_wsum h c e f N) /\
         drop(ns_p55p53_wsum h c e f N (ns_cyl_map z)) =
           c * ns_qq h z rpow c0 *
           ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N (\n. drop(f n (ns_sim_map h z))) /\
         ns_pd 1 (ns_p55p53_wsum h c e f N) (ns_cyl_map z) =
           c * ns_qq h z rpow (c0 - &1) / &2 *
           ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
             (\n. drop(partial_derivative 1 (f n) (ns_sim_map h z))) /\
         ns_pd 2 (ns_p55p53_wsum h c e f N) (ns_cyl_map z) =
           c * ns_qq h z rpow (c0 - (&1 / &2 - h)) *
           ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
             (\n. ns_Zb h (e n) (f n) (ns_sim_map h z)) /\
         ns_pd 3 (ns_p55p53_wsum h c e f N) (ns_cyl_map z) =
           c * ns_qq h z rpow (c0 - &1) *
           ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
             (\n. ns_Tb h (e n) (f n) (ns_sim_map h z)) /\
         ns_pd 1 (partial_derivative 1 (ns_p55p53_wsum h c e f N)) (ns_cyl_map z) =
           c * ns_qq h z rpow (c0 - &2) / &4 *
           ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
             (\n. drop(partial_derivative 1 (partial_derivative 1 (f n)) (ns_sim_map h z))) /\
         ns_pd 2 (partial_derivative 2 (ns_p55p53_wsum h c e f N)) (ns_cyl_map z) =
           c * ns_qq h z rpow ((c0 - (&1 / &2 - h)) - (&1 / &2 - h)) *
           ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
             (\n. ns_p55_Z2 h (e n) (f n) (ns_sim_map h z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `c:real`; `e:num->real`; `f:num->real^2->real^1`; `N:num`;
                 `V:real^2->bool`; `z:real^(3,1)finite_sum`] NS_P55P53_WSUM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < ns_qq h z` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_SIM_QQ_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ns_p55p53_Ss; GSYM SUM_LMUL] THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN BETA_TAC THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[NS_P55P53_RPOW_LAM; NS_P55P53_RPOW_LAM2; NS_P55P53_RPOW_LAM3] THEN
  REAL_ARITH_TAC);;

(* A common strip for finitely many admissible profiles.                    *)
let NS_P55P53_ADM_STRIP_N = prove
 (`!(g:num->real^2->real^1) N.
     (!n. n <= N ==> ns_p55p53_adm (g n))
     ==> ?d. &0 < d /\
             !n. n <= N ==> smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} (g n)`,
  GEN_TAC THEN INDUCT_TAC THENL
   [DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[LE_REFL] THEN
    DISCH_THEN(MP_TAC o MATCH_MP NS_P55P53_ADM_SMOOTH) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[LE] THEN GEN_TAC THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `SUC N`) THEN REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(MP_TAC o MATCH_MP NS_P55P53_ADM_SMOOTH) THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min d1 d2` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `n = SUC N` THENL
   [MATCH_MP_TAC NS_P55P53_STRIP_MONO THEN EXISTS_TAC `d2:real` THEN
    ASM_REWRITE_TAC[REAL_LT_MIN] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC NS_P55P53_STRIP_MONO THEN EXISTS_TAC `d1:real` THEN
    ASM_REWRITE_TAC[REAL_LT_MIN] THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]]);;

(* The truncated velocity is the axisymmetric field of three w-space sums.  *)
let NS_P55P53_VELOCITY = prove
 (`!h (Fs:num->real^2->real^1) (Us:num->real^2->real^1) N d (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ &0 < d /\
     (!n. n <= N ==> smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} (Us n)) /\
     (!n. smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_A h Us n)) /\
     drop(sndcart z) < &1
     ==> ns_curl (\z. ns_p55_A h Us 0 z + vsum(1..N) (\j. ns_p55_A h Us j z)) z +
         (ns_p55_B h Fs 0 z + vsum(1..N) (\j. ns_p55_B h Fs j z)) =
         ns_axisym_field
           (ns_p55p53_wsum h (&1 / &2) (\n. ns_p55_lam h n - &1)
                           (\n. ns_p55_V0Xm h n (Us n)) N)
           (ns_p55p53_wsum h (&1) (\n. --(&1 + h) + ns_p55_lam h n) Fs N)
           (ns_p55p53_wsum h (&1) (\n. --(&1 / &2 + h) + ns_p55_lam h n) Us N) z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!n. ns_p55_A h (Us:num->real^2->real^1) n differentiable at z`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
    ASM_REWRITE_TAC[NS_P55P53_T1_OPEN; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_curl (\z. ns_p55_A h Us 0 z + vsum(1..N) (\j. ns_p55_A h Us j z)) z =
    vsum(0..N) (\j. ns_p55_umer h (Us:num->real^2->real^1) j z)`
  SUBST1_TAC THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) NS_P55P53_CURL_ADD o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
      ASM_REWRITE_TAC[NS_P55P53_T1_OPEN; IN_ELIM_THM] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN
      ASM_REWRITE_TAC[NS_P55P53_T1_OPEN; FINITE_NUMSEG; ETA_AX];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[ETA_AX] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) NS_P55P53_CURL_VSUM o rand o lhand o snd) THEN
    REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0; ARITH_RULE `0 + 1 = 1`] THEN
    BINOP_TAC THENL [ALL_TAC; MATCH_MP_TAC VSUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC] THEN
    MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP] NS_P55P53_P2_CURL) THEN
    EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_p55_B h Fs 0 z + vsum(1..N) (\j. ns_p55_B h (Fs:num->real^2->real^1) j z) =
    vsum(0..N) (\j. ns_p55_B h Fs j z)`
  SUBST1_TAC THENL
   [SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0; ARITH_RULE `0 + 1 = 1`]; ALL_TAC] THEN
  SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_ADD_COMPONENT; VSUM_COMPONENT;
           ARITH] THEN
  REWRITE_TAC[ns_axisym_field; VECTOR_3; ns_p55p53_wsum; DROP_VSUM; o_DEF;
              DROP_CMUL; LIFT_DROP; ns_w_prof; NS_P42_CYL_COORDS] THEN
  REWRITE_TAC[ns_p55_umer; ns_p55_B; VECTOR_MUL_COMPONENT; VECTOR_3] THEN
  REWRITE_TAC[GSYM SUM_LMUL; GSYM SUM_ADD_NUMSEG; GSYM SUM_SUB_NUMSEG] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN
  BETA_TAC THEN REWRITE_TAC[ns_p55_V0Xm; LIFT_DROP; NS_P55P53_SIMV] THEN
  REAL_ARITH_TAC);;
let NS_P55P53_VSUM_0N = prove
 (`!(g:num->A->real^N) N y. g 0 y + vsum(1..N) (\j. g j y) = vsum(0..N) (\j. g j y)`,
  SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0; ARITH_RULE `0 + 1 = 1`]);;

let NS_P55P53_SS_DIVS = prove
 (`(!Q N (a:num->real) b X.
      ns_p55p53_Ss Q N a + ns_p55p53_Ss Q N b / X = ns_p55p53_Ss Q N (\n. a n + b n / X)) /\
   (!Q N (a:num->real) b X s.
      (&2 * X * ns_p55p53_Ss Q N a + ns_p55p53_Ss Q N b) / s =
      ns_p55p53_Ss Q N (\n. (&2 * X * a n + b n) / s))`,
  REWRITE_TAC[ns_p55p53_Ss; real_div; GSYM SUM_RMUL; GSYM SUM_LMUL;
              GSYM SUM_ADD_NUMSEG] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
  REPEAT STRIP_TAC THEN BETA_TAC THEN REAL_ARITH_TAC);;

(* The stress divergence of the truncated stresses, by the stress FTC.     *)
let NS_P55P53_STRESS_SUM = prove
 (`!h (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1)
    N d (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ &0 < d /\
     (!n. n <= N
          ==> smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1}
                            (ns_p55_Tthm h Fs Us n) /\
              smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1}
                            (ns_p55_Tzm h Us Ps n)) /\
     (!n X eta. n <= N /\ &0 < X /\ abs eta < &1
                ==> ns_pX (ns_p55_Tthm h Fs Us n) X eta + ns_p55_Tth h Fs Us n X eta / X =
                    --ns_p55_rth h Fs Us n X eta /\
                    (&2 * X * ns_pX (ns_p55_Tzm h Us Ps n) X eta +
                     ns_p55_Tz h Us Ps n X eta) / sqrt(&2 * X) =
                    --ns_p55_rz h Us Ps n X eta) /\
     (!n eta. n <= N /\ abs eta < &1 ==> ns_p55_rz h Us Ps n (&0) eta = &0) /\
     drop(sndcart z) < &1
     ==> ns_stress_div
           (\z. ns_p55_Sth h Fs Us 0 z + vsum(1..N) (\j. ns_p55_Sth h Fs Us j z))
           (\z. ns_p55_Sz h Us Ps 0 z + vsum(1..N) (\j. ns_p55_Sz h Us Ps j z)) z =
         vector[--(fstcart z$2) *
                (ns_qq h z rpow (--(&1 + h) - &1) *
                 ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
                   (\n. ns_p55_rth h Fs Us n (ns_XX h z) (ns_eta h z)));
                fstcart z$1 *
                (ns_qq h z rpow (--(&1 + h) - &1) *
                 ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
                   (\n. ns_p55_rth h Fs Us n (ns_XX h z) (ns_eta h z)));
                ns_qq h z rpow (--(&1 / &2 + h) - &1) *
                ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
                  (\n. ns_p55_rz h Us Ps n (ns_XX h z) (ns_eta h z))]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `V = {w:real^2 | --d < w$1 /\ abs(w$2) < &1}` THEN
  ABBREV_TAC `TT = ns_p55p53_wsum h (&1) (\n. --(&1 + h) + ns_p55_lam h n)
                     (\n. ns_p55_Tthm h (Fs:num->real^2->real^1) (Us:num->real^2->real^1) n) N` THEN
  ABBREV_TAC `TW = ns_p55p53_wsum h (&1) (\n. --(&1 + h) + ns_p55_lam h n)
                     (\n. ns_p55_Tzm h (Us:num->real^2->real^1) (Ps:num->real^2->real^1) n) N` THEN
  SUBGOAL_THEN
   `(\z. ns_p55_Sth h Fs Us 0 z + vsum(1..N) (\j. ns_p55_Sth h Fs Us j z)) =
    (\y. (TT:real^3->real^1) (ns_cyl_map y)) /\
    (\z. ns_p55_Sz h Us Ps 0 z + vsum(1..N) (\j. ns_p55_Sz h Us Ps j z)) =
    (\y. (TW:real^3->real^1) (ns_cyl_map y))`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [EXPAND_TAC "TT" THEN EXPAND_TAC "TW" THEN
    REWRITE_TAC[FUN_EQ_THM; NS_P55P53_VSUM_0N; ns_p55p53_wsum] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC VSUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN
    BETA_TAC THEN
    REWRITE_TAC[ns_p55_Sth; ns_p55_Sz; ns_w_prof; NS_P42_CYL_COORDS; ns_p55_Tthm;
                ns_p55_Tzm; LIFT_DROP; NS_P55P53_SIMV; VECTOR_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `open (V:real^2->bool) /\ (!w. w IN V ==> abs(w$2) < &1) /\
                ns_sim_map h z IN V`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN REWRITE_TAC[NS_P55P53_OPEN_STRIP2; IN_ELIM_THM] THEN
    MP_TAC(SPECL [`h:real`; `d:real`; `z:real^(3,1)finite_sum`] NS_P55P53_SIM_IN_STRIP) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `&1`; `--(&1 + h)`; `\n. --(&1 + h) + ns_p55_lam h n`;
                 `\n. ns_p55_Tthm h (Fs:num->real^2->real^1) (Us:num->real^2->real^1) n`;
                 `N:num`; `V:real^2->bool`; `z:real^(3,1)finite_sum`]
                NS_P55P53_WSUM_NORM) THEN
  MP_TAC(ISPECL [`h:real`; `&1`; `--(&1 + h)`; `\n. --(&1 + h) + ns_p55_lam h n`;
                 `\n. ns_p55_Tzm h (Us:num->real^2->real^1) (Ps:num->real^2->real^1) n`;
                 `N:num`; `V:real^2->bool`; `z:real^(3,1)finite_sum`]
                NS_P55P53_WSUM_NORM) THEN
  ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(TT:real^3->real^1) differentiable at (ns_cyl_map z) /\
                (TW:real^3->real^1) differentiable at (ns_cyl_map z)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `{w:real^3 | w$3 < &1 /\ vector[ns_w_X h w; ns_w_eta h w] IN (V:real^2->bool)}` THEN
    ASM_SIMP_TAC[NS_P42_WDOM_OPEN; NS_P42_CYL_IN_WDOM];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ns_pd]) THEN
  ASM_CASES_TAC `fstcart(z:real^(3,1)finite_sum)$1 pow 2 + fstcart z$2 pow 2 = &0` THENL
   [ASM_SIMP_TAC[NS_P55P53_STRESS_DIV_AXIS] THEN
    SUBGOAL_THEN `fstcart(z:real^(3,1)finite_sum)$1 = &0 /\ fstcart z$2 = &0`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[REAL_SOS_EQ_0]; ALL_TAC] THEN
    SUBGOAL_THEN `ns_XX h z = &0` ASSUME_TAC THENL
     [REWRITE_TAC[ns_XX; ns_rr2] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
        (\n. ns_p55_rz h (Us:num->real^2->real^1) (Ps:num->real^2->real^1) n
                       (ns_XX h z) (ns_eta h z)) = &0`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ns_p55p53_Ss] THEN MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN
      REPEAT STRIP_TAC THEN BETA_TAC THEN
      SUBGOAL_THEN `abs(ns_eta h z) < &1` ASSUME_TAC THENL
       [ASM_SIMP_TAC[NS_SIM_ETA_X_BOUNDS]; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_MUL_RZERO];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VEC_COMPONENT] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < fstcart(z:real^(3,1)finite_sum)$1 pow 2 + fstcart z$2 pow 2`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `fstcart(z:real^(3,1)finite_sum)$1` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `fstcart(z:real^(3,1)finite_sum)$2` REAL_LE_POW_2) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_P42_POINT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`TT:real^3->real^1`; `z:real^(3,1)finite_sum`] NS_CYL_PD_COMPOSE_DROP) THEN
  MP_TAC(ISPECL [`TW:real^3->real^1`; `z:real^(3,1)finite_sum`] NS_CYL_PD_COMPOSE_DROP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abs(ns_eta h z) < &1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_SIM_ETA_X_BOUNDS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
      (\n. ns_p55_rth h Fs Us n (ns_XX h z) (ns_eta h z)) =
    --(ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
         (\n. drop(partial_derivative 1 (ns_p55_Tthm h Fs Us n) (ns_sim_map h z))) +
       ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
         (\n. drop(ns_p55_Tthm h Fs Us n (ns_sim_map h z))) / ns_XX h z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CONJUNCT1 NS_P55P53_SS_DIVS;
                GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 NS_P55P53_SS_LIN)))] THEN
    MATCH_MP_TAC NS_P55P53_SS_EQ THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[ns_sim_map; ns_p55_Tthm; LIFT_DROP; VECTOR_2; GSYM ns_pX] THEN
    ASM_SIMP_TAC[REAL_NEG_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
      (\n. ns_p55_rz h Us Ps n (ns_XX h z) (ns_eta h z)) =
    --((&2 * ns_XX h z *
        ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
          (\n. drop(partial_derivative 1 (ns_p55_Tzm h Us Ps n) (ns_sim_map h z))) +
        ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
          (\n. drop(ns_p55_Tzm h Us Ps n (ns_sim_map h z)))) / sqrt(&2 * ns_XX h z))`
  SUBST1_TAC THENL
   [REWRITE_TAC[CONJUNCT2 NS_P55P53_SS_DIVS;
                GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2 NS_P55P53_SS_LIN)))] THEN
    MATCH_MP_TAC NS_P55P53_SS_EQ THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[ns_sim_map; ns_p55_Tzm; LIFT_DROP; VECTOR_2; GSYM ns_pX] THEN
    ASM_SIMP_TAC[REAL_NEG_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_qq h z rpow (--(&1 + h)) = ns_qq h z rpow (--(&1 + h) - &1) * ns_qq h z /\
    ns_qq h z rpow (--(&1 / &2 + h) - &1) =
    ns_qq h z rpow (--(&1 + h) - &1) * sqrt(ns_qq h z) /\
    sqrt(&2 * ns_qq h z * ns_XX h z) = sqrt(ns_qq h z) * sqrt(&2 * ns_XX h z) /\
    &0 < sqrt(ns_qq h z) /\ sqrt(ns_qq h z) pow 2 = ns_qq h z /\
    &0 < sqrt(&2 * ns_XX h z) /\ sqrt(&2 * ns_XX h z) pow 2 = &2 * ns_XX h z`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_SIM_RPOW_SUC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC NS_P42_RPOW_MULSQRT THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      REWRITE_TAC[GSYM SQRT_MUL] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      ASM_SIMP_TAC[SQRT_POS_LT];
      ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE];
      MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[ns_stress_div; ns_radial_d] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT;
              VECTOR_NEG_COMPONENT; VECTOR_3] THEN
  MAP_EVERY UNDISCH_TAC
   [`&0 < ns_qq h z`; `&0 < ns_XX h z`;
    `fstcart(z:real^(3,1)finite_sum)$1 pow 2 + fstcart z$2 pow 2 =
     &2 * ns_qq h z * ns_XX h z`;
    `&0 < sqrt(ns_qq h z)`; `sqrt(ns_qq h z) pow 2 = ns_qq h z`;
    `&0 < sqrt(&2 * ns_XX h z)`; `sqrt(&2 * ns_XX h z) pow 2 = &2 * ns_XX h z`] THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN
  SPEC_TAC(`sqrt(&2 * ns_XX h z)`, `s2:real`) THEN
  SPEC_TAC(`sqrt(ns_qq h z)`, `sq:real`) THEN
  SPEC_TAC(`ns_qq h z rpow (--(&1 + h) - &1)`, `p:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN REPEAT CONJ_TAC THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_FIELD);;
(* The three cylindrical components of the truncated residual, in weighted *)
(* sums S of profile atoms at the similarity point.                         *)
let ns_p55p53_bR = new_definition
 `ns_p55p53_bR h (Fs:num->real^2->real^1) (Us:num->real^2->real^1) N
               (z:real^(3,1)finite_sum) =
    ns_qq h z rpow (--(&1 + h) - &1) *
    (ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
       (\n. ns_Tb h (--(&1 + h) + ns_p55_lam h n) (Fs n) (ns_sim_map h z)) +
     ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
       (\n. drop(ns_p55_V0Xm h n (Us n) (ns_sim_map h z))) *
     (ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N (\n. drop(Fs n (ns_sim_map h z))) +
      ns_XX h z *
      ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
        (\n. drop(partial_derivative 1 (Fs n) (ns_sim_map h z)))) +
     ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N (\n. drop(Us n (ns_sim_map h z))) *
     ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
       (\n. ns_Zb h (--(&1 + h) + ns_p55_lam h n) (Fs n) (ns_sim_map h z)) -
     &4 * ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
       (\n. drop(partial_derivative 1 (Fs n) (ns_sim_map h z))) -
     &2 * ns_XX h z *
     ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
       (\n. drop(partial_derivative 1 (partial_derivative 1 (Fs n)) (ns_sim_map h z))) -
     ns_qq h z rpow (&2 * h) *
     ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
       (\n. ns_p55_Z2 h (--(&1 + h) + ns_p55_lam h n) (Fs n) (ns_sim_map h z)))`;;

let ns_p55p53_gR = new_definition
 `ns_p55p53_gR h (Us:num->real^2->real^1) (Ps:num->real^2->real^1) N
               (z:real^(3,1)finite_sum) =
    ns_qq h z rpow (--(&1 / &2 + h) - &1) *
    (ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
       (\n. ns_Tb h (--(&1 / &2 + h) + ns_p55_lam h n) (Us n) (ns_sim_map h z)) +
     ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
       (\n. drop(ns_p55_V0Xm h n (Us n) (ns_sim_map h z))) *
     (ns_XX h z *
      ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
        (\n. drop(partial_derivative 1 (Us n) (ns_sim_map h z)))) +
     ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N (\n. drop(Us n (ns_sim_map h z))) *
     ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
       (\n. ns_Zb h (--(&1 / &2 + h) + ns_p55_lam h n) (Us n) (ns_sim_map h z)) +
     ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
       (\n. ns_Zb h (--(&1 + &2 * h) + ns_p55_lam h n) (Ps n) (ns_sim_map h z)) -
     &2 * ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
       (\n. drop(partial_derivative 1 (Us n) (ns_sim_map h z))) -
     &2 * ns_XX h z *
     ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
       (\n. drop(partial_derivative 1 (partial_derivative 1 (Us n)) (ns_sim_map h z))) -
     ns_qq h z rpow (&2 * h) *
     ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
       (\n. ns_p55_Z2 h (--(&1 / &2 + h) + ns_p55_lam h n) (Us n) (ns_sim_map h z)))`;;

let ns_p55p53_aR = new_definition
 `ns_p55p53_aR h (Fs:num->real^2->real^1) (Us:num->real^2->real^1)
               (Ps:num->real^2->real^1) N (z:real^(3,1)finite_sum) =
    ns_qq h z rpow (--(&1 + &2 * h) - &1) *
    (--(ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N (\n. drop(Fs n (ns_sim_map h z))) *
        ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N (\n. drop(Fs n (ns_sim_map h z)))) +
     ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
       (\n. drop(partial_derivative 1 (Ps n) (ns_sim_map h z))) +
     &1 / &2 * ns_qq h z rpow (&2 * h) *
     (ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
        (\n. ns_Tb h (ns_p55_lam h n - &1) (ns_p55_V0Xm h n (Us n)) (ns_sim_map h z)) +
      ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
        (\n. drop(ns_p55_V0Xm h n (Us n) (ns_sim_map h z))) *
      (ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
         (\n. drop(ns_p55_V0Xm h n (Us n) (ns_sim_map h z))) / &2 +
       ns_XX h z *
       ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
         (\n. drop(partial_derivative 1 (ns_p55_V0Xm h n (Us n)) (ns_sim_map h z)))) +
      ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N (\n. drop(Us n (ns_sim_map h z))) *
      ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
        (\n. ns_Zb h (ns_p55_lam h n - &1) (ns_p55_V0Xm h n (Us n)) (ns_sim_map h z)) -
      &4 * ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
        (\n. drop(partial_derivative 1 (ns_p55_V0Xm h n (Us n)) (ns_sim_map h z))) -
      &2 * ns_XX h z *
      ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
        (\n. drop(partial_derivative 1 (partial_derivative 1 (ns_p55_V0Xm h n (Us n)))
                    (ns_sim_map h z))) -
      ns_qq h z rpow (&2 * h) *
      ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
        (\n. ns_p55_Z2 h (ns_p55_lam h n - &1) (ns_p55_V0Xm h n (Us n)) (ns_sim_map h z))))`;;

let NS_P55P53_VEC3_AXI = prove
 (`!x1 x2 a b g a' b' g'.
     a = a' /\ b = b' /\ g = g'
     ==> vector[x1 * a - x2 * b; x2 * a + x1 * b; g]:real^3 =
         vector[x1 * a' - x2 * b'; x2 * a' + x1 * b'; g']`,
  SIMP_TAC[]);;

let NS_P55P53_RHO = prove
 (`!h (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ drop(sndcart z) < &1
     ==> fstcart z$1 pow 2 + fstcart z$2 pow 2 = &2 * ns_qq h z * ns_XX h z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_qq h z` MP_TAC THENL
   [MATCH_MP_TAC NS_SIM_QQ_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ns_XX; ns_rr2] THEN CONV_TAC REAL_FIELD);;
let NS_P55P53_RPOW_INVQ = prove
 (`!q a. a = --(&1) ==> q rpow a = inv q`,
  SIMP_TAC[RPOW_NEG; RPOW_POW; REAL_POW_1]);;

let NS_P55P53_RPOW_NEGPOW = prove
 (`!q a k. a = --(&k) ==> q rpow a = inv(q pow k)`,
  SIMP_TAC[RPOW_NEG; RPOW_POW]);;

let NS_P55P53_RPOW_REL_TAC =
  FIRST
   [MATCH_MP_TAC NS_SIM_RPOW_SUC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_P42_RPOW_DIVQ THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC NS_P42_RPOW_DIV THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC NS_P42_RPOW_MUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC NS_P42_RPOW_EXP THEN REAL_ARITH_TAC;
    MATCH_MP_TAC NS_P55P53_RPOW_INVQ THEN REAL_ARITH_TAC;
    MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[]];;

let NS_P55P53_RESID_POINT = prove
 (`!h (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1)
    N d (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ &0 < d /\
     (!n. n <= N
          ==> smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} (Fs n) /\
              smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} (Us n) /\
              smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} (Ps n) /\
              smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1}
                            (ns_p55_V0Xm h n (Us n))) /\
     drop(sndcart z) < &1
     ==> ns_residual (&1)
           (ns_axisym_field
              (ns_p55p53_wsum h (&1 / &2) (\n. ns_p55_lam h n - &1)
                              (\n. ns_p55_V0Xm h n (Us n)) N)
              (ns_p55p53_wsum h (&1) (\n. --(&1 + h) + ns_p55_lam h n) Fs N)
              (ns_p55p53_wsum h (&1) (\n. --(&1 / &2 + h) + ns_p55_lam h n) Us N))
           (\z. ns_p55p53_wsum h (&1) (\n. --(&1 + &2 * h) + ns_p55_lam h n) Ps N
                  (ns_cyl_map z)) z =
         vector[fstcart z$1 * ns_p55p53_aR h Fs Us Ps N z -
                fstcart z$2 * ns_p55p53_bR h Fs Us N z;
                fstcart z$2 * ns_p55p53_aR h Fs Us Ps N z +
                fstcart z$1 * ns_p55p53_bR h Fs Us N z;
                ns_p55p53_gR h Us Ps N z]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `V = {w:real^2 | --d < w$1 /\ abs(w$2) < &1}` THEN
  SUBGOAL_THEN `open (V:real^2->bool) /\ (!w. w IN V ==> abs(w$2) < &1) /\
                ns_sim_map h z IN V`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN REWRITE_TAC[NS_P55P53_OPEN_STRIP2; IN_ELIM_THM] THEN
    MP_TAC(SPECL [`h:real`; `d:real`; `z:real^(3,1)finite_sum`] NS_P55P53_SIM_IN_STRIP) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_qq h z` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_SIM_QQ_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `&1 / &2`; `--(&1)`; `\n. ns_p55_lam h n - &1`;
                 `\n. ns_p55_V0Xm h n ((Us:num->real^2->real^1) n)`;
                 `N:num`; `V:real^2->bool`; `z:real^(3,1)finite_sum`]
                NS_P55P53_WSUM_NORM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN GEN_TAC THEN REAL_ARITH_TAC; REWRITE_TAC[] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `&1`; `--(&1 + h)`; `\n. --(&1 + h) + ns_p55_lam h n`;
                 `Fs:num->real^2->real^1`;
                 `N:num`; `V:real^2->bool`; `z:real^(3,1)finite_sum`]
                NS_P55P53_WSUM_NORM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `&1`; `--(&1 / &2 + h)`; `\n. --(&1 / &2 + h) + ns_p55_lam h n`;
                 `Us:num->real^2->real^1`;
                 `N:num`; `V:real^2->bool`; `z:real^(3,1)finite_sum`]
                NS_P55P53_WSUM_NORM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `&1`; `--(&1 + &2 * h)`; `\n. --(&1 + &2 * h) + ns_p55_lam h n`;
                 `Ps:num->real^2->real^1`;
                 `N:num`; `V:real^2->bool`; `z:real^(3,1)finite_sum`]
                NS_P55P53_WSUM_NORM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL
   [`{w:real^3 | w$3 < &1 /\ vector[ns_w_X h w; ns_w_eta h w] IN (V:real^2->bool)}`;
    `ns_p55p53_wsum h (&1 / &2) (\n. ns_p55_lam h n - &1)
                    (\n. ns_p55_V0Xm h n ((Us:num->real^2->real^1) n)) N`;
    `ns_p55p53_wsum h (&1) (\n. --(&1 + h) + ns_p55_lam h n) (Fs:num->real^2->real^1) N`;
    `ns_p55p53_wsum h (&1) (\n. --(&1 / &2 + h) + ns_p55_lam h n) (Us:num->real^2->real^1) N`;
    `ns_p55p53_wsum h (&1) (\n. --(&1 + &2 * h) + ns_p55_lam h n) (Ps:num->real^2->real^1) N`;
    `&1`; `z:real^(3,1)finite_sum`] NS_AXISYM_RESIDUAL) THEN
  ASM_SIMP_TAC[NS_P42_WDOM_OPEN; NS_P42_CYL_IN_WDOM] THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC NS_P55P53_VEC3_AXI THEN
  ASM_REWRITE_TAC[NS_CYL_MAP_COMPONENTS] THEN
  ASM_SIMP_TAC[NS_P55P53_RHO] THEN
  REWRITE_TAC[ns_p55p53_aR; ns_p55p53_bR; ns_p55p53_gR] THEN
  SUBGOAL_THEN `&0 < ns_qq h z rpow (--(&1 / &2 + h))` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `ns_qq h z rpow (--(&1) - (&1 / &2 - h)) =
      ns_qq h z rpow (--(&2)) / ns_qq h z rpow (--(&1 / &2 + h)) /\
      ns_qq h z rpow ((--(&1) - (&1 / &2 - h)) - (&1 / &2 - h)) =
      ns_qq h z rpow (--(&2)) * ns_qq h z rpow (&2 * h) /\
      ns_qq h z rpow (--(&1 + &2 * h) - &1) =
      ns_qq h z rpow (--(&2)) / ns_qq h z rpow (&2 * h)`
    (fun th -> REWRITE_TAC[th]) THENL
     [REPEAT CONJ_TAC THEN NS_P55P53_RPOW_REL_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `ns_qq h z rpow (--(&1) - &1) = inv(ns_qq h z pow 2) /\
      ns_qq h z rpow (--(&1)) = inv(ns_qq h z pow 1) /\
      ns_qq h z rpow (--(&1) - &2) = inv(ns_qq h z pow 3) /\
      ns_qq h z rpow (--(&2)) = inv(ns_qq h z pow 2)`
    (fun th -> REWRITE_TAC[th]) THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_P55P53_RPOW_NEGPOW THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ns_qq h z rpow (--(&1 + h)) pow 2 = inv(ns_qq h z pow 2) / ns_qq h z rpow (&2 * h) /\
      &0 < ns_qq h z rpow (&2 * h)`
    MP_TAC THENL
     [CONJ_TAC THENL
       [SUBGOAL_THEN
         `ns_qq h z rpow (--(&1 + h)) pow 2 =
          ns_qq h z rpow (--(&2)) / ns_qq h z rpow (&2 * h)`
        SUBST1_TAC THENL
         [REWRITE_TAC[REAL_POW_2] THEN ASM_SIMP_TAC[GSYM RPOW_ADD] THEN
          NS_P55P53_RPOW_REL_TAC;
          AP_THM_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC NS_P55P53_RPOW_NEGPOW THEN
          REAL_ARITH_TAC];
        MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC [`&0 < ns_qq h z`; `&0 < ns_qq h z rpow (--(&1 / &2 + h))`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC REAL_FIELD;
    SUBGOAL_THEN
     `ns_qq h z rpow (--(&1 + h)) = ns_qq h z rpow (--(&1 + h) - &1) * ns_qq h z /\
      ns_qq h z rpow (--(&1)) = inv(ns_qq h z) /\
      ns_qq h z rpow (--(&1 + h) - (&1 / &2 - h)) =
      ns_qq h z rpow (--(&1 + h) - &1) / ns_qq h z rpow (--(&1 / &2 + h)) /\
      ns_qq h z rpow (--(&1 + h) - &2) = ns_qq h z rpow (--(&1 + h) - &1) / ns_qq h z /\
      ns_qq h z rpow ((--(&1 + h) - (&1 / &2 - h)) - (&1 / &2 - h)) =
      ns_qq h z rpow (--(&1 + h) - &1) * ns_qq h z rpow (&2 * h)`
    (fun th -> REWRITE_TAC[th]) THENL
     [REPEAT CONJ_TAC THEN NS_P55P53_RPOW_REL_TAC; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC [`&0 < ns_qq h z`; `&0 < ns_qq h z rpow (--(&1 / &2 + h))`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC REAL_FIELD;
    SUBGOAL_THEN
     `ns_qq h z rpow (--(&1 / &2 + h)) =
      ns_qq h z rpow (--(&1 / &2 + h) - &1) * ns_qq h z /\
      ns_qq h z rpow (--(&1)) = inv(ns_qq h z) /\
      ns_qq h z rpow (--(&1 / &2 + h) - (&1 / &2 - h)) = inv(ns_qq h z) /\
      ns_qq h z rpow (--(&1 / &2 + h) - &2) =
      ns_qq h z rpow (--(&1 / &2 + h) - &1) / ns_qq h z /\
      ns_qq h z rpow ((--(&1 / &2 + h) - (&1 / &2 - h)) - (&1 / &2 - h)) =
      ns_qq h z rpow (--(&1 / &2 + h) - &1) * ns_qq h z rpow (&2 * h) /\
      ns_qq h z rpow (--(&1 + &2 * h) - (&1 / &2 - h)) =
      ns_qq h z rpow (--(&1 / &2 + h) - &1)`
    (fun th -> REWRITE_TAC[th]) THENL
     [REPEAT CONJ_TAC THEN NS_P55P53_RPOW_REL_TAC; ALL_TAC] THEN
    MAP_EVERY UNDISCH_TAC [`&0 < ns_qq h z`; `&0 < ns_qq h z rpow (--(&1 / &2 + h))`] THEN
    POP_ASSUM_LIST(K ALL_TAC) THEN CONV_TAC REAL_FIELD]);;

(* The leftover (uncancelled) parts of the three residual components.       *)
let ns_p55p53_LOt = new_definition
 `ns_p55p53_LOt h (Fs:num->real^2->real^1) (Us:num->real^2->real^1) N
                (z:real^(3,1)finite_sum) =
    ns_qq h z rpow (--(&1 + h) - &1) *
    (ns_p55p53_Hs (ns_qq h z rpow (&2 * h)) N
       (\n. drop(ns_p55_V0Xm h n (Us n) (ns_sim_map h z)))
       (\j. ns_XX h z * drop(partial_derivative 1 (Fs j) (ns_sim_map h z)) +
            drop(Fs j (ns_sim_map h z))) +
     ns_p55p53_Hs (ns_qq h z rpow (&2 * h)) N
       (\n. drop(Us n (ns_sim_map h z)))
       (\n. ns_Zb h (--(&1 + h) + ns_p55_lam h n) (Fs n) (ns_sim_map h z)) -
     (ns_qq h z rpow (&2 * h)) pow (N + 1) *
     ns_p55_Z2 h (--(&1 + h) + ns_p55_lam h N) (Fs N) (ns_sim_map h z))`;;

let ns_p55p53_LOz = new_definition
 `ns_p55p53_LOz h (Us:num->real^2->real^1) (Ps:num->real^2->real^1) N
                (z:real^(3,1)finite_sum) =
    ns_qq h z rpow (--(&1 / &2 + h) - &1) *
    (ns_p55p53_Hs (ns_qq h z rpow (&2 * h)) N
       (\n. drop(ns_p55_V0Xm h n (Us n) (ns_sim_map h z)))
       (\j. ns_XX h z * drop(partial_derivative 1 (Us j) (ns_sim_map h z))) +
     ns_p55p53_Hs (ns_qq h z rpow (&2 * h)) N
       (\n. drop(Us n (ns_sim_map h z)))
       (\n. ns_Zb h (--(&1 / &2 + h) + ns_p55_lam h n) (Us n) (ns_sim_map h z)) -
     (ns_qq h z rpow (&2 * h)) pow (N + 1) *
     ns_p55_Z2 h (--(&1 / &2 + h) + ns_p55_lam h N) (Us N) (ns_sim_map h z))`;;

let ns_p55p53_LOr = new_definition
 `ns_p55p53_LOr h (Fs:num->real^2->real^1) (Us:num->real^2->real^1) N
                (z:real^(3,1)finite_sum) =
    ns_qq h z rpow (--(&1 + &2 * h) - &1) *
    (--(ns_p55p53_Hs (ns_qq h z rpow (&2 * h)) N
          (\n. drop(Fs n (ns_sim_map h z))) (\n. drop(Fs n (ns_sim_map h z)))) +
     &1 / &2 * (ns_qq h z rpow (&2 * h)) pow (N + 1) *
     ns_p55_omega h Us N (ns_XX h z) (ns_eta h z) +
     &1 / &2 * ns_qq h z rpow (&2 * h) *
     ns_p55p53_Hs (ns_qq h z rpow (&2 * h)) N
       (\n. drop(ns_p55_V0Xm h n (Us n) (ns_sim_map h z)))
       (\j. ns_pX (ns_p55_Vm h j (Us j)) (ns_XX h z) (ns_eta h z) -
            drop(ns_p55_V0Xm h j (Us j) (ns_sim_map h z)) / &2) +
     &1 / &2 * ns_qq h z rpow (&2 * h) *
     ns_p55p53_Hs (ns_qq h z rpow (&2 * h)) N
       (\n. drop(Us n (ns_sim_map h z)))
       (\n. ns_Zb h (ns_p55_lam h n - &1) (ns_p55_V0Xm h n (Us n)) (ns_sim_map h z)) -
     &1 / &2 * (ns_qq h z rpow (&2 * h)) pow (N + 2) *
     ns_p55_Z2 h (ns_p55_lam h N - &1) (ns_p55_V0Xm h N (Us N)) (ns_sim_map h z))`;;

let NS_P55P53_BR_EQ = prove
 (`!h (Fs:num->real^2->real^1) (Us:num->real^2->real^1) N (z:real^(3,1)finite_sum).
     ns_p55p53_bR h Fs Us N z -
     ns_qq h z rpow (--(&1 + h) - &1) *
     ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
       (\n. ns_p55_rth h Fs Us n (ns_XX h z) (ns_eta h z)) =
     ns_p55p53_LOt h Fs Us N z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_p55p53_bR; ns_p55p53_LOt] THEN
  REWRITE_TAC[NS_P55P53_ALG_T] THEN
  MATCH_MP_TAC(REAL_RING `a = b ==> p * (a + c + d - e) - p * b = p * (c + d - e)`) THEN
  MATCH_MP_TAC NS_P55P53_SS_EQ THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_p55_rth; ns_pv; ns_pX; ns_p55_pXX; ns_sim_map; ns_p55_V0Xm;
              LIFT_DROP; VECTOR_2]);;

let NS_P55P53_GR_EQ = prove
 (`!h (Us:num->real^2->real^1) (Ps:num->real^2->real^1) N (z:real^(3,1)finite_sum).
     ns_p55p53_gR h Us Ps N z -
     ns_qq h z rpow (--(&1 / &2 + h) - &1) *
     ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
       (\n. ns_p55_rz h Us Ps n (ns_XX h z) (ns_eta h z)) =
     ns_p55p53_LOz h Us Ps N z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_p55p53_gR; ns_p55p53_LOz] THEN
  REWRITE_TAC[NS_P55P53_ALG_Z] THEN
  MATCH_MP_TAC(REAL_RING `a = b ==> p * (a + c + d - e) - p * b = p * (c + d - e)`) THEN
  MATCH_MP_TAC NS_P55P53_SS_EQ THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_p55_rz; ns_pv; ns_pX; ns_p55_pXX; ns_sim_map; ns_p55_V0Xm;
              LIFT_DROP; VECTOR_2]);;
let NS_P55P53_AR_EQ = prove
 (`!h (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1) N
    (z:real^(3,1)finite_sum).
     (!n. n <= N
          ==> ns_pX (Ps n) (ns_XX h z) (ns_eta h z) =
              ns_p55_prhs h Fs Us n (ns_XX h z) (ns_eta h z)) /\
     (!n. n <= N
          ==> ns_pX (ns_p55_Vm h n (Us n)) (ns_XX h z) (ns_eta h z) =
              drop(ns_p55_V0Xm h n (Us n) (ns_sim_map h z)) +
              ns_XX h z *
              drop(partial_derivative 1 (ns_p55_V0Xm h n (Us n)) (ns_sim_map h z)) /\
              ns_p55_pXX (ns_p55_Vm h n (Us n)) (ns_XX h z) (ns_eta h z) =
              &2 * drop(partial_derivative 1 (ns_p55_V0Xm h n (Us n)) (ns_sim_map h z)) +
              ns_XX h z *
              drop(partial_derivative 1 (partial_derivative 1 (ns_p55_V0Xm h n (Us n)))
                     (ns_sim_map h z)))
     ==> ns_p55p53_aR h Fs Us Ps N z = ns_p55p53_LOr h Fs Us N z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_p55p53_aR; ns_p55p53_LOr] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL
   [`ns_qq h z rpow (&2 * h)`; `ns_XX h z`; `N:num`;
    `\n. drop((Fs:num->real^2->real^1) n (ns_sim_map h z))`;
    `\n. drop(partial_derivative 1 ((Ps:num->real^2->real^1) n) (ns_sim_map h z))`;
    `\n. ns_p55_omega h (Us:num->real^2->real^1) n (ns_XX h z) (ns_eta h z)`;
    `\n. ns_Tb h (ns_p55_lam h n - &1) (ns_p55_V0Xm h n ((Us:num->real^2->real^1) n))
              (ns_sim_map h z)`;
    `\n. drop(ns_p55_V0Xm h n ((Us:num->real^2->real^1) n) (ns_sim_map h z))`;
    `\n. drop(partial_derivative 1 (ns_p55_V0Xm h n ((Us:num->real^2->real^1) n))
                (ns_sim_map h z))`;
    `\n. drop(partial_derivative 1
                (partial_derivative 1 (ns_p55_V0Xm h n ((Us:num->real^2->real^1) n)))
                (ns_sim_map h z))`;
    `\n. ns_pX (ns_p55_Vm h n ((Us:num->real^2->real^1) n)) (ns_XX h z) (ns_eta h z)`;
    `\n. ns_p55_pXX (ns_p55_Vm h n ((Us:num->real^2->real^1) n)) (ns_XX h z) (ns_eta h z)`;
    `\n. drop((Us:num->real^2->real^1) n (ns_sim_map h z))`;
    `\n. ns_Zb h (ns_p55_lam h n - &1) (ns_p55_V0Xm h n ((Us:num->real^2->real^1) n))
              (ns_sim_map h z)`;
    `\n. ns_p55_Z2 h (ns_p55_lam h n - &1) (ns_p55_V0Xm h n ((Us:num->real^2->real^1) n))
              (ns_sim_map h z)`]
   NS_P55P53_ALG_R) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      REWRITE_TAC[ns_sim_map; GSYM ns_pX] THEN
      REWRITE_TAC[GSYM ns_sim_map] THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[ns_p55_prhs; ns_pv; ns_sim_map];
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN
      REWRITE_TAC[ns_p55_omega; ns_sim_map; ns_pv; ns_p55_V0Xm; LIFT_DROP; VECTOR_2];
      ASM_SIMP_TAC[]];
    DISCH_THEN(fun th -> REWRITE_TAC[th])]);;
let NS_P55P53_LP_PRESSURE = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> !X eta. &0 <= X /\ abs eta < &1 ==> ns_pX Pi X eta = ns_pv Fp X eta pow 2`,
  REWRITE_TAC[ns_leading_profiles] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* Product rule for the profile X f (the map Vm = X V/X).                   *)
let NS_P55P53_XMUL_PD = prove
 (`!(f:real^2->real^1) V w.
     open V /\ smooth_map_on V f /\ w IN V
     ==> drop(partial_derivative 1 (\w. lift(w$1 * drop(f w))) w) =
         drop(f w) + w$1 * drop(partial_derivative 1 f w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`1`; `\w:real^2. w$1`; `\w:real^2. drop((f:real^2->real^1) w)`;
                 `w:real^2`] NS_AX_PD_LIFT_MUL) THEN
  REWRITE_TAC[LIFT_DROP; ETA_AX] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC DIFFERENTIABLE_LINEAR THEN REWRITE_TAC[LINEAR_LIFT_COMPONENT];
      ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE]];
    DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[PARTIAL_DERIVATIVE_LINEAR; LINEAR_LIFT_COMPONENT; LIFT_DROP;
           BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN
  REAL_ARITH_TAC);;

let NS_P55P53_XMUL_PD2 = prove
 (`!(f:real^2->real^1) V w.
     open V /\ smooth_map_on V f /\ w IN V
     ==> drop(partial_derivative 1 (partial_derivative 1 (\w. lift(w$1 * drop(f w)))) w) =
         &2 * drop(partial_derivative 1 f w) +
         w$1 * drop(partial_derivative 1 (partial_derivative 1 f) w)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `partial_derivative 1 (partial_derivative 1 (\w. lift(w$1 * drop((f:real^2->real^1) w)))) w =
    partial_derivative 1 (\w. lift(drop(f w) + w$1 * drop(partial_derivative 1 f w))) w`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN BETA_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM LIFT_DROP] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC NS_P55P53_XMUL_PD THEN EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(partial_derivative 1 (f:real^2->real^1)) differentiable at w /\
                (f:real^2->real^1) differentiable at w /\
                smooth_map_on V (partial_derivative 1 (f:real^2->real^1))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`1`; `\w:real^2. drop((f:real^2->real^1) w)`;
                 `\w:real^2. w$1 * drop(partial_derivative 1 (f:real^2->real^1) w)`;
                 `w:real^2`] NS_AX_PD_LIFT_ADD) THEN
  REWRITE_TAC[LIFT_DROP; ETA_AX] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`\w:real^2. w$1`; `\w:real^2. drop(partial_derivative 1 (f:real^2->real^1) w)`;
                   `w:real^2`] NS_AX_DIFF_LIFT_MUL) THEN
    REWRITE_TAC[LIFT_DROP; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIFFERENTIABLE_LINEAR THEN
    REWRITE_TAC[LINEAR_LIFT_COMPONENT];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`partial_derivative 1 (f:real^2->real^1)`; `V:real^2->bool`; `w:real^2`]
                NS_P55P53_XMUL_PD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC);;

let NS_P55P53_VM_EQ = prove
 (`!h n (u:real^2->real^1).
     ns_p55_Vm h n u = (\w. lift(w$1 * drop(ns_p55_V0Xm h n u w)))`,
  REWRITE_TAC[FUN_EQ_THM; ns_p55_Vm; ns_p55_V0Xm; LIFT_DROP]);;

let NS_P55P53_VM_DERIVS = prove
 (`!h n (u:real^2->real^1) V X eta.
     open V /\ smooth_map_on V (ns_p55_V0Xm h n u) /\ vector[X; eta] IN V
     ==> ns_pX (ns_p55_Vm h n u) X eta =
         drop(ns_p55_V0Xm h n u (vector[X; eta])) +
         X * drop(partial_derivative 1 (ns_p55_V0Xm h n u) (vector[X; eta])) /\
         ns_p55_pXX (ns_p55_Vm h n u) X eta =
         &2 * drop(partial_derivative 1 (ns_p55_V0Xm h n u) (vector[X; eta])) +
         X * drop(partial_derivative 1 (partial_derivative 1 (ns_p55_V0Xm h n u))
                    (vector[X; eta]))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pX; ns_p55_pXX; NS_P55P53_VM_EQ] THEN
  MP_TAC(ISPECL [`ns_p55_V0Xm h n (u:real^2->real^1)`; `V:real^2->bool`;
                 `vector[X; eta]:real^2`] NS_P55P53_XMUL_PD) THEN
  MP_TAC(ISPECL [`ns_p55_V0Xm h n (u:real^2->real^1)`; `V:real^2->bool`;
                 `vector[X; eta]:real^2`] NS_P55P53_XMUL_PD2) THEN
  ASM_REWRITE_TAC[VECTOR_2] THEN SIMP_TAC[]);;
(* The standing hypotheses of the finite-residual part, as one predicate.  *)
let ns_p55p53_hyp = new_definition
 `ns_p55p53_hyp h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
     (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) Xm Xp
     (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) (Pin:num->real^2->real^1)
     (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1) <=>
    ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\
    Xa < Xm /\ Fs 0 = Fp /\ Us 0 = U /\ Ps 0 = Pi /\
    (!n. 1 <= n ==> ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps n /\
                    ns_p55_fstress h Xa Xb Fp U Pi Xm Xp Fs Us Ps n)`;;

(* All stresses vanish near the axis, X < Xa.                              *)
let NS_P55P53_TSTRESS_NEAR_AXIS = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi Xm Xp Fi Ui Pin Fs Us Ps n X eta.
     ns_p55p53_hyp h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi Xm Xp
                   Fi Ui Pin Fs Us Ps /\
     X < Xa /\ abs eta < &1
     ==> ns_p55_Tth h Fs Us n X eta = &0 /\ ns_p55_Tz h Us Ps n X eta = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_p55p53_hyp] THEN STRIP_TAC THEN
  ASM_CASES_TAC `X <= &0` THEN ASM_SIMP_TAC[NS_P55P53_TSTRESS_NONPOS] THEN
  ASM_CASES_TAC `n = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`h:real`; `lam:real`; `Xa:real`; `Xb:real`; `Xan:real`; `Xv:real`;
                   `cinf:real`; `cpatch:real`; `p1:real`; `p2:real`; `m1:real`; `m2:real`;
                   `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`;
                   `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                   `Ps:num->real^2->real^1`] NS_P55P53_T0_IDENTITY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
    MP_TAC(ISPECL [`h:real`; `lam:real`; `Xa:real`; `Xb:real`; `Xan:real`; `Xv:real`;
                   `cinf:real`; `cpatch:real`; `p1:real`; `p2:real`; `m1:real`; `m2:real`;
                   `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`]
                  NS_P55P53_LP_T0SUPP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN REWRITE_TAC[ns_p55_fstress] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]);;
let NS_P55P53_HYP_FACTS = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi Xm Xp Fi Ui Pin Fs Us Ps.
     ns_p55p53_hyp h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi Xm Xp
                   Fi Ui Pin Fs Us Ps
     ==> &0 < h /\ h < &1 / &8 /\ &0 < Xa /\
         (!n. ns_p55p53_adm (Fs n) /\ ns_p55p53_adm (Us n) /\ ns_p55p53_adm (Ps n) /\
              ns_p55p53_adm (ns_p55_V0Xm h n (Us n)) /\
              ns_p55p53_adm (ns_p55_Tthm h Fs Us n) /\
              ns_p55p53_adm (ns_p55_Tzm h Us Ps n) /\
              ns_p55p53_adm (\w. lift(ns_p55_rth h Fs Us n (w$1) (w$2))) /\
              ns_p55p53_adm (\w. lift(ns_p55_rz h Us Ps n (w$1) (w$2)))) /\
         (!n. smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1}
                            (ns_p55_A h Us n)) /\
         (!n X eta. &0 < X /\ abs eta < &1
                    ==> ns_pX (ns_p55_Tthm h Fs Us n) X eta +
                        ns_p55_Tth h Fs Us n X eta / X =
                        --ns_p55_rth h Fs Us n X eta /\
                        (&2 * X * ns_pX (ns_p55_Tzm h Us Ps n) X eta +
                         ns_p55_Tz h Us Ps n X eta) / sqrt(&2 * X) =
                        --ns_p55_rz h Us Ps n X eta) /\
         (!n X eta. &0 <= X /\ abs eta < &1
                    ==> ns_pX (Ps n) X eta = ns_p55_prhs h Fs Us n X eta)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ns_p55p53_hyp]) THEN
  MP_TAC(ISPECL [`h:real`; `lam:real`; `Xa:real`; `Xb:real`; `Xan:real`; `Xv:real`;
                 `cinf:real`; `cpatch:real`; `p1:real`; `p2:real`; `m1:real`; `m2:real`;
                 `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`]
                NS_P55P53_LP_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `lam:real`; `Xa:real`; `Xb:real`; `Xan:real`; `Xv:real`;
                 `cinf:real`; `cpatch:real`; `p1:real`; `p2:real`; `m1:real`; `m2:real`;
                 `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`;
                 `Xm:real`; `Xp:real`; `Fi:num->real^2->real^1`; `Ui:num->real^2->real^1`;
                 `Pin:num->real^2->real^1`; `Fs:num->real^2->real^1`;
                 `Us:num->real^2->real^1`; `Ps:num->real^2->real^1`]
                NS_P55P53_ALL_PROFILE_ADM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `lam:real`; `Xa:real`; `Xb:real`; `Xan:real`; `Xv:real`;
                 `cinf:real`; `cpatch:real`; `p1:real`; `p2:real`; `m1:real`; `m2:real`;
                 `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`;
                 `Xm:real`; `Xp:real`; `Fi:num->real^2->real^1`; `Ui:num->real^2->real^1`;
                 `Pin:num->real^2->real^1`; `Fs:num->real^2->real^1`;
                 `Us:num->real^2->real^1`; `Ps:num->real^2->real^1`]
                NS_P55P53_P1_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `h < &1 / &8` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ns_p55p53_adm (\w. lift(ns_p55_rth h (Fs:num->real^2->real^1)
                                  (Us:num->real^2->real^1) n (w$1) (w$2))) /\
        ns_p55p53_adm (\w. lift(ns_p55_rz h Us (Ps:num->real^2->real^1) n (w$1) (w$2)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55P53_RTH_ADM; MATCH_MP_TAC NS_P55P53_RZ_ADM] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_P55P53_TSTRESS_FTC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `n = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    REWRITE_TAC[ns_p55_prhs; SUM_SING_NUMSEG; SUB_REFL; REAL_SUB_RZERO] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:real`; `lam:real`; `Xa:real`; `Xb:real`; `Xan:real`; `Xv:real`;
                   `cinf:real`; `cpatch:real`; `p1:real`; `p2:real`; `m1:real`; `m2:real`;
                   `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`]
                  NS_P55P53_LP_PRESSURE) THEN
    ASM_SIMP_TAC[REAL_POW_2];
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o check (fun th ->
      can (find_term ((=) `ns_p55_final`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[ns_p55_final] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2) THEN ASM_SIMP_TAC[]]);;

let NS_P55P53_RZ_AXIS = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi Xm Xp Fi Ui Pin Fs Us Ps n eta.
     ns_p55p53_hyp h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi Xm Xp
                   Fi Ui Pin Fs Us Ps /\ abs eta < &1
     ==> ns_p55_rz h Us Ps n (&0) eta = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_P55P53_HYP_FACTS) THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o check (fun th ->
    can (find_term ((=) `ns_p55p53_adm`)) (concl th) && is_forall(concl th))) THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP NS_P55P53_ADM_SMOOTH o
    check (fun th -> can (find_term ((=) `ns_p55_rz`)) (concl th) &&
                     not (is_forall (concl th)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`\w:real^2. lift(ns_p55_rz h (Us:num->real^2->real^1) (Ps:num->real^2->real^1) n
                  (w$1) (w$2))`;
    `{w:real^2 | --d < w$1 /\ abs(w$2) < &1} INTER {w:real^2 | w$1 < Xa}`;
    `&0`; `vector[&0; eta]:real^2`; `[]:num list`] NS_P55P53_EDGE_ZERO_R) THEN
  REWRITE_TAC[iterated_partial; LIFT_EQ; GSYM LIFT_NUM] THEN
  REWRITE_TAC[VECTOR_2] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[IN_INTER; IN_ELIM_THM; VECTOR_2] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_INTER THEN
    REWRITE_TAC[NS_P55P53_OPEN_STRIP2; OPEN_HALFSPACE_COMPONENT_LT];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{w:real^2 | --d < w$1 /\ abs(w$2) < &1}` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `y:real^2` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!w:real^2. w$1 < Xa /\ abs(w$2) < &1
               ==> ns_p55_Tz h (Us:num->real^2->real^1) (Ps:num->real^2->real^1) n
                             (w$1) (w$2) = &0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_MESON_TAC[NS_P55P53_TSTRESS_NEAR_AXIS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_p55_Tz h (Us:num->real^2->real^1) (Ps:num->real^2->real^1) n ((y:real^2)$1) (y$2) = &0 /\
    ns_pX (ns_p55_Tzm h Us Ps n) (y$1) (y$2) = &0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ns_pX] THEN
    SUBGOAL_THEN
     `partial_derivative 1 (ns_p55_Tzm h (Us:num->real^2->real^1) (Ps:num->real^2->real^1) n)
                          (vector[(y:real^2)$1; y$2]) =
      partial_derivative 1 (\w:real^2. vec 0:real^1) (vector[y$1; y$2])`
    SUBST1_TAC THENL
     [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
      EXISTS_TAC `{w:real^2 | w$1 < Xa} INTER {w:real^2 | abs(w$2) < &1}` THEN
      REWRITE_TAC[IN_INTER; IN_ELIM_THM; VECTOR_2] THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC OPEN_INTER THEN
        REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; NS_P55P53_OPEN_ETA2];
        X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
        REWRITE_TAC[ns_p55_Tzm; GSYM LIFT_NUM; LIFT_EQ] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[PARTIAL_DERIVATIVE_CONST; DROP_VEC]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `(y:real^2)$1`; `(y:real^2)$2`] o
    check (fun th -> can (find_term ((=) `sqrt`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_LID; real_div; REAL_MUL_LZERO] THEN
  REAL_ARITH_TAC);;

let NS_P55P53_MIN6 = prove
 (`!d1 d2 d3 d4 d5 d6.
     &0 < d1 /\ &0 < d2 /\ &0 < d3 /\ &0 < d4 /\ &0 < d5 /\ &0 < d6
     ==> ?d. &0 < d /\ d <= d1 /\ d <= d2 /\ d <= d3 /\ d <= d4 /\ d <= d5 /\ d <= d6`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `min d1 (min d2 (min d3 (min d4 (min d5 d6))))` THEN
  ASM_REWRITE_TAC[REAL_LT_MIN; REAL_MIN_LE; REAL_LE_REFL]);;

let NS_P55P53_HYP_STRIP = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi Xm Xp Fi Ui Pin Fs Us Ps N.
     ns_p55p53_hyp h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi Xm Xp
                   Fi Ui Pin Fs Us Ps
     ==> ?d. &0 < d /\
             !n. n <= N
                 ==> smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} (Fs n) /\
                     smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} (Us n) /\
                     smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} (Ps n) /\
                     smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1}
                                   (ns_p55_V0Xm h n (Us n)) /\
                     smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1}
                                   (ns_p55_Tthm h Fs Us n) /\
                     smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1}
                                   (ns_p55_Tzm h Us Ps n)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP NS_P55P53_HYP_FACTS) THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`Fs:num->real^2->real^1`; `N:num`] NS_P55P53_ADM_STRIP_N) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`Us:num->real^2->real^1`; `N:num`] NS_P55P53_ADM_STRIP_N) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`Ps:num->real^2->real^1`; `N:num`] NS_P55P53_ADM_STRIP_N) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(X_CHOOSE_THEN `d3:real` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`\n. ns_p55_V0Xm h n ((Us:num->real^2->real^1) n)`; `N:num`]
                NS_P55P53_ADM_STRIP_N) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[] THEN
                  DISCH_THEN(X_CHOOSE_THEN `d4:real` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`\n. ns_p55_Tthm h (Fs:num->real^2->real^1) (Us:num->real^2->real^1) n`;
                 `N:num`] NS_P55P53_ADM_STRIP_N) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[] THEN
                  DISCH_THEN(X_CHOOSE_THEN `d5:real` STRIP_ASSUME_TAC)] THEN
  MP_TAC(ISPECL [`\n. ns_p55_Tzm h (Us:num->real^2->real^1) (Ps:num->real^2->real^1) n`;
                 `N:num`] NS_P55P53_ADM_STRIP_N) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[] THEN
                  DISCH_THEN(X_CHOOSE_THEN `d6:real` STRIP_ASSUME_TAC)] THEN
  MP_TAC(SPECL [`d1:real`; `d2:real`; `d3:real`; `d4:real`; `d5:real`; `d6:real`]
               NS_P55P53_MIN6) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_P55P53_STRIP_MONO THENL
   [EXISTS_TAC `d1:real`; EXISTS_TAC `d2:real`; EXISTS_TAC `d3:real`;
    EXISTS_TAC `d4:real`; EXISTS_TAC `d5:real`; EXISTS_TAC `d6:real`] THEN
  ASM_SIMP_TAC[]);;

(* The truncated pressure is a w-space sum field.                           *)
let NS_P55P53_PRESSURE_EQ = prove
 (`!h (Ps:num->real^2->real^1) N (y:real^(3,1)finite_sum).
     ns_p55_p h Ps 0 y + vsum(1..N) (\j. ns_p55_p h Ps j y) =
     ns_p55p53_wsum h (&1) (\n. --(&1 + &2 * h) + ns_p55_lam h n) Ps N (ns_cyl_map y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NS_P55P53_VSUM_0N; ns_p55p53_wsum] THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
  REWRITE_TAC[ns_p55_p; ns_w_prof; NS_P42_CYL_COORDS; VECTOR_MUL_LID]);;
(* The finite slow residual of the truncation at N equals its leftovers.   *)
let NS_P55P53_EXPANSION = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi Xm Xp Fi Ui Pin
    (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1)
    N (z:real^(3,1)finite_sum).
     ns_p55p53_hyp h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi Xm Xp
                   Fi Ui Pin Fs Us Ps /\
     drop(sndcart z) < &1
     ==> ns_p55_Fslow
           (\z. ns_p55_A h Us 0 z + vsum(1..N) (\j. ns_p55_A h Us j z))
           (\z. ns_p55_B h Fs 0 z + vsum(1..N) (\j. ns_p55_B h Fs j z))
           (\z. ns_p55_p h Ps 0 z + vsum(1..N) (\j. ns_p55_p h Ps j z))
           (\z. ns_p55_Sth h Fs Us 0 z + vsum(1..N) (\j. ns_p55_Sth h Fs Us j z))
           (\z. ns_p55_Sz h Us Ps 0 z + vsum(1..N) (\j. ns_p55_Sz h Us Ps j z)) z =
         vector[fstcart z$1 * ns_p55p53_LOr h Fs Us N z -
                fstcart z$2 * ns_p55p53_LOt h Fs Us N z;
                fstcart z$2 * ns_p55p53_LOr h Fs Us N z +
                fstcart z$1 * ns_p55p53_LOt h Fs Us N z;
                ns_p55p53_LOz h Us Ps N z]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_P55P53_HYP_FACTS) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `N:num` o MATCH_MP NS_P55P53_HYP_STRIP) THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `h < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_eta h z) < &1 /\ &0 <= ns_XX h z` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC NS_SIM_ETA_X_BOUNDS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z. ns_p55_A h (Us:num->real^2->real^1) 0 z + vsum(1..N) (\j. ns_p55_A h Us j z)`;
    `\z. ns_p55_B h (Fs:num->real^2->real^1) 0 z + vsum(1..N) (\j. ns_p55_B h Fs j z)`;
    `\z. ns_p55_p h (Ps:num->real^2->real^1) 0 z + vsum(1..N) (\j. ns_p55_p h Ps j z)`;
    `\z. ns_p55_Sth h (Fs:num->real^2->real^1) (Us:num->real^2->real^1) 0 z +
         vsum(1..N) (\j. ns_p55_Sth h Fs Us j z)`;
    `\z. ns_p55_Sz h (Us:num->real^2->real^1) (Ps:num->real^2->real^1) 0 z +
         vsum(1..N) (\j. ns_p55_Sz h Us Ps j z)`;
    `z:real^(3,1)finite_sum`] NS_P55P53_FSLOW_IDENTITY) THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP (VECTOR_ARITH `r = s + f ==> f = r - s:real^3`)) THEN
  MP_TAC(ISPECL
   [`&1`;
    `\z. ns_curl (\z. ns_p55_A h (Us:num->real^2->real^1) 0 z +
                      vsum(1..N) (\j. ns_p55_A h Us j z)) z +
         (\z. ns_p55_B h (Fs:num->real^2->real^1) 0 z +
              vsum(1..N) (\j. ns_p55_B h Fs j z)) z`;
    `\z. ns_p55_p h (Ps:num->real^2->real^1) 0 z + vsum(1..N) (\j. ns_p55_p h Ps j z)`;
    `ns_axisym_field
       (ns_p55p53_wsum h (&1 / &2) (\n. ns_p55_lam h n - &1)
                       (\n. ns_p55_V0Xm h n ((Us:num->real^2->real^1) n)) N)
       (ns_p55p53_wsum h (&1) (\n. --(&1 + h) + ns_p55_lam h n)
                       (Fs:num->real^2->real^1) N)
       (ns_p55p53_wsum h (&1) (\n. --(&1 / &2 + h) + ns_p55_lam h n) Us N)`;
    `\z. ns_p55p53_wsum h (&1) (\n. --(&1 + &2 * h) + ns_p55_lam h n)
                        (Ps:num->real^2->real^1) N (ns_cyl_map z)`;
    `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`;
    `z:real^(3,1)finite_sum`] NS_RESIDUAL_LOCAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NS_P55P53_T1_OPEN; IN_ELIM_THM] THEN
    X_GEN_TAC `y:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    REWRITE_TAC[NS_P55P53_PRESSURE_EQ] THEN
    MATCH_MP_TAC NS_P55P53_VELOCITY THEN EXISTS_TAC `d:real` THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(SUBST1_TAC o CONJUNCT1)] THEN
  MP_TAC(ISPECL [`h:real`; `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                 `Ps:num->real^2->real^1`; `N:num`; `d:real`; `z:real^(3,1)finite_sum`]
                NS_P55P53_RESID_POINT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                 `Ps:num->real^2->real^1`; `N:num`; `d:real`; `z:real^(3,1)finite_sum`]
                NS_P55P53_STRESS_SUM) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] NS_P55P53_RZ_AXIS)) THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                `N:num`; `z:real^(3,1)finite_sum`] NS_P55P53_BR_EQ) THEN
  MP_TAC(SPECL [`h:real`; `Us:num->real^2->real^1`; `Ps:num->real^2->real^1`;
                `N:num`; `z:real^(3,1)finite_sum`] NS_P55P53_GR_EQ) THEN
  MP_TAC(SPECL [`h:real`; `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                `Ps:num->real^2->real^1`; `N:num`; `z:real^(3,1)finite_sum`]
               NS_P55P53_AR_EQ) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
      X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[ns_sim_map] THEN
      MATCH_MP_TAC NS_P55P53_VM_DERIVS THEN
      EXISTS_TAC `{w:real^2 | --d < w$1 /\ abs(w$2) < &1}` THEN
      ASM_SIMP_TAC[NS_P55P53_OPEN_STRIP2] THEN
      REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT DISCH_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_SUB_COMPONENT; VECTOR_3] THEN
  MAP_EVERY UNDISCH_TAC
   [`ns_p55p53_aR h Fs Us Ps N z = ns_p55p53_LOr h Fs Us N z`;
    `ns_p55p53_gR h Us Ps N z -
     ns_qq h z rpow (--(&1 / &2 + h) - &1) *
     ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
       (\n. ns_p55_rz h Us Ps n (ns_XX h z) (ns_eta h z)) =
     ns_p55p53_LOz h Us Ps N z`;
    `ns_p55p53_bR h Fs Us N z -
     ns_qq h z rpow (--(&1 + h) - &1) *
     ns_p55p53_Ss (ns_qq h z rpow (&2 * h)) N
       (\n. ns_p55_rth h Fs Us n (ns_XX h z) (ns_eta h z)) =
     ns_p55p53_LOt h Fs Us N z`] THEN
  POP_ASSUM_LIST(K ALL_TAC) THEN REPEAT DISCH_TAC THEN
  REPEAT CONJ_TAC THEN REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_RING);;
(* Class membership of single and tail-sum fields.                          *)
let NS_P55P53_CL1 = prove
 (`!h e c a1 a2 k (g:real^2->real^1).
     &0 < h /\ h < &1 / &2 /\
     ns_p55p53_adm g /\ e <= c + &2 * h * &k + (&a1 + &a2) / &2
     ==> ns_p55p53_cl h e
           (\z. lift(fstcart z$1 pow a1 * fstcart z$2 pow a2 * ns_qq h z rpow c *
                     (ns_qq h z rpow (&2 * h)) pow k * drop(g(ns_sim_map h z))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55P53_CL_EQ THEN
  EXISTS_TAC `ns_p55p53_term h (c + ns_p55_lam h k) a1 a2 (g:real^2->real^1)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55P53_CL_TERM THEN ASM_REWRITE_TAC[ns_p55_lam] THEN
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    REWRITE_TAC[ns_p55p53_term] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `&0 < ns_qq h z` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_SIM_QQ_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[NS_P55P53_RPOW_LAM] THEN REAL_ARITH_TAC]);;

let NS_P55P53_CLH = prove
 (`!h e c a1 a2 N (a:num->real^2->real^1) (b:num->real^2->real^1).
     &0 < h /\ h < &1 / &2 /\
     (!i. i <= N ==> ns_p55p53_adm (a i) /\ ns_p55p53_adm (b i)) /\
     e <= c + &2 * h * (&N + &1) + (&a1 + &a2) / &2
     ==> ns_p55p53_cl h e
           (\z. lift(fstcart z$1 pow a1 * fstcart z$2 pow a2 * ns_qq h z rpow c *
                     ns_p55p53_Hs (ns_qq h z rpow (&2 * h)) N
                       (\i. drop(a i (ns_sim_map h z))) (\j. drop(b j (ns_sim_map h z)))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55P53_CL_EQ THEN
  EXISTS_TAC
   `\z:real^(3,1)finite_sum.
      vsum(0..N) (\i. vsum(0..N) (\j.
        lift(fstcart z$1 pow a1 * fstcart z$2 pow a2 * ns_qq h z rpow c *
             (if N < i + j
              then (ns_qq h z rpow (&2 * h)) pow (i + j) *
                   drop(drop((a:num->real^2->real^1) i (ns_sim_map h z)) %
                        (b:num->real^2->real^1) j (ns_sim_map h z))
              else &0))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55P53_CL_VSUM THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC NS_P55P53_CL_VSUM THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    ASM_CASES_TAC `N < i + (j:num)` THEN ASM_REWRITE_TAC[] THENL
     [MP_TAC(ISPECL [`h:real`; `e:real`; `c:real`; `a1:num`; `a2:num`; `i + j:num`;
                     `\w:real^2. drop((a:num->real^2->real^1) i w) % (b:num->real^2->real^1) j w`]
                    NS_P55P53_CL1) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[NS_P55P53_ADM_MUL; ETA_AX] THEN
        MATCH_MP_TAC REAL_LE_TRANS THEN
        EXISTS_TAC `c + &2 * h * (&N + &1) + (&a1 + &a2) / &2` THEN
        ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC(REAL_ARITH `x <= y ==> c + x + a <= c + y + a`) THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[REAL_OF_NUM_ADD] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
        REWRITE_TAC[REAL_MUL_ASSOC]];
      REWRITE_TAC[REAL_MUL_RZERO; LIFT_NUM; NS_P55P53_CL_ZERO]];
    X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    REWRITE_TAC[ns_p55p53_Hs; GSYM SUM_LMUL; LIFT_SUM; o_DEF] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN BETA_TAC THEN
    REWRITE_TAC[GSYM SUM_LMUL; LIFT_SUM; o_DEF] THEN
    MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN BETA_TAC THEN
    AP_TERM_TAC THEN REWRITE_TAC[DROP_CMUL] THEN
    COND_CASES_TAC THEN REAL_ARITH_TAC]);;
(* Combine three class facts cl A, cl B, cl C into cl (A + B - C).           *)
let NS_P55P53_CL_COMB3_TAC =
  FIRST_X_ASSUM(fun th3 -> FIRST_X_ASSUM(fun th2 -> FIRST_X_ASSUM(fun th1 ->
    let th = BETA_RULE(MATCH_MP NS_P55P53_CL_SUB
                (CONJ (MATCH_MP NS_P55P53_CL_ADD (CONJ th1 th2)) th3)) in
    MATCH_MP_TAC NS_P55P53_CL_EQ THEN EXISTS_TAC (rand(concl th)) THEN
    CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC])));;

(* Generalize all weighted-sum atoms Hs, Ss (merging alpha-variants), so    *)
(* that the ring normalizers see them as identical atoms.                    *)
let NS_P55P53_GEN_SUMS_TAC : tactic = fun (asl,w as g) ->
  let is_sumatom t =
    try let c = fst(dest_const(fst(strip_comb t))) in
        (c = "ns_p55p53_Hs" && length(snd(strip_comb t)) = 4) ||
        (c = "ns_p55p53_Ss" && length(snd(strip_comb t)) = 3) ||
        (c = "real_pow" && length(snd(strip_comb t)) = 2 &&
         not(is_numeral(last(snd(strip_comb t)))))
    with Failure _ -> false in
  let tms = find_terms is_sumatom w in
  let tms' = itlist (fun t acc -> if exists (aconv t) acc then acc else t::acc) tms [] in
  MAP_EVERY (fun t -> SPEC_TAC(t, genvar(type_of t))) tms' g;;

let NS_P55P53_CL_LOT = prove
 (`!h (Fs:num->real^2->real^1) (Us:num->real^2->real^1) N a1 a2 e.
     &0 < h /\ h < &1 / &8 /\
     (!n. ns_p55p53_adm (Fs n) /\ ns_p55p53_adm (Us n) /\
          ns_p55p53_adm (ns_p55_V0Xm h n (Us n))) /\
     e <= (--(&1 + h) - &1) + &2 * h * (&N + &1) + (&a1 + &a2) / &2
     ==> ns_p55p53_cl h e
           (\z. lift(fstcart z$1 pow a1 * fstcart z$2 pow a2 * ns_p55p53_LOt h Fs Us N z))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `h < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ns_p55p53_adm (\w:real^2. lift(w$1 * drop(partial_derivative 1
                                                  ((Fs:num->real^2->real^1) n) w) +
                                       drop(Fs n w)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPEC `n:num`) THEN NS_P55P53_ADM_TAC;
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`h:real`; `e:real`; `--(&1 + h) - &1`; `a1:num`; `a2:num`; `N:num`;
    `\n. ns_p55_V0Xm h n ((Us:num->real^2->real^1) n)`;
    `\j (w:real^2). lift(w$1 * drop(partial_derivative 1 ((Fs:num->real^2->real^1) j) w) +
                         drop(Fs j w))`] NS_P55P53_CLH)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`h:real`; `e:real`; `--(&1 + h) - &1`; `a1:num`; `a2:num`; `N:num`;
    `Us:num->real^2->real^1`;
    `\n (w:real^2). lift(ns_Zb h (--(&1 + h) + ns_p55_lam h n)
                                ((Fs:num->real^2->real^1) n) w)`] NS_P55P53_CLH)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[NS_P55P53_ADM_ZB]; DISCH_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`h:real`; `e:real`; `--(&1 + h) - &1`; `a1:num`; `a2:num`; `N + 1`;
    `\w:real^2. lift(ns_p55_Z2 h (--(&1 + h) + ns_p55_lam h N)
                                ((Fs:num->real^2->real^1) N) w)`] NS_P55P53_CL1)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_P55P53_ADM_Z2] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN ASM_REAL_ARITH_TAC;
    DISCH_TAC] THEN
  NS_P55P53_CL_COMB3_TAC THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  REWRITE_TAC[ns_p55p53_LOt; LIFT_DROP; NS_P55P53_SIMV] THEN
  REWRITE_TAC[GSYM LIFT_ADD; GSYM LIFT_SUB; LIFT_EQ] THEN
  NS_P55P53_GEN_SUMS_TAC THEN REPEAT GEN_TAC THEN CONV_TAC REAL_RING);;
let NS_P55P53_CL_LOZ = prove
 (`!h (Us:num->real^2->real^1) (Ps:num->real^2->real^1) N a1 a2 e.
     &0 < h /\ h < &1 / &8 /\
     (!n. ns_p55p53_adm (Us n) /\ ns_p55p53_adm (ns_p55_V0Xm h n (Us n))) /\
     e <= (--(&1 / &2 + h) - &1) + &2 * h * (&N + &1) + (&a1 + &a2) / &2
     ==> ns_p55p53_cl h e
           (\z. lift(fstcart z$1 pow a1 * fstcart z$2 pow a2 * ns_p55p53_LOz h Us Ps N z))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `h < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ns_p55p53_adm (\w:real^2. lift(w$1 * drop(partial_derivative 1
                                                  ((Us:num->real^2->real^1) n) w)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPEC `n:num`) THEN NS_P55P53_ADM_TAC;
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`h:real`; `e:real`; `--(&1 / &2 + h) - &1`; `a1:num`; `a2:num`; `N:num`;
    `\n. ns_p55_V0Xm h n ((Us:num->real^2->real^1) n)`;
    `\j (w:real^2). lift(w$1 * drop(partial_derivative 1 ((Us:num->real^2->real^1) j) w))`]
   NS_P55P53_CLH)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`h:real`; `e:real`; `--(&1 / &2 + h) - &1`; `a1:num`; `a2:num`; `N:num`;
    `Us:num->real^2->real^1`;
    `\n (w:real^2). lift(ns_Zb h (--(&1 / &2 + h) + ns_p55_lam h n)
                                ((Us:num->real^2->real^1) n) w)`] NS_P55P53_CLH)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[NS_P55P53_ADM_ZB]; DISCH_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`h:real`; `e:real`; `--(&1 / &2 + h) - &1`; `a1:num`; `a2:num`; `N + 1`;
    `\w:real^2. lift(ns_p55_Z2 h (--(&1 / &2 + h) + ns_p55_lam h N)
                                ((Us:num->real^2->real^1) N) w)`] NS_P55P53_CL1)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_P55P53_ADM_Z2] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN ASM_REAL_ARITH_TAC;
    DISCH_TAC] THEN
  NS_P55P53_CL_COMB3_TAC THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  REWRITE_TAC[ns_p55p53_LOz; LIFT_DROP; NS_P55P53_SIMV] THEN
  REWRITE_TAC[GSYM LIFT_ADD; GSYM LIFT_SUB; LIFT_EQ] THEN
  NS_P55P53_GEN_SUMS_TAC THEN REPEAT GEN_TAC THEN CONV_TAC REAL_RING);;

let NS_P55P53_CL_LOR = prove
 (`!h (Fs:num->real^2->real^1) (Us:num->real^2->real^1) N a1 a2 e.
     &0 < h /\ h < &1 / &8 /\
     (!n. ns_p55p53_adm (Fs n) /\ ns_p55p53_adm (Us n) /\
          ns_p55p53_adm (ns_p55_V0Xm h n (Us n))) /\
     e <= (--(&1 + &2 * h) - &1) + &2 * h * (&N + &1) + (&a1 + &a2) / &2
     ==> ns_p55p53_cl h e
           (\z. lift(fstcart z$1 pow a1 * fstcart z$2 pow a2 * ns_p55p53_LOr h Fs Us N z))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `h < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. ns_p55p53_adm (\w:real^2. lift(drop(partial_derivative 1
                                         (ns_p55_Vm h n ((Us:num->real^2->real^1) n)) w) -
                                       drop(ns_p55_V0Xm h n (Us n) w) / &2))`
  ASSUME_TAC THENL
   [GEN_TAC THEN FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPEC `n:num`) THEN
    SUBGOAL_THEN `ns_p55p53_adm (ns_p55_Vm h n ((Us:num->real^2->real^1) n))`
    ASSUME_TAC THENL [MATCH_MP_TAC NS_P55P53_ADM_VM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[real_div] THEN NS_P55P53_ADM_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_p55p53_adm (\w:real^2. lift(ns_p55_omega h (Us:num->real^2->real^1) N (w$1) (w$2)))`
  ASSUME_TAC THENL [MATCH_MP_TAC NS_P55P53_OMEGA_ADM THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`h:real`; `e:real`; `--(&1 + &2 * h) - &1`; `a1:num`; `a2:num`; `N:num`;
    `Fs:num->real^2->real^1`; `Fs:num->real^2->real^1`] NS_P55P53_CLH)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`h:real`; `e:real`; `--(&1 + &2 * h) - &1`; `a1:num`; `a2:num`; `N + 1`;
    `\w:real^2. lift(ns_p55_omega h (Us:num->real^2->real^1) N (w$1) (w$2))`]
   NS_P55P53_CL1)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN ASM_REAL_ARITH_TAC;
    DISCH_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`h:real`; `e:real`; `(--(&1 + &2 * h) - &1) + &2 * h`; `a1:num`; `a2:num`; `N:num`;
    `\n. ns_p55_V0Xm h n ((Us:num->real^2->real^1) n)`;
    `\j (w:real^2). lift(drop(partial_derivative 1
                               (ns_p55_Vm h j ((Us:num->real^2->real^1) j)) w) -
                         drop(ns_p55_V0Xm h j (Us j) w) / &2)`] NS_P55P53_CLH)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`h:real`; `e:real`; `(--(&1 + &2 * h) - &1) + &2 * h`; `a1:num`; `a2:num`; `N:num`;
    `Us:num->real^2->real^1`;
    `\n (w:real^2). lift(ns_Zb h (ns_p55_lam h n - &1)
                                (ns_p55_V0Xm h n ((Us:num->real^2->real^1) n)) w)`]
   NS_P55P53_CLH)) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[NS_P55P53_ADM_ZB] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`h:real`; `e:real`; `--(&1 + &2 * h) - &1`; `a1:num`; `a2:num`; `N + 2`;
    `\w:real^2. lift(ns_p55_Z2 h (ns_p55_lam h N - &1)
                       (ns_p55_V0Xm h N ((Us:num->real^2->real^1) N)) w)`] NS_P55P53_CL1)) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_P55P53_ADM_Z2] THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN ASM_REAL_ARITH_TAC;
    DISCH_TAC] THEN
  FIRST_X_ASSUM(fun t5 -> FIRST_X_ASSUM(fun t4 -> FIRST_X_ASSUM(fun t3 ->
    FIRST_X_ASSUM(fun t2 -> FIRST_X_ASSUM(fun t1 ->
    let cm c th = let args = snd(strip_comb(concl th)) in
                  let hh = el 0 args and ee = el 1 args in
                  MATCH_MP (ISPECL [hh; ee; c] NS_P55P53_CL_CMUL) th in
    let ad a b = MATCH_MP NS_P55P53_CL_ADD (CONJ a b) in
    let sb a b = MATCH_MP NS_P55P53_CL_SUB (CONJ a b) in
    let th = BETA_RULE(sb (ad (ad (ad (cm `--(&1)` t1) (cm `&1 / &2` t2))
                                  (cm `&1 / &2` t3)) (cm `&1 / &2` t4))
                          (cm `&1 / &2` t5)) in
    MATCH_MP_TAC NS_P55P53_CL_EQ THEN EXISTS_TAC (rand(concl th)) THEN
    CONJ_TAC THENL [ACCEPT_TAC th; ALL_TAC]))))) THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < ns_qq h z` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_SIM_QQ_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[RPOW_ADD] THEN
  REWRITE_TAC[ns_p55p53_LOr; LIFT_DROP; NS_P55P53_SIMV] THEN
  REWRITE_TAC[ns_pX; ns_sim_map] THEN
  REWRITE_TAC[GSYM LIFT_ADD; GSYM LIFT_SUB; GSYM LIFT_CMUL; LIFT_EQ] THEN
  NS_P55P53_GEN_SUMS_TAC THEN REPEAT GEN_TAC THEN CONV_TAC REAL_RING);;
let ns_p55p53_hypvars =
  [`h:real`; `lam:real`; `Xa:real`; `Xb:real`; `Xan:real`; `Xv:real`; `cinf:real`;
   `cpatch:real`; `p1:real`; `p2:real`; `m1:real`; `m2:real`; `Fp:real^2->real^1`;
   `U:real^2->real^1`; `Pi:real^2->real^1`; `Xm:real`; `Xp:real`;
   `Fi:num->real^2->real^1`; `Ui:num->real^2->real^1`; `Pin:num->real^2->real^1`;
   `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`; `Ps:num->real^2->real^1`];;

(* Each Cartesian component of the truncated slow residual is in the class *)
(* of weight 2h(N+1) - (3/2 + 2h).                                          *)
let NS_P55P53_FSLOW_CL = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi Xm Xp Fi Ui Pin
    (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1) N.
     ns_p55p53_hyp h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi Xm Xp
                   Fi Ui Pin Fs Us Ps
     ==> !k. 1 <= k /\ k <= 3
             ==> ns_p55p53_cl h (&2 * h * (&N + &1) - (&3 / &2 + &2 * h))
                   (\z. lift(ns_p55_Fslow
                      (\z. ns_p55_A h Us 0 z + vsum(1..N) (\j. ns_p55_A h Us j z))
                      (\z. ns_p55_B h Fs 0 z + vsum(1..N) (\j. ns_p55_B h Fs j z))
                      (\z. ns_p55_p h Ps 0 z + vsum(1..N) (\j. ns_p55_p h Ps j z))
                      (\z. ns_p55_Sth h Fs Us 0 z + vsum(1..N) (\j. ns_p55_Sth h Fs Us j z))
                      (\z. ns_p55_Sz h Us Ps 0 z + vsum(1..N) (\j. ns_p55_Sz h Us Ps j z))
                      z$k))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_P55P53_HYP_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!n. ns_p55p53_adm ((Fs:num->real^2->real^1) n) /\
        ns_p55p53_adm ((Us:num->real^2->real^1) n) /\
        ns_p55p53_adm (ns_p55_V0Xm h n (Us n))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `h < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `1 <= k /\ k <= 3 <=> k = 1 \/ k = 2 \/ k = 3`] THEN
  GEN_TAC THEN DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  MATCH_MP_TAC NS_P55P53_CL_EQ THENL
   [EXISTS_TAC
     `\z. lift(fstcart z$1 pow 1 * fstcart z$2 pow 0 * ns_p55p53_LOr h Fs Us N z) -
          lift(fstcart z$1 pow 0 * fstcart z$2 pow 1 * ns_p55p53_LOt h Fs Us N z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55P53_CL_SUB THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_P55P53_CL_LOR; MATCH_MP_TAC NS_P55P53_CL_LOT] THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC];
    EXISTS_TAC
     `\z. lift(fstcart z$1 pow 0 * fstcart z$2 pow 1 * ns_p55p53_LOr h Fs Us N z) +
          lift(fstcart z$1 pow 1 * fstcart z$2 pow 0 * ns_p55p53_LOt h Fs Us N z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55P53_CL_ADD THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_P55P53_CL_LOR; MATCH_MP_TAC NS_P55P53_CL_LOT] THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC];
    EXISTS_TAC
     `\z. lift(fstcart z$1 pow 0 * fstcart z$2 pow 0 * ns_p55p53_LOz h Us Ps N z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55P53_CL_LOZ THEN ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC]] THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  MP_TAC(ISPECL (ns_p55p53_hypvars @ [`N:num`; `z:real^(3,1)finite_sum`])
                NS_P55P53_EXPANSION) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[VECTOR_3; GSYM LIFT_SUB; GSYM LIFT_ADD; LIFT_EQ; real_pow; REAL_POW_1] THEN
  REAL_ARITH_TAC);;
(* From class membership of the three components to the derivative bound   *)
(* with the exponent loss of m derivatives.                                  *)
let NS_P55P53_CL_TO_BOUND = prove
 (`!h e (Fd:real^(3,1)finite_sum->real^3) Xmax m l.
     &0 < h /\ h < &1 / &8 /\
     (!k. 1 <= k /\ k <= 3 ==> ns_p55p53_cl h e (\z. lift(Fd z$k))) /\
     ALL (\i. 1 <= i /\ i <= 4) l /\ LENGTH l <= m
     ==> ?C. !z:real^(3,1)finite_sum.
               drop(sndcart z) < &1 /\ ns_qq h z <= &1 /\ ns_XX h z <= Xmax
               ==> norm(iterated_partial l Fd z) <= C * ns_qq h z rpow (e - &m)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`Fd:real^(3,1)finite_sum->real^3`; `l:num list`;
    `{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ns_qq h z <= &1 /\
                               ns_XX h z <= Xmax}`;
    `\z:real^(3,1)finite_sum. ns_qq h z rpow (e - &(LENGTH(l:num list)))`]
   NS_P55P53_VEC3_REGION_BOUND) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55P53_VEC3_SMOOTH_CL THEN
      MAP_EVERY EXISTS_TAC [`h:real`; `e:real`; `e:real`; `e:real`] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RPOW_POS_LE THEN
      MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC NS_SIM_QQ_POS THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55P53_CL_DERIV_BOUND_Q THEN
      ASM_SIMP_TAC[]];
    DISCH_THEN(X_CHOOSE_TAC `C:real`)] THEN
  EXISTS_TAC `abs C` THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  SUBGOAL_THEN `&0 < ns_qq h z` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_SIM_QQ_POS THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `abs C * ns_qq h z rpow (e - &(LENGTH(l:num list)))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC RPOW_MONO_INV THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= y ==> e - y <= e - x`) THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE]]);;
(* Conjunct (10), the finite residual (5.25): K = 3/2 + 2h + m.              *)
let NS_P55P53_P5_RESIDUAL = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi Xm Xp Fi Ui Pin
    (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1).
     ns_p55p53_hyp h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi Xm Xp
                   Fi Ui Pin Fs Us Ps
     ==> !Xmax m. ?K. !N l. ALL (\i. 1 <= i /\ i <= 4) l /\ LENGTH l <= m
                ==> ?C. !z:real^(3,1)finite_sum.
                          drop(sndcart z) < &1 /\ ns_qq h z <= &1 /\ ns_XX h z <= Xmax
                          ==> norm(iterated_partial l
                                (ns_p55_Fslow
                                   (\z. ns_p55_A h Us 0 z + vsum(1..N) (\j. ns_p55_A h Us j z))
                                   (\z. ns_p55_B h Fs 0 z + vsum(1..N) (\j. ns_p55_B h Fs j z))
                                   (\z. ns_p55_p h Ps 0 z + vsum(1..N) (\j. ns_p55_p h Ps j z))
                                   (\z. ns_p55_Sth h Fs Us 0 z + vsum(1..N) (\j. ns_p55_Sth h Fs Us j z))
                                   (\z. ns_p55_Sz h Us Ps 0 z + vsum(1..N) (\j. ns_p55_Sz h Us Ps j z)))
                                z) <=
                              C * ns_qq h z rpow (&2 * h * (&N + &1) - K)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_P55P53_HYP_FACTS) THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`Xmax:real`; `m:num`] THEN
  EXISTS_TAC `&3 / &2 + &2 * h + &m` THEN
  MAP_EVERY X_GEN_TAC [`N:num`; `l:num list`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&2 * h * (&N + &1) - (&3 / &2 + &2 * h + &m) =
    (&2 * h * (&N + &1) - (&3 / &2 + &2 * h)) - &m`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_P55P53_CL_TO_BOUND THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(ACCEPT_TAC o SPEC `N:num` o MATCH_MP NS_P55P53_FSLOW_CL));;

(* ------------------------------------------------------------------------- *)
(* Conjunct (11): the leading slow residual vanishes for X >= Xb.           *)
(* ------------------------------------------------------------------------- *)

(* A profile vanishing on an open set has vanishing jets and T, Z, Z2 there. *)
let NS_P55P53_VANISH = prove
 (`!(g:real^2->real^1) O w.
     open O /\ (!y. y IN O ==> g y = vec 0) /\ w IN O
     ==> drop(g w) = &0 /\
         (!i. drop(partial_derivative i g w) = &0) /\
         (!i j. drop(partial_derivative i (partial_derivative j g) w) = &0) /\
         (!h b. ns_Tb h b g w = &0) /\ (!h b. ns_Zb h b g w = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!l. iterated_partial l (g:real^2->real^1) w = vec 0` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_P55P53_ITERATED_PARTIAL_LOCAL_ZERO THEN
    EXISTS_TAC `O:real^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `drop((g:real^2->real^1) w) = &0 /\ (!i. drop(partial_derivative i g w) = &0) /\
    (!i j. drop(partial_derivative i (partial_derivative j g) w) = &0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `[]:num list`);
      FIRST_X_ASSUM(MP_TAC o SPEC `[i]:num list`);
      FIRST_X_ASSUM(MP_TAC o SPEC `[i; j]:num list`)] THEN
    REWRITE_TAC[iterated_partial] THEN SIMP_TAC[DROP_VEC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_Tb; ns_Zb] THEN REAL_ARITH_TAC);;

let NS_P55P53_VANISH_Z2 = prove
 (`!(g:real^2->real^1) O w h b.
     open O /\ (!y. y IN O ==> g y = vec 0) /\ w IN O
     ==> ns_p55_Z2 h b g w = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_p55_Z2] THEN
  MP_TAC(ISPECL [`\w:real^2. lift(ns_Zb h b (g:real^2->real^1) w)`; `O:real^2->bool`;
                 `w:real^2`] NS_P55P53_VANISH) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN REWRITE_TAC[GSYM LIFT_NUM; LIFT_EQ] THEN
    MP_TAC(ISPECL [`g:real^2->real^1`; `O:real^2->bool`; `y:real^2`] NS_P55P53_VANISH) THEN
    ASM_SIMP_TAC[];
    SIMP_TAC[]]);;

(* The tail double sums vanish for N = 0.                                    *)
let NS_P55P53_HS_0 = prove
 (`!Q (a:num->real) b. ns_p55p53_Hs Q 0 a b = &0`,
  REWRITE_TAC[ns_p55p53_Hs; SUM_SING_NUMSEG; ADD_CLAUSES; LT_REFL]);;
(* Every profile point (X, eta), X >= 0, |eta| < 1, is a similarity point.   *)
let NS_P55P53_SIM_ONTO = prove
 (`!h X eta. &0 < h /\ h < &1 / &2 /\ &0 <= X /\ abs eta < &1
     ==> ?z:real^(3,1)finite_sum. drop(sndcart z) < &1 /\ ns_sim_map h z = vector[X; eta]`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `q0 = inv(&1 - eta pow 2)` THEN
  SUBGOAL_THEN `&0 < &1 - eta pow 2` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_SUB_LT; ABS_SQUARE_LT_1] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < q0 /\ q0 * (&1 - eta pow 2) = &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q0" THEN ASM_SIMP_TAC[REAL_LT_INV_EQ; REAL_MUL_LINV; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `q0 rpow (&1 / &2 - h) * q0 rpow (&1 / &2 - h) * q0 rpow (&2 * h) = q0 /\
    q0 rpow (&1 / &2 - h) * q0 rpow (--(&1 / &2 - h)) = &1`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN
    REWRITE_TAC[REAL_ARITH `a + a + &2 * h = (&2 * a + &2 * h)`] THEN
    REWRITE_TAC[REAL_ARITH `&2 * (&1 / &2 - h) + &2 * h = &1`;
                REAL_ARITH `a + --a = &0`; RPOW_0] THEN
    REWRITE_TAC[RPOW_POW; REAL_POW_1];
    ALL_TAC] THEN
  EXISTS_TAC `pastecart (vector[sqrt(&2 * q0 * X); &0; eta * q0 rpow (&1 / &2 - h)]:real^3)
                        (lift(&0)):real^(3,1)finite_sum` THEN
  REWRITE_TAC[SNDCART_PASTECART; LIFT_DROP; REAL_LT_01] THEN
  SUBGOAL_THEN
   `ns_qq h (pastecart (vector[sqrt(&2 * q0 * X); &0; eta * q0 rpow (&1 / &2 - h)]:real^3)
                       (lift(&0)):real^(3,1)finite_sum) = q0`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_qq; FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_3; LIFT_DROP;
                REAL_SUB_RZERO] THEN
    MATCH_MP_TAC NS_Q_UNIQUE THEN ASM_REWRITE_TAC[REAL_LT_01] THEN
    UNDISCH_TAC `q0 rpow (&1 / &2 - h) * q0 rpow (&1 / &2 - h) * q0 rpow (&2 * h) = q0` THEN
    UNDISCH_TAC `q0 * (&1 - eta pow 2) = &1` THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_sim_map; ns_XX; ns_eta; ns_rr2; FSTCART_PASTECART; VECTOR_3] THEN
  SUBGOAL_THEN `sqrt(&2 * q0 * X) pow 2 = &2 * q0 * X` SUBST1_TAC THENL
   [MATCH_MP_TAC SQRT_POW_2 THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `&0 pow 2 = &0`; REAL_ADD_RID] THEN
  AP_TERM_TAC THEN BINOP_TAC THENL
   [UNDISCH_TAC `&0 < q0` THEN CONV_TAC REAL_FIELD;
    REWRITE_TAC[CONS_11] THEN
    UNDISCH_TAC `q0 rpow (&1 / &2 - h) * q0 rpow (--(&1 / &2 - h)) = &1` THEN
    CONV_TAC REAL_RING]);;

let NS_P55P53_LP_HEAT = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> (!X eta. Xb <= X /\ abs eta < &1
                  ==> ns_profE Fp X eta =
                      cinf * X rpow (--(&1 / &2 + h)) * ns_heat_H h (&2 * ns_dd eta / X)) /\
         (!X eta. Xv <= X /\ abs eta < &1
                  ==> ns_pv U X eta = &0 /\ ns_profV0 h U X eta = &0)`,
  REWRITE_TAC[ns_leading_profiles] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[]);;

(* Beyond Xb the leading swirl field in w-space depends on rho and t only. *)
let NS_P55P53_HEAT_W = prove
 (`!h Xb cinf (Fp:real^2->real^1) (w:real^3).
     &0 < h /\ h < &1 / &2 /\ &0 < Xb /\
     (!X eta. Xb <= X /\ abs eta < &1
              ==> ns_profE Fp X eta =
                  cinf * X rpow (--(&1 / &2 + h)) * ns_heat_H h (&2 * ns_dd eta / X)) /\
     w$3 < &1 /\ Xb <= ns_w_X h w /\ abs(ns_w_eta h w) < &1
     ==> ns_w_q h w rpow (--(&1 + h)) * drop(ns_w_prof h Fp w) =
         cinf / sqrt(&2) * (w$1 / &2) rpow (--(&1 + h)) *
         ns_heat_H h (&4 * (&1 - w$3) / w$1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_w_q h w` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P42_WQ_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_w_X h w` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `w$1 = &2 * ns_w_q h w * ns_w_X h w` ASSUME_TAC THENL
   [REWRITE_TAC[ns_w_X] THEN UNDISCH_TAC `&0 < ns_w_q h w` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_w_q h w - (w:real^3)$2 pow 2 * ns_w_q h w rpow (&2 * h) = &1 - w$3`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_w_q] THEN
    MP_TAC(SPECL [`h:real`; `(w:real^3)$2`; `&1 - (w:real^3)$3`] NS_Q_ROOT) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_w_eta h w pow 2 = (w:real^3)$2 pow 2 * ns_w_q h w rpow (&2 * h - &1)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_w_eta; REAL_POW_MUL] THEN ASM_SIMP_TAC[NS_SIM_RPOW_D_SQ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_w_q h w rpow (&2 * h) = ns_w_q h w rpow (&2 * h - &1) * ns_w_q h w`
  ASSUME_TAC THENL [MATCH_MP_TAC NS_SIM_RPOW_SUC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `&2 * ns_dd (ns_w_eta h w) / ns_w_X h w = &4 * (&1 - (w:real^3)$3) / w$1`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_dd] THEN
    UNDISCH_TAC `ns_w_q h w - (w:real^3)$2 pow 2 * ns_w_q h w rpow (&2 * h) = &1 - w$3` THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MAP_EVERY UNDISCH_TAC [`&0 < ns_w_q h w`; `&0 < ns_w_X h w`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `drop(ns_w_prof h Fp w) =
    cinf * ns_w_X h w rpow (--(&1 / &2 + h)) *
    ns_heat_H h (&4 * (&1 - (w:real^3)$3) / w$1) / sqrt(&2 * ns_w_X h w)`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`ns_w_X h w`; `ns_w_eta h w`] o
      check (fun th -> can (find_term ((=) `ns_heat_H`)) (concl th) && is_forall(concl th))) THEN
    ASM_REWRITE_TAC[ns_profE; ns_pv; ns_w_prof] THEN
    SUBGOAL_THEN `&0 < sqrt(&2 * ns_w_X h w)` MP_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_w_X h w rpow (--(&1 / &2 + h)) = ns_w_X h w rpow (--(&1 + h)) * sqrt(ns_w_X h w) /\
    sqrt(&2 * ns_w_X h w) = sqrt(&2) * sqrt(ns_w_X h w) /\
    ((w:real^3)$1 / &2) rpow (--(&1 + h)) =
    ns_w_q h w rpow (--(&1 + h)) * ns_w_X h w rpow (--(&1 + h)) /\
    &0 < sqrt(ns_w_X h w) /\ &0 < sqrt(&2)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[GSYM RPOW_SQRT; REAL_LT_IMP_LE; GSYM RPOW_ADD] THEN
      AP_TERM_TAC THEN REAL_ARITH_TAC;
      REWRITE_TAC[SQRT_MUL];
      REWRITE_TAC[GSYM RPOW_MUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POS_LT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SQRT_POS_LT THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC [`&0 < sqrt(ns_w_X h w)`; `&0 < sqrt(&2)`] THEN
  CONV_TAC REAL_FIELD);;
(* Beyond Xb the axial derivatives of the leading swirl vanish:            *)
(* Z^[2] of the heat profile is zero (x3-independence of the heat swirl).   *)
let NS_P55P53_HEAT_Z2 = prove
 (`!h Xb cinf (Fp:real^2->real^1) d d'.
     &0 < h /\ h < &1 / &2 /\ &0 < Xb /\ &0 < d /\ &0 < d' /\
     smooth_map_on {w:real^2 | --d < w$1 /\ abs(w$2) < &1} Fp /\
     smooth_map_on {w:real^2 | --d' < w$1 /\ abs(w$2) < &1}
                   (\w. lift(ns_p55_Z2 h (--(&1 + h)) Fp w)) /\
     (!X eta. Xb <= X /\ abs eta < &1
              ==> ns_profE Fp X eta =
                  cinf * X rpow (--(&1 / &2 + h)) * ns_heat_H h (&2 * ns_dd eta / X))
     ==> !X eta. Xb <= X /\ abs eta < &1
                 ==> ns_p55_Z2 h (--(&1 + h)) Fp (vector[X; eta]) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `S0 = {w:real^2 | --d < w$1 /\ abs(w$2) < &1}` THEN
  ABBREV_TAC `Vb = {w:real^2 | Xb < w$1 /\ abs(w$2) < &1}` THEN
  ABBREV_TAC
   `g = \w:real^3. lift(ns_w_q h w rpow (--(&1 + h)) * drop(ns_w_prof h (Fp:real^2->real^1) w))` THEN
  ABBREV_TAC `O = {w:real^3 | w$3 < &1 /\ vector[ns_w_X h w; ns_w_eta h w] IN (Vb:real^2->bool)}` THEN
  SUBGOAL_THEN `open (S0:real^2->bool) /\ open (Vb:real^2->bool) /\ Vb SUBSET S0 /\
                (!w:real^2. w IN S0 ==> abs(w$2) < &1)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["S0"; "Vb"] THEN
    REWRITE_TAC[NS_P55P53_OPEN_STRIP2; SUBSET; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `open (O:real^3->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "O" THEN MATCH_MP_TAC NS_P42_WDOM_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^3. w IN O ==> (g:real^3->real^1) differentiable at w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `{w:real^3 | w$3 < &1 /\ vector[ns_w_X h w; ns_w_eta h w] IN (S0:real^2->bool)}` THEN
    ASM_SIMP_TAC[NS_P42_WDOM_OPEN] THEN CONJ_TAC THENL
     [EXPAND_TAC "g" THEN MATCH_MP_TAC NS_P42_WPROF_SMOOTH THEN ASM_REWRITE_TAC[];
      UNDISCH_TAC `(w:real^3) IN O` THEN EXPAND_TAC "O" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:real^3. w IN O
               ==> drop((g:real^3->real^1) w) =
                   cinf / sqrt(&2) * (w$1 / &2) rpow (--(&1 + h)) *
                   ns_heat_H h (&4 * (&1 - w$3) / w$1)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:real^3` THEN EXPAND_TAC "O" THEN EXPAND_TAC "Vb" THEN
    REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN STRIP_TAC THEN
    EXPAND_TAC "g" THEN REWRITE_TAC[LIFT_DROP] THEN
    MATCH_MP_TAC NS_P55P53_HEAT_W THEN EXISTS_TAC `Xb:real` THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^3. w IN O ==> partial_derivative 2 (g:real^3->real^1) w = vec 0`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:real^3` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM LIFT_NUM] THEN MATCH_MP_TAC NS_SIM_PD_LINE THEN
    ASM_SIMP_TAC[] THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [OPEN_CONTAINS_BALL]) THEN
    DISCH_THEN(MP_TAC o SPEC `w:real^3`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    EXISTS_TAC `\s:real. drop((g:real^3->real^1) w)` THEN EXISTS_TAC `e:real` THEN
    ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN
    X_GEN_TAC `s:real` THEN DISCH_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN `(w + s % basis 2:real^3) IN O` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      REWRITE_TAC[IN_BALL; dist; VECTOR_ARITH `w - (w + x:real^3) = --x`; NORM_NEG;
                  NORM_MUL] THEN
      SIMP_TAC[NORM_BASIS; DIMINDEX_3; ARITH] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[] THEN
    SIMP_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; BASIS_COMPONENT; DIMINDEX_3;
             ARITH] THEN
    REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:real^3. w IN O ==> partial_derivative 2 (partial_derivative 2 (g:real^3->real^1)) w = vec 0`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:real^3` THEN DISCH_TAC THEN
    TRANS_TAC EQ_TRANS `partial_derivative 2 (\w:real^3. vec 0:real^1) w` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `O:real^3->bool` THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[PARTIAL_DERIVATIVE_CONST]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X eta. Xb < X /\ abs eta < &1
            ==> ns_p55_Z2 h (--(&1 + h)) (Fp:real^2->real^1) (vector[X; eta]) = &0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`h:real`; `X:real`; `eta:real`] NS_P55P53_SIM_ONTO) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `z:real^(3,1)finite_sum` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `ns_sim_map h z IN (Vb:real^2->bool)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "Vb" THEN ASM_REWRITE_TAC[IN_ELIM_THM; VECTOR_2];
      ALL_TAC] THEN
    UNDISCH_TAC `ns_sim_map h z = vector[X; eta]` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL [`h:real`; `--(&1 + h)`; `S0:real^2->bool`; `Fp:real^2->real^1`;
                   `z:real^(3,1)finite_sum`] NS_P55P53_WPROF_PD22) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ns_cyl_map z IN (O:real^3->bool)` ASSUME_TAC THENL
     [EXPAND_TAC "O" THEN REWRITE_TAC[NS_P42_CYL_IN_WDOM] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[ns_pd] THEN
    UNDISCH_TAC `!w:real^3. w IN O ==> partial_derivative 2 (partial_derivative 2 (g:real^3->real^1)) w = vec 0` THEN
    EXPAND_TAC "g" THEN DISCH_THEN(MP_TAC o SPEC `ns_cyl_map z`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[DROP_VEC] THEN
    SUBGOAL_THEN `&0 < ns_qq h z rpow ((--(&1 + h) - (&1 / &2 - h)) - (&1 / &2 - h))`
    MP_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LT THEN MATCH_MP_TAC NS_SIM_QQ_POS THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `Xb < X` THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(X:real) = Xb` SUBST_ALL_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`\w:real^2. lift(ns_p55_Z2 h (--(&1 + h)) (Fp:real^2->real^1) w)`;
                 `{w:real^2 | --d' < w$1 /\ abs(w$2) < &1}`; `Xb:real`;
                 `vector[Xb; eta]:real^2`; `[]:num list`] NS_P55P53_EDGE_ZERO_R) THEN
  REWRITE_TAC[iterated_partial; GSYM LIFT_NUM; LIFT_EQ] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[NS_P55P53_OPEN_STRIP2; IN_ELIM_THM; VECTOR_2] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `y:real^2` THEN STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM NS_P55P53_VEC2_ETA] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;
(* Beyond Xv the leading axial profile and its radial velocity vanish.      *)
let NS_P55P53_U_ZERO = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) w.
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\
     Xv < w$1 /\ abs(w$2) < &1
     ==> U w = vec 0 /\ ns_p55_V0Xm h 0 U w = vec 0 /\ ns_p55_Vm h 0 U w = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_P55P53_LP_BASIC) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP NS_P55P53_LP_HEAT) THEN
  DISCH_THEN(MP_TAC o SPECL [`(w:real^2)$1`; `(w:real^2)$2`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `ns_p55_V0X h 0 U ((w:real^2)$1) (w$2) = &0` ASSUME_TAC THENL
   [REWRITE_TAC[NS_P55P53_V0X_0] THEN
    SUBGOAL_THEN `&0 < ns_Lh h ((w:real^2)$2) /\ &0 < w$1` MP_TAC THENL
     [CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      REWRITE_TAC[ns_Lh] THEN MATCH_MP_TAC NS_P55P53_LH_POS2 THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `ns_profV0 h U ((w:real^2)$1) (w$2) = &0` THEN
    REWRITE_TAC[ns_profV0X; ns_profV0] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_p55_V0Xm; ns_p55_Vm; REAL_MUL_RZERO; LIFT_NUM] THEN
  ONCE_REWRITE_TAC[GSYM NS_P55P53_VEC2_ETA] THEN
  REWRITE_TAC[GSYM DROP_EQ; DROP_VEC] THEN
  UNDISCH_TAC `ns_pv U ((w:real^2)$1) (w$2) = &0` THEN REWRITE_TAC[ns_pv; VECTOR_2]);;
let NS_P55P53_TRUNC0 = prove
 (`!(g:num->A->real^N). (\z. g 0 z + vsum(1..0) (\j. g j z)) = g 0`,
  GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  SIMP_TAC[VSUM_TRIV_NUMSEG; ARITH_RULE `0 < 1`; VECTOR_ADD_RID]);;

(* Conjunct (11): the leading slow residual vanishes for X >= Xb.           *)
let NS_P55P53_P6_EXTERIOR = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi Xm Xp Fi Ui Pin
    (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1).
     ns_p55p53_hyp h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi Xm Xp
                   Fi Ui Pin Fs Us Ps
     ==> !z:real^(3,1)finite_sum.
           drop(sndcart z) < &1 /\ Xb <= ns_XX h z
           ==> ns_p55_Fslow (ns_p55_A h Us 0) (ns_p55_B h Fs 0) (ns_p55_p h Ps 0)
                            (ns_p55_Sth h Fs Us 0) (ns_p55_Sz h Us Ps 0) z = vec 0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ns_p55p53_hyp]) THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_P55P53_HYP_FACTS) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_P55P53_LP_BASIC) THEN STRIP_TAC THEN
  SUBGOAL_THEN `h < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_eta h z) < &1 /\ &0 <= ns_XX h z` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC NS_SIM_ETA_X_BOUNDS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL (ns_p55p53_hypvars @ [`0`; `z:real^(3,1)finite_sum`])
                NS_P55P53_EXPANSION) THEN
  ASM_REWRITE_TAC[NS_P55P53_TRUNC0; ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC `Ov = {w:real^2 | Xv < w$1 /\ abs(w$2) < &1}` THEN
  SUBGOAL_THEN
   `open (Ov:real^2->bool) /\ ns_sim_map h z IN Ov /\
    vector[ns_XX h z; ns_eta h z] IN Ov /\
    (!w. w IN Ov ==> (U:real^2->real^1) w = vec 0) /\
    (!w. w IN Ov ==> ns_p55_V0Xm h 0 (U:real^2->real^1) w = vec 0) /\
    (!w. w IN Ov ==> ns_p55_Vm h 0 (U:real^2->real^1) w = vec 0)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!w:real^2. w IN Ov
                 ==> (U:real^2->real^1) w = vec 0 /\ ns_p55_V0Xm h 0 U w = vec 0 /\
                     ns_p55_Vm h 0 U w = vec 0`
    MP_TAC THENL
     [EXPAND_TAC "Ov" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN MATCH_MP_TAC NS_P55P53_U_ZERO THEN
      MAP_EVERY EXISTS_TAC [`lam:real`; `Xa:real`; `Xb:real`; `Xan:real`; `Xv:real`;
                            `cinf:real`; `cpatch:real`; `p1:real`; `p2:real`; `m1:real`;
                            `m2:real`; `Fp:real^2->real^1`; `Pi:real^2->real^1`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
    EXPAND_TAC "Ov" THEN
    REWRITE_TAC[NS_P55P53_OPEN_STRIP2; IN_ELIM_THM; NS_P55P53_SIMV; VECTOR_2] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`U:real^2->real^1`; `Ov:real^2->bool`;
                 `vector[ns_XX h z; ns_eta h z]:real^2`] NS_P55P53_VANISH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`ns_p55_V0Xm h 0 (U:real^2->real^1)`; `Ov:real^2->bool`;
                 `vector[ns_XX h z; ns_eta h z]:real^2`] NS_P55P53_VANISH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`ns_p55_Vm h 0 (U:real^2->real^1)`; `Ov:real^2->bool`;
                 `vector[ns_XX h z; ns_eta h z]:real^2`] NS_P55P53_VANISH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ns_p55_Z2 h (--(&1 / &2 + h)) (U:real^2->real^1) (ns_sim_map h z) = &0 /\
    ns_p55_Z2 h (&0 - &1) (ns_p55_V0Xm h 0 (U:real^2->real^1)) (ns_sim_map h z) = &0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_P55P53_VANISH_Z2 THEN
    EXISTS_TAC `Ov:real^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_p55_Z2 h (--(&1 + h)) (Fp:real^2->real^1) (ns_sim_map h z) = &0`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `0` o check (fun th ->
      can (find_term ((=) `ns_p55p53_adm`)) (concl th) && is_forall(concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPEC `Fp:real^2->real^1` NS_P55P53_ADM_SMOOTH) THEN
    MP_TAC(ISPEC `\w:real^2. lift(ns_p55_Z2 h (--(&1 + h)) (Fp:real^2->real^1) w)`
                 NS_P55P53_ADM_SMOOTH) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC NS_P55P53_ADM_Z2 THEN ASM_REWRITE_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `d':real` STRIP_ASSUME_TAC)] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
    REWRITE_TAC[ns_sim_map] THEN
    MP_TAC(ISPECL [`h:real`; `Xb:real`; `cinf:real`; `Fp:real^2->real^1`; `d:real`; `d':real`]
                  NS_P55P53_HEAT_Z2) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      FIRST_ASSUM(ACCEPT_TAC o CONJUNCT1 o MATCH_MP NS_P55P53_LP_HEAT);
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_p55_omega h (Us:num->real^2->real^1) 0 (ns_XX h z) (ns_eta h z) = &0`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_p55_omega; SUM_SING_NUMSEG; SUB_REFL; NS_P55P53_LAM_0] THEN
    REWRITE_TAC[ns_pX; ns_p55_pXX; ns_pv] THEN
    SUBGOAL_THEN `ns_p55_V0X h 0 (U:real^2->real^1) (ns_XX h z) (ns_eta h z) = &0`
    ASSUME_TAC THENL
     [UNDISCH_TAC `drop(ns_p55_V0Xm h 0 (U:real^2->real^1)
                          (vector[ns_XX h z; ns_eta h z])) = &0` THEN
      REWRITE_TAC[ns_p55_V0Xm; LIFT_DROP; VECTOR_2];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_p55p53_LOr; ns_p55p53_LOt; ns_p55p53_LOz; NS_P55P53_HS_0;
              NS_P55P53_LAM_0; REAL_ADD_RID] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VEC_COMPONENT] THEN
  REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f16: Proposition 5.3 (NS_PROP_5_3), assembled from the sequence  *)
(* construction NS_P55P53_SEQUENCE and the conjunct lemmas P1-P7.            *)
(* ========================================================================= *)

let NS_PROP_5_3 = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\
     ns_p55_uniform_collar h Xan Fp U Pi /\ ns_p55_terminal h Xa Xb cinf Fp U Pi
     ==> ?Xm Xp a (Fi:num->real^2->real^1) (Ui:num->real^2->real^1)
          (Pin:num->real^2->real^1) (Fs:num->real^2->real^1)
          (Us:num->real^2->real^1) (Ps:num->real^2->real^1).
           Fi 0 = Fp /\ Ui 0 = U /\ Pin 0 = Pi /\ ns_p55_inner h Xa Xan a Fi Ui Pin /\
           Xa < Xm /\ Xm < a pow 2 /\ Xv <= Xp /\ Xp < Xb /\
           Fs 0 = Fp /\ Us 0 = U /\ Ps 0 = Pi /\
           (!n. 1 <= n
                ==> ns_p55_final h p2 Xm Xp Fi Ui Pin Fs Us Ps n /\
                    ns_p55_fstress h Xa Xb Fp U Pi Xm Xp Fs Us Ps n) /\
           (!X eta. &0 < X /\ abs eta < &1
                    ==> ns_p55_Tth h Fs Us 0 X eta = ns_profT0th h Fp U X eta /\
                        ns_p55_Tz h Us Ps 0 X eta = ns_profT0z h Fp U Pi X eta) /\
           (!n. smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_A h Us n) /\
                smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_B h Fs n) /\
                smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_p h Ps n) /\
                smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_Sth h Fs Us n) /\
                smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns_p55_Sz h Us Ps n)) /\
           (!n (z:real^(3,1)finite_sum).
                drop(sndcart z) < &1 ==> ns_curl (ns_p55_A h Us n) z = ns_p55_umer h Us n z) /\
           (!n l. 1 <= n /\ ALL (\i. 1 <= i /\ i <= 4) l
                  ==> ?C. !z:real^(3,1)finite_sum.
                            drop(sndcart z) < &1 /\ ns_qq h z < &1
                            ==> norm(iterated_partial l (ns_p55_A h Us n) z) <=
                                C * ns_qq h z rpow (ns_p55_lam h n - (&1 + &2 * h + &(LENGTH l))) /\
                                norm(iterated_partial l (ns_p55_B h Fs n) z) <=
                                C * ns_qq h z rpow (ns_p55_lam h n - (&1 + &2 * h + &(LENGTH l))) /\
                                norm(iterated_partial l (ns_p55_p h Ps n) z) <=
                                C * ns_qq h z rpow (ns_p55_lam h n - (&1 + &2 * h + &(LENGTH l))) /\
                                norm(iterated_partial l (ns_p55_Sth h Fs Us n) z) <=
                                C * ns_qq h z rpow (ns_p55_lam h n - (&1 + &2 * h + &(LENGTH l))) /\
                                norm(iterated_partial l (ns_p55_Sz h Us Ps n) z) <=
                                C * ns_qq h z rpow (ns_p55_lam h n - (&1 + &2 * h + &(LENGTH l)))) /\
           (!Xmax l. ALL (\i. 1 <= i /\ i <= 4) l
                     ==> ?C K. !z:real^(3,1)finite_sum.
                                 drop(sndcart z) < &1 /\ ns_qq h z < &1 /\ ns_XX h z < Xmax
                                 ==> norm(iterated_partial l (ns_p55_A h Us 0) z) <=
                                     C * ns_qq h z rpow (--K) /\
                                     norm(iterated_partial l (ns_p55_B h Fs 0) z) <=
                                     C * ns_qq h z rpow (--K) /\
                                     norm(iterated_partial l (ns_p55_p h Ps 0) z) <=
                                     C * ns_qq h z rpow (--K) /\
                                     norm(iterated_partial l (ns_p55_Sth h Fs Us 0) z) <=
                                     C * ns_qq h z rpow (--K) /\
                                     norm(iterated_partial l (ns_p55_Sz h Us Ps 0) z) <=
                                     C * ns_qq h z rpow (--K)) /\
           (!Xmax m. ?K. !N l. ALL (\i. 1 <= i /\ i <= 4) l /\ LENGTH l <= m
                ==> ?C. !z:real^(3,1)finite_sum.
                          drop(sndcart z) < &1 /\ ns_qq h z <= &1 /\ ns_XX h z <= Xmax
                          ==> norm(iterated_partial l
                                (ns_p55_Fslow
                                   (\z. ns_p55_A h Us 0 z + vsum(1..N) (\j. ns_p55_A h Us j z))
                                   (\z. ns_p55_B h Fs 0 z + vsum(1..N) (\j. ns_p55_B h Fs j z))
                                   (\z. ns_p55_p h Ps 0 z + vsum(1..N) (\j. ns_p55_p h Ps j z))
                                   (\z. ns_p55_Sth h Fs Us 0 z + vsum(1..N) (\j. ns_p55_Sth h Fs Us j z))
                                   (\z. ns_p55_Sz h Us Ps 0 z + vsum(1..N) (\j. ns_p55_Sz h Us Ps j z)))
                                z) <=
                              C * ns_qq h z rpow (&2 * h * (&N + &1) - K)) /\
           (!z:real^(3,1)finite_sum.
                drop(sndcart z) < &1 /\ Xb <= ns_XX h z
                ==> ns_p55_Fslow (ns_p55_A h Us 0) (ns_p55_B h Fs 0) (ns_p55_p h Ps 0)
                                 (ns_p55_Sth h Fs Us 0) (ns_p55_Sz h Us Ps 0) z = vec 0) /\
           (!n K0 c c' l.
                compact K0 /\ &0 < c /\ c <= c' /\ ALL (\i. 1 <= i /\ i <= 4) l
                ==> ?M. !z:real^(3,1)finite_sum.
                          drop(sndcart z) < &1 /\ fstcart z IN K0 /\
                          c <= ns_qq h z /\ ns_qq h z <= c'
                          ==> norm(iterated_partial l (ns_p55_A h Us n) z) <= M /\
                              norm(iterated_partial l (ns_p55_B h Fs n) z) <= M /\
                              norm(iterated_partial l (ns_p55_p h Ps n) z) <= M /\
                              norm(iterated_partial l (ns_p55_Sth h Fs Us n) z) <= M /\
                              norm(iterated_partial l (ns_p55_Sz h Us Ps n) z) <= M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `lam:real`; `Xa:real`; `Xb:real`; `Xan:real`; `Xv:real`;
                 `cinf:real`; `cpatch:real`; `p1:real`; `p2:real`; `m1:real`; `m2:real`;
                 `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`]
                NS_P55P53_SEQUENCE) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_p55p53_hyp h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi Xm Xp
                  Fi Ui Pin Fs Us Ps`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[ns_p55p53_hyp]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_P55P53_HYP_FACTS) THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   (replicate (FIRST_ASSUM ACCEPT_TAC) 12 @
    [MP_TAC(ISPECL [`h:real`; `lam:real`; `Xa:real`; `Xb:real`; `Xan:real`; `Xv:real`;
                    `cinf:real`; `cpatch:real`; `p1:real`; `p2:real`; `m1:real`; `m2:real`;
                    `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`;
                    `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                    `Ps:num->real^2->real^1`] NS_P55P53_T0_IDENTITY) THEN
     ASM_REWRITE_TAC[];
     MP_TAC(ISPECL ns_p55p53_hypvars NS_P55P53_P1_SMOOTH) THEN ASM_REWRITE_TAC[];
     MAP_EVERY X_GEN_TAC [`n:num`; `z:real^(3,1)finite_sum`] THEN DISCH_TAC THEN
     FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o check (fun th ->
       can (find_term ((=) `ns_p55p53_adm`)) (concl th) && is_forall(concl th))) THEN
     STRIP_TAC THEN
     MP_TAC(ISPEC `(Us:num->real^2->real^1) n` NS_P55P53_ADM_SMOOTH) THEN
     ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
     MP_TAC(ISPECL [`h:real`; `Us:num->real^2->real^1`; `n:num`; `d:real`]
                   NS_P55P53_P2_CURL) THEN
     ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
     DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
     MP_TAC(ISPECL ns_p55p53_hypvars NS_P55P53_P3_INCREMENTS) THEN ASM_REWRITE_TAC[];
     MP_TAC(ISPECL ns_p55p53_hypvars NS_P55P53_P4_BASE) THEN ASM_REWRITE_TAC[];
     MP_TAC(ISPECL ns_p55p53_hypvars NS_P55P53_P5_RESIDUAL) THEN ASM_REWRITE_TAC[];
     MP_TAC(ISPECL ns_p55p53_hypvars NS_P55P53_P6_EXTERIOR) THEN ASM_REWRITE_TAC[];
     MP_TAC(ISPECL ns_p55p53_hypvars NS_P55P53_P7_LOCAL) THEN ASM_REWRITE_TAC[]]));;

