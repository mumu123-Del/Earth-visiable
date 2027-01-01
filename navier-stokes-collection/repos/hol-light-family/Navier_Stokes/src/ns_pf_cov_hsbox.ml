(* ========================================================================= *)
(* Unit ns_pf_cov_hsbox: the shared lemma NS_PF_COV_H_SBOX2: for the         *)
(* homogeneous pulses th of Lemma 7.4 the covariance matrices H = [C(b+) |   *)
(* C(b-)] of Proposition 7.5 are smooth on the shell, invertible with        *)
(* positive Cramer weights of the order-zero target on an open neighbourhood *)
(* of D = sbox(2) INTER shell, with the Cramer and determinant bounds (7.29) *)
(* and the jets of H, of the Cramer weights and of their square roots on D   *)
(* (paper (7.27)-(7.29)).                                                    *)
(*                                                                           *)
(* Route: the column formula (7.27) is ns_pf_cov_hscol.ml; the estimates     *)
(* (7.28) are ns_pf_cov_hsest.ml; here the smoothness of H, the cone         *)
(* algebra (7.29) with the comparison of the frames of the two signs, the   *)
(* jets, and the assembly.                                                   *)
(*                                                                           *)
(* Fragment g0: header and the definition ns_pf_cov_sbox2_ok (verbatim; a   *)
(* benign identical redefinition of the one in ns_pf_cov_camp.ml).           *)
(* ========================================================================= *)

needs "src/ns_pf_cov_hscol.ml";;
needs "src/ns_pf_cov_camp.ml";;
needs "src/ns_pf_cov_hsest.ml";;

prioritize_real();;

type_invention_error := true;;

let ns_pf_cov_sbox2_ok = new_definition
 `ns_pf_cov_sbox2_ok (c:ns69ctx) (g:ns69geo) (Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2) <=>
   let D = \na:num#(int#int#int). {p | (FST na,SND na,T) IN ns_labels c g /\ p IN ns_cshell c /\
                                       fstcart p IN ns_sbox (&2) (FST na) (SND na)} in
   (!n a i j. smooth_map_on (ns_cshell c) (\p. lift(Hm n a p$i$j))) /\
   (?U. !n a. open (U n a) /\ D (n,a) SUBSET U n a /\ U n a SUBSET ns_cshell c /\
              !p. p IN U n a ==> ~(ns_det2 (Hm n a p) = &0) /\ ns_strict_cone (Hm n a p) (ns_T0star c (fstcart p))) /\
   (?c2 C2. &0 < c2 /\
            !n a p. p IN D (n,a)
                    ==> c2 * sqrt(ns_bS n) * ns_shellw c p <= ns_cramer (Hm n a p) (ns_T0star c (fstcart p))$1 /\
                        c2 * sqrt(ns_bS n) * ns_shellw c p <= ns_cramer (Hm n a p) (ns_T0star c (fstcart p))$2 /\
                        norm(ns_cramer (Hm n a p) (ns_T0star c (fstcart p))) <= C2 * sqrt(ns_bS n) * norm(ns_T0star c (fstcart p)) /\
                        c2 / ns_bS n <= abs(ns_det2 (Hm n a p))) /\
   ns_wbound D (\na. ns_beps (ns69_h c) (FST na)) (\na. ns_bS (FST na)) (\na. ns_shelld c) (\na. ns_shellw c) (&0)
     (\na p. ns_cramer (Hm (FST na) (SND na) p) (ns_T0star c (fstcart p))) /\
   ns_wbound D (\na. ns_beps (ns69_h c) (FST na)) (\na. ns_bS (FST na)) (\na. ns_shelld c) (\na p. &1) (&0)
     (\na p. vector[Hm (FST na) (SND na) p$1$1; Hm (FST na) (SND na) p$1$2;
                    Hm (FST na) (SND na) p$2$1; Hm (FST na) (SND na) p$2$2]:real^4) /\
   (!k. k = 1 \/ k = 2
        ==> ns_wbound D (\na. ns_beps (ns69_h c) (FST na)) (\na. ns_bS (FST na)) (\na. ns_shelld c)
                        (\na p. sqrt(ns_shellw c p)) (&0)
                        (\na p. lift(sqrt(ns_cramer (Hm (FST na) (SND na) p) (ns_T0star c (fstcart p))$k))))`;;

(* Setup facts used throughout.                                              *)

(* ========================================================================= *)
(* Fragment h4: smoothness of the covariance matrices on the chart domain.  *)
(* The column is a parameter integral of the smooth integrand Q(x, t)        *)
(* (NSPA_PARAM_INTEGRAL_CD), so H th is smooth on the lifted chart domain.  *)
(* ========================================================================= *)

(* The canonical point map along t is smooth (affine).                       *)
let NS_PF_HS_YT_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (W:real^((3,1)finite_sum)->bool).
     open W
     ==> smooth_map_on W
           (\w. pastecart (fstcart w) (ns_pf_hs_yz c g lab (vector[&0; drop(sndcart w)])))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSPA_SMOOTH_LINEAR THEN ASM_REWRITE_TAC[LINEAR_FSTCART; ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pf_hs_yz; VECTOR_2; VECTOR_MUL_LZERO; VECTOR_ADD_LID] THEN
  SUBGOAL_THEN
   `(\w:real^((3,1)finite_sum).
       ns_Jipow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))
                (ns69g_cen g lab + drop(sndcart w) % ns_vt)) =
    ns_Jipow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) o
    (\w. ns69g_cen g lab + drop(sndcart w) % ns_vt)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_LINEAR_O THEN ASM_REWRITE_TAC[NS_PF_HS_JIPOW_LINEAR] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
  MATCH_MP_TAC NSPA_SMOOTH_LINEAR THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[linear; SNDCART_ADD; SNDCART_CMUL; DROP_ADD; DROP_CMUL] THEN
  REPEAT STRIP_TAC THEN VECTOR_ARITH_TAC);;

let NS_PF_HS_FIXED_H = prove
 (`!c:ns69ctx. ns69_fixed c ==> &0 < ns69_h c /\ ns69_h c < &1 / &2`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN REAL_ARITH_TAC);;

let NS_PF_HS_WT_OPEN = prove
 (`!h r. &0 < h /\ h < &1 / &2
         ==> open {w:real^((3,1)finite_sum) | fstcart w IN ns_cdom h /\ abs(drop(sndcart w)) < r}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{w:real^((3,1)finite_sum) | fstcart w IN ns_cdom h /\ abs(drop(sndcart w)) < r} =
                {w | fstcart w IN ns_cdom h} INTER {w | sndcart w IN {t:real^1 | abs(drop t) < r}}`
  SUBST1_TAC THENL [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM]; ALL_TAC] THEN
  MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART; LINEAR_SNDCART] THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_CDOM];
    SUBGOAL_THEN `{t:real^1 | abs(drop t) < r} = ball(vec 0,r)` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_BALL_0; IN_ELIM_THM; NORM_1]; REWRITE_TAC[OPEN_BALL]]]);;

(* The column integrand is smooth in (x, t).                                 *)
let NS_PF_HS_QF_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 th lab.
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us Cp c1 th /\ lab IN ns_labels c g
     ==> smooth_map_on {w:real^((3,1)finite_sum) | fstcart w IN ns_cdom (ns69_h c) /\
                                                  abs(drop(sndcart w)) < &2 * ns69g_r0 g}
           (\w. ns_pf_hs_q c g th lab (fstcart w) (drop(sndcart w)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_HS_SETUP_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_HS_FIXED_H) THEN
  ABBREV_TAC `W = {w:real^((3,1)finite_sum) | fstcart w IN ns_cdom (ns69_h c) /\
                                             abs(drop(sndcart w)) < &2 * ns69g_r0 g}` THEN
  SUBGOAL_THEN `open (W:real^((3,1)finite_sum)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN MATCH_MP_TAC NS_PF_HS_WT_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on W (\w. ns_pf_hs_th c g th lab (fstcart w) (drop(sndcart w)))` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pf_hs_th] THEN
    SUBGOAL_THEN
     `(\w:real^((3,1)finite_sum). (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab
         (pastecart (fstcart w) (ns_pf_hs_yz c g lab (vector[&0; drop(sndcart w)])))) =
      th lab o (\w. pastecart (fstcart w) (ns_pf_hs_yz c g lab (vector[&0; drop(sndcart w)])))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_Edom c g lab` THEN
    ASM_SIMP_TAC[NS_PF_HS_YT_SMOOTH; NS_PF_CLASSES_OPEN_EDOM] THEN CONJ_TAC THENL
     [EXPAND_TAC "W" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `w:real^((3,1)finite_sum)` THEN STRIP_TAC THEN
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                    `vector[&0; drop(sndcart(w:real^((3,1)finite_sum)))]:real^2`] NS_PF_HS_YZ_FACTS) THEN
      ASM_REWRITE_TAC[VECTOR_2] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
      ASM_REWRITE_TAC[ns_Edom; IN_ELIM_THM; ns_ldom; FSTCART_PASTECART; SNDCART_PASTECART];
      UNDISCH_TAC `ns_pf_cov_hpulse c g us Cp c1 th` THEN REWRITE_TAC[ns_pf_cov_hpulse] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pf_hs_q] THEN
  SUBGOAL_THEN
   `(\w:real^((3,1)finite_sum).
       ((&1 / &2) * ns69g_psi g ((drop(sndcart w) + ns69g_r0 g) / (&2 * ns69g_r0 g)) pow 2) %
       vector[ns_pf_hs_th c g th lab (fstcart w) (drop(sndcart w))$1 *
              ns_pf_hs_th c g th lab (fstcart w) (drop(sndcart w))$2;
              ns_pf_hs_th c g th lab (fstcart w) (drop(sndcart w))$1 *
              ns_pf_hs_th c g th lab (fstcart w) (drop(sndcart w))$3]:real^2) =
    (\w. drop(lift((&1 / &2) * ns69g_psi g ((drop(sndcart w) + ns69g_r0 g) / (&2 * ns69g_r0 g)) pow 2)) %
         vector[ns_pf_hs_th c g th lab (fstcart w) (drop(sndcart w))$1 *
                ns_pf_hs_th c g th lab (fstcart w) (drop(sndcart w))$2;
                ns_pf_hs_th c g th lab (fstcart w) (drop(sndcart w))$1 *
                ns_pf_hs_th c g th lab (fstcart w) (drop(sndcart w))$3])` SUBST1_TAC THENL
   [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_COV_SM_MUL THEN ASM_REWRITE_TAC[NS_PF_COV_SM_CONST] THEN
    MATCH_MP_TAC NS_PF_COV_SM_POW THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(\w:real^((3,1)finite_sum). lift(ns69g_psi g ((drop(sndcart w) + ns69g_r0 g) / (&2 * ns69g_r0 g)))) =
      (lift o ns69g_psi g o drop) o (\w. lift((drop(sndcart w) + ns69g_r0 g) / (&2 * ns69g_r0 g)))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^1)` THEN
    ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN
    SUBGOAL_THEN `(\w:real^((3,1)finite_sum). lift((drop(sndcart w) + ns69g_r0 g) / (&2 * ns69g_r0 g))) =
                  (\w. inv(&2 * ns69g_r0 g) % sndcart w + lift(ns69g_r0 g / (&2 * ns69g_r0 g)))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
      REWRITE_TAC[GSYM DROP_EQ; DROP_ADD; DROP_CMUL; LIFT_DROP; real_div] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
    MATCH_MP_TAC NSPA_SMOOTH_LINEAR THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LINEAR_COMPOSE_CMUL THEN REWRITE_TAC[LINEAR_SNDCART];
    MATCH_MP_TAC NS_PF_COV_SMOOTH_VECTOR2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC NS_PF_COV_SM_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[]]);;

(* The covariance column is smooth on the chart domain.                      *)
let NS_PF_HS_COL_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 th lab.
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us Cp c1 th /\ lab IN ns_labels c g
     ==> smooth_map_on (ns_cdom (ns69_h c)) (ns_pf_cov_col c g th lab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_HS_SETUP_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_HS_FIXED_H) THEN
  SUBGOAL_THEN `open (ns_cdom (ns69_h c))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_CDOM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC `\x:real^3. ((&1 + ns_bg pow 2) *
                         drop(integral (interval[lift(--(ns69g_r0 g)),lift(ns69g_r0 g)])
                                       (\t. lift(ns69g_chig g (drop t) pow 2)))) %
                        integral (interval[lift(--(ns69g_r0 g)),lift(ns69g_r0 g)])
                                 (\t. (\w. ns_pf_hs_q c g th lab (fstcart w) (drop(sndcart w))) (pastecart x t))` THEN
  ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC NS_PF_HS_COL_PROD THEN
    MAP_EVERY EXISTS_TAC [`us:real`; `Cp:real`; `c1:real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[smooth_map_on] THEN X_GEN_TAC `k:num` THEN
  MP_TAC(ISPECL [`k:num`; `ns_cdom (ns69_h c)`;
                 `{w:real^((3,1)finite_sum) | fstcart w IN ns_cdom (ns69_h c) /\
                                             abs(drop(sndcart w)) < &2 * ns69g_r0 g}`;
                 `lift(--(ns69g_r0 g))`; `lift(ns69g_r0 g)`;
                 `\w:real^((3,1)finite_sum). ns_pf_hs_q c g th lab (fstcart w) (drop(sndcart w))`]
         NSPA_PARAM_INTEGRAL_CD) THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_HS_WT_OPEN THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_HS_QF_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`us:real`; `Cp:real`; `c1:real`] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_ELIM_THM; IN_INTERVAL_1; DROP_NEG; LIFT_DROP; FSTCART_PASTECART; SNDCART_PASTECART] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

(* Labels do not depend on the sign.                                         *)
let NS_PF_HS_LABEL_SIGN = prove
 (`!(c:ns69ctx) (g:ns69geo) n a s s'. (n,a,s) IN ns_labels c g <=> (n,a,s') IN ns_labels c g`,
  REWRITE_TAC[ns_labels; IN_ELIM_THM; ns_lband; ns_lbox; FST; SND]);;

(* The entries of H(th) are smooth on the shell.                             *)
let NS_PF_HS_H_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 th.
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us Cp c1 th
     ==> !n a i j. smooth_map_on (ns_cshell c) (\p. lift(ns_pf_cov_H c g th n a p$i$j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`n:num`; `a:int#int#int`; `i:num`; `j:num`] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_HS_SETUP_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_HS_FIXED_H) THEN
  SUBGOAL_THEN `open (ns_cshell c)` ASSUME_TAC THENL [ASM_SIMP_TAC[NS_PF_COV_OPEN_CSHELL]; ALL_TAC] THEN
  MP_TAC(ISPEC `i:num` (INST_TYPE [`:real^2`,`:A`; `:2`,`:N`] FINITE_INDEX_INRANGE)) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `j:num` (INST_TYPE [`:real`,`:A`; `:2`,`:N`] FINITE_INDEX_INRANGE)) THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_pf_cov_H] THEN
  ASM_CASES_TAC `(n,a,T) IN ns_labels c g` THEN
  ASM_REWRITE_TAC[MAT_0_COMPONENT; LIFT_NUM; SMOOTH_MAP_ON_CONST] THEN
  SUBGOAL_THEN `(n,a,F) IN ns_labels c g` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_PF_HS_LABEL_SIGN]; ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[DIMINDEX_2]) THEN ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2] THEN
  SUBGOAL_THEN `!s. smooth_map_on (ns_cshell c) (\p:real^(3,2)finite_sum. lift(ns_pf_cov_col c g th (n,a,s) (fstcart p)$k))`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:bool` THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(\p:real^(3,2)finite_sum. ns_pf_cov_col c g th (n,a,s) (fstcart p)) =
                  ns_pf_cov_col c g th (n,a,s) o fstcart` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_cdom (ns69_h c)` THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_CDOM] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ns_cshell; ns_shell; IN_ELIM_THM] THEN MESON_TAC[];
      MATCH_MP_TAC NSPA_SMOOTH_LINEAR THEN ASM_REWRITE_TAC[LINEAR_FSTCART];
      MATCH_MP_TAC NS_PF_HS_COL_SMOOTH THEN MAP_EVERY EXISTS_TAC [`us:real`; `Cp:real`; `c1:real`] THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[NS_PF_HS_LABEL_SIGN]];
    ALL_TAC] THEN
  ASM_CASES_TAC `l = 1` THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Fragment h5: generic slices and parameter integrals of iterated partials *)
(* (dimension-generic versions of NS_PF_TOOLS_SLICE_ITER and                 *)
(* NS_PF_TOOLS_PARAM_ITER of ns_pf_step_tools.ml, which are stated for       *)
(* real^(3,1)finite_sum and are not in this unit's load chain).             *)
(* ========================================================================= *)

let NS_PF_HS_BASIS_PASTE = prove
 (`!i. 1 <= i /\ i <= dimindex(:M)
       ==> pastecart (basis i:real^M) (vec 0:real^N) = basis i`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[PASTECART_EQ] THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
  SIMP_TAC[CART_EQ; fstcart; sndcart; LAMBDA_BETA; BASIS_COMPONENT; VEC_COMPONENT;
           DIMINDEX_FINITE_SUM] THEN
  CONJ_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THENL
   [SUBGOAL_THEN `j <= dimindex(:M) + dimindex(:N)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[BASIS_COMPONENT; DIMINDEX_FINITE_SUM];
    SUBGOAL_THEN `1 <= j + dimindex(:M) /\ j + dimindex(:M) <= dimindex(:M) + dimindex(:N) /\
                  ~(j + dimindex(:M) = i)` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[BASIS_COMPONENT; DIMINDEX_FINITE_SUM]]);;

let NS_PF_HS_SLICE_ITER = prove
 (`!(W:real^(M,P)finite_sum->bool) (V:real^M->bool) (t:real^P).
     open W /\ open V /\ (!z. z IN V ==> pastecart z t IN W)
     ==> !l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l
             ==> !(G:real^(M,P)finite_sum->real^N). smooth_map_on W G
                 ==> !z. z IN V
                         ==> iterated_partial l (\z. G(pastecart z t)) z = iterated_partial l G (pastecart z t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial; ALL] THEN
  STRIP_TAC THEN X_GEN_TAC `G:real^(M,P)finite_sum->real^N` THEN DISCH_TAC THEN
  X_GEN_TAC `z:real^M` THEN DISCH_TAC THEN
  SUBGOAL_THEN `smooth_map_on W (iterated_partial t' (G:real^(M,P)finite_sum->real^N))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `partial_derivative h (\z. iterated_partial t' (G:real^(M,P)finite_sum->real^N) (pastecart z t)) z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `V:real^M->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\z (t:real^P). iterated_partial t' (G:real^(M,P)finite_sum->real^N) (pastecart z t)`;
                 `z:real^M`; `t:real^P`; `h:num`] NS_PF_GRAPH_SLICE_PD) THEN
  REWRITE_TAC[PASTECART_FST_SND; ETA_AX] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `W:real^(M,P)finite_sum->bool` THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[partial_derivative] THEN AP_TERM_TAC THEN MATCH_MP_TAC NS_PF_HS_BASIS_PASTE THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_HS_PARAM_ITER = prove
 (`!(V:real^M->bool) (W:real^(M,P)finite_sum->bool) (a:real^P) b.
     open V /\ open W /\ (!z t. z IN V /\ t IN interval[a,b] ==> pastecart z t IN W)
     ==> !n l. LENGTH l = n /\ ALL (\i. 1 <= i /\ i <= dimindex(:M)) l
               ==> !(G:real^(M,P)finite_sum->real^N). smooth_map_on W G
                   ==> !z. z IN V
                           ==> iterated_partial l (\z. integral (interval[a,b]) (\t. G(pastecart z t))) z =
                               integral (interval[a,b]) (\t. iterated_partial l G (pastecart z t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [SIMP_TAC[LENGTH_EQ_NIL; iterated_partial]; ALL_TAC] THEN
  X_GEN_TAC `l:num list` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l:num list = [])` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `LENGTH (l:num list) = SUC n` THEN ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `l:num list` APPEND_BUTLAST_LAST) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `l0 = BUTLAST (l:num list)` THEN ABBREV_TAC `i = LAST (l:num list)` THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALL_APPEND; ALL; LENGTH_APPEND; LENGTH]) THEN
  SUBGOAL_THEN `LENGTH (l0:num list) = n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `G:real^(M,P)finite_sum->real^N` THEN DISCH_TAC THEN
  X_GEN_TAC `z:real^M` THEN DISCH_TAC THEN
  REWRITE_TAC[ITERATED_PARTIAL_APPEND; iterated_partial] THEN
  SUBGOAL_THEN `smooth_map_on W (partial_derivative i (G:real^(M,P)finite_sum->real^N))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l0:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `partial_derivative i (G:real^(M,P)finite_sum->real^N)`) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP th (ASSUME `(z:real^M) IN V`))]) THEN
  MATCH_MP_TAC NS_FL_ITERATED_PARTIAL_LOCAL THEN EXISTS_TAC `V:real^M->bool` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:real^M` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`V:real^M->bool`; `W:real^(M,P)finite_sum->bool`; `a:real^P`; `b:real^P`;
                 `G:real^(M,P)finite_sum->real^N`] NS_PARAM_INTEGRAL_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`w:real^M`; `i:num`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `t:real^P` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`W:real^(M,P)finite_sum->bool`; `V:real^M->bool`; `t:real^P`] NS_PF_HS_SLICE_ITER) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `[i:num]`) THEN ASM_REWRITE_TAC[ALL] THEN
  DISCH_THEN(MP_TAC o SPEC `G:real^(M,P)finite_sum->real^N`) THEN
  ASM_SIMP_TAC[iterated_partial]);;

(* ========================================================================= *)
(* Fragment h6: the jets of the covariance columns (part of (D)).            *)
(* The column integrand is (1/2) psi^2 Phi(x, yz t) with                      *)
(* Phi = (th_r th_th, th_r th_z); derivatives in x pass under the integral   *)
(* and onto Phi (slices), and the jets of th (NS_PF_CE_TH_WB) bound them.    *)
(* ========================================================================= *)

let ns_pf_hs_phi = new_definition
 `ns_pf_hs_phi (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) (lab:num#(int#int#int)#bool)
               (p:real^(3,2)finite_sum) =
    vector[th lab p$1 * th lab p$2; th lab p$1 * th lab p$3]:real^2`;;

let NS_PF_HS_YZ_RECT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab t.
     abs t <= ns69g_r0 g ==> ns_pf_hs_yz c g lab (vector[&0; t]) IN ns_rect c g (ns69g_r0 g) lab`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_rect; IN_ELIM_THM] THEN
  MAP_EVERY EXISTS_TAC [`&0`; `t:real`; `vec 0:real^2`] THEN
  ASM_REWRITE_TAC[NS_PF_HS_YZ_JPOW; NS_PF_HS_ZVEC_0; VECTOR_2] THEN
  MP_TAC(SPEC `ns69g_r0 g` REAL_ABS_POS) THEN ASM_REAL_ARITH_TAC);;

let NS_PF_HS_PHI_BILINEAR = prove
 (`bilinear (\(u:real^3) (v:real^3). vector[u$1 * v$2; u$1 * v$3]:real^2)`,
  REWRITE_TAC[bilinear; linear; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT] THEN REPEAT STRIP_TAC THEN REAL_ARITH_TAC);;

(* Jets of Phi on the label domain.                                          *)
let NS_PF_HS_PHI_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 th.
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us Cp c1 th
     ==> ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                               fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab)})
                   (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                   (\lab. ns_shelld c)
                   (\lab p. ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)) *
                            ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) (&0)
                   (\lab. ns_pf_hs_phi th lab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CC_SETUP_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Cp:real`; `c1:real`;
                `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`] NS_PF_CE_TH_WB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[ETA_AX] THEN
  SUBGOAL_THEN `ns_pf_hs_phi (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) =
                (\lab p. (\(u:real^3) (v:real^3). vector[u$1 * v$2; u$1 * v$3]:real^2) (th lab p) (th lab p))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_pf_hs_phi]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 = &0 + &0` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_BILINEAR THEN
  EXISTS_TAC `\lab. if lab IN ns_labels c g then ns_Edom c g lab else {}` THEN
  ASM_REWRITE_TAC[NS_PF_HS_PHI_BILINEAR] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN BETA_TAC THEN
    ASM_CASES_TAC `lab IN ns_labels c g` THEN
    ASM_REWRITE_TAC[OPEN_EMPTY; NS_PF_CLASSES_SMOOTH_EMPTY; SUBSET; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM] THEN
    UNDISCH_TAC `ns_pf_cov_hpulse c g us Cp c1 th` THEN REWRITE_TAC[ns_pf_cov_hpulse] THEN
    DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o CONJUNCT1) THEN ASM_SIMP_TAC[] THEN
    DISCH_THEN(K ALL_TAC) THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN
    REWRITE_TAC[ns_Ecl; ns_Edom; IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_RECT_ORECT) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                  `p:real^(3,2)finite_sum`] NS_PF_CC_SHELL_PT) THEN
    ASM_SIMP_TAC[NS_PF_COV_LENV_POS; REAL_LT_IMP_LE];
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
    MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_BEPS) THEN ASM_SIMP_TAC[]]);;

let NS_PF_HS_PHI_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 th lab.
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us Cp c1 th /\ lab IN ns_labels c g
     ==> smooth_map_on (ns_Edom c g lab) (ns_pf_hs_phi th lab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CC_SETUP_FACTS) THEN
  SUBGOAL_THEN `open (ns_Edom c g lab) /\
                smooth_map_on (ns_Edom c g lab) ((th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM] THEN
    UNDISCH_TAC `ns_pf_cov_hpulse c g us Cp c1 th` THEN REWRITE_TAC[ns_pf_cov_hpulse] THEN
    DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o CONJUNCT1) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_pf_hs_phi th lab =
                (\p. vector[(th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab p$1 * th lab p$2;
                            th lab p$1 * th lab p$3]:real^2)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_pf_hs_phi]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_COV_SMOOTH_VECTOR2 THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC NS_PF_COV_SM_MUL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[ETA_AX]);;

(* The x-jets of the column: under the integral, onto Phi.                    *)
let NS_PF_HS_COL_XJET = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 th lab l (x:real^3).
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us Cp c1 th /\ lab IN ns_labels c g /\
     x IN ns_cdom (ns69_h c) /\ ALL (\i. 1 <= i /\ i <= 3) l
     ==> iterated_partial l (ns_pf_cov_col c g th lab) x =
         ((&1 + ns_bg pow 2) *
          drop(integral (interval[lift(--(ns69g_r0 g)),lift(ns69g_r0 g)])
                        (\t. lift(ns69g_chig g (drop t) pow 2)))) %
         integral (interval[lift(--(ns69g_r0 g)),lift(ns69g_r0 g)])
           (\t. ((&1 / &2) * ns69g_psi g ((drop t + ns69g_r0 g) / (&2 * ns69g_r0 g)) pow 2) %
                iterated_partial l (ns_pf_hs_phi th lab)
                  (pastecart x (ns_pf_hs_yz c g lab (vector[&0; drop t]))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_HS_SETUP_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_HS_FIXED_H) THEN
  ABBREV_TAC `K = (&1 + ns_bg pow 2) *
                  drop(integral (interval[lift(--(ns69g_r0 g)),lift(ns69g_r0 g)])
                                (\t. lift(ns69g_chig g (drop t) pow 2)))` THEN
  ABBREV_TAC `W = {w:real^((3,1)finite_sum) | fstcart w IN ns_cdom (ns69_h c) /\
                                             abs(drop(sndcart w)) < &2 * ns69g_r0 g}` THEN
  ABBREV_TAC `G = \w:real^((3,1)finite_sum). ns_pf_hs_q c g th lab (fstcart w) (drop(sndcart w))` THEN
  SUBGOAL_THEN `open (ns_cdom (ns69_h c)) /\ open (W:real^((3,1)finite_sum)->bool) /\
                smooth_map_on W (G:real^((3,1)finite_sum)->real^2)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_CDOM] THEN CONJ_TAC THENL
     [EXPAND_TAC "W" THEN MATCH_MP_TAC NS_PF_HS_WT_OPEN THEN ASM_REWRITE_TAC[];
      MAP_EVERY EXPAND_TAC ["W"; "G"] THEN MATCH_MP_TAC NS_PF_HS_QF_SMOOTH THEN
      MAP_EVERY EXISTS_TAC [`us:real`; `Cp:real`; `c1:real`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z t. z IN ns_cdom (ns69_h c) /\ t IN interval[lift(--(ns69g_r0 g)),lift(ns69g_r0 g)]
                      ==> pastecart z t IN (W:real^((3,1)finite_sum)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN
    REWRITE_TAC[IN_ELIM_THM; IN_INTERVAL_1; DROP_NEG; LIFT_DROP; FSTCART_PASTECART; SNDCART_PASTECART] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ALL (\i. 1 <= i /\ i <= dimindex(:3)) l` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[DIMINDEX_3]; ALL_TAC] THEN
  (* the column as the parameter integral of G *)
  SUBGOAL_THEN `iterated_partial l (ns_pf_cov_col c g th lab) x =
                iterated_partial l (\z. K % integral (interval[lift(--(ns69g_r0 g)),lift(ns69g_r0 g)])
                                              (\t. (G:real^((3,1)finite_sum)->real^2) (pastecart z t))) x`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_FL_ITERATED_PARTIAL_LOCAL THEN EXISTS_TAC `ns_cdom (ns69_h c)` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["G"; "K"] THEN REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
    MATCH_MP_TAC NS_PF_HS_COL_PROD THEN MAP_EVERY EXISTS_TAC [`us:real`; `Cp:real`; `c1:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_cdom (ns69_h c)`; `W:real^((3,1)finite_sum)->bool`;
                 `lift(--(ns69g_r0 g))`; `lift(ns69g_r0 g)`; `G:real^((3,1)finite_sum)->real^2`]
                NS_PARAM_INTEGRAL_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`l:num list`; `ns_cdom (ns69_h c)`;
                 `\z:real^3. integral (interval[lift(--(ns69g_r0 g)),lift(ns69g_r0 g)])
                                      (\t. (G:real^((3,1)finite_sum)->real^2) (pastecart z t))`;
                 `\v:real^2. K % v`; `x:real^3`] NS_FL_ITERATED_PARTIAL_LINEAR) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[linear] THEN REPEAT STRIP_TAC THEN VECTOR_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`ns_cdom (ns69_h c)`; `W:real^((3,1)finite_sum)->bool`;
                 `lift(--(ns69g_r0 g))`; `lift(ns69g_r0 g)`] (INST_TYPE [`:2`,`:N`] NS_PF_HS_PARAM_ITER)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`LENGTH(l:num list)`; `l:num list`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `G:real^((3,1)finite_sum)->real^2`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:real^3`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `abs(drop t) <= ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `t IN interval[lift(--(ns69g_r0 g)),lift(ns69g_r0 g)]` THEN
    REWRITE_TAC[IN_INTERVAL_1; DROP_NEG; LIFT_DROP] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `y0 = ns_pf_hs_yz c g lab (vector[&0; drop t])` THEN
  SUBGOAL_THEN `!z. z IN ns_cdom (ns69_h c) ==> pastecart z (y0:real^2) IN ns_Edom c g lab` ASSUME_TAC THENL
   [X_GEN_TAC `z:real^3` THEN DISCH_TAC THEN EXPAND_TAC "y0" THEN
    REWRITE_TAC[ns_Edom; ns_ldom; IN_ELIM_THM; FSTCART_PASTECART; SNDCART_PASTECART] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                  `vector[&0; drop t]:real^2`] NS_PF_HS_YZ_FACTS) THEN
    ASM_REWRITE_TAC[VECTOR_2] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `open (ns_Edom c g lab) /\ smooth_map_on (ns_Edom c g lab) (ns_pf_hs_phi th lab)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM] THEN MATCH_MP_TAC NS_PF_HS_PHI_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`us:real`; `Cp:real`; `c1:real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`W:real^((3,1)finite_sum)->bool`; `ns_cdom (ns69_h c)`; `t:real^1`] (INST_TYPE [`:2`,`:N`] NS_PF_HS_SLICE_ITER)) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `G:real^((3,1)finite_sum)->real^2`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `x:real^3`) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN
   `(\z:real^3. (G:real^((3,1)finite_sum)->real^2) (pastecart z t)) =
    (\z. ((&1 / &2) * ns69g_psi g ((drop t + ns69g_r0 g) / (&2 * ns69g_r0 g)) pow 2) %
         ns_pf_hs_phi th lab (pastecart z y0))` SUBST1_TAC THENL
   [EXPAND_TAC "G" THEN EXPAND_TAC "y0" THEN
    REWRITE_TAC[FUN_EQ_THM; FSTCART_PASTECART; SNDCART_PASTECART; ns_pf_hs_q; ns_pf_hs_th; ns_pf_hs_phi];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_cdom (ns69_h c)) (\z:real^3. ns_pf_hs_phi th lab (pastecart z y0))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(\z:real^3. ns_pf_hs_phi th lab (pastecart z (y0:real^2))) =
                  ns_pf_hs_phi th lab o (\z. pastecart z y0)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_Edom c g lab` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
    MATCH_MP_TAC NSPA_SMOOTH_LINEAR THEN ASM_REWRITE_TAC[LINEAR_ID; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:num list`; `ns_cdom (ns69_h c)`;
                 `\z:real^3. ns_pf_hs_phi th lab (pastecart z (y0:real^2))`;
                 `\v:real^2. ((&1 / &2) * ns69g_psi g ((drop t + ns69g_r0 g) / (&2 * ns69g_r0 g)) pow 2) % v`;
                 `x:real^3`] NS_FL_ITERATED_PARTIAL_LINEAR) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[linear] THEN REPEAT STRIP_TAC THEN VECTOR_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN
  MP_TAC(ISPECL [`ns_Edom c g lab`; `ns_cdom (ns69_h c)`; `y0:real^2`] (INST_TYPE [`:2`,`:N`] NS_PF_HS_SLICE_ITER)) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `ns_pf_hs_phi th lab`) THEN ASM_SIMP_TAC[]);;

(* The integrand of the x-jets is continuous in t.                           *)
let NS_PF_HS_XJET_CONT = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 th lab l (x:real^3).
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us Cp c1 th /\ lab IN ns_labels c g /\
     x IN ns_cdom (ns69_h c)
     ==> (\t. ((&1 / &2) * ns69g_psi g ((drop t + ns69g_r0 g) / (&2 * ns69g_r0 g)) pow 2) %
              iterated_partial l (ns_pf_hs_phi th lab)
                (pastecart x (ns_pf_hs_yz c g lab (vector[&0; drop t]))))
         continuous_on interval[lift(--(ns69g_r0 g)),lift(ns69g_r0 g)]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_HS_SETUP_FACTS) THEN
  SUBGOAL_THEN `open (ns_Edom c g lab) /\ smooth_map_on (ns_Edom c g lab) (ns_pf_hs_phi th lab)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM] THEN MATCH_MP_TAC NS_PF_HS_PHI_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`us:real`; `Cp:real`; `c1:real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_MUL THEN CONJ_TAC THENL
   [REWRITE_TAC[o_DEF; LIFT_CMUL] THEN MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN
    REWRITE_TAC[REAL_POW_2; LIFT_CMUL] THEN MATCH_MP_TAC CONTINUOUS_ON_MUL THEN REWRITE_TAC[o_DEF] THEN
    TRY(MATCH_MP_TAC(TAUT `p ==> p /\ p`)) THEN
    MATCH_MP_TAC NS_PF_HS_REAL_COMPOSE_GEN THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(\t:real^1. lift((drop t + ns69g_r0 g) / (&2 * ns69g_r0 g))) =
                  (\t. inv(&2 * ns69g_r0 g) % t + lift(ns69g_r0 g * inv(&2 * ns69g_r0 g)))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN REWRITE_TAC[GSYM DROP_EQ; LIFT_DROP; DROP_ADD; DROP_CMUL] THEN
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_ADD THEN REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
    MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN REWRITE_TAC[CONTINUOUS_ON_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\t:real^1. iterated_partial l (ns_pf_hs_phi th lab)
                  (pastecart x (ns_pf_hs_yz c g lab (vector[&0; drop t])))) =
    iterated_partial l (ns_pf_hs_phi th lab) o (\z. pastecart x (ns_pf_hs_yz c g lab z)) o
    (\t. vector[&0; drop t])`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
      REWRITE_TAC[linear; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
                  VECTOR_MUL_COMPONENT; DROP_ADD; DROP_CMUL] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^2)` THEN
      REWRITE_TAC[SUBSET_UNIV; NS_PF_HS_YZ_CONT]];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `ns_Edom c g lab` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN MATCH_MP_TAC SMOOTH_MAP_ON_ITERATED_PARTIAL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IMAGE_o; IN_INTERVAL_1; LIFT_DROP; DROP_NEG] THEN
  X_GEN_TAC `t:real^1` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `vector[&0; drop t]:real^2`]
         NS_PF_HS_YZ_FACTS) THEN
  ASM_REWRITE_TAC[VECTOR_2] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ASM_REWRITE_TAC[ns_Edom; IN_ELIM_THM; ns_ldom; FSTCART_PASTECART; SNDCART_PASTECART; o_THM]);;

let NS_PF_HS_ARITH3 = prove
 (`!C P L. &0 <= P /\ &0 <= L /\ L <= &1 ==> C * P * L <= abs C * P`,
  REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `abs C * P * L` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[]]);;

(* The jets of the columns on the doubled boxes of the shell.                *)
let NS_PF_HS_COL_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 th.
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us Cp c1 th /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab ==> ns_lenv c g us lab v <= &1)
     ==> ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_cshell c /\
                               fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab)})
                   (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                   (\lab. ns_shelld c) (\lab p. &1) (&0)
                   (\lab p. ns_pf_cov_col c g th lab (fstcart p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CC_SETUP_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_HS_SETUP_FACTS) THEN
  ABBREV_TAC `K = (&1 + ns_bg pow 2) *
                  drop(integral (interval[lift(--(ns69g_r0 g)),lift(ns69g_r0 g)])
                                (\t. lift(ns69g_chig g (drop t) pow 2)))` THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Cp:real`; `c1:real`;
                `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`] NS_PF_HS_PHI_WB) THEN
  ASM_REWRITE_TAC[ns_wbound; NS_PF_CLASSES_DIM5] THEN DISCH_THEN(LABEL_TAC "pw") THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  USE_THEN "pw" (fun th -> MP_TAC(MATCH_MP th (ASSUME `ALL (\i. 1 <= i /\ i <= 5) (l:num list)`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `b:num` (LABEL_TAC "bd"))) THEN
  EXISTS_TAC `abs K * (&1 / &2 * abs C) * (&2 * ns69g_r0 g)` THEN EXISTS_TAC `b:num` THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                `p:real^(3,2)finite_sum`] NS_PF_CC_SHELL_PT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `fstcart(p:real^(3,2)finite_sum) IN ns_cdom (ns69_h c)` ASSUME_TAC THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN REWRITE_TAC[ns_ldom; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (ns_bS (ns_lband lab) * ns_shelld c p) pow b` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_beps (ns69_h c) (ns_lband lab) rpow &0 = &1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_0; REAL_LT_IMP_NZ]; ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_MUL_LID; REAL_MUL_RID] THEN
  MP_TAC(ISPECL [`ns_pf_cov_col c g th lab`; `ns_cdom (ns69_h c)`] NS_PF_COV_FST_JETS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_CDOM] THEN MATCH_MP_TAC NS_PF_HS_COL_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`us:real`; `Cp:real`; `c1:real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`l:num list`; `p:real^(3,2)finite_sum`]) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= abs K * (&1 / &2 * abs C) * (&2 * ns69g_r0 g)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN REAL_ARITH_TAC;
                    ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN COND_CASES_TAC THENL
   [ALL_TAC; REWRITE_TAC[NORM_0] THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `ALL (\i. 1 <= i /\ i <= 3) (l:num list)` ASSUME_TAC THENL
   [UNDISCH_TAC `ALL (\i. i <= 3) (l:num list)` THEN
    UNDISCH_TAC `ALL (\i. 1 <= i /\ i <= 5) (l:num list)` THEN REWRITE_TAC[GSYM ALL_MEM] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Cp:real`; `c1:real`;
                `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`; `lab:num#(int#int#int)#bool`;
                `l:num list`; `fstcart(p:real^(3,2)finite_sum)`] NS_PF_HS_COL_XJET) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NORM_MUL] THEN
  SUBGOAL_THEN `(abs K * (&1 / &2 * abs C) * (&2 * ns69g_r0 g)) * (ns_bS (ns_lband lab) * ns_shelld c p) pow b =
                abs K * (((&1 / &2 * abs C) * (ns_bS (ns_lband lab) * ns_shelld c p) pow b) * (&2 * ns69g_r0 g))`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
  SUBGOAL_THEN `content(interval[lift(--(ns69g_r0 g)),lift(ns69g_r0 g)]) = &2 * ns69g_r0 g` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`lift(--(ns69g_r0 g))`; `lift(ns69g_r0 g)`] CONTENT_1) THEN REWRITE_TAC[LIFT_DROP] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV)
    [SYM(ASSUME `content(interval[lift(--(ns69g_r0 g)),lift(ns69g_r0 g)]) = &2 * ns69g_r0 g`)] THEN
  MATCH_MP_TAC HAS_INTEGRAL_BOUND THEN
  EXISTS_TAC `\t. ((&1 / &2) * ns69g_psi g ((drop t + ns69g_r0 g) / (&2 * ns69g_r0 g)) pow 2) %
                  iterated_partial l (ns_pf_hs_phi th lab)
                    (pastecart (fstcart(p:real^(3,2)finite_sum)) (ns_pf_hs_yz c g lab (vector[&0; drop t])))` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN REAL_ARITH_TAC;
    REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL] THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC NS_PF_HS_XJET_CONT THEN
    MAP_EVERY EXISTS_TAC [`us:real`; `Cp:real`; `c1:real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; DROP_NEG; LIFT_DROP] THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs(drop t) <= ns69g_r0 g` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(pastecart (fstcart(p:real^(3,2)finite_sum)) (ns_pf_hs_yz c g lab (vector[&0; drop t]))) IN ns_Ecl c g lab /\ (pastecart (fstcart(p:real^(3,2)finite_sum)) (ns_pf_hs_yz c g lab (vector[&0; drop t]))) IN ns_cshell c /\
                fstcart (pastecart (fstcart(p:real^(3,2)finite_sum)) (ns_pf_hs_yz c g lab (vector[&0; drop t]))) IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
                ns_shelld c (pastecart (fstcart(p:real^(3,2)finite_sum)) (ns_pf_hs_yz c g lab (vector[&0; drop t]))) = ns_shelld c p /\
                &0 <= ns_vcoord c g lab (sndcart (pastecart (fstcart(p:real^(3,2)finite_sum)) (ns_pf_hs_yz c g lab (vector[&0; drop t])))) /\ ns_vcoord c g lab (sndcart (pastecart (fstcart(p:real^(3,2)finite_sum)) (ns_pf_hs_yz c g lab (vector[&0; drop t])))) <= ns_Ls c g lab`
  STRIP_ASSUME_TAC THENL
   [    REWRITE_TAC[ns_Ecl; ns_ldom; IN_ELIM_THM; FSTCART_PASTECART; SNDCART_PASTECART; ns_shelld] THEN
    ASM_SIMP_TAC[NS_PF_HS_YZ_RECT] THEN CONJ_TAC THENL
     [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_cshell c` THEN
      REWRITE_TAC[ns_cshell; ns_shell; IN_ELIM_THM; FSTCART_PASTECART];
      MATCH_MP_TAC NS_PF_CLASSES_VCOORD THEN ASM_SIMP_TAC[NS_PF_HS_YZ_RECT]];
    ALL_TAC] THEN
  USE_THEN "bd" (MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `(pastecart (fstcart(p:real^(3,2)finite_sum)) (ns_pf_hs_yz c g lab (vector[&0; drop t])))`]) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_MUL_LID] THEN DISCH_TAC THEN
  REWRITE_TAC[NORM_MUL] THEN
  SUBGOAL_THEN `abs((&1 / &2) * ns69g_psi g ((drop t + ns69g_r0 g) / (&2 * ns69g_r0 g)) pow 2) <= &1 / &2`
  ASSUME_TAC THENL
   [MP_TAC(SPEC `(drop t + ns69g_r0 g) / (&2 * ns69g_r0 g)`
      (ASSUME `!s. &0 <= ns69g_psi g s /\ ns69g_psi g s <= &1`)) THEN
    STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`; REAL_ARITH `abs(&1 / &2) = &1 / &2`] THEN
    MATCH_MP_TAC(REAL_ARITH `x <= &1 ==> &1 / &2 * x <= &1 / &2`) THEN
    MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_lenv c g us lab (ns_vcoord c g lab (sndcart(pastecart (fstcart(p:real^(3,2)finite_sum)) (ns_pf_hs_yz c g lab (vector[&0; drop t]))))) /\
                ns_lenv c g us lab (ns_vcoord c g lab (sndcart (pastecart (fstcart(p:real^(3,2)finite_sum)) (ns_pf_hs_yz c g lab (vector[&0; drop t]))))) <= &1` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_COV_LENV_POS; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `(&1 / &2 * abs C) * (ns_bS (ns_lband lab) * ns_shelld c p) pow b =
                &1 / &2 * (abs C * (ns_bS (ns_lband lab) * ns_shelld c p) pow b)` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `C * (ns_bS (ns_lband lab) * ns_shelld c p) pow b * (ns_lenv c g us lab (ns_vcoord c g lab (sndcart (pastecart (fstcart(p:real^(3,2)finite_sum)) (ns_pf_hs_yz c g lab (vector[&0; drop t]))))) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart (pastecart (fstcart(p:real^(3,2)finite_sum)) (ns_pf_hs_yz c g lab (vector[&0; drop t]))))))` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_HS_ARITH3 THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Fragment h7: the 2x2 cone algebra of Proposition 7.5, Step 2 (7.29), in   *)
(* an orthonormal frame (N, K = rot N).  For columns v1, v2 within d of      *)
(* A N - us K and A N + us K (A < 0) and a target T in the strict cone       *)
(* (T.N < 0, |A| |T.K| <= (1 - e0) us |T.N|), the determinant               *)
(* rot v1 . v2 is <= A us < 0 and the Cramer numerators rot T . v2 and       *)
(* rot v1 . T are <= -(e0 us / 2) |T.N|, for d small.                        *)
(* ========================================================================= *)

let ns_pf_hs_rot = new_definition
 `ns_pf_hs_rot (u:real^2) = vector[--(u$2); u$1]:real^2`;;

let NS_PF_HS_ROT_FACTS = prove
 (`(!u:real^2. ns_pf_hs_rot u dot u = &0) /\
   (!u:real^2. ns_pf_hs_rot u dot ns_pf_hs_rot u = u dot u) /\
   (!u:real^2. norm(ns_pf_hs_rot u) = norm u) /\
   (!u:real^2. ns_pf_hs_rot(ns_pf_hs_rot u) = --u) /\
   (!a b (u:real^2) w. ns_pf_hs_rot(a % u + b % w) = a % ns_pf_hs_rot u + b % ns_pf_hs_rot w) /\
   (!(u:real^2) w. ns_pf_hs_rot(u + w) = ns_pf_hs_rot u + ns_pf_hs_rot w) /\
   (!(u:real^2) w. ns_pf_hs_rot(u - w) = ns_pf_hs_rot u - ns_pf_hs_rot w) /\
   (!(u:real^2) w. ns_pf_hs_rot u dot w = u$1 * w$2 - u$2 * w$1)`,
  REWRITE_TAC[ns_pf_hs_rot; DOT_2; VECTOR_2; NORM_EQ; CART_EQ; DIMINDEX_2; FORALL_2;
              VECTOR_ADD_COMPONENT; VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT; VECTOR_NEG_COMPONENT] THEN
  REPEAT STRIP_TAC THEN REAL_ARITH_TAC);;

let NS_PF_HS_FRAME_DECOMP = prove
 (`!(N:real^2) (w:real^2).
     norm N = &1 ==> w = (w dot N) % N + (w dot ns_pf_hs_rot N) % ns_pf_hs_rot N`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NORM_EQ_1; DOT_2] THEN DISCH_TAC THEN
  REWRITE_TAC[ns_pf_hs_rot; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; DOT_2;
              VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  CONJ_TAC THEN UNDISCH_TAC `(N:real^2)$1 * N$1 + N$2 * N$2 = &1` THEN CONV_TAC REAL_RING);;

let NS_PF_HS_CR_BOUND = prove
 (`!(u:real^2) w. abs(ns_pf_hs_rot u dot w) <= norm u * norm w`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`ns_pf_hs_rot (u:real^2)`; `w:real^2`] NORM_CAUCHY_SCHWARZ_ABS) THEN
  REWRITE_TAC[NS_PF_HS_ROT_FACTS]);;

let NS_PF_HS_ROT_ADD = prove
 (`!(u:real^2) w. ns_pf_hs_rot(u + w) = ns_pf_hs_rot u + ns_pf_hs_rot w`,
  REWRITE_TAC[NS_PF_HS_ROT_FACTS]);;

let NS_PF_HS_CONE2 = prove
 (`!(N:real^2) A us e0 (Tt:real^2) (v1:real^2) (v2:real^2) d.
     norm N = &1 /\ A < &0 /\ &0 < us /\ &0 < e0 /\
     Tt dot N < &0 /\ abs A * abs(Tt dot ns_pf_hs_rot N) <= (&1 - e0) * us * abs(Tt dot N) /\
     norm(v1 - (A % N - us % ns_pf_hs_rot N)) <= d /\
     norm(v2 - (A % N + us % ns_pf_hs_rot N)) <= d /\
     &0 <= d /\ d <= &1 /\ (&2 * (abs A + us) + &1) * d <= abs A * us / &2 /\
     (&1 + us / abs A) * d <= e0 * us / &2
     ==> ns_pf_hs_rot v1 dot v2 <= A * us /\
         ns_pf_hs_rot Tt dot v2 <= --(e0 * us / &2 * abs(Tt dot N)) /\
         ns_pf_hs_rot v1 dot Tt <= --(e0 * us / &2 * abs(Tt dot N)) /\
         norm Tt <= (&1 + us / abs A) * abs(Tt dot N) /\
         abs(ns_pf_hs_rot Tt dot v2) <= (abs A + us + d) * norm Tt /\
         abs(ns_pf_hs_rot v1 dot Tt) <= (abs A + us + d) * norm Tt`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `norm(ns_pf_hs_rot (N:real^2)) = &1 /\ (N:real^2) dot N = &1 /\
                ns_pf_hs_rot (N:real^2) dot ns_pf_hs_rot N = &1 /\
                (N:real^2) dot ns_pf_hs_rot N = &0 /\ ns_pf_hs_rot (N:real^2) dot N = &0 /\
                ns_pf_hs_rot (ns_pf_hs_rot N) = --(N:real^2)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NS_PF_HS_ROT_FACTS] THEN REWRITE_TAC[GSYM NORM_POW_2] THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[DOT_SYM] THEN REWRITE_TAC[NS_PF_HS_ROT_FACTS] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `K = ns_pf_hs_rot (N:real^2)` THEN
  ABBREV_TAC `m1 = A % (N:real^2) - us % K` THEN ABBREV_TAC `m2 = A % (N:real^2) + us % K` THEN
  SUBGOAL_THEN `norm(m1:real^2) <= abs A + us /\ norm(m2:real^2) <= abs A + us` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m1"; "m2"] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(NORM_ARITH `norm(x:real^2) <= a /\ norm(y:real^2) <= b ==> norm(x - y) <= a + b`);
      MATCH_MP_TAC(NORM_ARITH `norm(x:real^2) <= a /\ norm(y:real^2) <= b ==> norm(x + y) <= a + b`)] THEN
    ASM_REWRITE_TAC[NORM_MUL; REAL_MUL_RID] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `a = (Tt:real^2) dot N` THEN ABBREV_TAC `b = (Tt:real^2) dot K` THEN
  SUBGOAL_THEN `(Tt:real^2) = a % N + b % K` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "b"; "K"] THEN MATCH_MP_TAC NS_PF_HS_FRAME_DECOMP THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(Tt:real^2) <= abs a + abs b` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
    MATCH_MP_TAC(NORM_ARITH `norm(x:real^2) <= a /\ norm(y:real^2) <= b ==> norm(x + y) <= a + b`) THEN
    ASM_REWRITE_TAC[NORM_MUL; REAL_MUL_RID; REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < abs A` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs b <= us / abs A * abs a` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `x / y * z = (x * z) / y`] THEN
    UNDISCH_TAC `abs A * abs b <= (&1 - e0) * us * abs a` THEN
    SUBGOAL_THEN `&0 <= e0 * us * abs a` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(Tt:real^2) <= (&1 + us / abs A) * abs a` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  (* the leading cross products *)
  SUBGOAL_THEN `ns_pf_hs_rot m1 dot (m2:real^2) = &2 * A * us /\
                ns_pf_hs_rot (Tt:real^2) dot m2 = a * us - b * A /\
                ns_pf_hs_rot m1 dot (Tt:real^2) = A * b + us * a`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m1"; "m2"] THEN
    FIRST_X_ASSUM((fun th -> REWRITE_TAC[th]) o check (fun th -> is_eq(concl th) &&
                                                       lhs(concl th) = `Tt:real^2`)) THEN
    EXPAND_TAC "K" THEN UNDISCH_TAC `norm(N:real^2) = &1` THEN REWRITE_TAC[NORM_EQ_1; DOT_2] THEN
    REWRITE_TAC[ns_pf_hs_rot; DOT_2; VECTOR_2; VECTOR_ADD_COMPONENT; VECTOR_SUB_COMPONENT;
                VECTOR_MUL_COMPONENT; VECTOR_NEG_COMPONENT] THEN
    DISCH_TAC THEN REPEAT CONJ_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  (* the errors *)
  SUBGOAL_THEN `abs(ns_pf_hs_rot v1 dot v2 - ns_pf_hs_rot m1 dot (m2:real^2)) <=
                (&2 * (abs A + us) + &1) * d /\
                abs(ns_pf_hs_rot (Tt:real^2) dot v2 - ns_pf_hs_rot Tt dot m2) <= norm Tt * d /\
                abs(ns_pf_hs_rot v1 dot (Tt:real^2) - ns_pf_hs_rot m1 dot Tt) <= d * norm Tt`
  STRIP_ASSUME_TAC THENL
   [ALL_TAC; ALL_TAC] THENL
   [SUBGOAL_THEN `(v1:real^2) = m1 + (v1 - m1) /\ (v2:real^2) = m2 + (v2 - m2)` MP_TAC THENL
     [CONJ_TAC THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `e1:real^2 = v1 - m1` THEN ABBREV_TAC `e2:real^2 = v2 - m2` THEN
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    SUBGOAL_THEN `norm(e1:real^2) <= d /\ norm(e2:real^2) <= d` STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["e1"; "e2"; "m1"; "m2"] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[NS_PF_HS_ROT_ADD; DOT_LADD; DOT_RADD] THEN
    MP_TAC(ISPECL [`m1:real^2`; `e2:real^2`] NS_PF_HS_CR_BOUND) THEN
    MP_TAC(ISPECL [`e1:real^2`; `m2:real^2`] NS_PF_HS_CR_BOUND) THEN
    MP_TAC(ISPECL [`e1:real^2`; `e2:real^2`] NS_PF_HS_CR_BOUND) THEN
    MP_TAC(ISPECL [`Tt:real^2`; `e2:real^2`] NS_PF_HS_CR_BOUND) THEN
    MP_TAC(ISPECL [`e1:real^2`; `Tt:real^2`] NS_PF_HS_CR_BOUND) THEN
    SUBGOAL_THEN `norm(m1:real^2) * norm(e2:real^2) <= (abs A + us) * d /\
                  norm(e1:real^2) * norm(m2:real^2) <= d * (abs A + us) /\
                  norm(e1:real^2) * norm(e2:real^2) <= d * d /\
                  norm(Tt:real^2) * norm(e2:real^2) <= norm Tt * d /\
                  norm(e1:real^2) * norm(Tt:real^2) <= d * norm Tt` MP_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE; REAL_LE_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `d * d <= d` MP_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(v2:real^2) <= (abs A + us) + d /\ norm(v1:real^2) <= (abs A + us) + d` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC(NORM_ARITH `!m:real^2. norm(m) <= a /\ norm(v - m) <= d ==> norm v <= a + d`) THENL
     [EXISTS_TAC `m2:real^2`; EXISTS_TAC `m1:real^2`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_pf_hs_rot (Tt:real^2) dot v2) <= norm Tt * ((abs A + us) + d) /\
                abs(ns_pf_hs_rot v1 dot (Tt:real^2)) <= ((abs A + us) + d) * norm Tt` MP_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`Tt:real^2`; `v2:real^2`] NS_PF_HS_CR_BOUND) THEN
      MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[NORM_POS_LE];
      MP_TAC(ISPECL [`v1:real^2`; `Tt:real^2`] NS_PF_HS_CR_BOUND) THEN
      MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[NORM_POS_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= abs a /\ a = --(abs a)` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `norm(Tt:real^2) * d <= e0 * us / &2 * abs a` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `((&1 + us / abs A) * abs a) * d` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `((&1 + us / abs A) * abs a) * d = ((&1 + us / abs A) * d) * abs a` SUBST1_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `e0 * us / &2 * abs a = (e0 * us / &2) * abs a` SUBST1_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `b * A <= abs A * abs b /\ --(A * b) <= abs A * abs b` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_ABS_MUL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `A * us < &0 /\ abs A * us = --(A * us) /\ a * us = --(us * abs a)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_ARITH `x * y < &0 <=> &0 < --x * y`] THEN MATCH_MP_TAC REAL_LT_MUL THEN
      ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `abs A = --A` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      UNDISCH_TAC `a = --abs a` THEN CONV_TAC REAL_RING];
    ALL_TAC] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment h8: comparison of the frames of the two signs of a slow box.    *)
(* The frame data (N, K, c0) of a label are functions of its data vector     *)
(* z = (F0, g1, g2) at the representative; these functions are uniformly     *)
(* continuous on a compact set containing the data of all labels of large    *)
(* bands (NS_PF_PHASE_LABEL_LAM_ALL), and the data of both signs are close   *)
(* to the leading data at any point of the doubled box (NS_PF_UC_LOCAL).     *)
(* ========================================================================= *)

needs "src/ns_pf_ucone.ml";;

let ns_pf_hs_fg = new_definition `ns_pf_hs_fg (z:real^3) = vector[z$2; z$3]:real^2`;;

let ns_pf_hs_fN = new_definition
 `ns_pf_hs_fN (z:real^3) = inv(norm(ns_pf_hs_fg z)) % ns_pf_hs_fg z`;;

let ns_pf_hs_fu = new_definition `ns_pf_hs_fu (z:real^3) = &2 * z$1 * ns_pf_hs_fN z$1`;;

let ns_pf_hs_fc0 = new_definition
 `ns_pf_hs_fc0 (z:real^3) =
    sqrt(--(ns_pf_hs_fu z) * (ns_pf_hs_fu z + norm(ns_pf_hs_fg z))) / ns_pf_hs_fu z`;;

let ns_pf_hs_fm = new_definition
 `ns_pf_hs_fm us (z:real^3) =
    (ns_pf_hs_fc0 z * sqrt(&1 + us pow 2)) % ns_pf_hs_fN z + us % ns_pf_hs_rot (ns_pf_hs_fN z)`;;

(* The data vector of a label.                                               *)
let ns_pf_hs_lz = new_definition
 `ns_pf_hs_lz (c:ns69ctx) (g:ns69geo) lab =
    vector[ns_lF0 c g lab; ns_shear c (ns_lband lab) (ns69g_x0 g lab)$1;
           ns_shear c (ns_lband lab) (ns69g_x0 g lab)$2]:real^3`;;

let NS_PF_HS_LZ_FRAME = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     ns_pf_hs_fg (ns_pf_hs_lz c g lab) = ns_shear c (ns_lband lab) (ns69g_x0 g lab) /\
     ns_lN c g lab = ns_pf_hs_fN (ns_pf_hs_lz c g lab) /\
     ns_lK c g lab = ns_pf_hs_rot (ns_lN c g lab) /\
     ns_lc0 c g lab = ns_pf_hs_fc0 (ns_pf_hs_lz c g lab)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `ns_pf_hs_fg (ns_pf_hs_lz c g lab) = ns_shear c (ns_lband lab) (ns69g_x0 g lab)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_pf_hs_fg; ns_pf_hs_lz; VECTOR_3; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ns_lN c g lab = ns_pf_hs_fN (ns_pf_hs_lz c g lab)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_pf_hs_fN; ns_lN]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[ns_lK; ns_pf_hs_rot] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ns_lc0; ns_llam0; ns_pf_hs_fc0; ns_pf_hs_fu] THEN
    ASM_REWRITE_TAC[ns_pf_hs_lz; VECTOR_3; GSYM ns_lF0] THEN
    REWRITE_TAC[ns_lF0] THEN ASM_REWRITE_TAC[]]);;

let ns_pf_hs_freg = new_definition
 `ns_pf_hs_freg L1 L2 mu =
    {z:real^3 | L1 <= z$1 /\ z$1 <= L2 /\ L1 <= norm(ns_pf_hs_fg z) /\ norm(ns_pf_hs_fg z) <= L2 /\
                mu <= abs(ns_pf_hs_fu z)}`;;

let NS_PF_HS_FG_LINEAR = prove
 (`linear ns_pf_hs_fg`,
  REWRITE_TAC[linear; ns_pf_hs_fg; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT]);;

let NS_PF_HS_ROT_LINEAR = prove
 (`linear ns_pf_hs_rot`,
  REWRITE_TAC[linear; NS_PF_HS_ROT_FACTS] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:real`; `&0`; `x:real^2`; `vec 0:real^2`] (CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2
    NS_PF_HS_ROT_FACTS)))))) THEN
  REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID]);;

let NS_PF_HS_FN_CONT = prove
 (`!s. (!z. z IN s ==> ~(ns_pf_hs_fg z = vec 0)) ==> ns_pf_hs_fN continuous_on s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_pf_hs_fN = (\z. inv(norm(ns_pf_hs_fg z)) % ns_pf_hs_fg z)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_pf_hs_fN]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_MUL THEN
  SIMP_TAC[LINEAR_CONTINUOUS_ON; NS_PF_HS_FG_LINEAR; ETA_AX] THEN
  SUBGOAL_THEN `(lift o (\z. inv(norm(ns_pf_hs_fg z)))) = lift o inv o (\z. norm(ns_pf_hs_fg z))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_INV THEN ASM_REWRITE_TAC[NORM_EQ_0] THEN
  REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN
  SIMP_TAC[LINEAR_CONTINUOUS_ON; NS_PF_HS_FG_LINEAR; ETA_AX]);;

let NS_PF_HS_FM_CONT = prove
 (`!us s. (!z. z IN s ==> ~(ns_pf_hs_fg z = vec 0) /\ ~(ns_pf_hs_fu z = &0))
          ==> (ns_pf_hs_fm us) continuous_on s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_pf_hs_fN continuous_on s` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_HS_FN_CONT THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(\z. lift(ns_pf_hs_fu z)) continuous_on s` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pf_hs_fu] THEN MATCH_MP_TAC NS_PF_CC_CONT_MUL THEN
    REWRITE_TAC[CONTINUOUS_ON_CONST] THEN MATCH_MP_TAC NS_PF_CC_CONT_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_LIFT_COMPONENT THEN REWRITE_TAC[DIMINDEX_3] THEN ARITH_TAC;
      MATCH_MP_TAC CONTINUOUS_ON_LIFT_COMPONENT_COMPOSE THEN ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\z. lift(ns_pf_hs_fc0 z)) continuous_on s` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pf_hs_fc0; real_div] THEN MATCH_MP_TAC NS_PF_CC_CONT_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_LIFT_SQRT_COMPOSE THEN REWRITE_TAC[o_DEF] THEN
      MATCH_MP_TAC NS_PF_CC_CONT_MUL THEN CONJ_TAC THENL
       [REWRITE_TAC[LIFT_NEG] THEN MATCH_MP_TAC CONTINUOUS_ON_NEG THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[LIFT_ADD] THEN MATCH_MP_TAC CONTINUOUS_ON_ADD THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN
        SIMP_TAC[LINEAR_CONTINUOUS_ON; NS_PF_HS_FG_LINEAR; ETA_AX]];
      SUBGOAL_THEN `(\z. lift(inv(ns_pf_hs_fu z))) = lift o inv o (\z. ns_pf_hs_fu z)` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_INV THEN ASM_SIMP_TAC[o_DEF]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_pf_hs_fm us = (\z. (ns_pf_hs_fc0 z * sqrt(&1 + us pow 2)) % ns_pf_hs_fN z +
                                      us % (ns_pf_hs_rot o ns_pf_hs_fN) z)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_pf_hs_fm; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN REWRITE_TAC[o_DEF] THEN
    MATCH_MP_TAC NS_PF_CC_CONT_MUL THEN ASM_REWRITE_TAC[CONTINUOUS_ON_CONST];
    MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
    ASM_SIMP_TAC[LINEAR_CONTINUOUS_ON; NS_PF_HS_ROT_LINEAR]]);;

let NS_PF_HS_FREG_COMPACT = prove
 (`!L1 L2 mu. &0 < L1 ==> compact (ns_pf_hs_freg L1 L2 mu)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[COMPACT_EQ_BOUNDED_CLOSED] THEN CONJ_TAC THENL
   [REWRITE_TAC[BOUNDED_POS; ns_pf_hs_freg; IN_ELIM_THM] THEN
    EXISTS_TAC `&3 * abs L2 + &1` THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `z:real^3` THEN STRIP_TAC THEN
    MP_TAC(ISPEC `z:real^3` NORM_LE_L1) THEN
    REWRITE_TAC[DIMINDEX_3; SUM_3] THEN
    MP_TAC(ISPECL [`ns_pf_hs_fg z`; `1`] COMPONENT_LE_NORM) THEN
    MP_TAC(ISPECL [`ns_pf_hs_fg z`; `2`] COMPONENT_LE_NORM) THEN
    REWRITE_TAC[ns_pf_hs_fg; VECTOR_2] THEN RULE_ASSUM_TAC(REWRITE_RULE[ns_pf_hs_fg]) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `C0 = {z:real^3 | L1 <= z$1 /\ z$1 <= L2 /\
                               lift(norm(ns_pf_hs_fg z)) IN interval[lift L1,lift L2]}` THEN
  SUBGOAL_THEN `closed (C0:real^3->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "C0" THEN
    REWRITE_TAC[SET_RULE `{z:real^3 | P z /\ Q z /\ R z} = {z | P z} INTER {z | Q z} INTER {z | R z}`] THEN
    REPEAT(MATCH_MP_TAC CLOSED_INTER THEN CONJ_TAC) THENL
     [REWRITE_TAC[GSYM real_ge; CLOSED_HALFSPACE_COMPONENT_GE];
      REWRITE_TAC[CLOSED_HALFSPACE_COMPONENT_LE];
      MATCH_MP_TAC CONTINUOUS_CLOSED_PREIMAGE_UNIV THEN REWRITE_TAC[CLOSED_INTERVAL] THEN
      GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_LIFT_NORM_COMPOSE THEN
      MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN REWRITE_TAC[NS_PF_HS_FG_LINEAR; ETA_AX]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_pf_hs_freg L1 L2 mu =
                {z:real^3 | z IN C0 /\ (\z. lift(ns_pf_hs_fu z)) z IN {y:real^1 | mu <= abs(drop y)}}`
  SUBST1_TAC THENL
   [EXPAND_TAC "C0" THEN
    REWRITE_TAC[ns_pf_hs_freg; EXTENSION; IN_ELIM_THM; IN_INTERVAL_1; LIFT_DROP; GSYM CONJ_ASSOC];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_CLOSED_PREIMAGE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[ns_pf_hs_fu] THEN MATCH_MP_TAC NS_PF_CC_CONT_MUL THEN
    REWRITE_TAC[CONTINUOUS_ON_CONST] THEN MATCH_MP_TAC NS_PF_CC_CONT_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_LIFT_COMPONENT THEN REWRITE_TAC[DIMINDEX_3] THEN ARITH_TAC;
      MATCH_MP_TAC CONTINUOUS_ON_LIFT_COMPONENT_COMPOSE THEN MATCH_MP_TAC NS_PF_HS_FN_CONT THEN
      EXPAND_TAC "C0" THEN REWRITE_TAC[IN_ELIM_THM; IN_INTERVAL_1; LIFT_DROP; GSYM NORM_EQ_0] THEN
      ASM_REAL_ARITH_TAC];
    SUBGOAL_THEN `{y:real^1 | mu <= abs(drop y)} = {y | drop y <= --mu} UNION {y | drop y >= mu}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNION] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC CLOSED_UNION THEN REWRITE_TAC[drop] THEN
    REWRITE_TAC[CLOSED_HALFSPACE_COMPONENT_LE; CLOSED_HALFSPACE_COMPONENT_GE]]);;

(* The determinant-type bound: from lambda0^2 = -u (u + |g|) >= L1^2.          *)
let NS_PF_HS_U_LOWER = prove
 (`!L1 L2 u G.
     &0 < L1 /\ L1 <= L2 /\ &0 <= G /\ G <= L2 /\ L1 pow 2 <= --u * (u + G)
     ==> L1 pow 2 / L2 <= abs u`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < L2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `--u * (u + G)` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `--u * (u + G) = --(u pow 2) + --u * G` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `--u * G <= abs u * L2` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs u * G` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPEC `u:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC);;

(* The data vector of a label of a large band lies in the compact region.    *)
let NS_PF_HS_LZ_FREG = prove
 (`!(c:ns69ctx) L1 L2 (g:ns69geo) lab.
     &0 < L1 /\ L1 <= L2 /\
     L1 <= norm(ns_shear c (ns_lband lab) (ns69g_x0 g lab)) /\
     norm(ns_shear c (ns_lband lab) (ns69g_x0 g lab)) <= L2 /\
     L1 <= ns_lF0 c g lab /\ ns_lF0 c g lab <= L2 /\ L1 <= ns_llam0 c g lab /\
     ns_llam0 c g lab pow 2 =
     --(&2 * ns_lF0 c g lab * ns_lN c g lab$1) *
     (&2 * ns_lF0 c g lab * ns_lN c g lab$1 + norm(ns_shear c (ns_lband lab) (ns69g_x0 g lab)))
     ==> ns_pf_hs_lz c g lab IN ns_pf_hs_freg L1 L2 (L1 pow 2 / L2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pf_hs_freg; IN_ELIM_THM; NS_PF_HS_LZ_FRAME] THEN
  REWRITE_TAC[ns_pf_hs_fu; GSYM(CONJUNCT1(CONJUNCT2(SPEC_ALL NS_PF_HS_LZ_FRAME)))] THEN
  REWRITE_TAC[ns_pf_hs_lz; VECTOR_3] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_HS_U_LOWER THEN
  EXISTS_TAC `norm(ns_shear c (ns_lband lab) (ns69g_x0 g lab))` THEN
  ASM_REWRITE_TAC[NORM_POS_LE] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC);;

(* The frames of the two signs of a box are close, uniformly.                *)
let NS_PF_HS_FRAME_CLOSE = prove
 (`!(c:ns69ctx) us. ns69_fixed c
     ==> !e. &0 < e
             ==> ?N. !(g:ns69geo) n a x.
                   N <= n /\ ns69g_x0 g (n,a,T) IN ns_sbox (&2) n a INTER ns_active c /\
                   ns69g_x0 g (n,a,F) IN ns_sbox (&2) n a INTER ns_active c /\
                   x IN ns_sbox (&2) n a /\ x IN ns_cdom (ns69_h c)
                   ==> norm(ns_pf_hs_fm us (ns_pf_hs_lz c g (n,a,F)) -
                            ns_pf_hs_fm us (ns_pf_hs_lz c g (n,a,T))) < e`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `L1:real` (X_CHOOSE_THEN `L2:real` (X_CHOOSE_THEN `Nl:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lam"))))) o
    MATCH_MP NS_PF_PHASE_LABEL_LAM_ALL) THEN
  ABBREV_TAC `mu = L1 pow 2 / L2` THEN
  SUBGOAL_THEN `&0 < mu` ASSUME_TAC THENL
   [EXPAND_TAC "mu" THEN MATCH_MP_TAC REAL_LT_DIV THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_pf_hs_fm us`; `ns_pf_hs_freg L1 L2 mu`] COMPACT_UNIFORMLY_CONTINUOUS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_PF_HS_FREG_COMPACT] THEN MATCH_MP_TAC NS_PF_HS_FM_CONT THEN
    REWRITE_TAC[ns_pf_hs_freg; IN_ELIM_THM; GSYM NORM_EQ_0] THEN REPEAT STRIP_TAC THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[uniformly_continuous_on] THEN DISCH_THEN(MP_TAC o SPEC `e:real`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `d:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "uc"))) THEN
  FIRST_ASSUM(MP_TAC o SPEC `d / &7` o MATCH_MP NS_PF_UC_LOCAL) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Nu:num` (LABEL_TAC "loc")) THEN
  EXISTS_TAC `MAX Nl Nu` THEN MAP_EVERY X_GEN_TAC [`g:ns69geo`; `n:num`; `a:int#int#int`; `x:real^3`] THEN
  REWRITE_TAC[ARITH_RULE `MAX a b <= n <=> a <= n /\ b <= n`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!s. ns69g_x0 g (n,a,s) IN ns_sbox (&2) n a INTER ns_active c
                    ==> ns_pf_hs_lz c g (n,a,s) IN ns_pf_hs_freg L1 L2 mu /\
                        abs(ns_lF0 c g (n,a,s) - ns_pf_phase_LF c x) <= d / &7 /\
                        abs((ns_shear c n (ns69g_x0 g (n,a,s)))$1 - x$1 * ns_d1 1 (ns_pf_phase_LF c) x) <= d / &7 /\
                        abs((ns_shear c n (ns69g_x0 g (n,a,s)))$2 - ns_d1 1 (ns_pf_phase_LG c) x) <= d / &7`
  (LABEL_TAC "dat") THENL
   [X_GEN_TAC `s:bool` THEN DISCH_TAC THEN
    USE_THEN "loc" (MP_TAC o SPECL [`n:num`; `a:int#int#int`; `ns69g_x0 g (n,a,s)`; `x:real^3`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN ASM_REWRITE_TAC[ns_lF0; ns_lband; FST] THEN
    EXPAND_TAC "mu" THEN MATCH_MP_TAC NS_PF_HS_LZ_FREG THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "lam" (MP_TAC o SPECL [`g:ns69geo`; `(n:num,a:int#int#int,s:bool)`]) THEN
    REWRITE_TAC[ns_lband; FST] THEN ANTS_TAC THENL [ASM_MESON_TAC[IN_INTER]; ALL_TAC] THEN
    REWRITE_TAC[ns_lband; FST] THEN SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "dat" (fun th -> MP_TAC(MATCH_MP th
    (ASSUME `ns69g_x0 g (n,a,T) IN ns_sbox (&2) n a INTER ns_active c`))) THEN
  USE_THEN "dat" (fun th -> MP_TAC(MATCH_MP th
    (ASSUME `ns69g_x0 g (n,a,F) IN ns_sbox (&2) n a INTER ns_active c`))) THEN
  STRIP_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM dist] THEN USE_THEN "uc" MATCH_MP_TAC THEN ASM_REWRITE_TAC[dist] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `sum(1..dimindex(:3)) (\i. abs((ns_pf_hs_lz c g (n,a,F) - ns_pf_hs_lz c g (n,a,T))$i))` THEN
  REWRITE_TAC[NORM_LE_L1] THEN
  REWRITE_TAC[DIMINDEX_3; SUM_3; VECTOR_SUB_COMPONENT; ns_pf_hs_lz; VECTOR_3; ns_lband; FST] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ns_lF0; ns_lband; FST]) THEN REWRITE_TAC[ns_lF0; ns_lband; FST] THEN
  ASM_REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment h9: the Cramer bounds (7.29) at a point, from the cone algebra.  *)
(* For the normalized columns v1 = C(b+)/h+, v2 = C(b-)/h-, the scale-free  *)
(* Cramer solution y = [v1 | v2]^(-1) T has y_k >= c |T| and |y_k| <= C |T|; *)
(* then cramer(H, T)_k = y_k / h_k with h_k ~ S^(-1/2).                     *)
(* ========================================================================= *)

let NS_PF_HS_DIV_LOWER = prove
 (`!X R Q Dv P a t. &0 <= X /\ &0 <= t /\ &0 <= R /\ &0 <= Q /\ &0 < abs Dv /\ abs Dv <= Q /\
                    t <= R * a /\ X * R * Q * a <= abs P
                    ==> X * t <= abs P / abs Dv`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(X * t) * Q` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LE_MUL]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(X * (R * a)) * Q` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `X * R * Q * a <= abs P` THEN REAL_ARITH_TAC]);;

let NS_PF_HS_DIV_UPPER = prove
 (`!K t Dv P m. &0 < m /\ m <= abs Dv /\ &0 <= t /\ &0 <= K /\ abs P <= K * t
                ==> abs P / abs Dv <= K / m * t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < abs Dv` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `K * t` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(K / m * t) * abs Dv = (K * t) * (abs Dv / m)` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < m` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_RDIV_EQ; REAL_MUL_LID]);;

(* Nonnegativity of products and quotients of nonnegative factors.          *)
let NS_PF_HS_POS_TAC =
  REPEAT(FIRST[MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC; MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC;
               MATCH_MP_TAC REAL_POW_LE]) THEN ASM_REAL_ARITH_TAC;;

let NS_PF_HS_CONE_Y = prove
 (`!Dv P1 P2 a t A us e0 d.
     A < &0 /\ &0 < us /\ &0 < e0 /\ &0 <= d /\ d <= &1 /\ &0 <= a /\ &0 <= t /\
     Dv <= A * us /\ abs Dv <= (abs A + us + d) pow 2 /\
     P1 <= --(e0 * us / &2 * a) /\ P2 <= --(e0 * us / &2 * a) /\
     t <= (&1 + us / abs A) * a /\
     abs P1 <= (abs A + us + d) * t /\ abs P2 <= (abs A + us + d) * t
     ==> (e0 * us / &2) / ((&1 + us / abs A) * (abs A + us + &1) pow 2) * t <= P1 / Dv /\
         (e0 * us / &2) / ((&1 + us / abs A) * (abs A + us + &1) pow 2) * t <= P2 / Dv /\
         abs(P1 / Dv) <= (abs A + us + &1) / (abs A * us) * t /\
         abs(P2 / Dv) <= (abs A + us + &1) / (abs A * us) * t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < abs A /\ &0 < abs A * us /\ abs A * us <= abs Dv /\ &0 < abs Dv /\
                P1 / Dv = abs P1 / abs Dv /\ P2 / Dv = abs P2 / abs Dv /\
                e0 * us / &2 * a <= abs P1 /\ e0 * us / &2 * a <= abs P2`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < abs A /\ &0 < abs A * us /\ A * us < &0 /\ abs A * us = --(A * us)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_ARITH `x * y < &0 <=> &0 < --x * y`] THEN MATCH_MP_TAC REAL_LT_MUL THEN
        ASM_REAL_ARITH_TAC;
        SUBGOAL_THEN `abs A = --A` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= e0 * us / &2 * a` ASSUME_TAC THENL [NS_PF_HS_POS_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `abs P1 = --P1 /\ abs P2 = --P2 /\ abs Dv = --Dv` STRIP_ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC) THEN
    REWRITE_TAC[real_div; REAL_INV_NEG; REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &1 + us / abs A /\ &0 < (abs A + us + &1) pow 2 /\
                abs Dv <= (abs A + us + &1) pow 2 /\ abs A + us + d <= abs A + us + &1`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 < &1 + x`) THEN MATCH_MP_TAC REAL_LE_DIV THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(abs A + us + d) pow 2` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_ABS_DIV; REAL_ABS_ABS] THEN
  SUBGOAL_THEN `(e0 * us / &2) / ((&1 + us / abs A) * (abs A + us + &1) pow 2) *
                (&1 + us / abs A) * (abs A + us + &1) pow 2 * a = e0 * us / &2 * a` ASSUME_TAC THENL
   [SUBGOAL_THEN `~((&1 + us / abs A) * (abs A + us + &1) pow 2 = &0)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
      CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (e0 * us / &2) / ((&1 + us / abs A) * (abs A + us + &1) pow 2)` ASSUME_TAC THENL
   [NS_PF_HS_POS_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_HS_DIV_LOWER THEN
    MAP_EVERY EXISTS_TAC [`&1 + us / abs A`; `(abs A + us + &1) pow 2`; `a:real`] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC NS_PF_HS_DIV_LOWER THEN
    MAP_EVERY EXISTS_TAC [`&1 + us / abs A`; `(abs A + us + &1) pow 2`; `a:real`] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC NS_PF_HS_DIV_UPPER THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(abs A + us + d) * t` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_HS_DIV_UPPER THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(abs A + us + d) * t` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]]);;

(* The Cramer formulas of a matrix with columns u, w.                         *)
let NS_PF_HS_COLS_CRAMER = prove
 (`!(u:real^2) (w:real^2) (Tt:real^2).
     let H = (lambda i j. if j = 1 then u$i else w$i):real^2^2 in
     ns_det2 H = ns_pf_hs_rot u dot w /\
     ns_cramer H Tt = vector[(ns_pf_hs_rot Tt dot w) / (ns_pf_hs_rot u dot w);
                            (ns_pf_hs_rot u dot Tt) / (ns_pf_hs_rot u dot w)]:real^2`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SIMP_TAC[ns_det2; ns_cramer; LAMBDA_BETA; DIMINDEX_2; ARITH; NS_PF_HS_ROT_FACTS] THEN
  REWRITE_TAC[REAL_ARITH `(w:real^2)$1 * (u:real^2)$2 = u$2 * w$1`;
              REAL_ARITH `(w:real^2)$1 * (Tt:real^2)$2 = Tt$2 * w$1`;
              REAL_ARITH `(Tt:real^2)$1 * (u:real^2)$2 = u$2 * Tt$1`]);;

let NS_PF_HS_INV_SCALE = prove
 (`!h S Ch. &0 < h /\ &1 <= S /\ sqrt S * h <= Ch ==> sqrt S / Ch <= inv h`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sqrt S /\ &0 < Ch` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < sqrt S` ASSUME_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `sqrt S * h` THEN
    ASM_SIMP_TAC[REAL_LT_MUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `inv h * (sqrt S * h)` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_ARITH `inv h * (s * h) = s * (h * inv h)`] THEN
    ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ; REAL_MUL_RID; REAL_LE_REFL];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE]]);;

let NS_PF_HS_INV_UPPER = prove
 (`!h S h0. &0 < h0 /\ &1 <= S /\ h0 <= sqrt S * h ==> &0 < h /\ inv h <= sqrt S / h0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sqrt S` ASSUME_TAC THENL [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < h` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < sqrt S * h` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_MUL_EQ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `sqrt S / h0 = inv(h0 / sqrt S)` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_INV_DIV]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_LDIV_EQ] THEN
  ASM_REAL_ARITH_TAC);;

(* Small arithmetic steps of the Cramer bounds (kept apart from the long   *)
(* hypothesis lists, where ASM_REAL_ARITH_TAC case-splits on every abs).   *)
let NS_PF_HS_DET_ARITH = prove
 (`!h0 S hT hF a Dv.
     &0 < h0 /\ &1 <= S /\ h0 <= sqrt S * hT /\ h0 <= sqrt S * hF /\ &0 <= a /\ a <= abs Dv
     ==> h0 pow 2 * a / S <= abs(hT * hF * Dv)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sqrt S` ASSUME_TAC THENL [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `S = sqrt S pow 2` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `s = sqrt S` THEN
  SUBGOAL_THEN `h0 / s <= hT /\ h0 / s <= hF /\ &0 < h0 / s` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LT_DIV] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `h0 pow 2 * a / s pow 2 = (h0 / s) * (h0 / s) * a` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < s` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_HS_CRAMER_LOW_ARITH = prove
 (`!X t P D s Ch h. &0 <= X /\ &0 <= t /\ X * t <= P / D /\ &0 <= s / Ch /\ s / Ch <= inv h
                    ==> X * (s / Ch) * t <= P / D * inv h`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(X * t) * (s / Ch)` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LE_MUL]]);;

let NS_PF_HS_CRAMER_UP_ARITH = prove
 (`!p q u v Y t s h0. abs p <= Y * t /\ abs q <= Y * t /\ abs u <= s / h0 /\ abs v <= s / h0
                      ==> norm(vector[p * u; q * v]:real^2) <= &2 * Y * (s / h0) * t`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `abs(p * u) + abs(q * v)` THEN CONJ_TAC THENL
   [MP_TAC(ISPEC `vector[p * u; q * v]:real^2` NORM_LE_L1) THEN
    REWRITE_TAC[DIMINDEX_2; SUM_2; VECTOR_2];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= (Y * t) * w /\ b <= (Y * t) * w ==> a + b <= &2 * Y * w * t`) THEN
  CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS]);;

let NS_PF_HS_CONE_H = prove
 (`!(N:real^2) A us e0 (Tt:real^2) (colT:real^2) (colF:real^2) hT hF S d h0 Ch.
     norm N = &1 /\ A < &0 /\ &0 < us /\ &0 < e0 /\
     Tt dot N < &0 /\ abs A * abs(Tt dot ns_pf_hs_rot N) <= (&1 - e0) * us * abs(Tt dot N) /\
     norm(inv hT % colT - (A % N - us % ns_pf_hs_rot N)) <= d /\
     norm(inv hF % colF - (A % N + us % ns_pf_hs_rot N)) <= d /\
     &0 <= d /\ d <= &1 /\ (&2 * (abs A + us) + &1) * d <= abs A * us / &2 /\
     (&1 + us / abs A) * d <= e0 * us / &2 /\
     &1 <= S /\ &0 < h0 /\ h0 <= sqrt S * hT /\ sqrt S * hT <= Ch /\ h0 <= sqrt S * hF /\ sqrt S * hF <= Ch
     ==> let H = (lambda i j. if j = 1 then colT$i else colF$i):real^2^2 in
         h0 pow 2 * (abs A * us) / S <= abs(ns_det2 H) /\
         (e0 * us / &2) / ((&1 + us / abs A) * (abs A + us + &1) pow 2) * (sqrt S / Ch) * norm Tt
           <= ns_cramer H Tt$1 /\
         (e0 * us / &2) / ((&1 + us / abs A) * (abs A + us + &1) pow 2) * (sqrt S / Ch) * norm Tt
           <= ns_cramer H Tt$2 /\
         norm(ns_cramer H Tt) <= &2 * (abs A + us + &1) / (abs A * us) * (sqrt S / h0) * norm Tt`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(SPECL [`hT:real`; `S:real`; `h0:real`] NS_PF_HS_INV_UPPER) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`hF:real`; `S:real`; `h0:real`] NS_PF_HS_INV_UPPER) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`hT:real`; `S:real`; `Ch:real`] NS_PF_HS_INV_SCALE) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`hF:real`; `S:real`; `Ch:real`] NS_PF_HS_INV_SCALE) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < sqrt S /\ &0 < Ch` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < sqrt S` ASSUME_TAC THENL [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `sqrt S * hT` THEN
    ASM_SIMP_TAC[REAL_LT_MUL];
    ALL_TAC] THEN
  ABBREV_TAC `v1 = inv hT % (colT:real^2)` THEN ABBREV_TAC `v2 = inv hF % (colF:real^2)` THEN
  SUBGOAL_THEN `colT = hT % (v1:real^2) /\ colF = hF % (v2:real^2)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["v1"; "v2"] THEN
    ASM_SIMP_TAC[VECTOR_MUL_ASSOC; REAL_MUL_RINV; REAL_LT_IMP_NZ; VECTOR_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:real^2`; `A:real`; `us:real`; `e0:real`; `Tt:real^2`; `v1:real^2`; `v2:real^2`; `d:real`]
         NS_PF_HS_CONE2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs(ns_pf_hs_rot v1 dot (v2:real^2)) <= (abs A + us + d) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `norm(v1:real^2) * norm(v2:real^2)` THEN
    REWRITE_TAC[NS_PF_HS_CR_BOUND; REAL_POW_2] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[NORM_POS_LE] THEN
    SUBGOAL_THEN `norm(ns_pf_hs_rot (N:real^2)) = &1` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[NS_PF_HS_ROT_FACTS]; ALL_TAC] THEN
    CONJ_TAC THEN
    MATCH_MP_TAC(NORM_ARITH `!m:real^2. norm m <= a + b /\ norm(v - m) <= d ==> norm v <= a + b + d`) THENL
     [EXISTS_TAC `A % (N:real^2) - us % ns_pf_hs_rot N` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(NORM_ARITH `norm(x:real^2) <= a /\ norm(y:real^2) <= b ==> norm(x - y) <= a + b`);
      EXISTS_TAC `A % (N:real^2) + us % ns_pf_hs_rot N` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(NORM_ARITH `norm(x:real^2) <= a /\ norm(y:real^2) <= b ==> norm(x + y) <= a + b`)] THEN
    ASM_REWRITE_TAC[NORM_MUL; REAL_MUL_RID] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`ns_pf_hs_rot v1 dot (v2:real^2)`; `ns_pf_hs_rot (Tt:real^2) dot v2`;
                `ns_pf_hs_rot v1 dot (Tt:real^2)`; `abs((Tt:real^2) dot N)`; `norm(Tt:real^2)`;
                `A:real`; `us:real`; `e0:real`; `d:real`] NS_PF_HS_CONE_Y) THEN
  ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`hT % (v1:real^2)`; `hF % (v2:real^2)`; `Tt:real^2`] NS_PF_HS_COLS_CRAMER) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  REWRITE_TAC[VECTOR_2] THEN
  SUBGOAL_THEN `ns_pf_hs_rot (hT % (v1:real^2)) = hT % ns_pf_hs_rot v1` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`hT:real`; `&0`; `v1:real^2`; `vec 0:real^2`]
      (CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 NS_PF_HS_ROT_FACTS)))))) THEN
    REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID];
    ALL_TAC] THEN
  REWRITE_TAC[DOT_LMUL; DOT_RMUL] THEN
  ABBREV_TAC `Dv = ns_pf_hs_rot v1 dot (v2:real^2)` THEN
  ABBREV_TAC `P1 = ns_pf_hs_rot (Tt:real^2) dot (v2:real^2)` THEN
  ABBREV_TAC `P2 = ns_pf_hs_rot v1 dot (Tt:real^2)` THEN
  SUBGOAL_THEN `A * us < &0` ASSUME_TAC THENL
   [MP_TAC(SPECL [`--A`; `us:real`] REAL_LT_MUL) THEN REWRITE_TAC[REAL_MUL_LNEG] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(Dv = &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(hF * P1) / (hT * hF * Dv) = (P1 / Dv) * inv hT /\
                (hT * P2) / (hT * hF * Dv) = (P2 / Dv) * inv hF`
  (fun th -> REWRITE_TAC[th]) THENL
   [SUBGOAL_THEN `~(hT = &0) /\ ~(hF = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `~(Dv = &0)` THEN REPEAT(POP_ASSUM(K ALL_TAC)) THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= abs A * us /\ abs A * us <= abs Dv` STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`Dv <= A * us`; `A * us < &0`; `A < &0`] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (e0 * us / &2) / ((&1 + us / abs A) * (abs A + us + &1) pow 2)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [UNDISCH_TAC `&0 < e0` THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_DIV THEN UNDISCH_TAC `&0 < us` THEN REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= &1 + x`) THEN MATCH_MP_TAC REAL_LE_DIV THEN
        UNDISCH_TAC `&0 < us` THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_LE THEN UNDISCH_TAC `&0 < us` THEN REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= sqrt S / Ch` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `abs(inv hT) <= sqrt S / h0 /\ abs(inv hF) <= sqrt S / h0` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_ABS_INV; REAL_ARITH `&0 < h ==> abs h = h`]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_HS_DET_ARITH THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_HS_CRAMER_LOW_ARITH THEN ASM_REWRITE_TAC[NORM_POS_LE];
    MATCH_MP_TAC NS_PF_HS_CRAMER_LOW_ARITH THEN ASM_REWRITE_TAC[NORM_POS_LE];
    MATCH_MP_TAC NS_PF_HS_CRAMER_UP_ARITH THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Fragment h10: the bounds (7.29) on D, uniformly in the band.  The cone     *)
(* algebra of h9 at a point, made uniform with the label bounds L1, L2 of     *)
(* NS_PF_PHASE_LABEL_LAM_ALL (|A| between L1 and L2 sqrt(1 + us^2)), the     *)
(* margin dmax of the cone conditions and the Cramer constant xmin; then the  *)
(* pointwise statement at a label pair in terms of the frame data of (n,a,T). *)
(* ========================================================================= *)

let ns_pf_hs_dmax = new_definition
 `ns_pf_hs_dmax Amin Amax us e0 =
    min (&1) (min (Amin * us / (&2 * (&2 * (Amax + us) + &1))) (e0 * us / (&2 * (&1 + us / Amin))))`;;

let ns_pf_hs_xmin = new_definition
 `ns_pf_hs_xmin Amin Amax us e0 = (e0 * us / &2) / ((&1 + us / Amin) * (Amax + us + &1) pow 2)`;;

let NS_PF_HS_DMAX_FACTS = prove
 (`!Amin Amax us e0 a.
     &0 < Amin /\ Amin <= a /\ a <= Amax /\ &0 < us /\ &0 < e0
     ==> &0 < ns_pf_hs_dmax Amin Amax us e0 /\ ns_pf_hs_dmax Amin Amax us e0 <= &1 /\
         (&2 * (a + us) + &1) * ns_pf_hs_dmax Amin Amax us e0 <= a * us / &2 /\
         (&1 + us / a) * ns_pf_hs_dmax Amin Amax us e0 <= e0 * us / &2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_pf_hs_dmax] THEN
  ABBREV_TAC `d1 = Amin * us / (&2 * (&2 * (Amax + us) + &1))` THEN
  ABBREV_TAC `d2 = e0 * us / (&2 * (&1 + us / Amin))` THEN
  SUBGOAL_THEN `&0 < us / Amin /\ us / a <= us / Amin /\ &0 < us / a` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < d1 /\ (&2 * (Amax + us) + &1) * d1 = Amin * us / &2 /\
                &0 < d2 /\ (&1 + us / Amin) * d2 = e0 * us / &2` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["d1"; "d2"] THEN
    SUBGOAL_THEN `&0 < &2 * (Amax + us) + &1 /\ &0 < &1 + us / Amin` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_DIV THEN
      ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `&0 < &2 * (Amax + us) + &1` THEN CONV_TAC REAL_FIELD;
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_DIV THEN
      ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `&0 < &1 + us / Amin` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  ABBREV_TAC `d = min (&1) (min d1 d2)` THEN
  SUBGOAL_THEN `&0 < d /\ d <= &1 /\ d <= d1 /\ d <= d2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&2 * (Amax + us) + &1) * d1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&1 + us / Amin) * d2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[REAL_LE_REFL]]]);;

let NS_PF_HS_XMIN_FACTS = prove
 (`!Amin Amax us e0 a.
     &0 < Amin /\ Amin <= a /\ a <= Amax /\ &0 < us /\ &0 < e0
     ==> &0 < ns_pf_hs_xmin Amin Amax us e0 /\
         ns_pf_hs_xmin Amin Amax us e0 <= (e0 * us / &2) / ((&1 + us / a) * (a + us + &1) pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_pf_hs_xmin] THEN
  SUBGOAL_THEN `&0 < us / Amin /\ us / a <= us / Amin /\ &0 < us / a` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < e0 * us / &2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (&1 + us / a) * (a + us + &1) pow 2 /\
                (&1 + us / a) * (a + us + &1) pow 2 <= (&1 + us / Amin) * (Amax + us + &1) pow 2`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ONCE_REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[]);;

let NS_PF_HS_NORMCOL = prove
 (`!h S Ch (col:real^2) (m:real^2).
     &0 < h /\ &1 <= S /\ sqrt S * norm(col - h % m) <= Ch * h
     ==> norm(inv h % col - m) <= Ch / sqrt S`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sqrt S` ASSUME_TAC THENL [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `inv h % (col:real^2) - m = inv h % (col - h % m)` SUBST1_TAC THENL
   [REWRITE_TAC[VECTOR_SUB_LDISTRIB; VECTOR_MUL_ASSOC] THEN
    ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ; VECTOR_MUL_LID];
    ALL_TAC] THEN
  REWRITE_TAC[NORM_MUL] THEN ASM_SIMP_TAC[REAL_ABS_INV; REAL_ARITH `&0 < h ==> abs h = h`] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  SUBGOAL_THEN `(inv h * norm(col - h % m:real^2)) * sqrt S = inv h * (sqrt S * norm(col - h % m))`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `inv h * (Ch * h)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
    REWRITE_TAC[REAL_ARITH `inv h * (Ch * h) = Ch * (h * inv h)`] THEN
    ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ; REAL_MUL_RID; REAL_LE_REFL]]);;

let NS_PF_HS_UNIF_ARITH = prove
 (`!a Amin Amax us h0 S X Xm t s Ch dt c1 c2 cn.
     &0 < Amin /\ Amin <= a /\ a <= Amax /\ &0 < us /\ &0 < h0 /\ &1 <= S /\ &0 <= t /\ &0 < s /\
     &0 < Ch /\ Xm <= X /\
     h0 pow 2 * (a * us) / S <= dt /\ X * (s / Ch) * t <= c1 /\ X * (s / Ch) * t <= c2 /\
     cn <= &2 * (a + us + &1) / (a * us) * (s / h0) * t
     ==> h0 pow 2 * (Amin * us) / S <= dt /\ Xm * (s / Ch) * t <= c1 /\ Xm * (s / Ch) * t <= c2 /\
         cn <= &2 * (Amax + us + &1) / (Amin * us) * (s / h0) * t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < S /\ &0 < a /\ &0 <= (s / Ch) * t` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_DIV THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `h0 pow 2 * (a * us) / S` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `X * (s / Ch) * t` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `X * (s / Ch) * t` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 * (a + us + &1) / (a * us) * (s / h0) * t` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(Amax + us + &1) / (a * us)` THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_LT_MUL] THEN ASM_REAL_ARITH_TAC;
        ONCE_REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
         [ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
           [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
            MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC]]];
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_DIV THEN
      ASM_REAL_ARITH_TAC]]);;

let NS_PF_HS_CONE_UNIF = prove
 (`!(N:real^2) A us e0 (Tt:real^2) (colT:real^2) (colF:real^2) (mF:real^2) hT hF S h0 Ch Amin Amax e.
     norm N = &1 /\ A < &0 /\ &0 < us /\ &0 < e0 /\ &0 < Amin /\ Amin <= abs A /\ abs A <= Amax /\
     Tt dot N < &0 /\ abs A * abs(Tt dot ns_pf_hs_rot N) <= (&1 - e0) * us * abs(Tt dot N) /\
     &1 <= S /\ &0 < h0 /\ h0 <= sqrt S * hT /\ sqrt S * hT <= Ch /\ h0 <= sqrt S * hF /\ sqrt S * hF <= Ch /\
     sqrt S * norm(colT - hT % (A % N - us % ns_pf_hs_rot N)) <= Ch * hT /\
     sqrt S * norm(colF - hF % mF) <= Ch * hF /\ norm(mF - (A % N + us % ns_pf_hs_rot N)) <= e /\
     Ch / sqrt S + e <= ns_pf_hs_dmax Amin Amax us e0
     ==> let H = (lambda i j. if j = 1 then colT$i else colF$i):real^2^2 in
         h0 pow 2 * (Amin * us) / S <= abs(ns_det2 H) /\
         ns_pf_hs_xmin Amin Amax us e0 * (sqrt S / Ch) * norm Tt <= ns_cramer H Tt$1 /\
         ns_pf_hs_xmin Amin Amax us e0 * (sqrt S / Ch) * norm Tt <= ns_cramer H Tt$2 /\
         norm(ns_cramer H Tt) <= &2 * (Amax + us + &1) / (Amin * us) * (sqrt S / h0) * norm Tt`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Amin:real`; `Amax:real`; `us:real`; `e0:real`; `abs A`] NS_PF_HS_DMAX_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`Amin:real`; `Amax:real`; `us:real`; `e0:real`; `abs A`] NS_PF_HS_XMIN_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC `d = ns_pf_hs_dmax Amin Amax us e0` THEN
  SUBGOAL_THEN `&0 < hT /\ &0 < hF` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL [`hT:real`; `S:real`; `h0:real`] NS_PF_HS_INV_UPPER);
      MP_TAC(SPECL [`hF:real`; `S:real`; `h0:real`] NS_PF_HS_INV_UPPER)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt S /\ &0 < Ch` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < sqrt S` ASSUME_TAC THENL [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `sqrt S * hT` THEN
    ASM_SIMP_TAC[REAL_LT_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= e /\ &0 <= Ch / sqrt S` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `norm(mF - (A % N + us % ns_pf_hs_rot N):real^2)` THEN ASM_REWRITE_TAC[NORM_POS_LE];
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(inv hT % colT - (A % N - us % ns_pf_hs_rot N):real^2) <= d /\
                norm(inv hF % colF - (A % N + us % ns_pf_hs_rot N):real^2) <= d` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `Ch / sqrt S` THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_HS_NORMCOL THEN ASM_REWRITE_TAC[];
        MAP_EVERY UNDISCH_TAC [`Ch / sqrt S + e <= d`; `&0 <= e`] THEN REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `Ch / sqrt S + e` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(NORM_ARITH `!m:real^2. norm(v - m) <= a /\ norm(m - w) <= b ==> norm(v - w) <= a + b`) THEN
      EXISTS_TAC `mF:real^2` THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_HS_NORMCOL THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`N:real^2`; `A:real`; `us:real`; `e0:real`; `Tt:real^2`; `colT:real^2`; `colF:real^2`;
                `hT:real`; `hF:real`; `S:real`; `d:real`; `h0:real`; `Ch:real`] NS_PF_HS_CONE_H) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_HS_UNIF_ARITH THEN
  MAP_EVERY EXISTS_TAC [`abs A`; `(e0 * us / &2) / ((&1 + us / abs A) * (abs A + us + &1) pow 2)`] THEN
  ASM_REWRITE_TAC[NORM_POS_LE]);;

let NS_PF_HS_LC0_NEG = prove
 (`!lam F0 N1 G L1.
     &0 < L1 /\ L1 <= lam /\ L1 <= F0 /\ &0 <= G /\ lam pow 2 = --(&2 * F0 * N1) * (&2 * F0 * N1 + G)
     ==> &2 * F0 * N1 < &0 /\ lam / (&2 * F0 * N1) < &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < lam pow 2` ASSUME_TAC THENL [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&2 * F0 * N1 < &0` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= (&2 * F0 * N1) * (&2 * F0 * N1 + G)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `&0 < lam pow 2` THEN
    UNDISCH_TAC `lam pow 2 = --(&2 * F0 * N1) * (&2 * F0 * N1 + G)` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < lam / --(&2 * F0 * N1)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[real_div; REAL_INV_NEG] THEN REAL_ARITH_TAC]);;

let NS_PF_HS_M_FRAME = prove
 (`!(c:ns69ctx) (g:ns69geo) us n (a:int#int#int).
     ns_pf_hs_m c g us (n,a,T) =
       (ns_lc0 c g (n,a,T) * sqrt(&1 + us pow 2)) % ns_lN c g (n,a,T) - us % ns_pf_hs_rot (ns_lN c g (n,a,T)) /\
     ns_pf_hs_m c g us (n,a,F) = ns_pf_hs_fm us (ns_pf_hs_lz c g (n,a,F)) /\
     ns_pf_hs_fm us (ns_pf_hs_lz c g (n,a,T)) =
       (ns_lc0 c g (n,a,T) * sqrt(&1 + us pow 2)) % ns_lN c g (n,a,T) + us % ns_pf_hs_rot (ns_lN c g (n,a,T))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_pf_hs_m; ns_pf_hs_fm; ns_lsign; NS_PF_HS_LZ_FRAME] THEN
  REWRITE_TAC[GSYM(CONJUNCT1(CONJUNCT2(SPEC_ALL NS_PF_HS_LZ_FRAME)));
              GSYM(CONJUNCT2(CONJUNCT2(CONJUNCT2(SPEC_ALL NS_PF_HS_LZ_FRAME))))] THEN
  REWRITE_TAC[REAL_MUL_LID] THEN VECTOR_ARITH_TAC);;

let NS_PF_HS_LN_NORM = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     &0 < norm(ns_shear c (ns_lband lab) (ns69g_x0 g lab)) ==> norm(ns_lN c g lab) = &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_lN; NORM_MUL; REAL_ABS_INV; REAL_ABS_NORM] THEN
  MATCH_MP_TAC REAL_MUL_LINV THEN ASM_REAL_ARITH_TAC);;

let NS_PF_HS_CONE_PT = prove
 (`!(c:ns69ctx) (g:ns69geo) us n (a:int#int#int) (x:real^3) (colT:real^2) (colF:real^2) hT hF L1 L2 e0 h0 Cq.
     &0 < us /\ &0 < e0 /\ &0 < L1 /\ L1 <= L2 /\ &0 < h0 /\ 1 <= n /\
     &0 < norm(ns_shear c n (ns69g_x0 g (n,a,T))) /\
     L1 <= ns_lF0 c g (n,a,T) /\ L1 <= ns_llam0 c g (n,a,T) /\
     L1 <= abs(ns_lc0 c g (n,a,T)) /\ abs(ns_lc0 c g (n,a,T)) <= L2 /\
     ns_llam0 c g (n,a,T) pow 2 =
       --(&2 * ns_lF0 c g (n,a,T) * ns_lN c g (n,a,T)$1) *
       (&2 * ns_lF0 c g (n,a,T) * ns_lN c g (n,a,T)$1 + norm(ns_shear c n (ns69g_x0 g (n,a,T)))) /\
     ns_T0star c x dot ns_lN c g (n,a,T) < &0 /\
     abs(ns_lc0 c g (n,a,T) * (ns_T0star c x dot ns_lK c g (n,a,T))) * sqrt(&1 + us pow 2) <=
       (&1 - e0) * us * abs(ns_T0star c x dot ns_lN c g (n,a,T)) /\
     norm(ns_pf_hs_fm us (ns_pf_hs_lz c g (n,a,F)) - ns_pf_hs_fm us (ns_pf_hs_lz c g (n,a,T)))
       <= ns_pf_hs_dmax L1 (L2 * sqrt(&1 + us pow 2)) us e0 / &2 /\
     Cq / sqrt(ns_bS n) <= ns_pf_hs_dmax L1 (L2 * sqrt(&1 + us pow 2)) us e0 / &2 /\
     h0 <= sqrt(ns_bS n) * hT /\ sqrt(ns_bS n) * hT <= Cq /\
     sqrt(ns_bS n) * norm(colT - hT % ns_pf_hs_m c g us (n,a,T)) <= Cq * hT /\
     h0 <= sqrt(ns_bS n) * hF /\ sqrt(ns_bS n) * hF <= Cq /\
     sqrt(ns_bS n) * norm(colF - hF % ns_pf_hs_m c g us (n,a,F)) <= Cq * hF
     ==> let H = (lambda i j. if j = 1 then colT$i else colF$i):real^2^2 in
         h0 pow 2 * (L1 * us) / ns_bS n <= abs(ns_det2 H) /\
         ns_pf_hs_xmin L1 (L2 * sqrt(&1 + us pow 2)) us e0 * (sqrt(ns_bS n) / Cq) * norm(ns_T0star c x)
           <= ns_cramer H (ns_T0star c x)$1 /\
         ns_pf_hs_xmin L1 (L2 * sqrt(&1 + us pow 2)) us e0 * (sqrt(ns_bS n) / Cq) * norm(ns_T0star c x)
           <= ns_cramer H (ns_T0star c x)$2 /\
         norm(ns_cramer H (ns_T0star c x))
           <= &2 * (L2 * sqrt(&1 + us pow 2) + us + &1) / (L1 * us) * (sqrt(ns_bS n) / h0) *
              norm(ns_T0star c x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NS_PF_HS_M_FRAME]) THEN
  ABBREV_TAC `sq = sqrt(&1 + us pow 2)` THEN
  SUBGOAL_THEN `&1 <= sq` ASSUME_TAC THENL
   [EXPAND_TAC "sq" THEN GEN_REWRITE_TAC LAND_CONV [GSYM SQRT_1] THEN MATCH_MP_TAC SQRT_MONO_LE THEN
    MP_TAC(SPEC `us:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`ns_llam0 c g (n,a,T)`; `ns_lF0 c g (n,a,T)`; `ns_lN c g (n,a,T)$1`;
                `norm(ns_shear c n (ns69g_x0 g (n,a,T)))`; `L1:real`] NS_PF_HS_LC0_NEG) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[NORM_POS_LE]; REWRITE_TAC[GSYM ns_lc0] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `norm(ns_lN c g (n,a,T)) = &1` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_HS_LN_NORM THEN ASM_REWRITE_TAC[ns_lband]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= ns_bS n` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_lc0 c g (n,a,T) * sq < &0 /\ abs(ns_lc0 c g (n,a,T) * sq) = abs(ns_lc0 c g (n,a,T)) * sq`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL [`--(ns_lc0 c g (n,a,T))`; `sq:real`] REAL_LT_MUL) THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ABS_MUL] THEN AP_TERM_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`ns_lN c g (n,a,T)`; `ns_lc0 c g (n,a,T) * sq`; `us:real`; `e0:real`; `ns_T0star c x`;
                `colT:real^2`; `colF:real^2`; `ns_pf_hs_fm us (ns_pf_hs_lz c g (n,a,F))`; `hT:real`; `hF:real`;
                `ns_bS n`; `h0:real`; `Cq:real`; `L1:real`; `L2 * sq`;
                `ns_pf_hs_dmax L1 (L2 * sq) us e0 / &2`] NS_PF_HS_CONE_UNIF) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `abs(ns_lc0 c g (n,a,T)) <= abs(ns_lc0 c g (n,a,T)) * sq` MP_TAC THENL
       [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_REWRITE_TAC[REAL_ABS_POS];
        ALL_TAC] THEN
      UNDISCH_TAC `L1 <= abs(ns_lc0 c g (n,a,T))` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `abs(ns_lc0 c g (n,a,T) * (ns_T0star c x dot ns_lK c g (n,a,T))) * sq <=
                   (&1 - e0) * us * abs(ns_T0star c x dot ns_lN c g (n,a,T))` THEN
      REWRITE_TAC[CONJUNCT1(CONJUNCT2(CONJUNCT2(SPEC_ALL NS_PF_HS_LZ_FRAME)))] THEN
      MATCH_MP_TAC(REAL_ARITH `a = b ==> a <= z ==> b <= z`) THEN
      REWRITE_TAC[REAL_ABS_MUL] THEN REAL_ARITH_TAC;
      UNDISCH_TAC `Cq / sqrt(ns_bS n) <= ns_pf_hs_dmax L1 (L2 * sq) us e0 / &2` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN SIMP_TAC[]);;

(* ========================================================================= *)
(* Fragment h11: the bounds (7.29) on D, eventually in the first band.  From  *)
(* the strong pulses (NS_PF_PULSE_STRONG), the column estimates (7.28)        *)
(* (NS_PF_HS_COL_EST), the cone margin of the threshold geometry             *)
(* (ucone at with_n0 g N, with frames invariant under with_n0), the label    *)
(* bounds and the frame comparison of the two signs (h8): det H >= c2 / S,   *)
(* c2 sqrt(S) w <= cramer_k and |cramer| <= C2 sqrt(S) |T| on D(n,a).        *)
(* ========================================================================= *)

let NS_PF_HS_M_WITHN0 = prove
 (`!(c:ns69ctx) (g:ns69geo) us n1 lab. ns_pf_hs_m c (ns69g_with_n0 g n1) us lab = ns_pf_hs_m c g us lab`,
  REWRITE_TAC[ns_pf_hs_m; NS_PF_PULSE_WITHN0_WAVE; NS_PF_PULSE_WITHN0_LC0]);;

let NS_PF_HS_FINAL_ARITH = prove
 (`!S w t X Cq ct h0 L1 us Amx dt y1 y2 cn.
     &1 <= S /\ &0 < Cq /\ &0 < h0 /\ &0 < L1 /\ &0 < us /\ &0 <= w /\ ct * w <= t /\ &0 <= X /\
     h0 pow 2 * (L1 * us) / S <= dt /\ X * (sqrt S / Cq) * t <= y1 /\ X * (sqrt S / Cq) * t <= y2 /\
     cn <= &2 * (Amx + us + &1) / (L1 * us) * (sqrt S / h0) * t
     ==> min (h0 pow 2 * (L1 * us)) (X * ct / Cq) * sqrt S * w <= y1 /\
         min (h0 pow 2 * (L1 * us)) (X * ct / Cq) * sqrt S * w <= y2 /\
         cn <= (&2 * (Amx + us + &1) / (L1 * us) / h0) * sqrt S * t /\
         min (h0 pow 2 * (L1 * us)) (X * ct / Cq) / S <= dt`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < S /\ &0 < sqrt S` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC]; ALL_TAC] THEN
  ABBREV_TAC `m = min (h0 pow 2 * (L1 * us)) (X * ct / Cq)` THEN
  SUBGOAL_THEN `m <= h0 pow 2 * (L1 * us) /\ m <= X * ct / Cq` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "m" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `m * sqrt S * w <= X * (sqrt S / Cq) * t` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(X * ct / Cq) * sqrt S * w` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `(X * ct / Cq) * sqrt S * w = (X * (sqrt S / Cq)) * (ct * w)` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < Cq` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `X * (sqrt S / Cq) * t = (X * (sqrt S / Cq)) * t` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[REAL_LE_TRANS];
    ASM_MESON_TAC[REAL_LE_TRANS];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 * (Amx + us + &1) / (L1 * us) * (sqrt S / h0) * t` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN UNDISCH_TAC `&0 < h0` THEN CONV_TAC REAL_FIELD;
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `h0 pow 2 * (L1 * us) / S` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `h0 pow 2 * (L1 * us) / S = (h0 pow 2 * (L1 * us)) / S` SUBST1_TAC THENL
     [REWRITE_TAC[real_div; REAL_MUL_ASSOC]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ]]);;

let NS_PF_HS_CONE_D = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1.
     ns69_setup c g us /\ &0 < c1 /\ ns_eventually_g g (\g'. ns_pf_cov_ucone c g' us)
     ==> ?N c2 C2. &0 < c2 /\ 8 <= N /\ ns69g_n0 g <= N /\
           !n1 th n a p.
             N <= n1 /\ ns_pf_cov_hpulse c (ns69g_with_n0 g n1) us Cp c1 th /\
             (n,a,T) IN ns_labels c (ns69g_with_n0 g n1) /\ p IN ns_cshell c /\
             fstcart p IN ns_sbox (&2) n a
             ==> c2 * sqrt(ns_bS n) * ns_shellw c p <=
                   ns_cramer (ns_pf_cov_H c (ns69g_with_n0 g n1) th n a p) (ns_T0star c (fstcart p))$1 /\
                 c2 * sqrt(ns_bS n) * ns_shellw c p <=
                   ns_cramer (ns_pf_cov_H c (ns69g_with_n0 g n1) th n a p) (ns_T0star c (fstcart p))$2 /\
                 norm(ns_cramer (ns_pf_cov_H c (ns69g_with_n0 g n1) th n a p) (ns_T0star c (fstcart p))) <=
                   C2 * sqrt(ns_bS n) * norm(ns_T0star c (fstcart p)) /\
                 c2 / ns_bS n <= abs(ns_det2 (ns_pf_cov_H c (ns69g_with_n0 g n1) th n a p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ &0 < us` STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  (* the strong pulses, eventually *)
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_PULSE_STRONG) THEN
  ASM_REWRITE_TAC[ns_eventually_g] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cs:real` (X_CHOOSE_THEN `cs:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `Ns:num` (LABEL_TAC "strong"))))) THEN
  (* the column estimates (7.28) *)
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Cp:real`; `c1:real`; `Cs:real`; `cs:real`]
         NS_PF_HS_COL_EST) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Ch:real` (X_CHOOSE_THEN `h0:real` (X_CHOOSE_THEN `Nc:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "col"))))) THEN
  (* the cone margin, taken at the threshold geometry *)
  FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term (fun t -> t = `ns_pf_cov_ucone`)) (concl th))) THEN
  REWRITE_TAC[ns_eventually_g] THEN DISCH_THEN(X_CHOOSE_THEN `Nu:num` (LABEL_TAC "uc")) THEN
  USE_THEN "uc" (MP_TAC o SPEC `MAX Nu (ns69g_n0 g)`) THEN
  REWRITE_TAC[ARITH_RULE `Nu <= MAX Nu m`; ns_pf_cov_ucone] THEN
  DISCH_THEN(X_CHOOSE_THEN `e0:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "e0"))) THEN
  (* the label bounds *)
  MP_TAC(SPEC `c:ns69ctx` NS_PF_PHASE_LABEL_LAM_ALL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `L1:real` (X_CHOOSE_THEN `L2:real` (X_CHOOSE_THEN `Nl:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lam")))))) THEN
  SUBGOAL_THEN `&1 <= sqrt(&1 + us pow 2)` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM SQRT_1] THEN MATCH_MP_TAC SQRT_MONO_LE THEN
    MP_TAC(SPEC `us:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `L1 <= L2 * sqrt(&1 + us pow 2)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `L2:real` THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`L1:real`; `L2 * sqrt(&1 + us pow 2)`; `us:real`; `e0:real`; `L1:real`] NS_PF_HS_DMAX_FACTS) THEN
  MP_TAC(SPECL [`L1:real`; `L2 * sqrt(&1 + us pow 2)`; `us:real`; `e0:real`; `L1:real`] NS_PF_HS_XMIN_FACTS) THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN REPEAT STRIP_TAC THEN
  ABBREV_TAC `dm = ns_pf_hs_dmax L1 (L2 * sqrt(&1 + us pow 2)) us e0` THEN
  (* the frames of the two signs *)
  MP_TAC(SPECL [`c:ns69ctx`; `us:real`] NS_PF_HS_FRAME_CLOSE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `dm / &2`) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Nf:num` (LABEL_TAC "fc")) THEN
  (* the column constant and the band threshold *)
  ABBREV_TAC `Cq = max Ch (&1)` THEN
  SUBGOAL_THEN `Ch <= Cq /\ &1 <= Cq` STRIP_ASSUME_TAC THENL [EXPAND_TAC "Cq" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `&2 * Cq / dm` REAL_ARCH_SIMPLE) THEN DISCH_THEN(X_CHOOSE_TAC `Nd:num`) THEN
  (* the lower bound of the target *)
  MP_TAC(SPEC `c:ns69ctx` NS_PF_COV_T0STAR_LOWER) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `ct:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "t0"))) THEN
  MAP_EVERY EXISTS_TAC
   [`MAX (MAX Ns Nc) (MAX (MAX Nu (ns69g_n0 g)) (MAX (MAX Nl Nf) (MAX Nd 8)))`;
    `min (h0 pow 2 * (L1 * us)) (ns_pf_hs_xmin L1 (L2 * sqrt(&1 + us pow 2)) us e0 * ct / Cq)`;
    `&2 * (L2 * sqrt(&1 + us pow 2) + us + &1) / (L1 * us) / h0`] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REAL_LT_MIN] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_DIV THEN
      ASM_REAL_ARITH_TAC];
    ARITH_TAC;
    ARITH_TAC;
    ALL_TAC] THEN
  (MAP_EVERY X_GEN_TAC [`n1:num`; `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                       `n:num`; `a:int#int#int`; `p:real^(3,2)finite_sum`] THEN
  REWRITE_TAC[ARITH_RULE `MAX a b <= n <=> a <= n /\ b <= n`] THEN STRIP_TAC) THEN
  (SUBGOAL_THEN `ns69_setup c (ns69g_with_n0 g n1) us` ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_setup c g us` THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MATCH_MP_TAC NS_PF_LABELS_GEO_BASE_MONO; MATCH_MP_TAC NS_PF_LABELS_SLOT_MONO] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC]) THEN
  (USE_THEN "strong" (fun th -> MP_TAC(MATCH_MP th (ASSUME `Ns <= n1:num`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`
   (X_CHOOSE_THEN `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`
    (X_CHOOSE_TAC `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`)))) THEN
  (SUBGOAL_THEN `(n,a,F) IN ns_labels c (ns69g_with_n0 g n1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_PF_HS_LABEL_SIGN]; ALL_TAC]) THEN
  (SUBGOAL_THEN `n1 <= n /\ ~(ns_sbox (&2) n a INTER ns_active c = {})` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(n,a,T) IN ns_labels c (ns69g_with_n0 g n1)` THEN
    REWRITE_TAC[NS_PF_PULSE_WITHN0_LABELS; ns_lband; ns_lbox];
    ALL_TAC]) THEN
  (SUBGOAL_THEN `fstcart (p:real^(3,2)finite_sum) IN ns_cdom (ns69_h c) /\ ns69_Xa c < ns_Xc (ns69_h c) (fstcart p) /\
                ns_Xc (ns69_h c) (fstcart p) < ns69_Xb c` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `p IN ns_cshell c` THEN REWRITE_TAC[ns_cshell; ns_shell; IN_ELIM_THM]; ALL_TAC]) THEN
  (SUBGOAL_THEN `!s. ns69g_x0 g (n,a,s) IN ns_sbox (&2) n a INTER ns_active c` ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `ns_geo_base c (ns69g_with_n0 g n1)` MP_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
    REWRITE_TAC[ns_geo_base] THEN
    DISCH_THEN(MP_TAC o SPEC `(n,a,s):num#(int#int#int)#bool` o CONJUNCT1 o CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    REWRITE_TAC[NS_PF_LABELS_WITH_N0; ns_lband; ns_lbox] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_MESON_TAC[NS_PF_HS_LABEL_SIGN];
    ALL_TAC]) THEN
  (USE_THEN "col" (MP_TAC o SPECL [`n1:num`; `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
       `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
       `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
       `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
       `(n,a,T):num#(int#int#int)#bool`; `fstcart(p:real^(3,2)finite_sum)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ns_lband; ns_lbox]; REWRITE_TAC[ns_lband; ns_lbox; NS_PF_HS_M_WITHN0] THEN STRIP_TAC]) THEN
  (USE_THEN "col" (MP_TAC o SPECL [`n1:num`; `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
       `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
       `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
       `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
       `(n,a,F):num#(int#int#int)#bool`; `fstcart(p:real^(3,2)finite_sum)`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ns_lband; ns_lbox]; REWRITE_TAC[ns_lband; ns_lbox; NS_PF_HS_M_WITHN0] THEN STRIP_TAC]) THEN
  (USE_THEN "e0" (MP_TAC o SPECL [`(n,a,T):num#(int#int#int)#bool`; `fstcart(p:real^(3,2)finite_sum)`]) THEN
  REWRITE_TAC[NS_PF_PULSE_WITHN0_WAVE; NS_PF_PULSE_WITHN0_LC0; ns_lband; ns_lbox] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NS_PF_PULSE_WITHN0_LABELS; ns_lband; ns_lbox] THEN
    MAP_EVERY UNDISCH_TAC [`n1 <= n:num`; `Nu <= n1:num`; `ns69g_n0 g <= n1`] THEN ARITH_TAC;
    STRIP_TAC]) THEN
  (USE_THEN "lam" (MP_TAC o SPECL [`g:ns69geo`; `(n,a,T):num#(int#int#int)#bool`]) THEN
  REWRITE_TAC[ns_lband; ns_lbox] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`n1 <= n:num`; `Nl <= n1:num`] THEN ARITH_TAC;
      ASM_MESON_TAC[IN_INTER]];
    STRIP_TAC]) THEN
  (USE_THEN "fc" (MP_TAC o SPECL [`g:ns69geo`; `n:num`; `a:int#int#int`; `fstcart(p:real^(3,2)finite_sum)`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MAP_EVERY UNDISCH_TAC [`n1 <= n:num`; `Nf <= n1:num`] THEN ARITH_TAC;
    DISCH_TAC]) THEN
  (SUBGOAL_THEN `Cq / sqrt(ns_bS n) <= dm / &2` ASSUME_TAC THENL
   [SUBGOAL_THEN `sqrt(ns_bS n) = &n /\ &0 < &n /\ &Nd <= &n` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[ns_bS; REAL_OF_NUM_LT; REAL_OF_NUM_LE] THEN
      SIMP_TAC[POW_2_SQRT; REAL_POS] THEN
      MAP_EVERY UNDISCH_TAC [`n1 <= n:num`; `Nd <= n1:num`; `8 <= n1:num`] THEN ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    SUBGOAL_THEN `Cq / dm <= &n / &2` MP_TAC THENL
     [UNDISCH_TAC `&2 * Cq / dm <= &Nd` THEN UNDISCH_TAC `&Nd <= &n` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN REAL_ARITH_TAC;
    ALL_TAC]) THEN
  (SUBGOAL_THEN `&1 <= ns_bS n` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LE_1 THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN
    MAP_EVERY UNDISCH_TAC [`n1 <= n:num`; `8 <= n1:num`] THEN ARITH_TAC;
    ALL_TAC]) THEN
  (SUBGOAL_THEN `&0 < ns_pf_hs_h c (ns69g_with_n0 g n1) th (n,a,T) (fstcart(p:real^(3,2)finite_sum)) /\
                &0 < ns_pf_hs_h c (ns69g_with_n0 g n1) th (n,a,F) (fstcart(p:real^(3,2)finite_sum))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(SPECL [`ns_pf_hs_h c (ns69g_with_n0 g n1) th (n,a,T) (fstcart(p:real^(3,2)finite_sum))`;
                    `ns_bS n`; `h0:real`] NS_PF_HS_INV_UPPER);
      MP_TAC(SPECL [`ns_pf_hs_h c (ns69g_with_n0 g n1) th (n,a,F) (fstcart(p:real^(3,2)finite_sum))`;
                    `ns_bS n`; `h0:real`] NS_PF_HS_INV_UPPER)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC]) THEN
  (SUBGOAL_THEN
   `!s. &0 < ns_pf_hs_h c (ns69g_with_n0 g n1) th (n,a,s) (fstcart(p:real^(3,2)finite_sum)) /\
        sqrt(ns_bS n) * ns_pf_hs_h c (ns69g_with_n0 g n1) th (n,a,s) (fstcart p) <= Ch /\
        sqrt(ns_bS n) * norm(ns_pf_cov_col c (ns69g_with_n0 g n1) th (n,a,s) (fstcart p) -
                             ns_pf_hs_h c (ns69g_with_n0 g n1) th (n,a,s) (fstcart p) % ns_pf_hs_m c g us (n,a,s))
          <= Ch * ns_pf_hs_h c (ns69g_with_n0 g n1) th (n,a,s) (fstcart p)
        ==> sqrt(ns_bS n) * ns_pf_hs_h c (ns69g_with_n0 g n1) th (n,a,s) (fstcart p) <= Cq /\
            sqrt(ns_bS n) * norm(ns_pf_cov_col c (ns69g_with_n0 g n1) th (n,a,s) (fstcart p) -
                                 ns_pf_hs_h c (ns69g_with_n0 g n1) th (n,a,s) (fstcart p) % ns_pf_hs_m c g us (n,a,s))
              <= Cq * ns_pf_hs_h c (ns69g_with_n0 g n1) th (n,a,s) (fstcart p)`
  (LABEL_TAC "cq") THENL
   [GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[REAL_LE_TRANS];
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `Ch * ns_pf_hs_h c (ns69g_with_n0 g n1) th (n,a,s) (fstcart(p:real^(3,2)finite_sum))` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    ALL_TAC]) THEN
  (USE_THEN "cq" (MP_TAC o SPEC `T`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "cq" (MP_TAC o SPEC `F`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC]) THEN
  (SUBGOAL_THEN `ct * ns_shellw c p <= norm(ns_T0star c (fstcart(p:real^(3,2)finite_sum))) /\ &0 < ns_shellw c p`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [USE_THEN "t0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`c:ns69ctx`; `ns69g_with_n0 g n1`; `us:real`; `(n,a,T):num#(int#int#int)#bool`;
                    `p:real^(3,2)finite_sum`] NS_PF_CC_SHELL_PT) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC]) THEN
  (MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `n:num`; `a:int#int#int`; `fstcart(p:real^(3,2)finite_sum)`;
                `ns_pf_cov_col c (ns69g_with_n0 g n1) th (n,a,T) (fstcart(p:real^(3,2)finite_sum))`;
                `ns_pf_cov_col c (ns69g_with_n0 g n1) th (n,a,F) (fstcart(p:real^(3,2)finite_sum))`;
                `ns_pf_hs_h c (ns69g_with_n0 g n1) th (n,a,T) (fstcart(p:real^(3,2)finite_sum))`;
                `ns_pf_hs_h c (ns69g_with_n0 g n1) th (n,a,F) (fstcart(p:real^(3,2)finite_sum))`;
                `L1:real`; `L2:real`; `e0:real`; `h0:real`; `Cq:real`] NS_PF_HS_CONE_PT)) THEN
  (ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MAP_EVERY UNDISCH_TAC [`n1 <= n:num`; `8 <= n1:num`] THEN ARITH_TAC;
    ALL_TAC]) THEN
  (CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC) THEN
  (REWRITE_TAC[ns_pf_cov_H] THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_HS_FINAL_ARITH THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC));;

(* ========================================================================= *)
(* Fragment h12: the jets of the entries of H on D (weight 1, exponent 0):   *)
(* the column bounds of h6 reindexed from labels to boxes for both signs,    *)
(* their components, the vector of the four entries (NS_PF_COV_WB_VECTOR4), *)
(* and the matrix entries themselves on the open V(n,a) (the shell or {}).   *)
(* The envelope bound lenv <= 1 comes from NS_PF_CE_LENV_GAUSS.              *)
(* ========================================================================= *)

let NS_PF_HS_LENV_LE1 = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cs cs
    (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3)
    (Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2)
    (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2).
     ns69_setup c g us /\ &0 < cs /\ ns_pf_pulse_strong c g us Cs cs Bf Bl E
     ==> !lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab ==> ns_lenv c g us lab v <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `v:real`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ ns_slot_system c g /\ &0 < us` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_HS_FIXED_H) THEN
  SUBGOAL_THEN `cs <= ns_llam0 c g lab` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pf_pulse_strong c g us Cs cs Bf Bl E` THEN REWRITE_TAC[ns_pf_pulse_strong] THEN
    DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o CONJUNCT1) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_Ls c g lab` ASSUME_TAC THENL
   [REWRITE_TAC[ns_Ls] THEN MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_OF_NUM_LT; ARITH] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN REWRITE_TAC[NS_PF_CLASSES_CBAND_POS] THEN
    UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `v:real`]
    NS_PF_CE_LENV_GAUSS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC(REAL_ARITH `y <= &1 ==> x <= y ==> x <= &1`) THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN REWRITE_TAC[REAL_EXP_MONO_LE] THEN
  REWRITE_TAC[REAL_NEG_LE0] THEN
  SUBGOAL_THEN `&0 < (&1 + us pow 2) * sqrt(&1 + us pow 2)` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < &1 + us pow 2` ASSUME_TAC THENL
     [MP_TAC(SPEC `us:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[SQRT_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_llam0 c g lab` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN TRY(MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC) THEN
  TRY(ASM_SIMP_TAC[REAL_LE_POW_2; REAL_LT_IMP_LE]) THEN ASM_REAL_ARITH_TAC);;

(* The column of a label, as a function on the shell.                        *)
let NS_PF_HS_COLF_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 th lab.
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us Cp c1 th /\ lab IN ns_labels c g
     ==> smooth_map_on (ns_cshell c) (\p:real^(3,2)finite_sum. ns_pf_cov_col c g th lab (fstcart p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_HS_SETUP_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_HS_FIXED_H) THEN
  SUBGOAL_THEN `(\p:real^(3,2)finite_sum. ns_pf_cov_col c g th lab (fstcart p)) =
                ns_pf_cov_col c g th lab o fstcart` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_cdom (ns69_h c)` THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_CDOM; NS_PF_COV_OPEN_CSHELL] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ns_cshell; ns_shell; IN_ELIM_THM] THEN MESON_TAC[];
    MATCH_MP_TAC NSPA_SMOOTH_LINEAR THEN ASM_SIMP_TAC[LINEAR_FSTCART; NS_PF_COV_OPEN_CSHELL];
    MATCH_MP_TAC NS_PF_HS_COL_SMOOTH THEN MAP_EVERY EXISTS_TAC [`us:real`; `Cp:real`; `c1:real`] THEN
    ASM_REWRITE_TAC[]]);;

let NS_PF_HS_H_WB4 = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 th.
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us Cp c1 th /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab ==> ns_lenv c g us lab v <= &1)
     ==> ns_wbound (\na:num#(int#int#int). {p | (FST na,SND na,T) IN ns_labels c g /\ p IN ns_cshell c /\
                                               fstcart p IN ns_sbox (&2) (FST na) (SND na)})
           (\na. ns_beps (ns69_h c) (FST na)) (\na. ns_bS (FST na)) (\na. ns_shelld c) (\na p. &1) (&0)
           (\na p. vector[ns_pf_cov_H c g th (FST na) (SND na) p$1$1; ns_pf_cov_H c g th (FST na) (SND na) p$1$2;
                          ns_pf_cov_H c g th (FST na) (SND na) p$2$1;
                          ns_pf_cov_H c g th (FST na) (SND na) p$2$2]:real^4)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_HS_FIXED_H) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Cp:real`; `c1:real`;
                `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`] NS_PF_HS_COL_WB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* the column bounds, reindexed to the boxes, for both signs *)
  SUBGOAL_THEN
   `!s. ns_wbound (\na:num#(int#int#int). {p | (FST na,SND na,T) IN ns_labels c g /\ p IN ns_cshell c /\
                                              fstcart p IN ns_sbox (&2) (FST na) (SND na)})
          (\na. ns_beps (ns69_h c) (FST na)) (\na. ns_bS (FST na)) (\na. ns_shelld c) (\na p. &1) (&0)
          (\na p. ns_pf_cov_col c g th (FST na,SND na,s) (fstcart p))`
  (LABEL_TAC "ws") THENL
   [X_GEN_TAC `s:bool` THEN
    MP_TAC(ISPECL
     [`\lab:num#(int#int#int)#bool. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_cshell c /\
                                        fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab)}`;
      `\lab:num#(int#int#int)#bool. ns_beps (ns69_h c) (ns_lband lab)`;
      `\lab:num#(int#int#int)#bool. ns_bS (ns_lband lab)`;
      `\lab:num#(int#int#int)#bool. ns_shelld c`;
      `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). &1`; `&0`;
      `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). ns_pf_cov_col c g th lab (fstcart p)`;
      `\na:num#(int#int#int). {p:real^(3,2)finite_sum | (FST na,SND na,T) IN ns_labels c g /\
                                   p IN ns_cshell c /\ fstcart p IN ns_sbox (&2) (FST na) (SND na)}`;
      `\na:num#(int#int#int). (FST na,SND na,(s:bool))`] NS_PF_CLASSES_WB_REINDEX) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_ELIM_THM; ns_lband; ns_lbox] THEN
      MAP_EVERY X_GEN_TAC [`j:num#(int#int#int)`; `x:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[NS_PF_HS_LABEL_SIGN; PAIR];
      REWRITE_TAC[ns_lband; ns_lbox]];
    ALL_TAC] THEN
  ABBREV_TAC `V = \na:num#(int#int#int). if (FST na,SND na,T) IN ns_labels c g then ns_cshell c
                                          else {}:real^(3,2)finite_sum->bool` THEN
  SUBGOAL_THEN
   `!j:num#(int#int#int).
      open (V j:real^(3,2)finite_sum->bool) /\
      {p | (FST j,SND j,T) IN ns_labels c g /\ p IN ns_cshell c /\ fstcart p IN ns_sbox (&2) (FST j) (SND j)}
        SUBSET V j /\
      (!s. smooth_map_on (V j) (\p. ns_pf_cov_col c g th (FST j,SND j,s) (fstcart p)))`
  (LABEL_TAC "V") THENL
   [GEN_TAC THEN EXPAND_TAC "V" THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM; NOT_IN_EMPTY; OPEN_EMPTY; NS_PF_CLASSES_SMOOTH_EMPTY] THEN
    ASM_SIMP_TAC[NS_PF_COV_OPEN_CSHELL] THEN
    GEN_TAC THEN MATCH_MP_TAC NS_PF_HS_COLF_SMOOTH THEN MAP_EVERY EXISTS_TAC [`us:real`; `Cp:real`; `c1:real`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[NS_PF_HS_LABEL_SIGN; PAIR];
    ALL_TAC] THEN
  (* the four entries *)
  SUBGOAL_THEN
   `!s k. ns_wbound (\na:num#(int#int#int). {p | (FST na,SND na,T) IN ns_labels c g /\ p IN ns_cshell c /\
                                               fstcart p IN ns_sbox (&2) (FST na) (SND na)})
            (\na. ns_beps (ns69_h c) (FST na)) (\na. ns_bS (FST na)) (\na. ns_shelld c) (\na p. &1) (&0)
            (\na p. lift(ns_pf_cov_col c g th (FST na,SND na,s) (fstcart p)$k))`
  (LABEL_TAC "wc") THENL
   [MAP_EVERY X_GEN_TAC [`s:bool`; `k:num`] THEN
    MP_TAC(ISPECL
     [`\na:num#(int#int#int). {p:real^(3,2)finite_sum | (FST na,SND na,T) IN ns_labels c g /\
                                  p IN ns_cshell c /\ fstcart p IN ns_sbox (&2) (FST na) (SND na)}`;
      `V:num#(int#int#int)->real^(3,2)finite_sum->bool`;
      `\na:num#(int#int#int). ns_beps (ns69_h c) (FST na)`;
      `\na:num#(int#int#int). ns_bS (FST na)`;
      `\na:num#(int#int#int). ns_shelld c`;
      `\(na:num#(int#int#int)) (p:real^(3,2)finite_sum). &1`; `&0`;
      `\(na:num#(int#int#int)) (p:real^(3,2)finite_sum). ns_pf_cov_col c g th (FST na,SND na,(s:bool)) (fstcart p)`;
      `k:num`] NS_PF_COV_WB_COMPONENT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the vector of the entries, then the matrix entries on V *)
  MP_TAC(ISPECL
   [`\na:num#(int#int#int). {p:real^(3,2)finite_sum | (FST na,SND na,T) IN ns_labels c g /\
                                p IN ns_cshell c /\ fstcart p IN ns_sbox (&2) (FST na) (SND na)}`;
    `V:num#(int#int#int)->real^(3,2)finite_sum->bool`;
    `\na:num#(int#int#int). ns_beps (ns69_h c) (FST na)`;
    `\na:num#(int#int#int). ns_bS (FST na)`;
    `\na:num#(int#int#int). ns_shelld c`;
    `\(na:num#(int#int#int)) (p:real^(3,2)finite_sum). &1`; `&0`;
    `\(na:num#(int#int#int)) (p:real^(3,2)finite_sum). lift(ns_pf_cov_col c g th (FST na,SND na,T) (fstcart p)$1)`;
    `\(na:num#(int#int#int)) (p:real^(3,2)finite_sum). lift(ns_pf_cov_col c g th (FST na,SND na,F) (fstcart p)$1)`;
    `\(na:num#(int#int#int)) (p:real^(3,2)finite_sum). lift(ns_pf_cov_col c g th (FST na,SND na,T) (fstcart p)$2)`;
    `\(na:num#(int#int#int)) (p:real^(3,2)finite_sum). lift(ns_pf_cov_col c g th (FST na,SND na,F) (fstcart p)$2)`]
   NS_PF_COV_WB_VECTOR4) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_ELIM_THM; REAL_POS] THEN
      MAP_EVERY X_GEN_TAC [`j:num#(int#int#int)`; `x:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `(FST j,SND j,T):num#(int#int#int)#bool`;
                    `x:real^(3,2)finite_sum`] NS_PF_CC_SHELL_PT) THEN
      ASM_SIMP_TAC[ns_lband];
      GEN_TAC THEN ASM_SIMP_TAC[NS_PF_CLASSES_BEPS]];
    ALL_TAC] THEN
  REWRITE_TAC[LIFT_DROP] THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_LOCAL THEN
  EXISTS_TAC `V:num#(int#int#int)->real^(3,2)finite_sum->bool` THEN
  EXISTS_TAC `\(j:num#(int#int#int)) (x:real^(3,2)finite_sum).
                vector[ns_pf_cov_col c g th (FST j,SND j,T) (fstcart x)$1;
                       ns_pf_cov_col c g th (FST j,SND j,F) (fstcart x)$1;
                       ns_pf_cov_col c g th (FST j,SND j,T) (fstcart x)$2;
                       ns_pf_cov_col c g th (FST j,SND j,F) (fstcart x)$2]:real^4` THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `j:num#(int#int#int)` THEN X_GEN_TAC `x:real^(3,2)finite_sum` THEN
  EXPAND_TAC "V" THEN REWRITE_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY] THEN DISCH_TAC THEN
  REWRITE_TAC[ns_pf_cov_H] THEN
  ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH]);;

(* ========================================================================= *)
(* Fragment h13: the assembly of NS_PF_COV_H_SBOX2.  Smoothness of H (h4),   *)
(* the open set U = {det H <> 0, cramer > 0} of NS_PF_COV_UOPEN containing D *)
(* by the bounds (7.29) of h11, the jets of the entries (h12), and the jets  *)
(* of the Cramer weights and their square roots from NS_PF_COV_HSJET         *)
(* (ns_pf_cov_hsjet.ml).                                                     *)
(* ========================================================================= *)

needs "src/ns_pf_cov_hsjet.ml";;

let NS_PF_COV_H_SBOX2 = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1.
     ns69_setup c g us /\ &0 < c1 /\ ns_eventually_g g (\g'. ns_pf_cov_ucone c g' us)
     ==> ?N. !n1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3).
               N <= n1 /\ ns_pf_cov_hpulse c (ns69g_with_n0 g n1) us C c1 th
               ==> ns_pf_cov_sbox2_ok c (ns69g_with_n0 g n1) (ns_pf_cov_H c (ns69g_with_n0 g n1) th)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ &0 < us` STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_HS_FIXED_H) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`] NS_PF_HS_CONE_D) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `N0:num` (X_CHOOSE_THEN `c2:real` (X_CHOOSE_THEN `C2:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cd"))))))) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_PULSE_STRONG) THEN
  ASM_REWRITE_TAC[ns_eventually_g] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cs:real` (X_CHOOSE_THEN `cs:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `Ns:num` (LABEL_TAC "strong"))))) THEN
  EXISTS_TAC `MAX N0 Ns` THEN
  MAP_EVERY X_GEN_TAC [`n1:num`; `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`] THEN
  REWRITE_TAC[ARITH_RULE `MAX a b <= n <=> a <= n /\ b <= n`] THEN STRIP_TAC THEN
  (* the geometry with first band n1 *)
  SUBGOAL_THEN `ns69_setup c (ns69g_with_n0 g n1) us` ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_setup c g us` THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [MATCH_MP_TAC NS_PF_LABELS_GEO_BASE_MONO; MATCH_MP_TAC NS_PF_LABELS_SLOT_MONO] THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY UNDISCH_TAC [`ns69g_n0 g <= N0`; `N0 <= n1:num`] THEN ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "strong" (fun th -> MP_TAC(MATCH_MP th (ASSUME `Ns <= n1:num`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`
   (X_CHOOSE_THEN `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`
    (X_CHOOSE_TAC `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`))) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `ns69g_with_n0 g n1`; `us:real`; `Cs:real`; `cs:real`;
                `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`] NS_PF_HS_LENV_LE1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* smoothness of H and of the target *)
  MP_TAC(SPECL [`c:ns69ctx`; `ns69g_with_n0 g n1`; `us:real`; `C:real`; `c1:real`;
                `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`] NS_PF_HS_H_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `open (ns_cshell c) /\ smooth_map_on (ns_cshell c) (\p. ns_T0star c (fstcart p))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_COV_OPEN_CSHELL] THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `ns_ldom (ns69_h c)` THEN ASM_SIMP_TAC[NS_PF_COV_T0STAR_SMOOTH; NS_PF_CLASSES_CSHELL_LDOM];
    ALL_TAC] THEN
  (* the jets of the entries *)
  MP_TAC(SPECL [`c:ns69ctx`; `ns69g_with_n0 g n1`; `us:real`; `C:real`; `c1:real`;
                `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`] NS_PF_HS_H_WB4) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  (* the pointwise bounds (7.29) on D *)
  SUBGOAL_THEN
   `!n a p. p IN {p | (n,a,T) IN ns_labels c (ns69g_with_n0 g n1) /\ p IN ns_cshell c /\
                      fstcart p IN ns_sbox (&2) n a}
            ==> c2 * sqrt(ns_bS n) * ns_shellw c p <=
                  ns_cramer (ns_pf_cov_H c (ns69g_with_n0 g n1) th n a p) (ns_T0star c (fstcart p))$1 /\
                c2 * sqrt(ns_bS n) * ns_shellw c p <=
                  ns_cramer (ns_pf_cov_H c (ns69g_with_n0 g n1) th n a p) (ns_T0star c (fstcart p))$2 /\
                norm(ns_cramer (ns_pf_cov_H c (ns69g_with_n0 g n1) th n a p) (ns_T0star c (fstcart p))) <=
                  C2 * sqrt(ns_bS n) * norm(ns_T0star c (fstcart p)) /\
                c2 / ns_bS n <= abs(ns_det2 (ns_pf_cov_H c (ns69g_with_n0 g n1) th n a p))`
  (LABEL_TAC "pw") THENL
   [MAP_EVERY X_GEN_TAC [`n:num`; `a:int#int#int`; `p:real^(3,2)finite_sum`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN USE_THEN "cd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the open neighbourhood U of D where H is invertible with positive Cramer weights *)
  ABBREV_TAC
   `U = \n a. {p:real^(3,2)finite_sum |
               p IN ns_cshell c /\ ~(ns_det2 (ns_pf_cov_H c (ns69g_with_n0 g n1) th n a p) = &0) /\
               &0 < ns_cramer (ns_pf_cov_H c (ns69g_with_n0 g n1) th n a p) (ns_T0star c (fstcart p))$1 /\
               &0 < ns_cramer (ns_pf_cov_H c (ns69g_with_n0 g n1) th n a p) (ns_T0star c (fstcart p))$2}` THEN
  SUBGOAL_THEN
   `!n a. open (U n a) /\
          {p | (n,a,T) IN ns_labels c (ns69g_with_n0 g n1) /\ p IN ns_cshell c /\
               fstcart p IN ns_sbox (&2) n a} SUBSET U n a /\
          U n a SUBSET ns_cshell c /\
          (!p. p IN U n a ==> ~(ns_det2 (ns_pf_cov_H c (ns69g_with_n0 g n1) th n a p) = &0) /\
                              ns_strict_cone (ns_pf_cov_H c (ns69g_with_n0 g n1) th n a p)
                                             (ns_T0star c (fstcart p)))`
  (LABEL_TAC "U") THENL
   [MAP_EVERY X_GEN_TAC [`n:num`; `a:int#int#int`] THEN EXPAND_TAC "U" THEN REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`ns_cshell c`; `\p:real^(3,2)finite_sum. ns_pf_cov_H c (ns69g_with_n0 g n1) th n a p`;
                     `\p:real^(3,2)finite_sum. ns_T0star c (fstcart p)`] NS_PF_COV_UOPEN) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN
      USE_THEN "pw" (MP_TAC o SPECL [`n:num`; `a:int#int#int`; `p:real^(3,2)finite_sum`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM]; STRIP_TAC] THEN
      MP_TAC(SPECL [`c:ns69ctx`; `ns69g_with_n0 g n1`; `us:real`; `(n,a,T):num#(int#int#int)#bool`;
                    `p:real^(3,2)finite_sum`] NS_PF_CC_SHELL_PT) THEN
      ASM_REWRITE_TAC[ns_lband] THEN STRIP_TAC THEN
      SUBGOAL_THEN `&0 < c2 / ns_bS n /\ &0 < c2 * sqrt(ns_bS n) * ns_shellw c p` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_MUL THEN
          ASM_SIMP_TAC[SQRT_POS_LT]];
        ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [DISCH_THEN(fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th; REAL_ABS_0])) THEN ASM_REAL_ARITH_TAC;
        ASM_MESON_TAC[REAL_LTE_TRANS];
        ASM_MESON_TAC[REAL_LTE_TRANS]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
      REWRITE_TAC[IN_ELIM_THM; ns_strict_cone] THEN MESON_TAC[]];
    ALL_TAC] THEN
  (* the jets of the Cramer weights and of their square roots (NS_PF_COV_HSJET) *)
  MP_TAC(ISPECL
   [`c:ns69ctx`;
    `\na:num#(int#int#int). {p:real^(3,2)finite_sum | (FST na,SND na,T) IN ns_labels c (ns69g_with_n0 g n1) /\
                               p IN ns_cshell c /\ fstcart p IN ns_sbox (&2) (FST na) (SND na)}`;
    `\na:num#(int#int#int). (U:num->int#int#int->real^(3,2)finite_sum->bool) (FST na) (SND na)`;
    `\na:num#(int#int#int). ns_beps (ns69_h c) (FST na)`;
    `\na:num#(int#int#int). ns_bS (FST na)`;
    `\(na:num#(int#int#int)) (p:real^(3,2)finite_sum). ns_pf_cov_H c (ns69g_with_n0 g n1) th (FST na) (SND na) p`;
    `c2:real`] NS_PF_COV_HSJET) THEN
  REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN ASM_SIMP_TAC[NS_PF_CLASSES_BEPS];
      MAP_EVERY X_GEN_TAC [`j:num#(int#int#int)`; `p:real^(3,2)finite_sum`] THEN REWRITE_TAC[IN_ELIM_THM] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `n1 <= FST(j:num#(int#int#int))` ASSUME_TAC THENL
       [UNDISCH_TAC `(FST j,SND j,T) IN ns_labels c (ns69g_with_n0 g n1)` THEN
        REWRITE_TAC[NS_PF_PULSE_WITHN0_LABELS; ns_lband] THEN SIMP_TAC[];
        ALL_TAC] THEN
      REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LE_1 THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN
      MAP_EVERY UNDISCH_TAC [`n1 <= FST(j:num#(int#int#int))`; `N0 <= n1:num`; `8 <= N0`] THEN ARITH_TAC;
      REPEAT GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_cshell c` THEN
      ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`j:num#(int#int#int)`; `p:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
      USE_THEN "pw" (MP_TAC o SPECL [`FST(j:num#(int#int#int))`; `SND(j:num#(int#int#int))`;
                                     `p:real^(3,2)finite_sum`]) THEN
      ASM_SIMP_TAC[]];
    STRIP_TAC] THEN
  (* the assembly *)
  REWRITE_TAC[ns_pf_cov_sbox2_ok] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXISTS_TAC `U:num->int#int#int->real^(3,2)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC [`c2:real`; `C2:real`] THEN ASM_REWRITE_TAC[]]);;

