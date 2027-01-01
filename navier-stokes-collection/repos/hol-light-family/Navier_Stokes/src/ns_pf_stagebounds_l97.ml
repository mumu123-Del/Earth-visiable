(* ========================================================================= *)
(* ns_pf_stagebounds_l97.ml, the first part of unit ns_pf_stagebounds:       *)
(* Lemma 9.7 (one domain for all stages) of the Sections 6-9 construction,   *)
(* as NS_LEMMA_9_7.  Lemma 9.8 (physical stage bounds (9.17), (9.18)) is in  *)
(* ns_pf_stagebounds.ml.                                                     *)
(*                                                                           *)
(* Fragment f0: chart geometry of physical points.  The chart point of a    *)
(* physical point, the similarity identities (q / Q and X are band          *)
(* independent), chart-domain membership, the covering band of a point of  *)
(* the local domain, lifted chart points, and chart views versus physical   *)
(* restrictions of global lifted fields.                                     *)
(* ========================================================================= *)

needs "src/ns_sec69_base.ml";;
needs "src/ns_pf_graph.ml";;
needs "src/ns_pf_classes.ml";;
needs "src/ns_pf_labels.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Powers of the covering matrix: the inverse powers undo the powers.       *)
(* ------------------------------------------------------------------------- *)

let NS_PF_SB_JIPOW_JG = prove
 (`!i (x:real^2). ns_Jipow i (ns_Jg x) = ns_Jg (ns_Jipow i x)`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ns_Jipow; NS_PF_CLASSES_JPOW_JIPOW]);;

let NS_PF_SB_JIPOW_JPOW = prove
 (`!i (y:real^2). ns_Jipow i (ns_Jpow i y) = y`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ns_Jipow; ns_Jpow; NS_PF_SB_JIPOW_JG; NS_PF_CLASSES_JPOW_JIPOW]);;

(* ------------------------------------------------------------------------- *)
(* The chart point of a physical point and the similarity identities.       *)
(* ------------------------------------------------------------------------- *)

let NS_PF_SB_CHART_MER = prove
 (`!h n (z:real^(3,1)finite_sum).
     ns_chart h n (ns_mer z) =
     vector[sqrt(ns_rr2 z) / sqrt(ns_bQ n); fstcart z$3 / ns_bQ n rpow ns_dexp h;
            (&1 - drop(sndcart z)) / ns_bQ n]:real^3`,
  REWRITE_TAC[ns_chart; ns_mer; VECTOR_3]);;

let NS_PF_SB_RPOW_DH = prove
 (`!h Q. &0 < Q ==> (Q rpow ns_dexp h) pow 2 * Q rpow (&2 * h) = Q`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[REAL_POW_2; GSYM(MATCH_MP RPOW_ADD (ASSUME `&0 < Q`))] THEN
  REWRITE_TAC[ns_dexp; REAL_ARITH `((&1 / &2 - h) + (&1 / &2 - h)) + &2 * h = &1`] THEN
  REWRITE_TAC[RPOW_POW; REAL_POW_1]);;

let NS_PF_SB_QS_CHART = prove
 (`!h n (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ drop(sndcart z) < &1
     ==> ns_qs h (ns_chart h n (ns_mer z)) = ns_qq h z / ns_bQ n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_qs; NS_PF_SB_CHART_MER; VECTOR_3; ns_qq] THEN
  MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN
  SPEC_TAC(`ns_bQ n`,`Q:real`) THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &1 - drop(sndcart(z:real^(3,1)finite_sum))` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`&1 - drop(sndcart(z:real^(3,1)finite_sum))`,`tau:real`) THEN
  SPEC_TAC(`fstcart(z:real^(3,1)finite_sum)$3`,`w:real`) THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `w:real`; `tau:real`] NS_Q_ROOT) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ns_q h w tau`,`q:real`) THEN GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_Q_UNIQUE THEN ASM_SIMP_TAC[REAL_LT_DIV] THEN
  MP_TAC(SPECL [`h:real`; `Q:real`] NS_PF_SB_RPOW_DH) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < Q rpow ns_dexp h /\ &0 < Q rpow (&2 * h)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT]; ALL_TAC] THEN
  REWRITE_TAC[RPOW_DIV] THEN DISCH_TAC THEN
  MAP_EVERY UNDISCH_TAC [`&0 < Q rpow ns_dexp h`; `&0 < Q rpow (&2 * h)`; `&0 < Q`;
                         `q - w pow 2 * q rpow (&2 * h) = tau`;
                         `(Q rpow ns_dexp h) pow 2 * Q rpow (&2 * h) = Q`] THEN
  SPEC_TAC(`q rpow (&2 * h)`,`cq:real`) THEN SPEC_TAC(`Q rpow (&2 * h)`,`b:real`) THEN
  SPEC_TAC(`Q rpow ns_dexp h`,`a:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `tau = q - w pow 2 * cq` SUBST1_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `Q = a pow 2 * b` SUBST1_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(a = &0) /\ ~(b = &0)` MP_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_NZ]; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let NS_PF_SB_XC_CHART = prove
 (`!h n (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ drop(sndcart z) < &1
     ==> ns_Xc h (ns_chart h n (ns_mer z)) = ns_XX h z`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ns_Xc; NS_PF_SB_QS_CHART] THEN
  REWRITE_TAC[NS_PF_SB_CHART_MER; VECTOR_3; ns_XX] THEN
  SUBGOAL_THEN `&0 <= ns_rr2 z` ASSUME_TAC THENL
   [REWRITE_TAC[ns_rr2] THEN MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
  ASM_SIMP_TAC[REAL_POW_DIV; SQRT_POW_2; REAL_LT_IMP_LE] THEN
  SUBGOAL_THEN `~(ns_bQ n = &0)` MP_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_NZ]; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

(* Chart-domain membership of the chart point of a physical point t < 1.   *)
let NS_PF_SB_CDOM_CHART = prove
 (`!h n (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ drop(sndcart z) < &1
     ==> (ns_chart h n (ns_mer z) IN ns_cdom h <=>
          &0 < ns_rr2 z /\ ns_bQ n / &4 < ns_qq h z /\ ns_qq h z < &4 * ns_bQ n)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ns_cdom; IN_ELIM_THM; NS_PF_SB_QS_CHART] THEN
  REWRITE_TAC[NS_PF_SB_CHART_MER; VECTOR_3] THEN
  MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= ns_rr2 z` ASSUME_TAC THENL
   [REWRITE_TAC[ns_rr2] THEN MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_SUB_LT; SQRT_POS_LT; REAL_LT_RDIV_EQ; REAL_LT_LDIV_EQ] THEN
  ASM_SIMP_TAC[REAL_LT_LDIV_EQ; SQRT_POS_LT; REAL_MUL_LZERO; SQRT_LT_0] THEN
  REWRITE_TAC[REAL_ARITH `inv(&4) * Q < q <=> Q / &4 < q`] THEN
  ASM_REAL_ARITH_TAC);;

(* The covering band of a scale q < Q_(n0) / 2.                             *)
let NS_PF_SB_BAND_EXISTS = prove
 (`!n0 q. &0 < q /\ q < ns_bQ n0 / &2
          ==> ?n. n0 <= n /\ ns_bQ n / &2 <= q /\ q < ns_bQ n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?n. q < ns_bQ n /\ ns_bQ (SUC n) <= q /\ n0 <= n` MP_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ns_bQ (SUC n) <= q` THEN REWRITE_TAC[ns_bQ; real_pow; REAL_INV_MUL] THEN
    REAL_ARITH_TAC] THEN
  SUBGOAL_THEN `?m. ns_bQ m <= q` MP_TAC THENL
   [MP_TAC(SPECL [`inv(&2)`; `q:real`] REAL_ARCH_POW_INV) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN REWRITE_TAC[ns_bQ; REAL_POW_INV] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `SUC n0 <= m` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ns_bQ n0 <= ns_bQ m` MP_TAC THENL
     [REWRITE_TAC[ns_bQ] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
      SIMP_TAC[REAL_POW_LT; REAL_ARITH `&0 < &2`] THEN
      MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL [REAL_ARITH_TAC; ASM_ARITH_TAC];
      MP_TAC(SPEC `n0:num` NS_PF_LABELS_BQ_POS) THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `m - 1` THEN
  SUBGOAL_THEN `SUC(m - 1) = m` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `m - 1`) THEN ANTS_TAC THENL [ASM_ARITH_TAC; REAL_ARITH_TAC];
    ASM_ARITH_TAC]);;

print_string "NS_PF_SB_F0_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* The local domain, the positivity of q, the covering band of a point.     *)
(* ------------------------------------------------------------------------- *)

let NS_PF_SB_DOM = prove
 (`!(c:ns69ctx) (g:ns69geo) (z:real^(3,1)finite_sum).
     z IN ns69_dom c g <=>
     drop(sndcart z) < &1 /\ ns_qq (ns69_h c) z < ns_bQ (ns69g_n0 g) / &2`,
  REWRITE_TAC[ns69_dom; ns_local_domain; ns69_qbig; IN_ELIM_THM]);;

let NS_PF_SB_QQ_POS = prove
 (`!h (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ drop(sndcart z) < &1 ==> &0 < ns_qq h z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_qq] THEN
  MP_TAC(SPECL [`h:real`; `fstcart(z:real^(3,1)finite_sum)$3`;
                `&1 - drop(sndcart(z:real^(3,1)finite_sum))`] NS_Q_ROOT) THEN
  ASM_REWRITE_TAC[REAL_SUB_LT] THEN SIMP_TAC[]);;

let NS_PF_SB_RR2_POS = prove
 (`!z:real^(3,1)finite_sum. &0 <= ns_rr2 z`,
  GEN_TAC THEN REWRITE_TAC[ns_rr2] THEN MATCH_MP_TAC REAL_LE_ADD THEN
  REWRITE_TAC[REAL_LE_POW_2]);;

let NS_PF_SB_COVER = prove
 (`!h n0 (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ drop(sndcart z) < &1 /\ ns_qq h z < ns_bQ n0 / &2
     ==> ?n. n0 <= n /\ ns_bQ n / &2 <= ns_qq h z /\ ns_qq h z < ns_bQ n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_SB_BAND_EXISTS THEN
  ASM_SIMP_TAC[NS_PF_SB_QQ_POS]);;

(* ------------------------------------------------------------------------- *)
(* Lifted chart points, chart views versus restrictions, and chart-domain   *)
(* and shell membership of lifted physical points.                          *)
(* ------------------------------------------------------------------------- *)

let NS_PF_SB_LPT2_PARTS = prove
 (`!h n (z:real^(3,1)finite_sum) (y:real^2).
     fstcart(ns_lpt2 h n z y) = ns_chart h n (ns_mer z) /\
     sndcart(ns_lpt2 h n z y) = ns_Jpow (ns_clev h n) y`,
  REWRITE_TAC[ns_lpt2; FSTCART_PASTECART; SNDCART_PASTECART]);;

let NS_PF_SB_VIEW_LPT2 = prove
 (`!h n a (G:real^(3,2)finite_sum->real^N) (z:real^(3,1)finite_sum) (y:real^2).
     ns_view h n a G (ns_lpt2 h n z y) = ns_bQ n rpow a % G(pastecart (ns_mer z) y)`,
  REWRITE_TAC[ns_view; NS_PF_SB_LPT2_PARTS; NS_PF_LABELS_UNCHART; NS_PF_SB_JIPOW_JPOW]);;

let NS_PF_SB_LPT2_LDOM = prove
 (`!h n (z:real^(3,1)finite_sum) (y:real^2).
     &0 < h /\ h < &1 / &2 /\ drop(sndcart z) < &1
     ==> (ns_lpt2 h n z y IN ns_ldom h <=>
          &0 < ns_rr2 z /\ ns_bQ n / &4 < ns_qq h z /\ ns_qq h z < &4 * ns_bQ n)`,
  SIMP_TAC[ns_ldom; IN_ELIM_THM; NS_PF_SB_LPT2_PARTS; NS_PF_SB_CDOM_CHART]);;

let NS_PF_SB_LPT2_XC = prove
 (`!h n (z:real^(3,1)finite_sum) (y:real^2).
     &0 < h /\ h < &1 / &2 /\ drop(sndcart z) < &1
     ==> ns_Xc h (fstcart(ns_lpt2 h n z y)) = ns_XX h z`,
  SIMP_TAC[NS_PF_SB_LPT2_PARTS; NS_PF_SB_XC_CHART]);;

let NS_PF_SB_LPT2_CSHELL = prove
 (`!(c:ns69ctx) n (z:real^(3,1)finite_sum) (y:real^2).
     &0 < ns69_h c /\ ns69_h c < &1 / &2 /\ drop(sndcart z) < &1
     ==> (ns_lpt2 (ns69_h c) n z y IN ns_cshell c <=>
          ns_lpt2 (ns69_h c) n z y IN ns_ldom (ns69_h c) /\
          ns69_Xa c < ns_XX (ns69_h c) z /\ ns_XX (ns69_h c) z < ns69_Xb c)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_cshell; ns_shell; IN_ELIM_THM] THEN
  REWRITE_TAC[GSYM(REWRITE_RULE[EXTENSION; IN_ELIM_THM] ns_ldom)] THEN
  REWRITE_TAC[IN_ELIM_THM; ns_ldom] THEN ASM_SIMP_TAC[NS_PF_SB_LPT2_XC]);;

(* The lifted point of a physical point is the lifted chart point at the    *)
(* phase map.                                                                *)
let NS_PF_SB_LPT_LPT2 = prove
 (`!h n (z:real^(3,1)finite_sum).
     ns_lpt h n z = ns_lpt2 h n z (ns_yph h (ns_mer z))`,
  REWRITE_TAC[ns_lpt; ns_lpt2; ns_hph; NS_PF_LABELS_UNCHART]);;

print_string "NS_PF_SB_F0B_LOADED\n";;

(* ========================================================================= *)
(* Fragment f1: smoothness tools.  Open lifted and band sets; smoothness of *)
(* small vectors, coordinates, the chart point and the lifted chart point;  *)
(* the cylindrical frame; restrictions of mean-class fields (Definition     *)
(* 6.4 views) are smooth on the local domain and vanish off the shell.      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Open sets.                                                                *)
(* ------------------------------------------------------------------------- *)

let NS_PF_SB_OPEN_FST_PRE = prove
 (`!s. open (s:real^M->bool) ==> open {w:real^(M,N)finite_sum | fstcart w IN s}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  ASM_SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART]);;

let NS_PF_SB_OPEN_LIFT = prove
 (`!h qb. &0 < h /\ h < &1 / &2
          ==> open {w:real^((3,1)finite_sum,2)finite_sum |
                      &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain h qb}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{w:real^((3,1)finite_sum,2)finite_sum |
       &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain h qb} =
    {w | &0 < ns_rr2 (fstcart w)} INTER {w | fstcart w IN ns_local_domain h qb}`
  SUBST1_TAC THENL [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM]; ALL_TAC] THEN
  MATCH_MP_TAC OPEN_INTER THEN REWRITE_TAC[NS_PF_GRAPH_OPEN_FST] THEN
  MATCH_MP_TAC NS_PF_SB_OPEN_FST_PRE THEN ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN]);;

let NS_PF_SB_OPEN_QBAND = prove
 (`!h a b. &0 < h /\ h < &1 / &2
           ==> open {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ a < ns_qq h z /\ ns_qq h z < b}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ a < ns_qq h z /\ ns_qq h z < b} =
    {z | drop(sndcart z) < &1 /\ a < ns_qq h z} INTER {z | drop(sndcart z) < &1 /\ ns_qq h z < b}`
  SUBST1_TAC THENL [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC OPEN_INTER THEN ASM_SIMP_TAC[NS_LOC_OPEN_QQ_LT; NS_LOC_OPEN_QQ_GT]);;

(* ------------------------------------------------------------------------- *)
(* Smoothness of coordinates and of small vectors.                           *)
(* ------------------------------------------------------------------------- *)

let NS_PF_SB_SMOOTH_FSTCART = prove
 (`!s. open s ==> smooth_map_on s (fstcart:real^(M,N)finite_sum->real^M)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^(M,N)finite_sum->bool`; `\x:real^(M,N)finite_sum. x`]
         SMOOTH_MAP_ON_FSTCART_OPEN) THEN
  ASM_REWRITE_TAC[SMOOTH_MAP_ON_ID; o_DEF; ETA_AX]);;

let NS_PF_SB_SMOOTH_SNDCART = prove
 (`!s. open s ==> smooth_map_on s (sndcart:real^(M,N)finite_sum->real^N)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^(M,N)finite_sum->bool`; `\x:real^(M,N)finite_sum. x`]
         SMOOTH_MAP_ON_SNDCART_OPEN) THEN
  ASM_REWRITE_TAC[SMOOTH_MAP_ON_ID; o_DEF; ETA_AX]);;

let NS_PF_SB_SMOOTH_FST_COMP = prove
 (`!s k. open s ==> smooth_map_on s (\z:real^(M,N)finite_sum. lift(fstcart z$k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^(M,N)finite_sum->bool`; `fstcart:real^(M,N)finite_sum->real^M`; `k:num`]
         SMOOTH_MAP_ON_LIFT_COMPONENT) THEN
  ASM_SIMP_TAC[NS_PF_SB_SMOOTH_FSTCART]);;

let NS_PF_SB_SMOOTH_VECTOR3 = prove
 (`!s (f1:real^M->real) f2 f3.
     open s /\ smooth_map_on s (\x. lift(f1 x)) /\ smooth_map_on s (\x. lift(f2 x)) /\
     smooth_map_on s (\x. lift(f3 x))
     ==> smooth_map_on s (\x. vector[f1 x; f2 x; f3 x]:real^3)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x. vector[(f1:real^M->real) x; f2 x; f3 x]:real^3) =
    (\x. (drop(lift(f1 x)) % basis 1 + drop(lift(f2 x)) % basis 2) + drop(lift(f3 x)) % basis 3)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; LIFT_DROP; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3;
                VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
    SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; DIMINDEX_2; ARITH] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC) THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST]);;

let NS_PF_SB_SMOOTH_VECTOR2 = prove
 (`!s (f1:real^M->real) f2.
     open s /\ smooth_map_on s (\x. lift(f1 x)) /\ smooth_map_on s (\x. lift(f2 x))
     ==> smooth_map_on s (\x. vector[f1 x; f2 x]:real^2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x. vector[(f1:real^M->real) x; f2 x]:real^2) =
    (\x. drop(lift(f1 x)) % basis 1 + drop(lift(f2 x)) % basis 2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; LIFT_DROP; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
                VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
    SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; DIMINDEX_2; ARITH] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST]);;

(* Lifted real expressions (adapted from NS_SIM_SMOOTH_* of ns_similarity.ml *)
(* and NS_PF_PHASE_SM_* of ns_pf_phase.ml).                                  *)
let NS_PF_SB_SM_ADD = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x + g x))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`;
                 `\x:real^M. lift((g:real^M->real) x)`] SMOOTH_MAP_ON_LIFT_ADD) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_PF_SB_SM_SUB = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x - g x))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`;
                 `\x:real^M. lift((g:real^M->real) x)`] SMOOTH_MAP_ON_LIFT_SUB) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_PF_SB_SM_MUL = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x * g x))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`;
                 `\x:real^M. lift((g:real^M->real) x)`] SMOOTH_MAP_ON_LIFT_MUL) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_PF_SB_SM_DIV = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x)) /\
     (!x. x IN s ==> ~(g x = &0))
     ==> smooth_map_on s (\x. lift(f x / g x))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`;
                 `\x:real^M. lift((g:real^M->real) x)`] SMOOTH_MAP_ON_LIFT_DIV) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_PF_SB_SM_NEG = prove
 (`!s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x)) ==> smooth_map_on s (\x. lift(--(f x)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`] SMOOTH_MAP_ON_LIFT_NEG) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_PF_SB_SM_INV = prove
 (`!s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> ~(f x = &0))
     ==> smooth_map_on s (\x. lift(inv(f x)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`] SMOOTH_MAP_ON_LIFT_INV) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_PF_SB_SM_POW = prove
 (`!s (f:real^M->real) n.
     open s /\ smooth_map_on s (\x. lift(f x)) ==> smooth_map_on s (\x. lift(f x pow n))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`; `n:num`]
         SMOOTH_MAP_ON_LIFT_POW) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_PF_SB_SM_RPOW = prove
 (`!s (f:real^M->real) a.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> &0 < f x)
     ==> smooth_map_on s (\x. lift(f x rpow a))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`; `a:real`]
         SMOOTH_MAP_ON_LIFT_RPOW) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_PF_SB_SM_SQRT = prove
 (`!s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> &0 < f x)
     ==> smooth_map_on s (\x. lift(sqrt(f x)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`]
         SMOOTH_MAP_ON_LIFT_SQRT) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_PF_SB_SM_CONST = prove
 (`!s c. smooth_map_on (s:real^M->bool) (\x. lift c)`,
  REWRITE_TAC[SMOOTH_MAP_ON_CONST]);;

let NS_PF_SB_SM_DROP = prove
 (`!s (f:real^M->real^1). smooth_map_on s f ==> smooth_map_on s (\x. lift(drop(f x)))`,
  REWRITE_TAC[LIFT_DROP; ETA_AX]);;

(* Recursive tactic for lifted real expressions; the leaves are closed by    *)
(* the given theorems (adapted from NS_PF_PHASE_SMOOTH_TAC).                 *)
let NS_PF_SB_SMOOTH_TAC ths =
  let base = FIRST (map MATCH_ACCEPT_TAC (ths @ [NS_PF_SB_SM_CONST])) in
  let rec tac g =
    (base ORELSE
     (MATCH_MP_TAC NS_PF_SB_SM_ADD THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_SB_SM_SUB THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_SB_SM_MUL THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_SB_SM_DIV THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_SB_SM_NEG THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_SB_SM_INV THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_SB_SM_POW THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_SB_SM_RPOW THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_SB_SM_SQRT THEN REPEAT CONJ_TAC THEN tac)) g in
  tac;;

let NS_PF_SB_SMOOTH_ASM_TAC = W(fun (asl,w) -> NS_PF_SB_SMOOTH_TAC (map snd asl));;

(* ------------------------------------------------------------------------- *)
(* The chart point, the lifted chart point and the cylindrical frame.        *)
(* ------------------------------------------------------------------------- *)

let NS_PF_SB_RR2_SMOOTH_ON = prove
 (`!s. smooth_map_on s (\z:real^(3,1)finite_sum. lift(ns_rr2 z))`,
  GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
  EXISTS_TAC `(:real^(3,1)finite_sum)` THEN REWRITE_TAC[SUBSET_UNIV; NS_FL_RR2_SMOOTH]);;

let NS_PF_SB_CHART_MER_SMOOTH = prove
 (`!h n. smooth_map_on {z:real^(3,1)finite_sum | &0 < ns_rr2 z} (\z. ns_chart h n (ns_mer z))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NS_PF_SB_CHART_MER] THEN
  MATCH_MP_TAC NS_PF_SB_SMOOTH_VECTOR3 THEN REWRITE_TAC[NS_FL_OPEN_RR2_POS] THEN
  REWRITE_TAC[real_div] THEN REPEAT CONJ_TAC THENL
   [ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN MATCH_MP_TAC NS_PF_SB_SM_MUL THEN
    REWRITE_TAC[NS_FL_OPEN_RR2_POS; NS_PF_SB_SM_CONST; NS_PF_GRAPH_SQRT_SMOOTH];
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN MATCH_MP_TAC NS_PF_SB_SM_MUL THEN
    REWRITE_TAC[NS_FL_OPEN_RR2_POS; NS_PF_SB_SM_CONST] THEN
    MATCH_MP_TAC NS_PF_SB_SMOOTH_FST_COMP THEN REWRITE_TAC[NS_FL_OPEN_RR2_POS];
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN MATCH_MP_TAC NS_PF_SB_SM_MUL THEN
    REWRITE_TAC[NS_FL_OPEN_RR2_POS; NS_PF_SB_SM_CONST] THEN
    MATCH_MP_TAC NS_PF_SB_SM_SUB THEN REWRITE_TAC[NS_FL_OPEN_RR2_POS; NS_PF_SB_SM_CONST] THEN
    REWRITE_TAC[LIFT_DROP; ETA_AX] THEN MATCH_MP_TAC NS_PF_SB_SMOOTH_SNDCART THEN
    REWRITE_TAC[NS_FL_OPEN_RR2_POS]]);;

let NS_PF_SB_LPT2_SMOOTH = prove
 (`!h n. smooth_map_on {w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w)}
                       (\w. ns_lpt2 h n (fstcart w) (sndcart w))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_lpt2] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN REWRITE_TAC[NS_PF_GRAPH_OPEN_FST] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\w:real^((3,1)finite_sum,2)finite_sum. ns_chart h n (ns_mer (fstcart w))) =
      (\z. ns_chart h n (ns_mer z)) o fstcart`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < ns_rr2 z}` THEN
    REWRITE_TAC[NS_PF_GRAPH_OPEN_FST; NS_FL_OPEN_RR2_POS; NS_PF_SB_CHART_MER_SMOOTH] THEN
    SIMP_TAC[NS_PF_SB_SMOOTH_FSTCART; NS_PF_GRAPH_OPEN_FST] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM];
    SUBGOAL_THEN
     `(\w:real^((3,1)finite_sum,2)finite_sum. ns_Jpow (ns_clev h n) (sndcart w)) =
      ns_Jpow (ns_clev h n) o sndcart`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LINEAR_O THEN
    SIMP_TAC[NS_PF_GRAPH_OPEN_FST; NS_PF_CLASSES_JPOW_LINEAR; NS_PF_SB_SMOOTH_SNDCART]]);;

(* The frame vectors e_r, e_theta of the spatial part, off the axis.        *)
let NS_PF_SB_ETH_SMOOTH = prove
 (`smooth_map_on {z:real^(3,1)finite_sum | &0 < ns_rr2 z} (\z. ns_eth (fstcart z))`,
  REWRITE_TAC[ns_eth] THEN
  SUBGOAL_THEN
   `(\z:real^(3,1)finite_sum.
       inv(sqrt(fstcart z$1 pow 2 + fstcart z$2 pow 2)) % vector[--(fstcart z$2); fstcart z$1; &0]:real^3) =
    (\z. drop(lift(inv(sqrt(ns_rr2 z)))) % vector[--(fstcart z$2); fstcart z$1; &0])`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; LIFT_DROP; ns_rr2]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN REWRITE_TAC[NS_FL_OPEN_RR2_POS] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_SM_INV THEN
    REWRITE_TAC[NS_FL_OPEN_RR2_POS; NS_PF_GRAPH_SQRT_SMOOTH; IN_ELIM_THM] THEN
    SIMP_TAC[SQRT_POS_LT; REAL_LT_IMP_NZ];
    MATCH_MP_TAC NS_PF_SB_SMOOTH_VECTOR3 THEN
    SIMP_TAC[NS_FL_OPEN_RR2_POS; NS_PF_SB_SM_CONST; NS_PF_SB_SMOOTH_FST_COMP] THEN
    MATCH_MP_TAC NS_PF_SB_SM_NEG THEN
    SIMP_TAC[NS_FL_OPEN_RR2_POS; NS_PF_SB_SMOOTH_FST_COMP]]);;

let NS_PF_SB_ER_SMOOTH = prove
 (`smooth_map_on {z:real^(3,1)finite_sum | &0 < ns_rr2 z} (\z. ns_er (fstcart z))`,
  REWRITE_TAC[ns_er] THEN
  SUBGOAL_THEN
   `(\z:real^(3,1)finite_sum.
       inv(sqrt(fstcart z$1 pow 2 + fstcart z$2 pow 2)) % vector[fstcart z$1; fstcart z$2; &0]:real^3) =
    (\z. drop(lift(inv(sqrt(ns_rr2 z)))) % vector[fstcart z$1; fstcart z$2; &0])`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; LIFT_DROP; ns_rr2]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN REWRITE_TAC[NS_FL_OPEN_RR2_POS] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_SM_INV THEN
    REWRITE_TAC[NS_FL_OPEN_RR2_POS; NS_PF_GRAPH_SQRT_SMOOTH; IN_ELIM_THM] THEN
    SIMP_TAC[SQRT_POS_LT; REAL_LT_IMP_NZ];
    MATCH_MP_TAC NS_PF_SB_SMOOTH_VECTOR3 THEN
    SIMP_TAC[NS_FL_OPEN_RR2_POS; NS_PF_SB_SM_CONST; NS_PF_SB_SMOOTH_FST_COMP]]);;

print_string "NS_PF_SB_F1_LOADED\n";;

(* ========================================================================= *)
(* Fragment f2: restrictions of mean-class fields (Definition 6.4 views of  *)
(* one global lifted field).  Off the axis the lifted field is a rescaled    *)
(* chart view composed with the lifted chart point of a covering band, hence *)
(* smooth; it vanishes on the axis (state clause) and off the open shell     *)
(* (class clause), hence near the axis.                                      *)
(* ========================================================================= *)

let NS_PF_SB_FIXED_H = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> &0 < ns69_h c /\ ns69_h c < &1 / &2 /\ &0 < ns69_Xa c /\ ns69_Xa c < ns69_Xb c`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN REAL_ARITH_TAC);;

(* The view clause of a mean class at a band n >= n0.                       *)
let NS_PF_SB_MCLS_VIEW = prove
 (`!(c:ns69ctx) n0 a alpha (G:real^(3,2)finite_sum->real^N) n.
     ns_Mcls c n0 a alpha G /\ n0 <= n
     ==> smooth_map_on (ns_ldom (ns69_h c)) (ns_view (ns69_h c) n a G) /\
         (!p. p IN ns_ldom (ns69_h c) /\ ~(p IN ns_cshell c) ==> ns_view (ns69_h c) n a G p = vec 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_Mcls; ns_mcls] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o CONJUNCT1) ASSUME_TAC) THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let NS_PF_SB_MEAN_ZERO = prove
 (`!(c:ns69ctx) n0 a alpha (G:real^(3,2)finite_sum->real^N) (z:real^(3,1)finite_sum) (y:real^2).
     ns69_fixed c /\ ns_Mcls c n0 a alpha G /\ (!p. (fstcart p)$1 = &0 ==> G p = vec 0) /\
     drop(sndcart z) < &1 /\ ns_qq (ns69_h c) z < ns_bQ n0 / &2 /\
     (ns_XX (ns69_h c) z <= ns69_Xa c \/ ns69_Xb c <= ns_XX (ns69_h c) z)
     ==> G(pastecart (ns_mer z) y) = vec 0`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  ASM_CASES_TAC `ns_rr2 (z:real^(3,1)finite_sum) = &0` THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[FSTCART_PASTECART; ns_mer; VECTOR_3; SQRT_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_rr2 (z:real^(3,1)finite_sum)` ASSUME_TAC THENL
   [MP_TAC(SPEC `z:real^(3,1)finite_sum` NS_PF_SB_RR2_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `n0:num`; `z:real^(3,1)finite_sum`] NS_PF_SB_COVER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `a:real`; `alpha:real`; `G:real^(3,2)finite_sum->real^N`;
                 `n:num`] NS_PF_SB_MCLS_VIEW) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `ns_lpt2 (ns69_h c) n z y` o CONJUNCT2) THEN
  ASM_SIMP_TAC[NS_PF_SB_LPT2_LDOM; NS_PF_SB_LPT2_CSHELL; NS_PF_SB_VIEW_LPT2] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[VECTOR_MUL_EQ_0] THEN
  SUBGOAL_THEN `~(ns_bQ n rpow a = &0)` (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[]);;

(* The lifted field (z, y) |-> G(r(z), z3, t; y) is smooth off the axis.    *)
let NS_PF_SB_MEAN_LIFT_SMOOTH = prove
 (`!(c:ns69ctx) n0 a alpha (G:real^(3,2)finite_sum->real^N) qb.
     ns69_fixed c /\ ns_Mcls c n0 a alpha G /\ qb <= ns_bQ n0 / &2
     ==> smooth_map_on {w:real^((3,1)finite_sum,2)finite_sum |
                          &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}
                       (\w. G(pastecart (ns_mer (fstcart w)) (sndcart w)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MATCH_MP_TAC NS_QSCALE_SMOOTH_LOCAL THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_LIFT] THEN
  X_GEN_TAC `w0:real^((3,1)finite_sum,2)finite_sum` THEN
  REWRITE_TAC[IN_ELIM_THM; ns_local_domain] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `n0:num`; `fstcart(w0:real^((3,1)finite_sum,2)finite_sum)`]
         NS_PF_SB_COVER) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
  ABBREV_TAC `t = {w:real^((3,1)finite_sum,2)finite_sum |
                     &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb} INTER
                  {w | fstcart w IN {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\
                                       ns_bQ n / &4 < ns_qq (ns69_h c) z /\
                                       ns_qq (ns69_h c) z < &4 * ns_bQ n}}` THEN
  SUBGOAL_THEN `open (t:real^((3,1)finite_sum,2)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN MATCH_MP_TAC OPEN_INTER THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_LIFT] THEN
    MATCH_MP_TAC NS_PF_SB_OPEN_FST_PRE THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_QBAND];
    ALL_TAC] THEN
  EXISTS_TAC `t:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM; ns_local_domain] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; ns_local_domain] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC `\w:real^((3,1)finite_sum,2)finite_sum.
                inv(ns_bQ n rpow a) %
                ns_view (ns69_h c) n a (G:real^(3,2)finite_sum->real^N)
                  (ns_lpt2 (ns69_h c) n (fstcart w) (sndcart w))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `w:real^((3,1)finite_sum,2)finite_sum` THEN DISCH_TAC THEN
    REWRITE_TAC[NS_PF_SB_VIEW_LPT2; VECTOR_MUL_ASSOC] THEN
    SUBGOAL_THEN `inv(ns_bQ n rpow a) * ns_bQ n rpow a = &1`
      (fun th -> REWRITE_TAC[th; VECTOR_MUL_LID]) THEN
    MATCH_MP_TAC REAL_MUL_LINV THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
    MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\w:real^((3,1)finite_sum,2)finite_sum.
       ns_view (ns69_h c) n a (G:real^(3,2)finite_sum->real^N)
         (ns_lpt2 (ns69_h c) n (fstcart w) (sndcart w))) =
    ns_view (ns69_h c) n a G o (\w. ns_lpt2 (ns69_h c) n (fstcart w) (sndcart w))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
  EXISTS_TAC `ns_ldom (ns69_h c)` THEN ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM] THEN
  REPEAT CONJ_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `w:real^((3,1)finite_sum,2)finite_sum` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[NS_PF_SB_LPT2_LDOM];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w)}` THEN
    REWRITE_TAC[NS_PF_SB_LPT2_SMOOTH] THEN
    EXPAND_TAC "t" THEN REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN SIMP_TAC[];
    MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `a:real`; `alpha:real`; `G:real^(3,2)finite_sum->real^N`;
                   `n:num`] NS_PF_SB_MCLS_VIEW) THEN
    ASM_SIMP_TAC[]]);;

print_string "NS_PF_SB_F2_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Smoothness of X on the local domain; gluing across the axis: a field     *)
(* smooth off the axis that vanishes where X < Xa is smooth on the domain.  *)
(* ------------------------------------------------------------------------- *)

let NS_PF_SB_QQ_SMOOTH_DOM = prove
 (`!h qb. &0 < h /\ h < &1 / &2
          ==> smooth_map_on (ns_local_domain h qb) (\z. lift(ns_qq h z))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
  EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
  ASM_SIMP_TAC[NS_QQ_SMOOTH] THEN
  REWRITE_TAC[SUBSET; ns_local_domain; IN_ELIM_THM] THEN SIMP_TAC[]);;

let NS_PF_SB_XX_SMOOTH = prove
 (`!h qb. &0 < h /\ h < &1 / &2
          ==> smooth_map_on (ns_local_domain h qb) (\z. lift(ns_XX h z))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_XX] THEN
  MATCH_MP_TAC NS_PF_SB_SM_DIV THEN ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN] THEN
  REWRITE_TAC[NS_PF_SB_RR2_SMOOTH_ON] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_SM_MUL THEN ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN; NS_PF_SB_SM_CONST] THEN
    ASM_SIMP_TAC[NS_PF_SB_QQ_SMOOTH_DOM];
    REWRITE_TAC[ns_local_domain; IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < q ==> ~(&2 * q = &0)`) THEN
    MATCH_MP_TAC NS_PF_SB_QQ_POS THEN ASM_REWRITE_TAC[]]);;

let NS_PF_SB_OPEN_DOM_OFFAXIS = prove
 (`!h qb. &0 < h /\ h < &1 / &2
          ==> open {z:real^(3,1)finite_sum | z IN ns_local_domain h qb /\ &0 < ns_rr2 z}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{z:real^(3,1)finite_sum | z IN ns_local_domain h qb /\ &0 < ns_rr2 z} =
                ns_local_domain h qb INTER {z | &0 < ns_rr2 z}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM]; ALL_TAC] THEN
  MATCH_MP_TAC OPEN_INTER THEN ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN; NS_FL_OPEN_RR2_POS]);;

let NS_PF_SB_OPEN_DOM_XLT = prove
 (`!h qb a. &0 < h /\ h < &1 / &2
            ==> open {z:real^(3,1)finite_sum | z IN ns_local_domain h qb /\ ns_XX h z < a}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_local_domain h qb`; `\z:real^(3,1)finite_sum. lift(ns_XX h z)`; `a:real`]
         NS_LOC_OPEN_LT) THEN
  ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN; LIFT_DROP; SMOOTH_MAP_ON_CONTINUOUS; NS_PF_SB_XX_SMOOTH]);;

let NS_PF_SB_OPEN_DOM_XGT = prove
 (`!h qb a. &0 < h /\ h < &1 / &2
            ==> open {z:real^(3,1)finite_sum | z IN ns_local_domain h qb /\ a < ns_XX h z}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_local_domain h qb`; `\z:real^(3,1)finite_sum. lift(ns_XX h z)`; `a:real`]
         NS_LOC_OPEN_GT) THEN
  ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN; LIFT_DROP; SMOOTH_MAP_ON_CONTINUOUS; NS_PF_SB_XX_SMOOTH]);;

let NS_PF_SB_XX_AXIS = prove
 (`!h (z:real^(3,1)finite_sum). ns_rr2 z = &0 ==> ns_XX h z = &0`,
  SIMP_TAC[ns_XX; real_div; REAL_MUL_LZERO]);;

let NS_PF_SB_AXIS_GLUE = prove
 (`!h qb Xa (Fd:real^(3,1)finite_sum->real^N).
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\
     smooth_map_on {z | z IN ns_local_domain h qb /\ &0 < ns_rr2 z} Fd /\
     (!z. z IN ns_local_domain h qb /\ ns_XX h z < Xa ==> Fd z = vec 0)
     ==> smooth_map_on (ns_local_domain h qb) Fd`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_QSCALE_SMOOTH_LOCAL THEN
  ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN] THEN X_GEN_TAC `z0:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  ASM_CASES_TAC `&0 < ns_rr2 (z0:real^(3,1)finite_sum)` THENL
   [EXISTS_TAC `{z:real^(3,1)finite_sum | z IN ns_local_domain h qb /\ &0 < ns_rr2 z}` THEN
    ASM_SIMP_TAC[NS_PF_SB_OPEN_DOM_OFFAXIS; IN_ELIM_THM] THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_rr2 (z0:real^(3,1)finite_sum) = &0` ASSUME_TAC THENL
   [MP_TAC(SPEC `z0:real^(3,1)finite_sum` NS_PF_SB_RR2_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `{z:real^(3,1)finite_sum | z IN ns_local_domain h qb /\ ns_XX h z < Xa}` THEN
  ASM_SIMP_TAC[NS_PF_SB_OPEN_DOM_XLT; IN_ELIM_THM; NS_PF_SB_XX_AXIS] THEN
  CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN EXISTS_TAC `\z:real^(3,1)finite_sum. vec 0:real^N` THEN
  ASM_SIMP_TAC[NS_PF_SB_OPEN_DOM_XLT; SMOOTH_MAP_ON_CONST; IN_ELIM_THM]);;

(* ------------------------------------------------------------------------- *)
(* Physical restrictions of mean-class fields.                               *)
(* ------------------------------------------------------------------------- *)

let NS_PF_SB_RESTRICT_PHYS = prove
 (`!h (G:real^(3,2)finite_sum->real^N).
     ns_restrict h G = ns_phys h (\z y. G(pastecart (ns_mer z) y))`,
  REWRITE_TAC[FUN_EQ_THM; ns_restrict; ns_phys]);;

let NS_PF_SB_PHYS_ON_LIFT = prove
 (`!h qb (V:real^(3,1)finite_sum->real^2->real^N).
     &0 < h /\ h < &1 / &2 /\
     smooth_map_on {w:real^((3,1)finite_sum,2)finite_sum |
                      &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain h qb}
                   (\w. V (fstcart w) (sndcart w))
     ==> smooth_map_on {z | z IN ns_local_domain h qb /\ &0 < ns_rr2 z} (ns_phys h V)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `V:real^(3,1)finite_sum->real^2->real^N`;
                 `{w:real^((3,1)finite_sum,2)finite_sum |
                     &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain h qb}`]
         NS_PF_GRAPH_PHYS_SMOOTH_ON) THEN
  ASM_SIMP_TAC[NS_PF_SB_OPEN_LIFT] THEN DISCH_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
  EXISTS_TAC `{x:real^(3,1)finite_sum | &0 < ns_rr2 x /\
                pastecart x (ns_yph h (ns_mer x)) IN
                {w:real^((3,1)finite_sum,2)finite_sum |
                   &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain h qb}}` THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM; FSTCART_PASTECART] THEN MESON_TAC[]);;

let NS_PF_SB_MEAN_RESTRICT_SMOOTH = prove
 (`!(c:ns69ctx) n0 a alpha (G:real^(3,2)finite_sum->real^N) qb.
     ns69_fixed c /\ ns_Mcls c n0 a alpha G /\ (!p. (fstcart p)$1 = &0 ==> G p = vec 0) /\
     qb <= ns_bQ n0 / &2
     ==> smooth_map_on (ns_local_domain (ns69_h c) qb) (ns_restrict (ns69_h c) G)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MATCH_MP_TAC NS_PF_SB_AXIS_GLUE THEN EXISTS_TAC `ns69_Xa c` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[NS_PF_SB_RESTRICT_PHYS] THEN MATCH_MP_TAC NS_PF_SB_PHYS_ON_LIFT THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_SB_MEAN_LIFT_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`n0:num`; `a:real`; `alpha:real`] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ns_restrict; ns_local_domain; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NS_PF_SB_MEAN_ZERO THEN
    MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `n0:num`; `a:real`; `alpha:real`] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

let NS_PF_SB_MEAN_ETH_SMOOTH = prove
 (`!(c:ns69ctx) n0 a alpha (G:real^(3,2)finite_sum->real^1) qb.
     ns69_fixed c /\ ns_Mcls c n0 a alpha G /\ (!p. (fstcart p)$1 = &0 ==> G p = vec 0) /\
     qb <= ns_bQ n0 / &2
     ==> smooth_map_on (ns_local_domain (ns69_h c) qb)
                       (\z. drop(ns_restrict (ns69_h c) G z) % ns_eth (fstcart z))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MATCH_MP_TAC NS_PF_SB_AXIS_GLUE THEN EXISTS_TAC `ns69_Xa c` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
    ASM_SIMP_TAC[NS_PF_SB_OPEN_DOM_OFFAXIS] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
      EXISTS_TAC `ns_local_domain (ns69_h c) qb` THEN
      CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC NS_PF_SB_MEAN_RESTRICT_SMOOTH THEN
      MAP_EVERY EXISTS_TAC [`n0:num`; `a:real`; `alpha:real`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
      EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < ns_rr2 z}` THEN
      REWRITE_TAC[NS_PF_SB_ETH_SMOOTH] THEN SET_TAC[]];
    REWRITE_TAC[ns_restrict; ns_local_domain; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(G:real^(3,2)finite_sum->real^1)
                    (pastecart (ns_mer z) (ns_yph (ns69_h c) (ns_mer z))) = vec 0`
      (fun th -> REWRITE_TAC[th; DROP_VEC; VECTOR_MUL_LZERO]) THEN
    MATCH_MP_TAC NS_PF_SB_MEAN_ZERO THEN
    MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `n0:num`; `a:real`; `alpha:real`] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

print_string "NS_PF_SB_F2B_LOADED\n";;

(* ========================================================================= *)
(* Fragment f3: building blocks of the wave fields.  The slow cutoff support *)
(* stays in 1/2 <= q/Q <= 2; integer angular harmonics e^(i N theta) are    *)
(* smooth off the axis; e^(i t) as a vector; the rectangle coordinates and   *)
(* the pulse coordinate are smooth on the open enlarged rectangle (slot     *)
(* property (a)); the chart base fields are smooth on the chart domain; the  *)
(* full phase k m Phi splits as N theta + (smooth chart remainder).          *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The label support: q/Q in [1/2, 2] on Kstar at T > 0.                     *)
(* ------------------------------------------------------------------------- *)

let NS_PF_SB_KSTAR_QS = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (x:real^3).
     ns69_fixed c /\ ns_geo_base c g /\ x IN ns_Kstar c g lab /\ &0 < x$3
     ==> &1 / &2 <= ns_qs (ns69_h c) x /\ ns_qs (ns69_h c) x <= &2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `!s. ~(ns69g_chi g s = &0) ==> &1 / &2 <= s /\ s <= &2` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_geo_base c g` THEN REWRITE_TAC[ns_geo_base; ns_dyadic_profile] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `U = {x:real^3 | x IN {x | &0 < x$3} /\ drop(lift(ns_qs (ns69_h c) x)) < &1 / &2} UNION
                  {x:real^3 | x IN {x | &0 < x$3} /\ &2 < drop(lift(ns_qs (ns69_h c) x))}` THEN
  SUBGOAL_THEN `open (U:real^3->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN MATCH_MP_TAC OPEN_UNION THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_LOC_OPEN_LT; MATCH_MP_TAC NS_LOC_OPEN_GT] THEN
    REWRITE_TAC[NS_PF_CLASSES_OPEN_T] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_QS_SMOOTH];
    ALL_TAC] THEN
  SUBGOAL_THEN `U INTER {x:real^3 | ~(ns_lcut c g lab x = &0)} = {}` ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN REWRITE_TAC[EXTENSION; IN_INTER; IN_UNION; IN_ELIM_THM; NOT_IN_EMPTY;
                                    LIFT_DROP; ns_lcut; REAL_ENTIRE; DE_MORGAN_THM] THEN
    X_GEN_TAC `y:real^3` THEN
    ASM_CASES_TAC `ns69g_chi g (ns_qs (ns69_h c) y) = &0` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ns_qs (ns69_h c) y`) THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((x:real^3) IN U)` MP_TAC THENL
   [MP_TAC(ISPECL [`U:real^3->bool`; `{x:real^3 | ~(ns_lcut c g lab x = &0)}`]
                  OPEN_INTER_CLOSURE_EQ_EMPTY) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `(x:real^3) IN ns_Kstar c g lab` THEN
    REWRITE_TAC[ns_Kstar] THEN SET_TAC[];
    EXPAND_TAC "U" THEN ASM_REWRITE_TAC[IN_UNION; IN_ELIM_THM; LIFT_DROP] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Integer angular harmonics and the exponential of a real phase.            *)
(* ------------------------------------------------------------------------- *)

let NS_PF_SB_CEXP_ARG_POW = prove
 (`!w n. ~(w = Cx(&0)) ==> cexp(ii * Cx(&n * Arg w)) = (w / Cx(norm w)) pow n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `cexp(ii * Cx(Arg w)) = w / Cx(norm w)` (fun th -> REWRITE_TAC[GSYM th]) THENL
   [MP_TAC(SPEC `w:complex` ARG) THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [last(CONJUNCTS th)]) THEN
    SUBGOAL_THEN `~(Cx(norm(w:complex)) = Cx(&0))` MP_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; COMPLEX_NORM_ZERO]; ALL_TAC] THEN
    CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[GSYM CEXP_N; CX_MUL] THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING]);;

let NS_PF_SB_CEXP_NEG = prove
 (`!t. cexp(ii * Cx(--t)) = cnj(cexp(ii * Cx t))`,
  GEN_TAC THEN REWRITE_TAC[CNJ_CEXP; CNJ_MUL; CNJ_II; CNJ_CX; CX_NEG] THEN
  AP_TERM_TAC THEN CONV_TAC COMPLEX_RING);;

let NS_PF_SB_CEXP_II_REAL = prove
 (`!t. cexp(ii * Cx t) = complex(cos t, sin t)`,
  GEN_TAC THEN
  REWRITE_TAC[CEXP_EULER; GSYM CX_COS; GSYM CX_SIN; COMPLEX_EQ; RE_ADD; IM_ADD; RE_CX; IM_CX;
              RE_MUL_II; IM_MUL_II; RE; IM] THEN
  REAL_ARITH_TAC);;

(* The unit vector (x1 + i x2) / r and its powers, off the axis.            *)
let NS_PF_SB_UNITC_SMOOTH = prove
 (`smooth_map_on {z:real^(3,1)finite_sum | &0 < ns_rr2 z}
                 (\z. complex(fstcart z$1,fstcart z$2) /
                      Cx(norm(complex(fstcart z$1,fstcart z$2))))`,
  SUBGOAL_THEN
   `(\z:real^(3,1)finite_sum. complex(fstcart z$1,fstcart z$2) /
                             Cx(norm(complex(fstcart z$1,fstcart z$2)))) =
    (\z. drop(lift(inv(sqrt(ns_rr2 z)))) % vector[fstcart z$1; fstcart z$2]:complex)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; LIFT_DROP; complex_norm; RE; IM; ns_rr2; COMPLEX_CMUL; complex_div] THEN
    REWRITE_TAC[GSYM complex; GSYM CX_INV] THEN REWRITE_TAC[COMPLEX_MUL_SYM];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN REWRITE_TAC[NS_FL_OPEN_RR2_POS] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_SM_INV THEN
    REWRITE_TAC[NS_FL_OPEN_RR2_POS; NS_PF_GRAPH_SQRT_SMOOTH; IN_ELIM_THM] THEN
    SIMP_TAC[SQRT_POS_LT; REAL_LT_IMP_NZ];
    MATCH_MP_TAC NS_PF_SB_SMOOTH_VECTOR2 THEN
    SIMP_TAC[NS_FL_OPEN_RR2_POS; NS_PF_SB_SMOOTH_FST_COMP]]);;

let NS_PF_SB_CPOW_SMOOTH = prove
 (`!s (u:real^M->complex) n.
     open s /\ smooth_map_on s u ==> smooth_map_on s (\x. u x pow n)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[complex_pow; SMOOTH_MAP_ON_CONST] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `( * ):complex->complex->complex`; `u:real^M->complex`;
                 `\x:real^M. (u:real^M->complex) x pow n`] SMOOTH_MAP_ON_BILINEAR_OPEN) THEN
  ASM_SIMP_TAC[BILINEAR_COMPLEX_MUL]);;

let NS_PF_SB_COMPLEX_RR2 = prove
 (`!z:real^(3,1)finite_sum.
     complex(fstcart z$1,fstcart z$2) = Cx(&0) <=> ns_rr2 z = &0`,
  GEN_TAC THEN REWRITE_TAC[COMPLEX_EQ; RE; IM; RE_CX; IM_CX; ns_rr2] THEN
  MP_TAC(SPEC `fstcart(z:real^(3,1)finite_sum)$1` REAL_LE_POW_2) THEN
  MP_TAC(SPEC `fstcart(z:real^(3,1)finite_sum)$2` REAL_LE_POW_2) THEN
  REWRITE_TAC[REAL_POW_2] THEN
  SPEC_TAC(`fstcart(z:real^(3,1)finite_sum)$1`,`a:real`) THEN
  SPEC_TAC(`fstcart(z:real^(3,1)finite_sum)$2`,`b:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN EQ_TAC THENL
   [SIMP_TAC[REAL_MUL_LZERO; REAL_ADD_LID];
    DISCH_TAC THEN
    SUBGOAL_THEN `a * a = &0 /\ b * b = &0` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; REWRITE_TAC[REAL_ENTIRE] THEN MESON_TAC[]]]);;

let NS_PF_SB_ANGLE_NUM_SMOOTH = prove
 (`!n. smooth_map_on {z:real^(3,1)finite_sum | &0 < ns_rr2 z}
                     (\z. cexp(ii * Cx(&n * ns_angle z)))`,
  GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC `\z:real^(3,1)finite_sum.
                (complex(fstcart z$1,fstcart z$2) / Cx(norm(complex(fstcart z$1,fstcart z$2)))) pow n` THEN
  REWRITE_TAC[NS_FL_OPEN_RR2_POS] THEN CONJ_TAC THENL
   [X_GEN_TAC `z:real^(3,1)finite_sum` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
    REWRITE_TAC[ns_angle] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_PF_SB_CEXP_ARG_POW THEN
    REWRITE_TAC[NS_PF_SB_COMPLEX_RR2] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC NS_PF_SB_CPOW_SMOOTH THEN REWRITE_TAC[NS_FL_OPEN_RR2_POS; NS_PF_SB_UNITC_SMOOTH]]);;

let NS_PF_SB_ANGLE_FACTOR_SMOOTH = prove
 (`!N. integer N
       ==> smooth_map_on {z:real^(3,1)finite_sum | &0 < ns_rr2 z}
                         (\z. cexp(ii * Cx(N * ns_angle z)))`,
  GEN_TAC THEN REWRITE_TAC[INTEGER_CASES] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[NS_PF_SB_ANGLE_NUM_SMOOTH] THEN
  REWRITE_TAC[REAL_MUL_LNEG; NS_PF_SB_CEXP_NEG] THEN
  SUBGOAL_THEN `(\z:real^(3,1)finite_sum. cnj(cexp(ii * Cx(&n * ns_angle z)))) =
                cnj o (\z. cexp(ii * Cx(&n * ns_angle z)))` SUBST1_TAC THENL
   [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_LINEAR_O THEN
  REWRITE_TAC[NS_FL_OPEN_RR2_POS; LINEAR_CNJ; NS_PF_SB_ANGLE_NUM_SMOOTH]);;

(* The exponential of a smooth real phase, and the real part.                *)
let NS_PF_SB_CEXP_PHASE_SMOOTH = prove
 (`!s (R:real^M->real).
     open s /\ smooth_map_on s (\x. lift(R x))
     ==> smooth_map_on s (\x. cexp(ii * Cx(R x)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_SB_CEXP_II_REAL; complex] THEN
  MATCH_MP_TAC NS_PF_SB_SMOOTH_VECTOR2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((R:real^M->real) x)`] SMOOTH_MAP_ON_LIFT_COS);
    MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((R:real^M->real) x)`] SMOOTH_MAP_ON_LIFT_SIN)] THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_PF_SB_RE_SMOOTH = prove
 (`!s (f:real^M->complex). open s /\ smooth_map_on s f ==> smooth_map_on s (\x. lift(Re(f x)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RE_DEF] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[]);;

let NS_PF_SB_CMUL_SMOOTH = prove
 (`!s (f:real^M->complex) g.
     open s /\ smooth_map_on s f /\ smooth_map_on s g ==> smooth_map_on s (\x. f x * g x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `( * ):complex->complex->complex`; `f:real^M->complex`;
                 `g:real^M->complex`] SMOOTH_MAP_ON_BILINEAR_OPEN) THEN
  ASM_SIMP_TAC[BILINEAR_COMPLEX_MUL]);;

print_string "NS_PF_SB_F3_LOADED\n";;

(* ========================================================================= *)
(* Fragment f4: the rectangle and pulse coordinates (copied block), the     *)
(* chart base fields, and the splitting of the full phase k m Phi into an   *)
(* integer angular part and a smooth chart remainder.                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Rectangle coordinates and the pulse coordinate.  The following block is   *)
(* copied, with renaming (NS_PF_PHASE_ to NS_PF_SB_PH_, ns_pf_phase_ca/cb to *)
(* ns_pf_sb_ca/cb), from ns_pf_phase_l71.ml (parts of it were in turn        *)
(* copied from ns_pf_labels.ml): the (vr, vt) coordinates, uniqueness of     *)
(* the rectangle pair under the slot system, local affineness of ns_vcoord   *)
(* on the open enlarged rectangle, and smoothness of the pulse coordinate.   *)
(* ------------------------------------------------------------------------- *)

let ns_pf_sb_ca = new_definition
 `ns_pf_sb_ca (w:real^2) = (w$1 - ns_bg * w$2) / (&1 + ns_bg pow 2)`;;

let ns_pf_sb_cb = new_definition
 `ns_pf_sb_cb (w:real^2) = (ns_bg * w$1 + w$2) / (&1 + ns_bg pow 2)`;;

(* Copied from ns_pf_labels.ml, renamed.                                     *)
let NS_PF_SB_PH_BG = prove
 (`&0 < ns_bg /\ ns_bg < &1`,
  REWRITE_TAC[ns_bg] THEN
  MP_TAC(SPECL [`&1`; `&2`] SQRT_MONO_LT) THEN
  MP_TAC(SPECL [`&2`; `&4`] SQRT_MONO_LT) THEN
  REWRITE_TAC[SQRT_1] THEN
  SUBGOAL_THEN `sqrt(&4) = &2` SUBST1_TAC THENL
   [MATCH_MP_TAC SQRT_UNIQUE THEN CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  REAL_ARITH_TAC);;

let NS_PF_SB_PH_JG_COMPONENTS = prove
 (`!y:real^2. (ns_Jg y)$1 = &3 * y$1 + y$2 /\ (ns_Jg y)$2 = y$1 + &5 * y$2`,
  REWRITE_TAC[ns_Jg; VECTOR_2]);;

let NS_PF_SB_PH_JPOW_ADD = prove
 (`!i (x:real^2) y. ns_Jpow i (x + y) = ns_Jpow i x + ns_Jpow i y`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ns_Jpow] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; NS_PF_SB_PH_JG_COMPONENTS;
              VECTOR_ADD_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_PF_SB_PH_JPOW_CMUL = prove
 (`!i c (x:real^2). ns_Jpow i (c % x) = c % ns_Jpow i x`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ns_Jpow] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; NS_PF_SB_PH_JG_COMPONENTS;
              VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_PF_SB_PH_JPOW_LINEAR = prove
 (`!i. linear(ns_Jpow i)`,
  REWRITE_TAC[linear; NS_PF_SB_PH_JPOW_ADD; NS_PF_SB_PH_JPOW_CMUL]);;

let NS_PF_SB_PH_JG_CMUL = prove
 (`!c (x:real^2). ns_Jg (c % x) = c % ns_Jg x`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; NS_PF_SB_PH_JG_COMPONENTS;
              VECTOR_MUL_COMPONENT] THEN REAL_ARITH_TAC);;

(* Copied from ns_pf_labels.ml, renamed.                                     *)
let NS_PF_SB_PH_JPOW_BOUND = prove
 (`!i (y:real^2) M. abs(y$1) <= M /\ abs(y$2) <= M
     ==> abs((ns_Jpow i y)$1) <= &6 pow i * M /\ abs((ns_Jpow i y)$2) <= &6 pow i * M`,
  INDUCT_TAC THENL
   [SIMP_TAC[ns_Jpow; real_pow; REAL_MUL_LID]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`y:real^2`; `M:real`]) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_Jpow; real_pow; NS_PF_SB_PH_JG_COMPONENTS] THEN REAL_ARITH_TAC);;

let NS_PF_SB_PH_CACB = prove
 (`!w:real^2. w = ns_pf_sb_ca w % ns_vr + ns_pf_sb_cb w % ns_vt`,
  GEN_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_ADD_COMPONENT;
                           VECTOR_MUL_COMPONENT; ns_vr; ns_vt; VECTOR_2;
                           ns_pf_sb_ca; ns_pf_sb_cb] THEN
  SUBGOAL_THEN `~(&1 + ns_bg pow 2 = &0)` MP_TAC THENL
   [MP_TAC(SPEC `ns_bg` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let NS_PF_SB_PH_CACB_LINEAR = prove
 (`(!x y:real^2. ns_pf_sb_ca(x + y) = ns_pf_sb_ca x + ns_pf_sb_ca y) /\
   (!x y:real^2. ns_pf_sb_cb(x + y) = ns_pf_sb_cb x + ns_pf_sb_cb y) /\
   (!c x:real^2. ns_pf_sb_ca(c % x) = c * ns_pf_sb_ca x) /\
   (!c x:real^2. ns_pf_sb_cb(c % x) = c * ns_pf_sb_cb x) /\
   ns_pf_sb_ca ns_vt = &0 /\ ns_pf_sb_cb ns_vt = &1`,
  REWRITE_TAC[ns_pf_sb_ca; ns_pf_sb_cb; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
              ns_vt; VECTOR_2] THEN
  SUBGOAL_THEN `~(&1 + ns_bg pow 2 = &0)` MP_TAC THENL
   [MP_TAC(SPEC `ns_bg` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let NS_PF_SB_PH_CACB_BOUND = prove
 (`!w:real^2. abs(ns_pf_sb_ca w) <= abs(w$1) + abs(w$2) /\
              abs(ns_pf_sb_cb w) <= abs(w$1) + abs(w$2)`,
  GEN_TAC THEN REWRITE_TAC[ns_pf_sb_ca; ns_pf_sb_cb] THEN
  MP_TAC NS_PF_SB_PH_BG THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= &1 + ns_bg pow 2` ASSUME_TAC THENL
   [MP_TAC(SPEC `ns_bg` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_DIV] THEN
  SUBGOAL_THEN `abs(&1 + ns_bg pow 2) = &1 + ns_bg pow 2` SUBST1_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &1 + ns_bg pow 2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  SUBGOAL_THEN `abs(ns_bg * (w:real^2)$2) <= abs(w$2) /\ abs(ns_bg * (w:real^2)$1) <= abs(w$1)`
  MP_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN ASM_SIMP_TAC[REAL_ARITH `&0 < b ==> abs b = b`] THEN
    CONJ_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (abs((w:real^2)$1) + abs(w$2)) * ns_bg pow 2` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

let NS_PF_SB_PH_ZVEC_SUB = prove
 (`!k k':real^2. ns_zvec k /\ ns_zvec k' ==> ns_zvec(k - k')`,
  SIMP_TAC[ns_zvec; VECTOR_SUB_COMPONENT; INTEGER_CLOSED]);;

let NS_PF_SB_PH_RPAIR_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2) xi et k.
     ns_slot_system c g /\ abs xi < &2 * ns69g_r0 g /\ abs et < &2 * ns69g_r0 g /\ ns_zvec k /\
     ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) H =
     ns69g_cen g lab + xi % ns_vr + et % ns_vt + k
     ==> ns_rpair c g lab H = (xi, et)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_rpair] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN
  REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`xi':real`; `et':real`] THEN EQ_TAC THENL
   [ALL_TAC;
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN EXISTS_TAC `k:real^2` THEN ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `k':real^2` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `ns_slot_system c g` THEN REWRITE_TAC[ns_slot_system] THEN
  DISCH_THEN(MP_TAC o SPECL [`xi' - xi`; `et' - et`; `k - k':real^2`] o CONJUNCT1 o CONJUNCT2) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[FST; SND]) THEN
    REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC) THEN
    TRY(MATCH_MP_TAC NS_PF_SB_PH_ZVEC_SUB THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    UNDISCH_TAC `ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) H =
                 ns69g_cen g lab + xi % ns_vr + et % ns_vt + k` THEN
    UNDISCH_TAC `ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) H =
                 ns69g_cen g lab + xi' % ns_vr + et' % ns_vt + k'` THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC VECTOR_ARITH;
    REAL_ARITH_TAC]);;

let NS_PF_SB_PH_ORECT_LOCAL = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H0:real^2).
     H0 IN ns_orect c g (&2 * ns69g_r0 g) lab
     ==> ?e. &0 < e /\
         !y. norm(y - H0) < e
             ==> y IN ns_orect c g (&2 * ns69g_r0 g) lab /\
                 (ns_slot_system c g
                  ==> ns_vcoord c g lab y =
                      ns_vcoord c g lab H0 +
                      ns_pf_sb_cb
                        (ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))
                                 (y - H0)) /
                      ns_cband (ns69_h c) (ns_lband lab))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_orect; IN_ELIM_THM] THEN
  ABBREV_TAC `d = ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)` THEN
  DISCH_THEN(X_CHOOSE_THEN `xi0:real` (X_CHOOSE_THEN `et0:real`
    (X_CHOOSE_THEN `k:real^2` STRIP_ASSUME_TAC))) THEN
  ABBREV_TAC `m = &2 * ns69g_r0 g - max (abs xi0) (abs et0)` THEN
  SUBGOAL_THEN `&0 < m` ASSUME_TAC THENL [EXPAND_TAC "m" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 * &6 pow d` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_OF_NUM_LT; ARITH] THEN
    MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `m / (&2 * &6 pow d)` THEN ASM_SIMP_TAC[REAL_LT_DIV] THEN
  X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN
  ABBREV_TAC `w = ns_Jpow d (y - H0:real^2)` THEN
  SUBGOAL_THEN `abs(ns_pf_sb_ca w) < m /\ abs(ns_pf_sb_cb w) < m` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `abs((w:real^2)$1) <= &6 pow d * norm(y - H0:real^2) /\
                  abs((w:real^2)$2) <= &6 pow d * norm(y - H0:real^2)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN MATCH_MP_TAC NS_PF_SB_PH_JPOW_BOUND THEN
      REWRITE_TAC[COMPONENT_LE_NORM];
      ALL_TAC] THEN
    SUBGOAL_THEN `&2 * &6 pow d * norm(y - H0:real^2) < m` ASSUME_TAC THENL
     [UNDISCH_TAC `norm(y - H0:real^2) < m / (&2 * &6 pow d)` THEN
      ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPEC `w:real^2` NS_PF_SB_PH_CACB_BOUND) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_Jpow d y = ns69g_cen g lab + (xi0 + ns_pf_sb_ca w) % ns_vr +
                              (et0 + ns_pf_sb_cb w) % ns_vt + k`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `y:real^2 = H0 + (y - H0)` SUBST1_TAC THENL
     [VECTOR_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[NS_PF_SB_PH_JPOW_ADD] THEN ASM_REWRITE_TAC[VECTOR_ARITH `H0 + y - H0:real^2 = y`] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [NS_PF_SB_PH_CACB] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(xi0 + ns_pf_sb_ca w) < &2 * ns69g_r0 g /\
                abs(et0 + ns_pf_sb_cb w) < &2 * ns69g_r0 g`
  STRIP_ASSUME_TAC THENL [EXPAND_TAC "m" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`xi0 + ns_pf_sb_ca w`; `et0 + ns_pf_sb_cb w`; `k:real^2`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[ns_vcoord] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `y:real^2`;
                `xi0 + ns_pf_sb_ca w`; `et0 + ns_pf_sb_cb w`; `k:real^2`]
         NS_PF_SB_PH_RPAIR_EQ) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `H0:real^2`;
                `xi0:real`; `et0:real`; `k:real^2`] NS_PF_SB_PH_RPAIR_EQ) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let NS_PF_SB_PH_ORECT_OPEN = prove
 (`!(c:ns69ctx) (g:ns69geo) lab. open(ns_orect c g (&2 * ns69g_r0 g) lab)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[OPEN_CONTAINS_BALL] THEN X_GEN_TAC `H0:real^2` THEN
  DISCH_THEN(MP_TAC o MATCH_MP NS_PF_SB_PH_ORECT_LOCAL) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SUBSET; IN_BALL] THEN X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:real^2`) THEN ANTS_TAC THENL
   [ONCE_REWRITE_TAC[NORM_SUB] THEN ASM_REWRITE_TAC[GSYM dist]; SIMP_TAC[]]);;

let NS_PF_SB_PH_OPEN_SNDCART = prove
 (`!u:real^2->bool. open u ==> open {p:real^(3,2)finite_sum | sndcart p IN u}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{p:real^(3,2)finite_sum | sndcart p IN u} = (:real^3) PCROSS u` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; PCROSS; IN_UNIV] THEN
    MESON_TAC[PASTECART_FST_SND; FSTCART_PASTECART; SNDCART_PASTECART];
    ASM_SIMP_TAC[OPEN_PCROSS; OPEN_UNIV]]);;

let NS_PF_SB_PH_SMOOTH_LINEAR = prove
 (`!s (f:real^M->real^N). open s /\ linear f ==> smooth_map_on s f`,
  SIMP_TAC[smooth_map_on; CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN]);;

let NS_PF_SB_PH_VCOORD_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     ns_slot_system c g
     ==> smooth_map_on {p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}
                       (\p. lift(ns_vcoord c g lab (sndcart p)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_QSCALE_SMOOTH_LOCAL THEN
  SIMP_TAC[NS_PF_SB_PH_OPEN_SNDCART; NS_PF_SB_PH_ORECT_OPEN] THEN
  X_GEN_TAC `p:real^(3,2)finite_sum` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_SB_PH_ORECT_LOCAL) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `{q:real^(3,2)finite_sum | sndcart q IN ball(sndcart(p:real^(3,2)finite_sum),e)}` THEN
  SIMP_TAC[NS_PF_SB_PH_OPEN_SNDCART; OPEN_BALL] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; CENTRE_IN_BALL] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_BALL] THEN X_GEN_TAC `q:real^(3,2)finite_sum` THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `sndcart(q:real^(3,2)finite_sum)`) THEN
    ANTS_TAC THENL [ONCE_REWRITE_TAC[NORM_SUB] THEN ASM_REWRITE_TAC[GSYM dist]; SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `d = ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)` THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC `\q:real^(3,2)finite_sum.
                lift(ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum)) -
                     ns_pf_sb_cb (ns_Jpow d (sndcart p)) / ns_cband (ns69_h c) (ns_lband lab)) +
                lift(ns_pf_sb_cb (ns_Jpow d (sndcart q)) / ns_cband (ns69_h c) (ns_lband lab))` THEN
  SIMP_TAC[NS_PF_SB_PH_OPEN_SNDCART; OPEN_BALL] THEN CONJ_TAC THENL
   [X_GEN_TAC `q:real^(3,2)finite_sum` THEN REWRITE_TAC[IN_ELIM_THM; IN_BALL] THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `sndcart(q:real^(3,2)finite_sum)`) THEN
    ANTS_TAC THENL [ONCE_REWRITE_TAC[NORM_SUB] THEN ASM_REWRITE_TAC[GSYM dist]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[GSYM LIFT_ADD] THEN AP_TERM_TAC THEN
    REWRITE_TAC[VECTOR_SUB; NS_PF_SB_PH_JPOW_ADD; NS_PF_SB_PH_JPOW_CMUL; VECTOR_NEG_MINUS1;
                NS_PF_SB_PH_CACB_LINEAR] THEN
    REWRITE_TAC[GSYM VECTOR_NEG_MINUS1; real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN
  SIMP_TAC[NS_PF_SB_PH_OPEN_SNDCART; OPEN_BALL; SMOOTH_MAP_ON_CONST] THEN
  MATCH_MP_TAC NS_PF_SB_PH_SMOOTH_LINEAR THEN
  SIMP_TAC[NS_PF_SB_PH_OPEN_SNDCART; OPEN_BALL] THEN
  REWRITE_TAC[linear; LIFT_ADD; LIFT_CMUL; SNDCART_ADD; SNDCART_CMUL;
              NS_PF_SB_PH_JPOW_ADD; NS_PF_SB_PH_JPOW_CMUL; NS_PF_SB_PH_CACB_LINEAR] THEN
  REWRITE_TAC[real_div; REAL_ADD_RDISTRIB; GSYM LIFT_ADD; GSYM LIFT_CMUL] THEN
  REPEAT GEN_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;


(* ------------------------------------------------------------------------- *)
(* The base velocity and the chart base fields F = V / R, G (adapted from    *)
(* NS_PF_PHASE_UB_SMOOTH .. NS_PF_PHASE_BG_SMOOTH of ns_pf_phase.ml).        *)
(* ------------------------------------------------------------------------- *)

let NS_PF_SB_OPEN_T1 = prove
 (`open {z:real^(3,1)finite_sum | drop(sndcart z) < &1}`,
  SUBGOAL_THEN `{z:real^(3,1)finite_sum | drop(sndcart z) < &1} =
                {z | sndcart z IN {y:real^1 | y$1 < &1}}`
  SUBST1_TAC THENL [REWRITE_TAC[EXTENSION; IN_ELIM_THM; drop]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT] THEN GEN_TAC THEN
  MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN REWRITE_TAC[LINEAR_SNDCART]);;

let NS_PF_SB_UB_SMOOTH = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns69_uB c)`,
  GEN_TAC THEN REWRITE_TAC[ns69_fixed; ns_base_field; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  REWRITE_TAC[ns69_uB] THEN MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN
  ASM_SIMP_TAC[NS_PF_SB_OPEN_T1; SMOOTH_MAP_ON_NS_CURL; ETA_AX]);;

(* The physical point (r, 0, z, t) at angle 0 of a chart point x of band n. *)
let ns_pf_sb_ppt = new_definition
 `ns_pf_sb_ppt h n (x:real^3) =
    pastecart (vector[(ns_unchart h n x)$1; &0; (ns_unchart h n x)$2]:real^3)
              (lift((ns_unchart h n x)$3)):real^(3,1)finite_sum`;;

let NS_PF_SB_BCHART_EQ = prove
 (`!(c:ns69ctx) n x.
     ns_bchart c n x = ns_bQ n rpow ns_aexp (ns69_h c) % ns69_uB c (ns_pf_sb_ppt (ns69_h c) n x)`,
  REWRITE_TAC[ns_bchart; ns_bcyl; ns_pf_sb_ppt]);;

let NS_PF_SB_PPT_SMOOTH = prove
 (`!h n s. open s ==> smooth_map_on s (ns_pf_sb_ppt h n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_pf_sb_ppt h n =
    (\x:real^3. pastecart (vec 0:real^3) (lift(&1)) +
                pastecart (vector[sqrt(ns_bQ n) * x$1; &0; ns_bQ n rpow ns_dexp h * x$2]:real^3)
                          (lift(--(ns_bQ n * x$3))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_pf_sb_ppt; ns_unchart; VECTOR_3; PASTECART_ADD; PASTECART_INJ] THEN
    GEN_TAC THEN REWRITE_TAC[GSYM LIFT_ADD; LIFT_EQ] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_ADD_COMPONENT; VEC_COMPONENT; VECTOR_3] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
  MATCH_MP_TAC NS_PF_SB_PH_SMOOTH_LINEAR THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[linear; PASTECART_ADD; GSYM PASTECART_CMUL; PASTECART_INJ] THEN
  REWRITE_TAC[GSYM LIFT_ADD; GSYM LIFT_CMUL; LIFT_EQ] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
              VECTOR_3] THEN
  REAL_ARITH_TAC);;

let NS_PF_SB_PPT_T1 = prove
 (`!h n x:real^3. &0 < x$3 ==> drop(sndcart(ns_pf_sb_ppt h n x)) < &1`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_pf_sb_ppt; SNDCART_PASTECART; LIFT_DROP; ns_unchart; VECTOR_3] THEN
  MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < ns_bQ n * (x:real^3)$3` MP_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC]);;

let NS_PF_SB_UBPPT_SMOOTH = prove
 (`!(c:ns69ctx) n. ns69_fixed c
     ==> smooth_map_on {x:real^3 | &0 < x$3} (\x. ns69_uB c (ns_pf_sb_ppt (ns69_h c) n x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:real^3. ns69_uB c (ns_pf_sb_ppt (ns69_h c) n x)) =
                ns69_uB c o ns_pf_sb_ppt (ns69_h c) n` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
  EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_T; NS_PF_SB_OPEN_T1; NS_PF_SB_UB_SMOOTH; NS_PF_SB_PPT_SMOOTH] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN SIMP_TAC[NS_PF_SB_PPT_T1]);;

let NS_PF_SB_OPEN_TPOS2 = prove
 (`open {x:real^3 | &0 < x$1 /\ &0 < x$3}`,
  SUBGOAL_THEN `{x:real^3 | &0 < x$1 /\ &0 < x$3} = {x | x$1 > &0} INTER {x | x$3 > &0}`
  SUBST1_TAC THENL [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt]; ALL_TAC] THEN
  MATCH_MP_TAC OPEN_INTER THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT]);;

let NS_PF_SB_BF_SMOOTH = prove
 (`!(c:ns69ctx) n. ns69_fixed c
     ==> smooth_map_on {x:real^3 | &0 < x$1 /\ &0 < x$3} (\x. lift(ns_bF c n x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x. lift(ns_bF c n x)) =
                (\x:real^3. lift((ns_bQ n rpow ns_aexp (ns69_h c) *
                                 (ns69_uB c (ns_pf_sb_ppt (ns69_h c) n x))$2) / x$1))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_bF; NS_PF_SB_BCHART_EQ; VECTOR_MUL_COMPONENT]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {x:real^3 | &0 < x$1 /\ &0 < x$3}
                  (\x. lift((ns69_uB c (ns_pf_sb_ppt (ns69_h c) n x))$2)) /\
                smooth_map_on {x:real^3 | &0 < x$1 /\ &0 < x$3} (\x. lift(x$1)) /\
                (!x. x IN {x:real^3 | &0 < x$1 /\ &0 < x$3} ==> ~(x$1 = &0)) /\
                open {x:real^3 | &0 < x$1 /\ &0 < x$3}`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_PF_SB_OPEN_TPOS2] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN REWRITE_TAC[NS_PF_SB_OPEN_TPOS2] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{x:real^3 | &0 < x$3}` THEN
      ASM_SIMP_TAC[NS_PF_SB_UBPPT_SMOOTH] THEN SET_TAC[];
      SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE; NS_PF_SB_OPEN_TPOS2];
      SIMP_TAC[IN_ELIM_THM; REAL_LT_IMP_NZ]];
    ALL_TAC] THEN
  NS_PF_SB_SMOOTH_ASM_TAC);;

let NS_PF_SB_BG_SMOOTH = prove
 (`!(c:ns69ctx) n. ns69_fixed c
     ==> smooth_map_on {x:real^3 | &0 < x$1 /\ &0 < x$3} (\x. lift(ns_bG c n x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x. lift(ns_bG c n x)) =
                (\x:real^3. lift(ns_bQ n rpow ns_aexp (ns69_h c) *
                                 (ns69_uB c (ns_pf_sb_ppt (ns69_h c) n x))$3))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_bG; NS_PF_SB_BCHART_EQ; VECTOR_MUL_COMPONENT]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {x:real^3 | &0 < x$1 /\ &0 < x$3}
                  (\x. lift((ns69_uB c (ns_pf_sb_ppt (ns69_h c) n x))$3)) /\
                open {x:real^3 | &0 < x$1 /\ &0 < x$3}`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_PF_SB_OPEN_TPOS2] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN REWRITE_TAC[NS_PF_SB_OPEN_TPOS2] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{x:real^3 | &0 < x$3}` THEN
    ASM_SIMP_TAC[NS_PF_SB_UBPPT_SMOOTH] THEN SET_TAC[];
    ALL_TAC] THEN
  NS_PF_SB_SMOOTH_ASM_TAC);;

print_string "NS_PF_SB_F4_LOADED\n";;

(* ========================================================================= *)
(* Fragment f5: the full phase k m Phi = N theta + (chart remainder) with an *)
(* integer N, and smoothness of one lifted scalar wave term                  *)
(* Re(b(lifted chart point) e^(i k m Phi)) off the axis, for an amplitude b  *)
(* smooth on the chart domain and supported in the label's rectangle and    *)
(* slow support.                                                             *)
(* ========================================================================= *)

let ns_pf_sb_crem = new_definition
 `ns_pf_sb_crem (c:ns69ctx) (g:ns69geo) us lab (m:int) (p:real^(3,2)finite_sum) =
    ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m *
    (ns_lpz c g us lab / ns_beps (ns69_h c) (ns_lband lab) * (fstcart p)$2 +
     ns_lx0 c g us lab * (fstcart p)$1 -
     ns_vcoord c g lab (sndcart p) *
     (ns_lp c g us lab * ns_bF c (ns_lband lab) (fstcart p) +
      ns_lpz c g us lab * ns_bG c (ns_lband lab) (fstcart p)))`;;

let ns_pf_sb_aint = new_definition
 `ns_pf_sb_aint (c:ns69ctx) (g:ns69geo) us lab (m:int) =
    real_of_int m *
    ns_rnz(ns_kfreq (ns69_h c) (ns_lband lab) * (ns69g_x0 g lab)$1 * ns_lptil c g us lab$1)`;;

let NS_PF_SB_KFREQ_POS = prove
 (`!h n. &0 < ns_kfreq h n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_kfreq] THEN
  MP_TAC(SPEC `--(ns_beps h n rpow --(&1 / &2))` FLOOR) THEN
  SUBGOAL_THEN `&0 < ns_beps h n rpow --(&1 / &2)` MP_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN REWRITE_TAC[ns_beps] THEN MATCH_MP_TAC RPOW_POS_LT THEN
    REWRITE_TAC[NS_PF_LABELS_BQ_POS];
    REAL_ARITH_TAC]);;

let NS_PF_SB_RNZ_INTEGER = prove
 (`!y. integer(ns_rnz y)`,
  GEN_TAC THEN REWRITE_TAC[ns_rnz] THEN
  REPEAT COND_CASES_TAC THEN SIMP_TAC[FLOOR; INTEGER_CLOSED]);;

let NS_PF_SB_AINT_INTEGER = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab m. integer(ns_pf_sb_aint c g us lab m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_sb_aint] THEN
  MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 INTEGER_CLOSED)))) THEN
  REWRITE_TAC[NS_PF_SB_RNZ_INTEGER; INTEGER_REAL_OF_INT]);;

let NS_PF_SB_KMPHASE_SPLIT = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int) (z:real^(3,1)finite_sum) (y:real^2).
     ns_kmphase c g us lab m z y =
     ns_pf_sb_aint c g us lab m * ns_angle z +
     ns_pf_sb_crem c g us lab m (ns_lpt2 (ns69_h c) (ns_lband lab) z y)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_kmphase; ns_lphase; ns_phase; ns_pf_sb_crem; ns_pf_sb_aint; ns_lp] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_SB_KFREQ_POS) THEN
  SPEC_TAC(`ns_kfreq (ns69_h c) (ns_lband lab)`,`k:real`) THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(k = &0)` MP_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_NZ]; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

(* The chart remainder of the phase is smooth on chart points with R, T > 0 *)
(* and torus point in the open enlarged rectangle.                           *)
let NS_PF_SB_OPEN_CREM_DOM = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     open {p:real^(3,2)finite_sum | (&0 < (fstcart p)$1 /\ &0 < (fstcart p)$3) /\
                                    sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `{p:real^(3,2)finite_sum | (&0 < (fstcart p)$1 /\ &0 < (fstcart p)$3) /\
                              sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab} =
    {p | fstcart p IN {x:real^3 | &0 < x$1 /\ &0 < x$3}} INTER
    {p | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}`
  SUBST1_TAC THENL [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM]; ALL_TAC] THEN
  MATCH_MP_TAC OPEN_INTER THEN
  SIMP_TAC[NS_PF_SB_OPEN_FST_PRE; NS_PF_SB_OPEN_TPOS2; NS_PF_SB_PH_OPEN_SNDCART;
           NS_PF_SB_PH_ORECT_OPEN]);;

let NS_PF_SB_CREM_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab m.
     ns69_fixed c /\ ns_slot_system c g
     ==> smooth_map_on {p:real^(3,2)finite_sum | (&0 < (fstcart p)$1 /\ &0 < (fstcart p)$3) /\
                                                  sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}
                       (\p. lift(ns_pf_sb_crem c g us lab m p))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `s = {p:real^(3,2)finite_sum | (&0 < (fstcart p)$1 /\ &0 < (fstcart p)$3) /\
                                            sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}` THEN
  SUBGOAL_THEN `open (s:real^(3,2)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[NS_PF_SB_OPEN_CREM_DOM]; ALL_TAC] THEN
  SUBGOAL_THEN `!k. smooth_map_on s (\p:real^(3,2)finite_sum. lift((fstcart p)$k))` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_SB_SMOOTH_FST_COMP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on s (\p:real^(3,2)finite_sum. lift(ns_vcoord c g lab (sndcart p)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}` THEN
    ASM_SIMP_TAC[NS_PF_SB_PH_VCOORD_SMOOTH] THEN EXPAND_TAC "s" THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on s (\p:real^(3,2)finite_sum. lift(ns_bF c (ns_lband lab) (fstcart p))) /\
    smooth_map_on s (\p:real^(3,2)finite_sum. lift(ns_bG c (ns_lband lab) (fstcart p)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    (SUBGOAL_THEN `!f:real^3->real.
        smooth_map_on {x:real^3 | &0 < x$1 /\ &0 < x$3} (\x. lift(f x))
        ==> smooth_map_on s (\p:real^(3,2)finite_sum. lift(f (fstcart p)))`
       MATCH_MP_TAC THENL
      [GEN_TAC THEN DISCH_TAC THEN
       SUBGOAL_THEN `(\p:real^(3,2)finite_sum. lift((f:real^3->real) (fstcart p))) =
                     (\x. lift(f x)) o fstcart` SUBST1_TAC THENL
        [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
       MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
       EXISTS_TAC `{x:real^3 | &0 < x$1 /\ &0 < x$3}` THEN
       ASM_SIMP_TAC[NS_PF_SB_OPEN_TPOS2; NS_PF_SB_SMOOTH_FSTCART] THEN
       EXPAND_TAC "s" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN SIMP_TAC[];
       ASM_SIMP_TAC[NS_PF_SB_BF_SMOOTH; NS_PF_SB_BG_SMOOTH]]);
    ALL_TAC] THEN
  REWRITE_TAC[ns_pf_sb_crem] THEN NS_PF_SB_SMOOTH_ASM_TAC);;

(* ------------------------------------------------------------------------- *)
(* One lifted scalar wave term.                                              *)
(* ------------------------------------------------------------------------- *)

let NS_PF_SB_CEXP_SPLIT = prove
 (`!a t r. cexp(ii * Cx(a * t + r)) = cexp(ii * Cx(a * t)) * cexp(ii * Cx r)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM CEXP_ADD; CX_ADD] THEN AP_TERM_TAC THEN
  CONV_TAC COMPLEX_RING);;

let NS_PF_SB_LIFT_OPEN_PRE = prove
 (`!h qb (u:real^(3,2)finite_sum->bool) n.
     &0 < h /\ h < &1 / &2 /\ open u
     ==> open {w:real^((3,1)finite_sum,2)finite_sum |
                 w IN {w | &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain h qb} /\
                 ns_lpt2 h n (fstcart w) (sndcart w) IN u}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
  ASM_SIMP_TAC[NS_PF_SB_OPEN_LIFT] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
  EXISTS_TAC `{w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w)}` THEN
  REWRITE_TAC[NS_PF_SB_LPT2_SMOOTH] THEN SET_TAC[]);;

let NS_PF_SB_LIFT_QQ_CONT = prove
 (`!h qb. &0 < h /\ h < &1 / &2
          ==> (\w:real^((3,1)finite_sum,2)finite_sum. lift(ns_qq h (fstcart w))) continuous_on
              {w | &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain h qb}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS THEN
  SUBGOAL_THEN `(\w:real^((3,1)finite_sum,2)finite_sum. lift(ns_qq h (fstcart w))) =
                (\z. lift(ns_qq h z)) o fstcart` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_local_domain h qb` THEN
  ASM_SIMP_TAC[NS_PF_SB_OPEN_LIFT; NS_LOC_DOMAIN_OPEN; NS_PF_SB_QQ_SMOOTH_DOM;
               NS_PF_SB_SMOOTH_FSTCART] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN SIMP_TAC[]);;

let NS_PF_SB_WTERM_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int) (b:real^(3,2)finite_sum->complex) qb.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\
     smooth_map_on (ns_ldom (ns69_h c)) b /\
     (!p. ~(b p = vec 0)
          ==> p IN ns_ldom (ns69_h c) /\ sndcart p IN ns_rect c g (ns69g_r0 g) lab /\
              fstcart p IN ns_Kstar c g lab)
     ==> smooth_map_on {w:real^((3,1)finite_sum,2)finite_sum |
                          &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}
           (\w. lift(Re(b(ns_lpt2 (ns69_h c) (ns_lband lab) (fstcart w) (sndcart w)) *
                       cexp(ii * Cx(ns_kmphase c g us lab m (fstcart w) (sndcart w))))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  ABBREV_TAC `h = ns69_h c` THEN ABBREV_TAC `n = ns_lband lab` THEN
  ABBREV_TAC `S = {w:real^((3,1)finite_sum,2)finite_sum |
                     &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain h qb}` THEN
  SUBGOAL_THEN `open (S:real^((3,1)finite_sum,2)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_LIFT]; ALL_TAC] THEN
  ABBREV_TAC `S1 = {w:real^((3,1)finite_sum,2)finite_sum |
                      w IN S /\ ns_lpt2 h n (fstcart w) (sndcart w) IN ns_Edom c g lab}` THEN
  SUBGOAL_THEN `open (S1:real^((3,1)finite_sum,2)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S1" THEN EXPAND_TAC "S" THEN MATCH_MP_TAC NS_PF_SB_LIFT_OPEN_PRE THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM];
    ALL_TAC] THEN
  MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
  ABBREV_TAC `S0 = {w:real^((3,1)finite_sum,2)finite_sum |
                      w IN S /\ sndcart(ns_lpt2 h n (fstcart w) (sndcart w)) IN
                                (:real^2) DIFF ns_rect c g (ns69g_r0 g) lab} UNION
                   {w | w IN S /\ drop(lift(ns_qq h (fstcart w))) < ns_bQ n / &2} UNION
                   {w | w IN S /\ &2 * ns_bQ n < drop(lift(ns_qq h (fstcart w)))}` THEN
  SUBGOAL_THEN `open (S0:real^((3,1)finite_sum,2)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S0" THEN REPEAT(MATCH_MP_TAC OPEN_UNION THEN CONJ_TAC) THENL
     [MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN ASM_REWRITE_TAC[GSYM closed] THEN
      REWRITE_TAC[NS_PF_CLASSES_CLOSED_RECT; NS_PF_SB_LPT2_PARTS] THEN
      MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
      REWRITE_TAC[o_DEF; ETA_AX] THEN
      MATCH_MP_TAC(REWRITE_RULE[o_DEF] LINEAR_COMPOSE) THEN
      REWRITE_TAC[LINEAR_SNDCART; NS_PF_CLASSES_JPOW_LINEAR];
      MATCH_MP_TAC NS_LOC_OPEN_LT THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        EXPAND_TAC "S" THEN MATCH_MP_TAC NS_PF_SB_LIFT_QQ_CONT THEN CONJ_TAC THEN
        FIRST_ASSUM ACCEPT_TAC];
      MATCH_MP_TAC NS_LOC_OPEN_GT THEN CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        EXPAND_TAC "S" THEN MATCH_MP_TAC NS_PF_SB_LIFT_QQ_CONT THEN CONJ_TAC THEN
        FIRST_ASSUM ACCEPT_TAC]];
    ALL_TAC] THEN
  (* Every point of S lies in S1 or in S0. *)
  SUBGOAL_THEN `!w:real^((3,1)finite_sum,2)finite_sum. w IN S ==> w IN S1 \/ w IN S0`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:real^((3,1)finite_sum,2)finite_sum` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["S1"; "S0"] THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM; IN_DIFF; IN_UNIV; LIFT_DROP] THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `sndcart(ns_lpt2 h n (fstcart(w:real^((3,1)finite_sum,2)finite_sum)) (sndcart w))
                   IN ns_rect c g (ns69g_r0 g) lab` THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `ns_qq h (fstcart(w:real^((3,1)finite_sum,2)finite_sum)) < ns_bQ n / &2` THEN
    ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `&2 * ns_bQ n < ns_qq h (fstcart(w:real^((3,1)finite_sum,2)finite_sum))` THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(w:real^((3,1)finite_sum,2)finite_sum) IN S` THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_ELIM_THM; ns_local_domain] THEN STRIP_TAC THEN
    REWRITE_TAC[ns_Edom; IN_ELIM_THM] THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[NS_PF_SB_LPT2_LDOM] THEN ASM_REAL_ARITH_TAC;
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_RECT_ORECT) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      UNDISCH_TAC `sndcart(ns_lpt2 h n (fstcart(w:real^((3,1)finite_sum,2)finite_sum)) (sndcart w))
                   IN ns_rect c g (ns69g_r0 g) lab` THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  (* The amplitude vanishes on S0. *)
  SUBGOAL_THEN `!w:real^((3,1)finite_sum,2)finite_sum.
                  w IN S0 ==> (b:real^(3,2)finite_sum->complex)(ns_lpt2 h n (fstcart w) (sndcart w)) = vec 0`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:real^((3,1)finite_sum,2)finite_sum` THEN EXPAND_TAC "S0" THEN
    REWRITE_TAC[IN_UNION; IN_ELIM_THM; IN_DIFF; IN_UNIV; LIFT_DROP] THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ns_lpt2 h n (fstcart(w:real^((3,1)finite_sum,2)finite_sum)) (sndcart w)`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(w:real^((3,1)finite_sum,2)finite_sum) IN S ==>
                  ns_bQ n / &2 <= ns_qq h (fstcart w) /\ ns_qq h (fstcart w) <= &2 * ns_bQ n`
      (fun th -> MESON_TAC[th; REAL_NOT_LT]) THEN
    EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM; ns_local_domain] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                   `fstcart(ns_lpt2 h n (fstcart(w:real^((3,1)finite_sum,2)finite_sum)) (sndcart w))`]
           NS_PF_SB_KSTAR_QS) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ns_lpt2 h n (fstcart(w:real^((3,1)finite_sum,2)finite_sum)) (sndcart w) IN ns_ldom h` THEN
    REWRITE_TAC[ns_ldom; ns_cdom; IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[NS_PF_SB_LPT2_PARTS; NS_PF_SB_QS_CHART] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NS_QSCALE_SMOOTH_LOCAL THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w0:real^((3,1)finite_sum,2)finite_sum` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o C MATCH_MP (ASSUME `(w0:real^((3,1)finite_sum,2)finite_sum) IN S`)) THENL
   [EXISTS_TAC `S1:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [EXPAND_TAC "S1" THEN SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC
     `\w:real^((3,1)finite_sum,2)finite_sum.
        lift(Re((b:real^(3,2)finite_sum->complex)(ns_lpt2 h n (fstcart w) (sndcart w)) *
                (cexp(ii * Cx(ns_pf_sb_aint c g us lab m * ns_angle (fstcart w))) *
                 cexp(ii * Cx(ns_pf_sb_crem c g us lab m (ns_lpt2 h n (fstcart w) (sndcart w)))))))` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_SB_KMPHASE_SPLIT; NS_PF_SB_CEXP_SPLIT] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!w:real^((3,1)finite_sum,2)finite_sum.
                    w IN S1 ==> &0 < ns_rr2 (fstcart w) /\
                                ns_lpt2 h n (fstcart w) (sndcart w) IN ns_Edom c g lab`
    ASSUME_TAC THENL
     [EXPAND_TAC "S1" THEN EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_SB_RE_SMOOTH THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_SB_CMUL_SMOOTH THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `(\w:real^((3,1)finite_sum,2)finite_sum. (b:real^(3,2)finite_sum->complex)(ns_lpt2 h n (fstcart w) (sndcart w))) =
                    (b:real^(3,2)finite_sum->complex) o (\w. ns_lpt2 h n (fstcart w) (sndcart w))` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_ldom h` THEN
      ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM] THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN
        ASM_MESON_TAC[NS_PF_CLASSES_EDOM_LDOM; SUBSET];
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
        EXISTS_TAC `{w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w)}` THEN
        REWRITE_TAC[NS_PF_SB_LPT2_SMOOTH; SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_SB_CMUL_SMOOTH THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\w:real^((3,1)finite_sum,2)finite_sum.
           cexp(ii * Cx(ns_pf_sb_aint c g us lab m * ns_angle (fstcart w)))) =
        (\z. cexp(ii * Cx(ns_pf_sb_aint c g us lab m * ns_angle z))) o fstcart`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
      EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < ns_rr2 z}` THEN
      ASM_SIMP_TAC[NS_FL_OPEN_RR2_POS; NS_PF_SB_SMOOTH_FSTCART; NS_PF_SB_ANGLE_FACTOR_SMOOTH;
                   NS_PF_SB_AINT_INTEGER] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_SB_CEXP_PHASE_SMOOTH THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(\w:real^((3,1)finite_sum,2)finite_sum.
         lift(ns_pf_sb_crem c g us lab m (ns_lpt2 h n (fstcart w) (sndcart w)))) =
      (\p. lift(ns_pf_sb_crem c g us lab m p)) o (\w. ns_lpt2 h n (fstcart w) (sndcart w))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
    EXISTS_TAC `{p:real^(3,2)finite_sum | (&0 < (fstcart p)$1 /\ &0 < (fstcart p)$3) /\
                                          sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}` THEN
    ASM_REWRITE_TAC[NS_PF_SB_OPEN_CREM_DOM] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
      X_GEN_TAC `w:real^((3,1)finite_sum,2)finite_sum` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:real^((3,1)finite_sum,2)finite_sum`) THEN
      ASM_REWRITE_TAC[ns_Edom; ns_ldom; ns_cdom; IN_ELIM_THM] THEN SIMP_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
      EXISTS_TAC `{w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w)}` THEN
      REWRITE_TAC[NS_PF_SB_LPT2_SMOOTH; SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[];
      EXPAND_TAC "h" THEN EXPAND_TAC "n" THEN ASM_SIMP_TAC[NS_PF_SB_CREM_SMOOTH]];
    EXISTS_TAC `S0:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [EXPAND_TAC "S0" THEN SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `\w:real^((3,1)finite_sum,2)finite_sum. vec 0:real^1` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONST] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LZERO; RE_CX; LIFT_NUM]]);;

print_string "NS_PF_SB_F5_LOADED\n";;

(* ========================================================================= *)
(* Fragment f6: the lifted wave fields (vector field of an amplitude family *)
(* and the scalar wave pressure) are smooth off the axis on the local       *)
(* domain: near each point only labels of finitely many bands contribute,   *)
(* and labels whose enlarged domain misses the point contribute zero.       *)
(* ========================================================================= *)

(* One harmonic of one label, as a Cartesian vector.                         *)
let NS_PF_SB_WAVE_TERM_EQ = prove
 (`!Phi (a:num->complex) (x:real^3).
     ns_wave_term Phi a x =
     drop(lift(Re(a 1 * cexp(ii * Cx Phi)))) % ns_er x +
     drop(lift(Re(a 2 * cexp(ii * Cx Phi)))) % ns_eth x +
     drop(lift(Re(a 3 * cexp(ii * Cx Phi)))) % basis 3`,
  REWRITE_TAC[ns_wave_term; ns_cyl2cart; VECTOR_3; LIFT_DROP]);;

let NS_PF_SB_SUPPORT_OF_CUT = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab.
     ns_wcls_cut c g P alpha a /\ lab IN ns_labels c g
     ==> smooth_map_on (ns_ldom (ns69_h c)) (a lab) /\
         (!p. ~(a lab p = vec 0)
              ==> p IN ns_ldom (ns69_h c) /\ sndcart p IN ns_rect c g (ns69g_r0 g) lab /\
                  fstcart p IN ns_Kstar c g lab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [UNDISCH_TAC `ns_wcls_cut c g P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)` THEN
    REWRITE_TAC[ns_wcls_cut] THEN
    DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o CONJUNCT1 o CONJUNCT2) THEN
    ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                   `a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                   `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_CUT_SUPPORT) THEN
    ASM_SIMP_TAC[]]);;

let NS_PF_SB_WAVE_VEC_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int) (b:num->real^(3,2)finite_sum->complex) qb.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\
     (!i. 1 <= i /\ i <= 3
          ==> smooth_map_on (ns_ldom (ns69_h c)) (b i) /\
              (!p. ~(b i p = vec 0)
                   ==> p IN ns_ldom (ns69_h c) /\ sndcart p IN ns_rect c g (ns69g_r0 g) lab /\
                       fstcart p IN ns_Kstar c g lab))
     ==> smooth_map_on {w:real^((3,1)finite_sum,2)finite_sum |
                          &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}
           (\w. ns_wave_term (ns_kmphase c g us lab m (fstcart w) (sndcart w))
                  (\i. b i (ns_lpt2 (ns69_h c) (ns_lband lab) (fstcart w) (sndcart w)))
                  (fstcart(fstcart w)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  ABBREV_TAC `S = {w:real^((3,1)finite_sum,2)finite_sum |
                     &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}` THEN
  SUBGOAL_THEN `open (S:real^((3,1)finite_sum,2)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC NS_PF_SB_OPEN_LIFT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. 1 <= i /\ i <= 3
                    ==> smooth_map_on S
                          (\w:real^((3,1)finite_sum,2)finite_sum.
                             lift(Re(b i (ns_lpt2 (ns69_h c) (ns_lband lab) (fstcart w) (sndcart w)) *
                                     cexp(ii * Cx(ns_kmphase c g us lab m (fstcart w) (sndcart w))))))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "S" THEN MATCH_MP_TAC NS_PF_SB_WTERM_SMOOTH THEN
    REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on S (\w:real^((3,1)finite_sum,2)finite_sum. ns_er (fstcart(fstcart w))) /\
    smooth_map_on S (\w:real^((3,1)finite_sum,2)finite_sum. ns_eth (fstcart(fstcart w)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    (SUBGOAL_THEN `!e:real^3->real^3.
        smooth_map_on {z:real^(3,1)finite_sum | &0 < ns_rr2 z} (\z. e(fstcart z))
        ==> smooth_map_on S (\w:real^((3,1)finite_sum,2)finite_sum. e(fstcart(fstcart w)))`
       (fun th -> MATCH_MP_TAC th THEN REWRITE_TAC[NS_PF_SB_ER_SMOOTH; NS_PF_SB_ETH_SMOOTH]) THEN
     GEN_TAC THEN DISCH_TAC THEN
     SUBGOAL_THEN `(\w:real^((3,1)finite_sum,2)finite_sum. (e:real^3->real^3)(fstcart(fstcart w))) =
                   (\z. e(fstcart z)) o fstcart` SUBST1_TAC THENL
      [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
     MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
     EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < ns_rr2 z}` THEN
     ASM_SIMP_TAC[NS_FL_OPEN_RR2_POS; NS_PF_SB_SMOOTH_FSTCART] THEN
     EXPAND_TAC "S" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN SIMP_TAC[]);
    ALL_TAC] THEN
  REWRITE_TAC[NS_PF_SB_WAVE_TERM_EQ] THEN
  REPEAT(MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC) THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC);;

(* The contribution of one label: the band normalization times the sum over *)
(* the finite harmonic set.                                                  *)
let NS_PF_SB_WAVE_LABEL_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) a P alpha
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab qb.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ FINITE Hs /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g P alpha (\lab. f lab m i)) /\
     lab IN ns_labels c g
     ==> smooth_map_on {w:real^((3,1)finite_sum,2)finite_sum |
                          &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}
           (\w. ns_bQ (ns_lband lab) rpow (--a) %
                vsum Hs (\m. ns_wave_term (ns_kmphase c g us lab m (fstcart w) (sndcart w))
                               (\i. f lab m i (ns_lpt2 (ns69_h c) (ns_lband lab) (fstcart w) (sndcart w)))
                               (fstcart(fstcart w))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_LIFT] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_LIFT] THEN
  X_GEN_TAC `m:int` THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_PF_SB_WAVE_VEC_SMOOTH THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                 `\lab. (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i`;
                 `lab:num#(int#int#int)#bool`] NS_PF_SB_SUPPORT_OF_CUT) THEN
  REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[ETA_AX]);;

let NS_PF_SB_WAVE_PR_LABEL_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) e P alpha
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab qb.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ FINITE Hs /\
     (!m. m IN Hs ==> ns_wcls_cut c g P alpha (\lab. wpr lab m)) /\
     lab IN ns_labels c g
     ==> smooth_map_on {w:real^((3,1)finite_sum,2)finite_sum |
                          &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}
           (\w. lift(ns_bQ (ns_lband lab) rpow e *
                     sum Hs (\m. Re(wpr lab m (ns_lpt2 (ns69_h c) (ns_lband lab) (fstcart w) (sndcart w)) *
                                    cexp(ii * Cx(ns_kmphase c g us lab m (fstcart w) (sndcart w)))))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  REWRITE_TAC[LIFT_CMUL] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_LIFT] THEN
  REWRITE_TAC[LIFT_SUM; o_DEF] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_LIFT] THEN
  X_GEN_TAC `m:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_SB_WTERM_SMOOTH THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                 `\lab. (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m`;
                 `lab:num#(int#int#int)#bool`] NS_PF_SB_SUPPORT_OF_CUT) THEN
  REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[ETA_AX]);;

print_string "NS_PF_SB_F6_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Local finiteness of the label sums.                                       *)
(* ------------------------------------------------------------------------- *)

let NS_PF_SB_BAND_FINITE = prove
 (`!q. &0 < q ==> FINITE {n | q < ns_bQ n}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`inv(&2)`; `q:real`] REAL_ARCH_POW_INV) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{n:num | n < N}` THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `n:num` THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[NOT_LT; REAL_NOT_LT] THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `inv(&2) pow N` THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  REWRITE_TAC[ns_bQ; GSYM REAL_POW_INV] THEN MATCH_MP_TAC REAL_POW_MONO_INV THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NS_PF_SB_LABELS_NEAR_FINITE = prove
 (`!(c:ns69ctx) (g:ns69geo) q.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < q
     ==> FINITE {lab | lab IN ns_labels c g /\ q < ns_bQ (ns_lband lab)}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `UNIONS (IMAGE (\n. {lab | lab IN ns_labels c g /\ ns_lband lab = n})
                            {n | q < ns_bQ n})` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[FINITE_UNIONS] THEN ASM_SIMP_TAC[FINITE_IMAGE; NS_PF_SB_BAND_FINITE] THEN
    REWRITE_TAC[FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[NS_PF_CLASSES_LABELS_FINITE];
    REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[]]);;

let NS_PF_SB_WAVE_TERM_ZERO = prove
 (`!Phi (a:num->complex) (x:real^3).
     (!i. 1 <= i /\ i <= 3 ==> a i = vec 0) ==> ns_wave_term Phi a x = vec 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_SB_WAVE_TERM_EQ] THEN
  ASM_SIMP_TAC[ARITH; COMPLEX_VEC_0; COMPLEX_MUL_LZERO; RE_CX; LIFT_NUM; DROP_VEC;
               VECTOR_MUL_LZERO; VECTOR_ADD_LID]);;

(* For points of the local domain with q > q0/2, only labels of bands with  *)
(* Q > q0/8 meet the enlarged label domains.                                 *)
let NS_PF_SB_LABS_AT_NEAR = prove
 (`!(c:ns69ctx) (g:ns69geo) (z:real^(3,1)finite_sum) (y:real^2) q0.
     ns69_fixed c /\ drop(sndcart z) < &1 /\ q0 / &2 < ns_qq (ns69_h c) z
     ==> ns_labs_at c g z y SUBSET
         {lab | lab IN ns_labels c g /\ q0 / &8 < ns_bQ (ns_lband lab)}`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  REWRITE_TAC[SUBSET; ns_labs_at; IN_ELIM_THM] THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_EDOM_LDOM) THEN
  REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `ns_lpt2 (ns69_h c) (ns_lband lab) z y`) THEN
  ASM_SIMP_TAC[NS_PF_SB_LPT2_LDOM] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_SB_WAVE_FIELD_LIFT_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) a P alpha
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) qb.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ FINITE Hs /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g P alpha (\lab. f lab m i))
     ==> smooth_map_on {w:real^((3,1)finite_sum,2)finite_sum |
                          &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}
           (\w. ns_wave_field c g us Hs a f (fstcart w) (sndcart w))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g /\ 1 <= ns69g_n0 g` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system];
      UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base] THEN ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `S = {w:real^((3,1)finite_sum,2)finite_sum |
                     &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}` THEN
  SUBGOAL_THEN `open (S:real^((3,1)finite_sum,2)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC NS_PF_SB_OPEN_LIFT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC NS_QSCALE_SMOOTH_LOCAL THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w0:real^((3,1)finite_sum,2)finite_sum` THEN DISCH_TAC THEN
  ABBREV_TAC `q0 = ns_qq (ns69_h c) (fstcart(w0:real^((3,1)finite_sum,2)finite_sum))` THEN
  SUBGOAL_THEN `&0 < q0` ASSUME_TAC THENL
   [EXPAND_TAC "q0" THEN MATCH_MP_TAC NS_PF_SB_QQ_POS THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(w0:real^((3,1)finite_sum,2)finite_sum) IN S` THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_ELIM_THM; ns_local_domain] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `t = {w:real^((3,1)finite_sum,2)finite_sum |
                     w IN S /\ q0 / &2 < drop(lift(ns_qq (ns69_h c) (fstcart w)))}` THEN
  SUBGOAL_THEN `open (t:real^((3,1)finite_sum,2)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN MATCH_MP_TAC NS_LOC_OPEN_GT THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      EXPAND_TAC "S" THEN MATCH_MP_TAC NS_PF_SB_LIFT_QQ_CONT THEN CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `t:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM; LIFT_DROP] THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [EXPAND_TAC "t" THEN SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `L = {lab | lab IN ns_labels c g /\ q0 / &8 < ns_bQ (ns_lband lab)}` THEN
  SUBGOAL_THEN `FINITE (L:(num#(int#int#int)#bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN MATCH_MP_TAC NS_PF_SB_LABELS_NEAR_FINITE THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC
   `\w:real^((3,1)finite_sum,2)finite_sum.
      vsum L (\lab. ns_bQ (ns_lband lab) rpow (--a) %
                    vsum Hs (\m. ns_wave_term (ns_kmphase c g us lab m (fstcart w) (sndcart w))
                                   (\i. (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
                                          lab m i (ns_lpt2 (ns69_h c) (ns_lband lab) (fstcart w) (sndcart w)))
                                   (fstcart(fstcart w))))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `w:real^((3,1)finite_sum,2)finite_sum` THEN
    EXPAND_TAC "t" THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_ELIM_THM; LIFT_DROP; ns_local_domain] THEN STRIP_TAC THEN
    REWRITE_TAC[ns_wave_field] THEN MATCH_MP_TAC VSUM_SUPERSET THEN
    CONJ_TAC THENL
     [EXPAND_TAC "L" THEN MATCH_MP_TAC NS_PF_SB_LABS_AT_NEAR THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN EXPAND_TAC "L" THEN
    REWRITE_TAC[IN_ELIM_THM; ns_labs_at] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[VECTOR_MUL_EQ_0] THEN DISJ2_TAC THEN
    MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `m:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_SB_WAVE_TERM_ZERO THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                   `\lab. (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i`;
                   `lab:num#(int#int#int)#bool`;
                   `ns_lpt2 (ns69_h c) (ns_lband lab) (fstcart(w:real^((3,1)finite_sum,2)finite_sum))
                                                      (sndcart w)`] NS_PF_CLASSES_CUT_EDOM) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN EXPAND_TAC "L" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
  EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN
  CONJ_TAC THENL [EXPAND_TAC "t" THEN SET_TAC[]; ALL_TAC] THEN
  EXPAND_TAC "S" THEN MATCH_MP_TAC NS_PF_SB_WAVE_LABEL_SMOOTH THEN
  MAP_EVERY EXISTS_TAC [`P:num#(int#int#int)#bool->real->real`; `alpha:real`] THEN
  ASM_REWRITE_TAC[]);;

print_string "NS_PF_SB_F6B_LOADED\n";;

let NS_PF_SB_WAVE_PR_LIFT_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) P alpha
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) qb.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ FINITE Hs /\
     (!m. m IN Hs ==> ns_wcls_cut c g P alpha (\lab. wpr lab m))
     ==> smooth_map_on {w:real^((3,1)finite_sum,2)finite_sum |
                          &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}
           (\w. ns_wave_pr c g us Hs wpr (fstcart w) (sndcart w))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g /\ 1 <= ns69g_n0 g` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system];
      UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base] THEN ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `S = {w:real^((3,1)finite_sum,2)finite_sum |
                     &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}` THEN
  SUBGOAL_THEN `open (S:real^((3,1)finite_sum,2)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC NS_PF_SB_OPEN_LIFT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC NS_QSCALE_SMOOTH_LOCAL THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w0:real^((3,1)finite_sum,2)finite_sum` THEN DISCH_TAC THEN
  ABBREV_TAC `q0 = ns_qq (ns69_h c) (fstcart(w0:real^((3,1)finite_sum,2)finite_sum))` THEN
  SUBGOAL_THEN `&0 < q0` ASSUME_TAC THENL
   [EXPAND_TAC "q0" THEN MATCH_MP_TAC NS_PF_SB_QQ_POS THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(w0:real^((3,1)finite_sum,2)finite_sum) IN S` THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_ELIM_THM; ns_local_domain] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `t = {w:real^((3,1)finite_sum,2)finite_sum |
                     w IN S /\ q0 / &2 < drop(lift(ns_qq (ns69_h c) (fstcart w)))}` THEN
  SUBGOAL_THEN `open (t:real^((3,1)finite_sum,2)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN MATCH_MP_TAC NS_LOC_OPEN_GT THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      EXPAND_TAC "S" THEN MATCH_MP_TAC NS_PF_SB_LIFT_QQ_CONT THEN CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `t:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM; LIFT_DROP] THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [EXPAND_TAC "t" THEN SET_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `L = {lab | lab IN ns_labels c g /\ q0 / &8 < ns_bQ (ns_lband lab)}` THEN
  SUBGOAL_THEN `FINITE (L:(num#(int#int#int)#bool)->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN MATCH_MP_TAC NS_PF_SB_LABELS_NEAR_FINITE THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC
   `\w:real^((3,1)finite_sum,2)finite_sum.
      vsum L (\lab. lift(ns_bQ (ns_lband lab) rpow (--(&2 * ns_aexp (ns69_h c))) *
                    sum Hs (\m. Re((wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
                                     lab m (ns_lpt2 (ns69_h c) (ns_lband lab) (fstcart w) (sndcart w)) *
                                   cexp(ii * Cx(ns_kmphase c g us lab m (fstcart w) (sndcart w)))))))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `w:real^((3,1)finite_sum,2)finite_sum` THEN
    EXPAND_TAC "t" THEN EXPAND_TAC "S" THEN
    REWRITE_TAC[IN_ELIM_THM; LIFT_DROP; ns_local_domain] THEN STRIP_TAC THEN
    REWRITE_TAC[ns_wave_pr; LIFT_SUM; o_DEF] THEN MATCH_MP_TAC VSUM_SUPERSET THEN
    CONJ_TAC THENL
     [EXPAND_TAC "L" THEN MATCH_MP_TAC NS_PF_SB_LABS_AT_NEAR THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN EXPAND_TAC "L" THEN
    REWRITE_TAC[IN_ELIM_THM; ns_labs_at] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM LIFT_NUM; LIFT_EQ; REAL_ENTIRE] THEN DISJ2_TAC THEN
    MATCH_MP_TAC SUM_EQ_0 THEN X_GEN_TAC `m:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                   `\lab. (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m`;
                   `lab:num#(int#int#int)#bool`;
                   `ns_lpt2 (ns69_h c) (ns_lband lab) (fstcart(w:real^((3,1)finite_sum,2)finite_sum))
                                                      (sndcart w)`] NS_PF_CLASSES_CUT_EDOM) THEN
    ASM_SIMP_TAC[COMPLEX_VEC_0; COMPLEX_MUL_LZERO; RE_CX];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN EXPAND_TAC "L" THEN REWRITE_TAC[IN_ELIM_THM] THEN
  STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
  EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN
  CONJ_TAC THENL [EXPAND_TAC "t" THEN SET_TAC[]; ALL_TAC] THEN
  EXPAND_TAC "S" THEN MATCH_MP_TAC NS_PF_SB_WAVE_PR_LABEL_SMOOTH THEN
  MAP_EVERY EXISTS_TAC [`P:num#(int#int#int)#bool->real->real`; `alpha:real`] THEN
  ASM_REWRITE_TAC[]);;

(* Wave fields vanish where X < Xa or X > Xb (in particular near the axis). *)
let NS_PF_SB_CUT_ZERO_OFFSHELL = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex)
    lab (z:real^(3,1)finite_sum) (y:real^2).
     ns69_fixed c /\ ns_wcls_cut c g P alpha a /\ lab IN ns_labels c g /\ drop(sndcart z) < &1 /\
     (ns_XX (ns69_h c) z < ns69_Xa c \/ ns69_Xb c < ns_XX (ns69_h c) z)
     ==> a lab (ns_lpt2 (ns69_h c) (ns_lband lab) z y) = vec 0`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                 `a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                 `lab:num#(int#int#int)#bool`; `ns_lpt2 (ns69_h c) (ns_lband lab) z y`]
         NS_PF_CLASSES_CUT_SUPPORT) THEN
  ASM_SIMP_TAC[NS_PF_SB_LPT2_XC] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_SB_WAVE_FIELD_ZERO = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) a P alpha
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (z:real^(3,1)finite_sum) (y:real^2).
     ns69_fixed c /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g P alpha (\lab. f lab m i)) /\
     drop(sndcart z) < &1 /\
     (ns_XX (ns69_h c) z < ns69_Xa c \/ ns69_Xb c < ns_XX (ns69_h c) z)
     ==> ns_wave_field c g us Hs a f z y = vec 0`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REWRITE_TAC[ns_wave_field] THEN MATCH_MP_TAC VSUM_EQ_0 THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN REWRITE_TAC[ns_labs_at; IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[VECTOR_MUL_EQ_0] THEN DISJ2_TAC THEN
  MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `m:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_SB_WAVE_TERM_ZERO THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_SB_CUT_ZERO_OFFSHELL THEN
  MAP_EVERY EXISTS_TAC [`g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`] THEN
  ASM_SIMP_TAC[]);;

let NS_PF_SB_WAVE_PR_ZERO = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) P alpha
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) (z:real^(3,1)finite_sum) (y:real^2).
     ns69_fixed c /\
     (!m. m IN Hs ==> ns_wcls_cut c g P alpha (\lab. wpr lab m)) /\
     drop(sndcart z) < &1 /\
     (ns_XX (ns69_h c) z < ns69_Xa c \/ ns69_Xb c < ns_XX (ns69_h c) z)
     ==> ns_wave_pr c g us Hs wpr z y = vec 0`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REWRITE_TAC[ns_wave_pr; GSYM LIFT_NUM; LIFT_EQ] THEN MATCH_MP_TAC SUM_EQ_0 THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN REWRITE_TAC[ns_labs_at; IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[REAL_ENTIRE] THEN DISJ2_TAC THEN
  MATCH_MP_TAC SUM_EQ_0 THEN X_GEN_TAC `m:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `(wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m
                  (ns_lpt2 (ns69_h c) (ns_lband lab) z y) = vec 0`
    (fun th -> REWRITE_TAC[th; COMPLEX_VEC_0; COMPLEX_MUL_LZERO; RE_CX]) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                 `\lab. (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m`;
                 `lab:num#(int#int#int)#bool`; `z:real^(3,1)finite_sum`; `y:real^2`]
         NS_PF_SB_CUT_ZERO_OFFSHELL) THEN
  ASM_SIMP_TAC[]);;

print_string "NS_PF_SB_F6C_LOADED\n";;

(* ========================================================================= *)
(* Fragment f7: preparation of Lemma 9.7.  Facts extracted from the fixed   *)
(* data, the cycle setup and the correction state; the physical potential,  *)
(* direct field, pressure and velocity unfolded; smoothness of the physical *)
(* wave fields on the local domain; the lifted potential is smooth off the  *)
(* axis; the angular derivative of an axisymmetric function vanishes        *)
(* (through the cylinder map).                                               *)
(* ========================================================================= *)

let NS_PF_SB_CYC_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0.
     ns69_cyclable c g us w0 ==> ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g`,
  REWRITE_TAC[ns69_cyclable; ns69_setup] THEN SIMP_TAC[]);;

let NS_PF_SB_CSTATE_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 j Hs wpot wpr Psi vth pm.
     ns_cstate c g us w0 j Hs wpot wpr Psi vth pm
     ==> FINITE Hs /\
         (!p. (fstcart p)$1 = &0 ==> Psi p = vec 0 /\ vth p = vec 0 /\ pm p = vec 0) /\
         (!m i. m IN Hs /\ 1 <= i /\ i <= 3
                ==> ns_wcls_cut c g (ns_lenv c g us) (&1) (\lab. wpot lab m i)) /\
         (!m. m IN Hs ==> ns_wcls_cut c g (ns_lenv c g us) (&1) (\lab. wpr lab m)) /\
         ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) (&9 / &10) Psi /\
         ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) (&9 / &10) vth /\
         ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) (&9 / &10) pm`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_cstate; LET_DEF; LET_END_DEF] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let NS_PF_SB_BASE_FACTS = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns69_AB c) /\
         smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns69_BB c) /\
         smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns69_pB c) /\
         (!z. drop(sndcart z) < &1
              ==> ns69_BB c z$3 = &0 /\
                  fstcart z$1 * ns69_BB c z$1 + fstcart z$2 * ns69_BB c z$2 = &0 /\
                  ns_div (ns69_BB c) z = &0)`,
  GEN_TAC THEN REWRITE_TAC[ns69_fixed; ns_base_field; LET_DEF; LET_END_DEF; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[]);;

let NS_PF_SB_DOM_T1 = prove
 (`!h qb. ns_local_domain h qb SUBSET {z:real^(3,1)finite_sum | drop(sndcart z) < &1}`,
  REWRITE_TAC[SUBSET; ns_local_domain; IN_ELIM_THM] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The physical fields of a state, unfolded.                                 *)
(* ------------------------------------------------------------------------- *)

let NS_PF_SB_PPOT_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot Psi.
     ns_st_ppot c g us Hs wpot Psi =
     (\z. ns69_AB c z +
          ns_phys (ns69_h c) (ns_wave_field c g us Hs (ns_aexp (ns69_h c) - &1 / &2) wpot) z +
          drop(ns_restrict (ns69_h c) Psi z) % ns_eth (fstcart z))`,
  REWRITE_TAC[FUN_EQ_THM; ns_st_ppot; ns_phys; ns_st_pot; ns_restrict; ns_wave_pot]);;

let NS_PF_SB_PPR_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpr pm.
     ns_st_ppr c g us Hs wpr pm =
     (\z. ns69_pB c z + ns_restrict (ns69_h c) pm z +
          ns_phys (ns69_h c) (ns_wave_pr c g us Hs wpr) z)`,
  REWRITE_TAC[FUN_EQ_THM; ns_st_ppr; ns_phys; ns_st_pr; ns_restrict]);;

let NS_PF_SB_DIR_EQ = prove
 (`!(c:ns69ctx) vth.
     ns_st_dir c vth =
     (\z. ns69_BB c z + drop(ns_restrict (ns69_h c) vth z) % ns_eth (fstcart z))`,
  REWRITE_TAC[FUN_EQ_THM; ns_st_dir]);;

let NS_PF_SB_PVEL_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot Psi vth (z:real^(3,1)finite_sum).
     ns_st_pvel c g us Hs wpot Psi vth z =
     ns_gcurl (ns69_h c) (ns_st_pot c g us Hs wpot Psi) z (ns_yph (ns69_h c) (ns_mer z)) +
     ns_st_dir c vth z`,
  REWRITE_TAC[ns_st_pvel; ns_phys; ns_st_vel; ns_st_dir; ns_restrict; VECTOR_ADD_ASSOC]);;

(* ------------------------------------------------------------------------- *)
(* Physical wave fields: smooth on the local domain, zero off the shell.    *)
(* ------------------------------------------------------------------------- *)

let NS_PF_SB_WAVE_PHYS_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) a P alpha
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) qb.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ FINITE Hs /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g P alpha (\lab. f lab m i))
     ==> smooth_map_on (ns_local_domain (ns69_h c) qb)
                       (ns_phys (ns69_h c) (ns_wave_field c g us Hs a f))`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MATCH_MP_TAC NS_PF_SB_AXIS_GLUE THEN EXISTS_TAC `ns69_Xa c` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_PHYS_ON_LIFT THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_SB_WAVE_FIELD_LIFT_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`P:num#(int#int#int)#bool->real->real`; `alpha:real`] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[ns_local_domain; IN_ELIM_THM; ns_phys] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NS_PF_SB_WAVE_FIELD_ZERO THEN
    MAP_EVERY EXISTS_TAC [`P:num#(int#int#int)#bool->real->real`; `alpha:real`] THEN
    ASM_REWRITE_TAC[]]);;

let NS_PF_SB_WAVE_PR_PHYS_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) P alpha
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) qb.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ FINITE Hs /\
     (!m. m IN Hs ==> ns_wcls_cut c g P alpha (\lab. wpr lab m))
     ==> smooth_map_on (ns_local_domain (ns69_h c) qb)
                       (ns_phys (ns69_h c) (ns_wave_pr c g us Hs wpr))`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MATCH_MP_TAC NS_PF_SB_AXIS_GLUE THEN EXISTS_TAC `ns69_Xa c` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_PHYS_ON_LIFT THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_SB_WAVE_PR_LIFT_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`P:num#(int#int#int)#bool->real->real`; `alpha:real`] THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[ns_local_domain; IN_ELIM_THM; ns_phys] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NS_PF_SB_WAVE_PR_ZERO THEN
    MAP_EVERY EXISTS_TAC [`P:num#(int#int#int)#bool->real->real`; `alpha:real`] THEN
    ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The lifted potential of a state is smooth off the axis.                   *)
(* ------------------------------------------------------------------------- *)

let NS_PF_SB_POT_LIFT_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 j Hs wpot wpr Psi vth pm.
     ns69_cyclable c g us w0 /\ ns_cstate c g us w0 j Hs wpot wpr Psi vth pm
     ==> smooth_map_on {w:real^((3,1)finite_sum,2)finite_sum |
                          &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns69_dom c g}
           (\w. ns_st_pot c g us Hs wpot Psi (fstcart w) (sndcart w))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_CYC_FACTS)
                             (STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_CSTATE_FACTS)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_BASE_FACTS) THEN
  REWRITE_TAC[ns69_dom; ns69_qbig; ns_st_pot; ns_wave_pot] THEN
  ABBREV_TAC `S = {w:real^((3,1)finite_sum,2)finite_sum |
                     &0 < ns_rr2 (fstcart w) /\
                     fstcart w IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)}` THEN
  SUBGOAL_THEN `open (S:real^((3,1)finite_sum,2)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC NS_PF_SB_OPEN_LIFT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `(\w:real^((3,1)finite_sum,2)finite_sum. ns69_AB c (fstcart w)) =
                  ns69_AB c o fstcart` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
    ASM_SIMP_TAC[NS_PF_SB_OPEN_T1; NS_PF_SB_SMOOTH_FSTCART] THEN
    EXPAND_TAC "S" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; ns_local_domain] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC NS_PF_SB_WAVE_FIELD_LIFT_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `&1`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC NS_PF_SB_MEAN_LIFT_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`ns69g_n0 g`; `ns_aexp (ns69_h c) - &1 / &2`; `&9 / &10`] THEN
    ASM_REWRITE_TAC[REAL_LE_REFL];
    SUBGOAL_THEN `(\w:real^((3,1)finite_sum,2)finite_sum. ns_eth (fstcart(fstcart w))) =
                  (\z. ns_eth (fstcart z)) o fstcart` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < ns_rr2 z}` THEN
    ASM_SIMP_TAC[NS_FL_OPEN_RR2_POS; NS_PF_SB_SMOOTH_FSTCART; NS_PF_SB_ETH_SMOOTH] THEN
    EXPAND_TAC "S" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Axisymmetric functions through the cylinder map (r^2, z, t).              *)
(* ------------------------------------------------------------------------- *)

let ns_pf_sb_psi = new_definition
 `ns_pf_sb_psi (w:real^3) =
    pastecart (vector[sqrt(w$1); &0; w$2]:real^3) (lift(w$3)):real^(3,1)finite_sum`;;

let NS_PF_SB_PSI_CYL = prove
 (`!z:real^(3,1)finite_sum.
     ns_mer (ns_pf_sb_psi (ns_cyl_map z)) = ns_mer z /\
     ns_rr2 (ns_pf_sb_psi (ns_cyl_map z)) = ns_rr2 z /\
     fstcart (ns_pf_sb_psi (ns_cyl_map z))$3 = fstcart z$3 /\
     drop(sndcart (ns_pf_sb_psi (ns_cyl_map z))) = drop(sndcart z)`,
  GEN_TAC THEN
  SUBGOAL_THEN `ns_rr2 (ns_pf_sb_psi (ns_cyl_map z)) = ns_rr2 z` ASSUME_TAC THENL
   [REWRITE_TAC[ns_rr2; ns_pf_sb_psi; ns_cyl_map; FSTCART_PASTECART; VECTOR_3] THEN
    SIMP_TAC[SQRT_POW_2; REAL_LE_ADD; REAL_LE_POW_2] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_mer] THEN
  REWRITE_TAC[ns_pf_sb_psi; ns_cyl_map; FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_3;
              LIFT_DROP]);;

let NS_PF_SB_PSI_SMOOTH = prove
 (`smooth_map_on {w:real^3 | &0 < w$1} ns_pf_sb_psi`,
  SUBGOAL_THEN `open {w:real^3 | &0 < w$1}` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_pf_sb_psi = (\w:real^3. pastecart (vector[sqrt(w$1); &0; w$2]:real^3) (lift(w$3)))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_pf_sb_psi]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_SMOOTH_VECTOR3 THEN
    ASM_SIMP_TAC[NS_PF_SB_SM_CONST; SMOOTH_MAP_ON_LIFT_COORDINATE] THEN
    MATCH_MP_TAC NS_PF_SB_SM_SQRT THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE; IN_ELIM_THM];
    ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE]]);;

(* If f(z) depends only on the meridional point and f is differentiable at  *)
(* the angle-0 point, then its angular derivative vanishes.                  *)
let NS_PF_SB_AXISYM_PD = prove
 (`!(f:real^(3,1)finite_sum->real^1) (z:real^(3,1)finite_sum).
     (!y. f y = f(ns_pf_sb_psi(ns_cyl_map y))) /\ &0 < ns_rr2 z /\
     f differentiable at (ns_pf_sb_psi(ns_cyl_map z))
     ==> ?gg. drop(partial_derivative 1 f z) = fstcart z$1 * gg /\
              drop(partial_derivative 2 f z) = fstcart z$2 * gg`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(f:real^(3,1)finite_sum->real^1) =
                (\y:real^(3,1)finite_sum. (f o ns_pf_sb_psi) (ns_cyl_map y))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `((f:real^(3,1)finite_sum->real^1) o ns_pf_sb_psi) differentiable at (ns_cyl_map z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `{w:real^3 | &0 < w$1}` THEN
    REWRITE_TAC[NS_PF_SB_PSI_SMOOTH; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT] THEN
    REWRITE_TAC[IN_ELIM_THM; real_gt; NS_CYL_MAP_COMPONENTS] THEN
    UNDISCH_TAC `&0 < ns_rr2 z` THEN REWRITE_TAC[ns_rr2];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(f:real^(3,1)finite_sum->real^1) o ns_pf_sb_psi`; `z:real^(3,1)finite_sum`]
         NS_CYL_PD_COMPOSE_DROP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXISTS_TAC `&2 * drop(partial_derivative 1 ((f:real^(3,1)finite_sum->real^1) o ns_pf_sb_psi)
                                          (ns_cyl_map z))` THEN
  REAL_ARITH_TAC);;

print_string "NS_PF_SB_F7_LOADED\n";;

(* ========================================================================= *)
(* Fragment f8: Lemma 9.7 (one domain for all stages).  On the local domain *)
(* of qbig = Q_n0 / 2: the physical potential, direct field and pressure of *)
(* a state are smooth; the velocity is curl A + B; B is azimuthal and       *)
(* divergence-free; outside the shell the state equals the base.             *)
(* ========================================================================= *)

(* The rotation field (-x2, x1, 0) is linear and divergence-free.            *)
let NS_PF_SB_FSTCART_BASIS = prove
 (`!i k. 1 <= k /\ k <= 3
         ==> fstcart(basis i:real^(3,1)finite_sum)$k = if i = k then &1 else &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `fstcart(basis i:real^(3,1)finite_sum)$k = (basis i:real^(3,1)finite_sum)$k`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[fstcart; LAMBDA_BETA; DIMINDEX_3]; ALL_TAC] THEN
  SUBGOAL_THEN `k <= dimindex(:(3,1)finite_sum)` ASSUME_TAC THENL
   [REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_1] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[BASIS_COMPONENT] THEN MESON_TAC[]);;

let NS_PF_SB_ROTF_LINEAR = prove
 (`linear (\y:real^(3,1)finite_sum. vector[--(fstcart y$2); fstcart y$1; &0]:real^3)`,
  REWRITE_TAC[linear; FSTCART_ADD; FSTCART_CMUL; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3;
              VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_PF_SB_ROTF_DIV = prove
 (`!z:real^(3,1)finite_sum.
     ns_div (\y:real^(3,1)finite_sum. vector[--(fstcart y$2); fstcart y$1; &0]:real^3) z = &0`,
  GEN_TAC THEN REWRITE_TAC[ns_div] THEN
  SIMP_TAC[PARTIAL_DERIVATIVE_LINEAR; NS_PF_SB_ROTF_LINEAR] THEN
  REWRITE_TAC[SUM_3; VECTOR_3] THEN
  SIMP_TAC[NS_PF_SB_FSTCART_BASIS; ARITH] THEN REAL_ARITH_TAC);;

let NS_PF_SB_DIV_ADD = prove
 (`!(a:real^(3,1)finite_sum->real^3) b z.
     a differentiable at z /\ b differentiable at z
     ==> ns_div (\y. a y + b y) z = ns_div a z + ns_div b z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_div] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_ADD; VECTOR_ADD_COMPONENT; SUM_ADD_NUMSEG]);;

let NS_PF_SB_DIV_CONST0 = prove
 (`!z:real^(3,1)finite_sum. ns_div (\y. vec 0:real^3) z = &0`,
  REWRITE_TAC[ns_div; PARTIAL_DERIVATIVE_CONST; VEC_COMPONENT; SUM_0]);;

(* ------------------------------------------------------------------------- *)
(* The state fields reduce to the base where X < Xa or X > Xb.               *)
(* ------------------------------------------------------------------------- *)

let NS_PF_SB_POT_BASE = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 j Hs wpot wpr Psi vth pm (w:real^(3,1)finite_sum) (y:real^2).
     ns69_cyclable c g us w0 /\ ns_cstate c g us w0 j Hs wpot wpr Psi vth pm /\
     w IN ns69_dom c g /\
     (ns_XX (ns69_h c) w < ns69_Xa c \/ ns69_Xb c < ns_XX (ns69_h c) w)
     ==> ns_st_pot c g us Hs wpot Psi w y = ns69_AB c w /\
         Psi(pastecart (ns_mer w) y) = vec 0 /\ vth(pastecart (ns_mer w) y) = vec 0 /\
         pm(pastecart (ns_mer w) y) = vec 0 /\
         ns_wave_field c g us Hs (ns_aexp (ns69_h c) - &1 / &2) wpot w y = vec 0 /\
         ns_wave_pr c g us Hs wpr w y = vec 0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_CYC_FACTS)
    (CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_CSTATE_FACTS)
      (CONJUNCTS_THEN2 MP_TAC ASSUME_TAC))) THEN
  REWRITE_TAC[NS_PF_SB_DOM] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(Psi:real^(3,2)finite_sum->real^1)(pastecart (ns_mer w) y) = vec 0 /\
    (vth:real^(3,2)finite_sum->real^1)(pastecart (ns_mer w) y) = vec 0 /\
    (pm:real^(3,2)finite_sum->real^1)(pastecart (ns_mer (w:real^(3,1)finite_sum)) (y:real^2)) = vec 0`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_PF_SB_MEAN_ZERO THENL
     [MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `ns69g_n0 g`; `ns_aexp (ns69_h c) - &1 / &2`; `&9 / &10`];
      MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `ns69g_n0 g`; `ns_aexp (ns69_h c)`; `&9 / &10`];
      MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `ns69g_n0 g`; `&2 * ns_aexp (ns69_h c)`; `&9 / &10`]] THEN
    ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_wave_field c g us Hs (ns_aexp (ns69_h c) - &1 / &2) wpot w y = vec 0 /\
    ns_wave_pr c g us Hs wpr w y = vec 0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_SB_WAVE_FIELD_ZERO THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `&1`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_SB_WAVE_PR_ZERO THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `&1`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_st_pot; ns_wave_pot; DROP_VEC; VECTOR_MUL_LZERO; VECTOR_ADD_RID]);;

let NS_PF_SB_L97_BASE = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 j Hs wpot wpr Psi vth pm (z:real^(3,1)finite_sum).
     ns69_cyclable c g us w0 /\ ns_cstate c g us w0 j Hs wpot wpr Psi vth pm /\
     z IN ns69_dom c g /\
     (ns_XX (ns69_h c) z < ns69_Xa c \/ ns69_Xb c < ns_XX (ns69_h c) z)
     ==> ns_st_ppot c g us Hs wpot Psi z = ns69_AB c z /\
         ns_st_dir c vth z = ns69_BB c z /\
         ns_st_ppr c g us Hs wpr pm z = ns69_pB c z`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `ns_yph (ns69_h c) (ns_mer z)` o MATCH_MP NS_PF_SB_POT_BASE) THEN
  STRIP_TAC THEN
  REWRITE_TAC[NS_PF_SB_PPOT_EQ; NS_PF_SB_DIR_EQ; NS_PF_SB_PPR_EQ; ns_phys; ns_restrict] THEN
  ASM_REWRITE_TAC[DROP_VEC; VECTOR_MUL_LZERO; VECTOR_ADD_RID]);;

(* ------------------------------------------------------------------------- *)
(* Smoothness of the physical fields.                                        *)
(* ------------------------------------------------------------------------- *)

let NS_PF_SB_T1_DOM_SMOOTH = prove
 (`!h qb (Fd:real^(3,1)finite_sum->real^N).
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} Fd
     ==> smooth_map_on (ns_local_domain h qb) Fd`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
  EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
  ASM_REWRITE_TAC[NS_PF_SB_DOM_T1]);;

let NS_PF_SB_L97_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 j Hs wpot wpr Psi vth pm.
     ns69_cyclable c g us w0 /\ ns_cstate c g us w0 j Hs wpot wpr Psi vth pm
     ==> smooth_map_on (ns69_dom c g) (ns_st_ppot c g us Hs wpot Psi) /\
         smooth_map_on (ns69_dom c g) (ns_st_dir c vth) /\
         smooth_map_on (ns69_dom c g) (ns_st_ppr c g us Hs wpr pm)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_CYC_FACTS)
                             (STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_CSTATE_FACTS)) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_BASE_FACTS) THEN
  REWRITE_TAC[ns69_dom; ns69_qbig; NS_PF_SB_PPOT_EQ; NS_PF_SB_DIR_EQ; NS_PF_SB_PPR_EQ] THEN
  SUBGOAL_THEN `open (ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)) (ns69_AB c) /\
    smooth_map_on (ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)) (ns69_BB c) /\
    smooth_map_on (ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)) (ns69_pB c)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_PF_SB_T1_DOM_SMOOTH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  REPEAT(MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC) THEN
  REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC NS_PF_SB_WAVE_PHYS_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `&1`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_SB_MEAN_ETH_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`ns69g_n0 g`; `ns_aexp (ns69_h c) - &1 / &2`; `&9 / &10`] THEN
    ASM_SIMP_TAC[REAL_LE_REFL];
    MATCH_MP_TAC NS_PF_SB_MEAN_ETH_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`ns69g_n0 g`; `ns_aexp (ns69_h c)`; `&9 / &10`] THEN
    ASM_SIMP_TAC[REAL_LE_REFL];
    MATCH_MP_TAC NS_PF_SB_MEAN_RESTRICT_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`ns69g_n0 g`; `&2 * ns_aexp (ns69_h c)`; `&9 / &10`] THEN
    ASM_SIMP_TAC[REAL_LE_REFL];
    MATCH_MP_TAC NS_PF_SB_WAVE_PR_PHYS_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `&1`] THEN ASM_REWRITE_TAC[]]);;

print_string "NS_PF_SB_F8_LOADED\n";;

(* ========================================================================= *)
(* Fragment f9: Lemma 9.7, the velocity u = curl A + B (graph curl bridge   *)
(* off the axis; near the axis the state is the base) and the direct field  *)
(* (azimuthal; divergence-free since its coefficient is axisymmetric).      *)
(* ========================================================================= *)

(* Where a lifted field is y-independent and equal to A near z, its graph   *)
(* partials and graph curl are the ordinary ones of A.                       *)
let NS_PF_SB_GPARTIAL_LOCAL = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^N) (A:real^(3,1)finite_sum->real^N) s z y0 i.
     open s /\ z IN s /\ (!w y. w IN s ==> U w y = A w)
     ==> ns_gpartial h i U z y0 = partial_derivative i A z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_gpartial] THEN
  SUBGOAL_THEN `(U:real^(3,1)finite_sum->real^2->real^N) z = (\y. A z)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[FRECHET_DERIVATIVE_CONST_AT; VECTOR_ADD_RID] THEN
  MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
  ASM_SIMP_TAC[]);;

let NS_PF_SB_GCURL_LOCAL = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^3) (A:real^(3,1)finite_sum->real^3) s z y0.
     open s /\ z IN s /\ (!w y. w IN s ==> U w y = A w)
     ==> ns_gcurl h U z y0 = ns_curl A z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_gcurl; ns_curl] THEN
  SUBGOAL_THEN `!i. ns_gpartial h i (U:real^(3,1)finite_sum->real^2->real^3) z y0 =
                    partial_derivative i A z`
    (fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN MATCH_MP_TAC NS_PF_SB_GPARTIAL_LOCAL THEN
  EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[]);;

let NS_PF_SB_DOM_OPEN = prove
 (`!(c:ns69ctx) (g:ns69geo). ns69_fixed c ==> open (ns69_dom c g)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  REWRITE_TAC[ns69_dom] THEN ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN]);;

let NS_PF_SB_OPEN_DOMX = prove
 (`!(c:ns69ctx) (g:ns69geo) a.
     ns69_fixed c ==> open {z:real^(3,1)finite_sum | z IN ns69_dom c g /\ ns_XX (ns69_h c) z < a}`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  REWRITE_TAC[ns69_dom] THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_DOM_XLT]);;

(* ------------------------------------------------------------------------- *)
(* The velocity.                                                             *)
(* ------------------------------------------------------------------------- *)

let NS_PF_SB_L97_VEL = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 j Hs wpot wpr Psi vth pm (z:real^(3,1)finite_sum).
     ns69_cyclable c g us w0 /\ ns_cstate c g us w0 j Hs wpot wpr Psi vth pm /\
     z IN ns69_dom c g
     ==> ns_st_pvel c g us Hs wpot Psi vth z =
         ns_curl (ns_st_ppot c g us Hs wpot Psi) z + ns_st_dir c vth z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_CYC_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  REWRITE_TAC[NS_PF_SB_PVEL_EQ; VECTOR_ARITH `a + b:real^3 = c + b <=> a = c`] THEN
  ASM_CASES_TAC `&0 < ns_rr2 (z:real^(3,1)finite_sum)` THENL
   [CONV_TAC SYM_CONV THEN REWRITE_TAC[ns_st_ppot] THEN
    MP_TAC(ISPECL [`ns69_h c`; `ns_st_pot c g us Hs wpot Psi`; `z:real^(3,1)finite_sum`]
           NS_PF_GRAPH_BRIDGE_CURL_AT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `{w:real^((3,1)finite_sum,2)finite_sum |
                     &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns69_dom c g}` THEN
      REPEAT CONJ_TAC THENL
       [REWRITE_TAC[ns69_dom] THEN MATCH_MP_TAC NS_PF_SB_OPEN_LIFT THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC NS_PF_SB_POT_LIFT_SMOOTH THEN
        MAP_EVERY EXISTS_TAC [`w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                              `j:num`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                              `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] THEN
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART]];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ns_phys]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_rr2 (z:real^(3,1)finite_sum) = &0` ASSUME_TAC THENL
   [MP_TAC(SPEC `z:real^(3,1)finite_sum` NS_PF_SB_RR2_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `O = {y:real^(3,1)finite_sum | y IN ns69_dom c g /\ ns_XX (ns69_h c) y < ns69_Xa c}` THEN
  SUBGOAL_THEN `open (O:real^(3,1)finite_sum->bool) /\ z IN O` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "O" THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_DOMX; IN_ELIM_THM; NS_PF_SB_XX_AXIS];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w. w IN O ==> ns_XX (ns69_h c) w < ns69_Xa c \/ ns69_Xb c < ns_XX (ns69_h c) w`
  ASSUME_TAC THENL [EXPAND_TAC "O" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!w. w IN O ==> w IN ns69_dom c g` ASSUME_TAC THENL
   [EXPAND_TAC "O" THEN SIMP_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `ns_curl (ns69_AB c) z` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_GCURL_LOCAL THEN EXISTS_TAC `O:real^(3,1)finite_sum->bool` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                  `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `j:num`;
                  `Hs:int->bool`;
                  `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                  `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                  `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                  `pm:real^(3,2)finite_sum->real^1`; `w:real^(3,1)finite_sum`; `y:real^2`]
           NS_PF_SB_POT_BASE) THEN
    ASM_SIMP_TAC[];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_CURL_LOCAL THEN
    EXISTS_TAC `O:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                  `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `j:num`;
                  `Hs:int->bool`;
                  `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                  `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                  `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                  `pm:real^(3,2)finite_sum->real^1`; `y:real^(3,1)finite_sum`]
           NS_PF_SB_L97_BASE) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The direct field: azimuthal and divergence-free.                          *)
(* ------------------------------------------------------------------------- *)

let NS_PF_SB_ETH_EXPAND = prove
 (`!(v:real^(3,1)finite_sum->real^1).
     (\y. drop(v y) % ns_eth (fstcart y)) =
     (\y. drop(lift(drop(v y) / sqrt(ns_rr2 y))) %
          vector[--(fstcart y$2); fstcart y$1; &0]:real^3)`,
  GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; ns_eth; ns_rr2; LIFT_DROP; VECTOR_MUL_ASSOC; real_div]);;

let NS_PF_SB_L97_AZIM = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 j Hs wpot wpr Psi vth pm (z:real^(3,1)finite_sum).
     ns69_cyclable c g us w0 /\ ns_cstate c g us w0 j Hs wpot wpr Psi vth pm /\
     z IN ns69_dom c g
     ==> ns_st_dir c vth z$3 = &0 /\
         fstcart z$1 * ns_st_dir c vth z$1 + fstcart z$2 * ns_st_dir c vth z$2 = &0 /\
         ns_div (ns_st_dir c vth) z = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_CYC_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_CSTATE_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_BASE_FACTS) THEN
  SUBGOAL_THEN `drop(sndcart(z:real^(3,1)finite_sum)) < &1` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_PF_SB_DOM]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[NS_PF_SB_DIR_EQ; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; ns_eth; VECTOR_3] THEN
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    REWRITE_TAC[NS_PF_SB_DIR_EQ; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; ns_eth; VECTOR_3] THEN
    SUBGOAL_THEN `fstcart z$1 * ns69_BB c z$1 + fstcart z$2 * ns69_BB c z$2 = &0` MP_TAC THENL
     [ASM_SIMP_TAC[]; CONV_TAC REAL_RING];
    ALL_TAC] THEN
  SUBGOAL_THEN `open (ns69_dom c g)` ASSUME_TAC THENL [ASM_SIMP_TAC[NS_PF_SB_DOM_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (ns69_dom c g) (ns69_BB c) /\
    smooth_map_on (ns69_dom c g) (\y. drop(ns_restrict (ns69_h c) vth y) % ns_eth (fstcart y)) /\
    smooth_map_on (ns69_dom c g) (ns_restrict (ns69_h c) vth)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ns69_dom] THEN MATCH_MP_TAC NS_PF_SB_T1_DOM_SMOOTH THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ns69_dom; ns69_qbig] THEN MATCH_MP_TAC NS_PF_SB_MEAN_ETH_SMOOTH THEN
      MAP_EVERY EXISTS_TAC [`ns69g_n0 g`; `ns_aexp (ns69_h c)`; `&9 / &10`] THEN
      ASM_SIMP_TAC[REAL_LE_REFL];
      REWRITE_TAC[ns69_dom; ns69_qbig] THEN MATCH_MP_TAC NS_PF_SB_MEAN_RESTRICT_SMOOTH THEN
      MAP_EVERY EXISTS_TAC [`ns69g_n0 g`; `ns_aexp (ns69_h c)`; `&9 / &10`] THEN
      ASM_SIMP_TAC[REAL_LE_REFL]];
    ALL_TAC] THEN
  REWRITE_TAC[NS_PF_SB_DIR_EQ] THEN
  MP_TAC(ISPECL [`ns69_BB c`; `\y. drop(ns_restrict (ns69_h c) vth y) % ns_eth (fstcart y)`;
                 `z:real^(3,1)finite_sum`] NS_PF_SB_DIV_ADD) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `ns69_dom c g` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[REAL_ADD_LID] THEN
  ASM_CASES_TAC `&0 < ns_rr2 (z:real^(3,1)finite_sum)` THENL
   [ALL_TAC;
    SUBGOAL_THEN `ns_rr2 (z:real^(3,1)finite_sum) = &0` ASSUME_TAC THENL
     [MP_TAC(SPEC `z:real^(3,1)finite_sum` NS_PF_SB_RR2_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC EQ_TRANS `ns_div (\y:real^(3,1)finite_sum. vec 0:real^3) z` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[NS_PF_SB_DIV_CONST0]] THEN MATCH_MP_TAC NS_DIV_LOCAL THEN
    EXISTS_TAC `{y:real^(3,1)finite_sum | y IN ns69_dom c g /\ ns_XX (ns69_h c) y < ns69_Xa c}` THEN
    ASM_SIMP_TAC[NS_PF_SB_OPEN_DOMX; IN_ELIM_THM; NS_PF_SB_XX_AXIS] THEN
    X_GEN_TAC `y:real^(3,1)finite_sum` THEN STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                  `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `j:num`;
                  `Hs:int->bool`;
                  `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                  `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                  `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                  `pm:real^(3,2)finite_sum->real^1`; `y:real^(3,1)finite_sum`;
                  `ns_yph (ns69_h c) (ns_mer y)`] NS_PF_SB_POT_BASE) THEN
    ASM_SIMP_TAC[ns_restrict; DROP_VEC; VECTOR_MUL_LZERO]] THEN
  (* Off the axis: div (v e_theta) = grad(v / r) . (-x2, x1, 0) = 0. *)
  REWRITE_TAC[NS_PF_SB_ETH_EXPAND] THEN
  ABBREV_TAC `cf = \y:real^(3,1)finite_sum. lift(drop(ns_restrict (ns69_h c) vth y) / sqrt(ns_rr2 y))` THEN
  SUBGOAL_THEN `(\y:real^(3,1)finite_sum. drop(lift(drop(ns_restrict (ns69_h c) vth y) / sqrt(ns_rr2 y))) %
                   vector[--(fstcart y$2); fstcart y$1; &0]:real^3) =
                (\y. drop(cf y) % vector[--(fstcart y$2); fstcart y$1; &0])` SUBST1_TAC THENL
   [EXPAND_TAC "cf" THEN REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `s = {y:real^(3,1)finite_sum | y IN ns69_dom c g /\ &0 < ns_rr2 y}` THEN
  SUBGOAL_THEN `open (s:real^(3,1)finite_sum->bool) /\ z IN s` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[ns69_dom; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[NS_PF_SB_OPEN_DOM_OFFAXIS] THEN ASM_MESON_TAC[ns69_dom];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on s (cf:real^(3,1)finite_sum->real^1)` ASSUME_TAC THENL
   [EXPAND_TAC "cf" THEN MATCH_MP_TAC NS_PF_SB_SM_DIV THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [REWRITE_TAC[LIFT_DROP; ETA_AX] THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
      EXISTS_TAC `ns69_dom c g` THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "s" THEN SET_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
      EXISTS_TAC `{y:real^(3,1)finite_sum | &0 < ns_rr2 y}` THEN
      REWRITE_TAC[NS_PF_GRAPH_SQRT_SMOOTH] THEN EXPAND_TAC "s" THEN SET_TAC[];
      EXPAND_TAC "s" THEN SIMP_TAC[IN_ELIM_THM; SQRT_POS_LT; REAL_LT_IMP_NZ]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`; `cf:real^(3,1)finite_sum->real^1`;
                 `\y:real^(3,1)finite_sum. vector[--(fstcart y$2); fstcart y$1; &0]:real^3`;
                 `z:real^(3,1)finite_sum`] NS_DIV_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_SB_PH_SMOOTH_LINEAR THEN
    ASM_REWRITE_TAC[NS_PF_SB_ROTF_LINEAR];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NS_PF_SB_ROTF_DIV; REAL_MUL_RZERO; REAL_ADD_LID] THEN
  MATCH_MP_TAC NS_GRAD_DOT_AZIMUTHAL THEN REWRITE_TAC[VECTOR_3] THEN
  REWRITE_TAC[REAL_ARITH `a * --b + b * a = &0`] THEN
  MATCH_MP_TAC NS_PF_SB_AXISYM_PD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXPAND_TAC "cf" THEN REWRITE_TAC[ns_restrict; NS_PF_SB_PSI_CYL]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "s" THEN
  UNDISCH_TAC `(z:real^(3,1)finite_sum) IN s` THEN EXPAND_TAC "s" THEN
  REWRITE_TAC[IN_ELIM_THM; ns69_dom; ns_local_domain; NS_PF_SB_PSI_CYL; ns_qq] THEN
  SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lemma 9.7.                                                                *)
(* ------------------------------------------------------------------------- *)

let NS_LEMMA_9_7 = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 j Hs wpot wpr Psi vth pm.
    ns69_cyclable c g us w0 /\ ns_cstate c g us w0 j Hs wpot wpr Psi vth pm
    ==> smooth_map_on (ns69_dom c g) (ns_st_ppot c g us Hs wpot Psi) /\
        smooth_map_on (ns69_dom c g) (ns_st_dir c vth) /\
        smooth_map_on (ns69_dom c g) (ns_st_ppr c g us Hs wpr pm) /\
        (!z. z IN ns69_dom c g
             ==> ns_st_pvel c g us Hs wpot Psi vth z =
                 ns_curl (ns_st_ppot c g us Hs wpot Psi) z + ns_st_dir c vth z) /\
        (!z. z IN ns69_dom c g
             ==> ns_st_dir c vth z$3 = &0 /\
                 fstcart z$1 * ns_st_dir c vth z$1 + fstcart z$2 * ns_st_dir c vth z$2 = &0 /\
                 ns_div (ns_st_dir c vth) z = &0) /\
        (!z. z IN ns69_dom c g /\
             (ns_XX (ns69_h c) z < ns69_Xa c \/ ns69_Xb c < ns_XX (ns69_h c) z)
             ==> ns_st_ppot c g us Hs wpot Psi z = ns69_AB c z /\
                 ns_st_dir c vth z = ns69_BB c z /\
                 ns_st_ppr c g us Hs wpr pm z = ns69_pB c z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                  `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `j:num`;
                  `Hs:int->bool`;
                  `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                  `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                  `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                  `pm:real^(3,2)finite_sum->real^1`] NS_PF_SB_L97_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                  `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `j:num`;
                  `Hs:int->bool`;
                  `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                  `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                  `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                  `pm:real^(3,2)finite_sum->real^1`; `z:real^(3,1)finite_sum`] NS_PF_SB_L97_VEL) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                  `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `j:num`;
                  `Hs:int->bool`;
                  `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                  `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                  `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                  `pm:real^(3,2)finite_sum->real^1`; `z:real^(3,1)finite_sum`] NS_PF_SB_L97_AZIM) THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                  `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `j:num`;
                  `Hs:int->bool`;
                  `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                  `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                  `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                  `pm:real^(3,2)finite_sum->real^1`; `z:real^(3,1)finite_sum`] NS_PF_SB_L97_BASE) THEN ASM_REWRITE_TAC[]]);;

print_string "NS_PF_SB_F9_LOADED\n";;

