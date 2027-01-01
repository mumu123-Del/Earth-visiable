(* ========================================================================= *)
(* Unit ns_pf_labels: Lemma 6.3 (number of relevant labels)                  *)
(* and Lemma 6.1 (slots) of the paper, on top of ns_sec69_base.ml.          *)
(*                                                                           *)
(* Fragment f0: basic facts on labels, boxes, the active region, charts.    *)
(* ========================================================================= *)

needs "src/ns_sec69_base.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Basic ranges of the fixed data (copy of NS69_FIXED_BASICS of the          *)
(* assembly, which cannot be loaded here).                                  *)
(* ------------------------------------------------------------------------- *)

let NS_PF_LABELS_FIXED_BASICS = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> &0 < ns69_h c /\ ns69_h c < &1 / &100 /\ &0 < ns69_Xa c /\ ns69_Xa c < ns69_Xb c`,
  GEN_TAC THEN REWRITE_TAC[ns69_fixed] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[ns_leading_profiles] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `ns69_Xan c` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Record updates of the geometry.                                           *)
(* ------------------------------------------------------------------------- *)

let NS_PF_LABELS_WITH_SLOTS = prove
 (`!(g:ns69geo) (cen:num#(int#int#int)#bool->real^2) r0.
     ns69g_n0 (ns69g_with_slots g cen r0) = ns69g_n0 g /\
     ns69g_chi (ns69g_with_slots g cen r0) = ns69g_chi g /\
     ns69g_sm (ns69g_with_slots g cen r0) = ns69g_sm g /\
     ns69g_cen (ns69g_with_slots g cen r0) = cen /\
     ns69g_r0 (ns69g_with_slots g cen r0) = r0`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REWRITE_TAC(ns69g_with_slots :: ns69geo_accessors));;

let NS_PF_LABELS_WITH_N0 = prove
 (`!(g:ns69geo) n1.
     ns69g_n0 (ns69g_with_n0 g n1) = n1 /\
     ns69g_chi (ns69g_with_n0 g n1) = ns69g_chi g /\
     ns69g_sm (ns69g_with_n0 g n1) = ns69g_sm g /\
     ns69g_cen (ns69g_with_n0 g n1) = ns69g_cen g /\
     ns69g_r0 (ns69g_with_n0 g n1) = ns69g_r0 g /\
     ns69g_x0 (ns69g_with_n0 g n1) = ns69g_x0 g /\
     ns69g_chig (ns69g_with_n0 g n1) = ns69g_chig g /\
     ns69g_psi (ns69g_with_n0 g n1) = ns69g_psi g`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REWRITE_TAC(ns69g_with_n0 :: ns69geo_accessors));;

let NS_PF_LABELS_WITH_SLOTS_SETS = prove
 (`!(c:ns69ctx) (g:ns69geo) cen r0.
     ns_labels c (ns69g_with_slots g cen r0) = ns_labels c g /\
     (!lab. ns_Kphys c (ns69g_with_slots g cen r0) lab = ns_Kphys c g lab)`,
  REWRITE_TAC[ns_labels; ns_Kphys; ns_Kstar; ns_lcut; NS_PF_LABELS_WITH_SLOTS]);;

(* ------------------------------------------------------------------------- *)
(* Mesh, band scale, boxes.                                                  *)
(* ------------------------------------------------------------------------- *)

let NS_PF_LABELS_MESH = prove
 (`!n. 1 <= n
       ==> &0 < ns_mesh n /\ &1 <= ns_bS n /\ ns_mesh n * ns_bS n pow 3 = &1 /\
           ns_mesh n <= inv(&n)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= &n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= ns_bS n` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= ns_bS n pow 3` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_mesh] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_MUL_LINV THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ns_bS; REAL_POW_POW] THEN CONV_TAC NUM_REDUCE_CONV THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN
    MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

let NS_PF_LABELS_MESH_ANTI = prove
 (`!n n'. 1 <= n /\ n <= n' ==> ns_mesh n' <= ns_mesh n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_mesh] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
  REWRITE_TAC[ns_bS] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN MATCH_MP_TAC REAL_POW_LT THEN
    REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
    MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[REAL_POS; REAL_OF_NUM_LE] THEN
    ASM_REWRITE_TAC[]]);;

let NS_PF_LABELS_MESH_SMALL = prove
 (`!e. &0 < e ==> ?N. 1 <= N /\ !n. N <= n ==> ns_mesh n <= e`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `inv(e:real)` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `M:num`) THEN EXISTS_TAC `M + 1` THEN
  CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MP_TAC(SPEC `n:num` NS_PF_LABELS_MESH) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `inv(&n)` THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_INV]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&M` THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
  ASM_ARITH_TAC);;

let NS_PF_LABELS_SBOX_CLOSED = prove
 (`!K n a. closed (ns_sbox K n a)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_sbox] THEN
  MATCH_MP_TAC CLOSED_FORALL THEN X_GEN_TAC `j:num` THEN
  ASM_CASES_TAC `1 <= j /\ j <= 3` THEN
  ASM_REWRITE_TAC[SET_RULE `{x:real^3 | T} = UNIV`; CLOSED_UNIV] THEN
  REWRITE_TAC[REAL_ARITH `abs(x - c) <= r <=> x <= c + r /\ x >= c - r`] THEN
  REWRITE_TAC[SET_RULE `{x:real^3 | P x /\ Q x} = {x | P x} INTER {x | Q x}`] THEN
  MATCH_MP_TAC CLOSED_INTER THEN
  REWRITE_TAC[CLOSED_HALFSPACE_COMPONENT_LE; CLOSED_HALFSPACE_COMPONENT_GE]);;

let NS_PF_LABELS_KSTAR_SUBSET = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     ns_slow_partition (ns69g_sm g)
     ==> ns_Kstar c g lab SUBSET ns_sbox (&2) (ns_lband lab) (ns_lbox lab)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_slow_partition] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_Kstar] THEN MATCH_MP_TAC CLOSURE_MINIMAL THEN
  REWRITE_TAC[NS_PF_LABELS_SBOX_CLOSED; SUBSET; IN_ELIM_THM; ns_lcut; REAL_ENTIRE;
              DE_MORGAN_THM] THEN
  ASM_MESON_TAC[]);;

let NS_PF_LABELS_GEO_BASE_PARTS = prove
 (`!(c:ns69ctx) (g:ns69geo).
     ns_geo_base c g
     ==> 4 <= ns69g_n0 g /\ ns_slow_partition (ns69g_sm g) /\
         (!lab. lab IN ns_labels c g ==> ns69g_n0 g <= ns_lband lab)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_geo_base] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[ns_labels; IN_ELIM_THM]);;

print_string "NS_PF_LABELS_F0A_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* The radial chart coordinate on the active region and on label boxes.      *)
(* ------------------------------------------------------------------------- *)

let NS_PF_LABELS_ACTIVE_R = prove
 (`!(c:ns69ctx) (x:real^3).
     ns69_fixed c /\ x IN ns_active c
     ==> sqrt(ns69_Xa c) <= abs(x$1) /\ abs(x$1) <= &2 * sqrt(ns69_Xb c)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP NS_PF_LABELS_FIXED_BASICS) MP_TAC) THEN
  REWRITE_TAC[ns_active; IN_ELIM_THM; ns_Xc] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &2 * ns_qs (ns69_h c) x` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns69_Xa c <= (x:real^3)$1 pow 2 /\ (x:real^3)$1 pow 2 <= &2 pow 2 * ns69_Xb c`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_Xa c <= (x:real^3)$1 pow 2 / (&2 * ns_qs (ns69_h c) x)` THEN
    UNDISCH_TAC `(x:real^3)$1 pow 2 / (&2 * ns_qs (ns69_h c) x) <= ns69_Xb c` THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ] THEN REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= ns69_Xa c * (&2 * ns_qs (ns69_h c) x - &1) /\
                  &0 <= ns69_Xb c * (&4 - &2 * ns_qs (ns69_h c) x)` MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM POW_2_SQRT_ABS] THEN MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM POW_2_SQRT_ABS] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `sqrt(&2 pow 2 * ns69_Xb c)` THEN
    ASM_SIMP_TAC[SQRT_MONO_LE] THEN
    REWRITE_TAC[SQRT_MUL; POW_2_SQRT_ABS] THEN REAL_ARITH_TAC]);;

let NS_PF_LABELS_LABEL_R = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (x:real^3).
     ns69_fixed c /\ lab IN ns_labels c g /\
     x IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab)
     ==> sqrt(ns69_Xa c) - &4 * ns_mesh (ns_lband lab) <= abs(x$1) /\
         abs(x$1) <= &2 * sqrt(ns69_Xb c) + &4 * ns_mesh (ns_lband lab)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_labels; IN_ELIM_THM; GSYM MEMBER_NOT_EMPTY; IN_INTER] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `x':real^3`] NS_PF_LABELS_ACTIVE_R) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `abs((x:real^3)$1 - (x':real^3)$1) <= &4 * ns_mesh (ns_lband lab)` MP_TAC THENL
   [UNDISCH_TAC `(x:real^3) IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab)` THEN
    UNDISCH_TAC `(x':real^3) IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab)` THEN
    REWRITE_TAC[ns_sbox; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `1`) THEN REWRITE_TAC[ARITH] THEN DISCH_TAC THEN
    DISCH_THEN(MP_TAC o SPEC `1`) THEN REWRITE_TAC[ARITH] THEN
    POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

(* Under the band threshold 8 mesh <= sqrt Xa: squared bounds Xa/4, 9 Xb.    *)
let NS_PF_LABELS_LABEL_R2 = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (x:real^3).
     ns69_fixed c /\ lab IN ns_labels c g /\
     x IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
     &8 * ns_mesh (ns_lband lab) <= sqrt(ns69_Xa c)
     ==> ns69_Xa c / &4 <= x$1 pow 2 /\ x$1 pow 2 <= &9 * ns69_Xb c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_LABELS_FIXED_BASICS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `x:real^3`]
    NS_PF_LABELS_LABEL_R) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `sqrt(ns69_Xa c) <= sqrt(ns69_Xb c) /\ &0 <= sqrt(ns69_Xa c) /\
                sqrt(ns69_Xa c) pow 2 = ns69_Xa c /\ sqrt(ns69_Xb c) pow 2 = ns69_Xb c`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(sqrt(ns69_Xa c) / &2) pow 2` THEN
    CONJ_TAC THENL
     [ASM_REWRITE_TAC[REAL_POW_DIV] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&3 * sqrt(ns69_Xb c)) pow 2` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[REAL_POW_MUL] THEN REAL_ARITH_TAC]]);;

print_string "NS_PF_LABELS_F0B_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Charts: the first coordinate of unchart, and chart o unchart = id.        *)
(* ------------------------------------------------------------------------- *)

let NS_PF_LABELS_BQ_POS = prove
 (`!n. &0 < ns_bQ n`,
  GEN_TAC THEN REWRITE_TAC[ns_bQ] THEN MATCH_MP_TAC REAL_LT_INV THEN
  MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC);;

let NS_PF_LABELS_UNCHART = prove
 (`!h n (x:real^3).
     (ns_unchart h n x)$1 = sqrt(ns_bQ n) * x$1 /\
     ns_chart h n (ns_unchart h n x) = x /\
     ns_unchart h n (ns_chart h n x) = x`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `&0 < sqrt(ns_bQ n) /\ &0 < ns_bQ n rpow ns_dexp h /\ &0 < ns_bQ n`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[SQRT_POS_LT; RPOW_POS_LT; NS_PF_LABELS_BQ_POS]; ALL_TAC] THEN
  REWRITE_TAC[ns_unchart; ns_chart; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_FIELD);;

let NS_PF_LABELS_KPHYS = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (m:real^3).
     m IN ns_Kphys c g lab
     ==> ns_chart (ns69_h c) (ns_lband lab) m IN ns_Kstar c g lab /\
         m$1 = sqrt(ns_bQ (ns_lband lab)) * (ns_chart (ns69_h c) (ns_lband lab) m)$1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_Kphys; IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:real^3` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[NS_PF_LABELS_UNCHART]);;

let NS_PF_LABELS_KPHYS_SBOX = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (m:real^3).
     ns_slow_partition (ns69g_sm g) /\ m IN ns_Kphys c g lab
     ==> ns_chart (ns69_h c) (ns_lband lab) m IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_LABELS_KSTAR_SUBSET) THEN
  ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_MESON_TAC[NS_PF_LABELS_KPHYS]);;

print_string "NS_PF_LABELS_F0_LOADED\n";;

(* ========================================================================= *)
(* Fragment f1: counting.  Integer windows, boxes containing a chart point  *)
(* or meeting a radial segment, labels per band, and the band ratio of two  *)
(* labels whose physical slow supports meet.                                *)
(* ========================================================================= *)

(* An integer window of half-width L contains at most 2 L + 3 integers.     *)
let NS_PF_LABELS_INT_WINDOW = prove
 (`!w L. &0 <= L
     ==> FINITE {k:int | abs(real_of_int k - w) <= L} /\
         &(CARD {k:int | abs(real_of_int k - w) <= L}) <= &2 * L + &3`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `integer(floor(w - L)) /\ integer(floor(w + L) + &1) /\
    floor(w - L) <= w - L /\ w - L < floor(w - L) + &1 /\
    w + L < floor(w + L) + &1 /\ floor(w + L) + &1 <= w + L + &1`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `w - L:real` FLOOR) THEN MP_TAC(SPEC `w + L:real` FLOOR) THEN
    SIMP_TAC[INTEGER_CLOSED] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE real_of_int {k:int | abs(real_of_int k - w) <= L} SUBSET
    {x | integer x /\ floor(w - L) <= x /\ x <= floor(w + L) + &1}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; INTEGER_REAL_OF_INT] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x y. x IN {k:int | abs(real_of_int k - w) <= L} /\
          y IN {k:int | abs(real_of_int k - w) <= L} /\ real_of_int x = real_of_int y
          ==> x = y`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM int_eq] THEN MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {k:int | abs(real_of_int k - w) <= L}` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`real_of_int`; `{k:int | abs(real_of_int k - w) <= L}`]
      FINITE_IMAGE_INJ_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{x | integer x /\ floor(w - L) <= x /\ x <= floor(w + L) + &1}` THEN
    ASM_REWRITE_TAC[FINITE_INTSEG];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `CARD {k:int | abs(real_of_int k - w) <= L} =
    CARD (IMAGE real_of_int {k:int | abs(real_of_int k - w) <= L})`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC CARD_IMAGE_INJ THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&(CARD {x | integer x /\ floor(w - L) <= x /\ x <= floor(w + L) + &1})` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN MATCH_MP_TAC CARD_SUBSET THEN
    ASM_REWRITE_TAC[FINITE_INTSEG];
    ASM_SIMP_TAC[REAL_CARD_INTSEG_INT] THEN COND_CASES_TAC THEN ASM_REAL_ARITH_TAC]);;

(* Rescaling a box condition by a positive mesh.                             *)
let NS_PF_LABELS_SCALE_ABS = prove
 (`!m u v L. &0 < m ==> (abs(u - m * v) <= L * m <=> abs(v - u / m) <= L)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `v - u / m = --((u - m * v) / m)` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < m` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_NEG; REAL_ABS_DIV; REAL_ARITH `&0 < m ==> abs m = m`;
               REAL_LE_LDIV_EQ]);;

let NS_PF_LABELS_GRIDPT = prove
 (`!n a1 a2 a3.
     ns_gridpt n (a1,a2,a3) $1 = ns_mesh n * real_of_int a1 /\
     ns_gridpt n (a1,a2,a3) $2 = ns_mesh n * real_of_int a2 /\
     ns_gridpt n (a1,a2,a3) $3 = ns_mesh n * real_of_int a3`,
  REWRITE_TAC[ns_gridpt; VECTOR_MUL_COMPONENT; VECTOR_3]);;

let NS_PF_LABELS_SBOX_ALT = prove
 (`!n a1 a2 a3 (x:real^3). 1 <= n
     ==> (x IN ns_sbox (&2) n (a1,a2,a3) <=>
          abs(real_of_int a1 - x$1 / ns_mesh n) <= &2 /\
          abs(real_of_int a2 - x$2 / ns_mesh n) <= &2 /\
          abs(real_of_int a3 - x$3 / ns_mesh n) <= &2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_LABELS_MESH) THEN
  REWRITE_TAC[ns_sbox; IN_ELIM_THM; FORALL_3; NS_PF_LABELS_GRIDPT] THEN
  ASM_SIMP_TAC[NS_PF_LABELS_SCALE_ABS]);;

print_string "NS_PF_LABELS_F1A_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Boxes containing a chart point; labels of one band at a chart point.      *)
(* ------------------------------------------------------------------------- *)

let NS_PF_LABELS_WIN7 = prove
 (`!w. FINITE {k:int | abs(real_of_int k - w) <= &2} /\
       CARD {k:int | abs(real_of_int k - w) <= &2} <= 7`,
  GEN_TAC THEN
  MATCH_MP_TAC(prove
   (`!s:int->bool. FINITE s /\ &(CARD s) <= &2 * &2 + &3 ==> FINITE s /\ CARD s <= 7`,
    GEN_TAC THEN REWRITE_TAC[REAL_ARITH `&2 * &2 + &3 = &7`; REAL_OF_NUM_LE])) THEN
  MATCH_MP_TAC NS_PF_LABELS_INT_WINDOW THEN REAL_ARITH_TAC);;

let NS_PF_LABELS_BOXES_AT = prove
 (`!n (x:real^3). 1 <= n
     ==> FINITE {a:int#int#int | x IN ns_sbox (&2) n a} /\
         CARD {a:int#int#int | x IN ns_sbox (&2) n a} <= 343`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `{a:int#int#int | x IN ns_sbox (&2) n a} SUBSET
    {k:int | abs(real_of_int k - (x:real^3)$1 / ns_mesh n) <= &2} CROSS
    ({k:int | abs(real_of_int k - (x:real^3)$2 / ns_mesh n) <= &2} CROSS
     {k:int | abs(real_of_int k - (x:real^3)$3 / ns_mesh n) <= &2})`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS] THEN
    ASM_SIMP_TAC[NS_PF_LABELS_SBOX_ALT];
    ALL_TAC] THEN
  MP_TAC(SPEC `(x:real^3)$1 / ns_mesh n` NS_PF_LABELS_WIN7) THEN
  MP_TAC(SPEC `(x:real^3)$2 / ns_mesh n` NS_PF_LABELS_WIN7) THEN
  MP_TAC(SPEC `(x:real^3)$3 / ns_mesh n` NS_PF_LABELS_WIN7) THEN
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `{k:int | abs(real_of_int k - (x:real^3)$1 / ns_mesh n) <= &2} CROSS
      ({k:int | abs(real_of_int k - (x:real^3)$2 / ns_mesh n) <= &2} CROSS
       {k:int | abs(real_of_int k - (x:real^3)$3 / ns_mesh n) <= &2})` THEN
    ASM_SIMP_TAC[FINITE_CROSS];
    MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC
     `CARD({k:int | abs(real_of_int k - (x:real^3)$1 / ns_mesh n) <= &2} CROSS
      ({k:int | abs(real_of_int k - (x:real^3)$2 / ns_mesh n) <= &2} CROSS
       {k:int | abs(real_of_int k - (x:real^3)$3 / ns_mesh n) <= &2}))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CARD_SUBSET THEN ASM_SIMP_TAC[FINITE_CROSS]; ALL_TAC] THEN
    ASM_SIMP_TAC[CARD_CROSS; FINITE_CROSS] THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `7 * 7 * 7` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[];
      ARITH_TAC]]);;

let NS_PF_LABELS_LABELS_AT = prove
 (`!n (x:real^3). 1 <= n
     ==> FINITE {lab:num#(int#int#int)#bool | ns_lband lab = n /\
                                              x IN ns_sbox (&2) n (ns_lbox lab)} /\
         CARD {lab:num#(int#int#int)#bool | ns_lband lab = n /\
                                            x IN ns_sbox (&2) n (ns_lbox lab)} <= 686`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `x:real^3` o MATCH_MP NS_PF_LABELS_BOXES_AT) THEN
  SUBGOAL_THEN
   `{lab:num#(int#int#int)#bool | ns_lband lab = n /\ x IN ns_sbox (&2) n (ns_lbox lab)}
    SUBSET {n} CROSS ({a:int#int#int | x IN ns_sbox (&2) n a} CROSS (:bool))`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS; IN_SING; IN_UNIV;
                ns_lband; ns_lbox] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE ({n} CROSS ({a:int#int#int | x IN ns_sbox (&2) n a} CROSS (:bool)))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS; FINITE_SING; FINITE_BOOL]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[FINITE_SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC LE_TRANS THEN
  EXISTS_TAC `CARD ({n} CROSS ({a:int#int#int | x IN ns_sbox (&2) n a} CROSS (:bool)))` THEN
  CONJ_TAC THENL [MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[CARD_CROSS; FINITE_CROSS; FINITE_SING; FINITE_BOOL; CARD_SING; CARD_BOOL] THEN
  MATCH_MP_TAC(ARITH_RULE `x <= 343 ==> 1 * x * 2 <= 686`) THEN ASM_REWRITE_TAC[]);;

print_string "NS_PF_LABELS_F1B_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Boxes of one band meeting a radial segment 0 <= R <= R1 at fixed Z, T0.  *)
(* ------------------------------------------------------------------------- *)

let NS_PF_LABELS_SEG_COORD = prove
 (`!m y R1 a. &0 < m /\ &0 <= y /\ y <= R1 /\ abs(a - y / m) <= &2
     ==> abs(a - R1 / &2 / m) <= abs R1 / &2 / m + &2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abs(y / m - R1 / &2 / m) <= abs R1 / &2 / m` MP_TAC THENL
   [REWRITE_TAC[GSYM REAL_SUB_RDISTRIB; real_div] THEN
    REWRITE_TAC[REAL_ABS_MUL] THEN
    ASM_SIMP_TAC[REAL_ABS_INV; REAL_ARITH `&0 < m ==> abs m = m`] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

let NS_PF_LABELS_BOXES_SEG = prove
 (`!n R1 Z T0. 1 <= n
     ==> FINITE {a:int#int#int | ~(ns_sbox (&2) n a INTER
                    {x:real^3 | &0 <= x$1 /\ x$1 <= R1 /\ x$2 = Z /\ x$3 = T0} = {})} /\
         &(CARD {a:int#int#int | ~(ns_sbox (&2) n a INTER
                    {x:real^3 | &0 <= x$1 /\ x$1 <= R1 /\ x$2 = Z /\ x$3 = T0} = {})})
         <= &49 * (abs R1 * ns_bS n pow 3 + &7)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_LABELS_MESH) THEN
  ABBREV_TAC `W1 = {k:int | abs(real_of_int k - R1 / &2 / ns_mesh n) <= abs R1 / &2 / ns_mesh n + &2}` THEN
  ABBREV_TAC `W2 = {k:int | abs(real_of_int k - Z / ns_mesh n) <= &2}` THEN
  ABBREV_TAC `W3 = {k:int | abs(real_of_int k - T0 / ns_mesh n) <= &2}` THEN
  SUBGOAL_THEN
   `{a:int#int#int | ~(ns_sbox (&2) n a INTER
         {x:real^3 | &0 <= x$1 /\ x$1 <= R1 /\ x$2 = Z /\ x$3 = T0} = {})}
    SUBSET (W1:int->bool) CROSS ((W2:int->bool) CROSS (W3:int->bool))`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS] THEN
    MAP_EVERY X_GEN_TAC [`a1:int`; `a2:int`; `a3:int`] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTER; IN_ELIM_THM] THEN
    ASM_SIMP_TAC[NS_PF_LABELS_SBOX_ALT] THEN
    DISCH_THEN(X_CHOOSE_THEN `y:real^3` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXPAND_TAC ["W1"; "W2"; "W3"] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_LABELS_SEG_COORD THEN EXISTS_TAC `(y:real^3)$1` THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `abs(real_of_int a2 - (y:real^3)$2 / ns_mesh n) <= &2` THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `abs(real_of_int a3 - (y:real^3)$3 / ns_mesh n) <= &2` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= abs R1 / &2 / ns_mesh n + &2` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= x + &2`) THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`R1 / &2 / ns_mesh n`; `abs R1 / &2 / ns_mesh n + &2`] NS_PF_LABELS_INT_WINDOW) THEN
  MP_TAC(SPEC `Z / ns_mesh n` NS_PF_LABELS_WIN7) THEN
  MP_TAC(SPEC `T0 / ns_mesh n` NS_PF_LABELS_WIN7) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `(W1:int->bool) CROSS ((W2:int->bool) CROSS (W3:int->bool))` THEN
    ASM_SIMP_TAC[FINITE_CROSS];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&(CARD((W1:int->bool) CROSS ((W2:int->bool) CROSS (W3:int->bool))))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN MATCH_MP_TAC CARD_SUBSET THEN ASM_SIMP_TAC[FINITE_CROSS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARD_CROSS; FINITE_CROSS; GSYM REAL_OF_NUM_MUL] THEN
  SUBGOAL_THEN `abs R1 / &2 / ns_mesh n = abs R1 * ns_bS n pow 3 / &2` SUBST_ALL_TAC THENL
   [UNDISCH_TAC `ns_mesh n * ns_bS n pow 3 = &1` THEN UNDISCH_TAC `&0 < ns_mesh n` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `&(CARD(W2:int->bool)) * &(CARD(W3:int->bool)) <= &49` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
    MATCH_MP_TAC LE_TRANS THEN EXISTS_TAC `7 * 7` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LE_MULT2 THEN ASM_REWRITE_TAC[]; ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(abs R1 * ns_bS n pow 3 + &7) * &49` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_POS] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS];
    REAL_ARITH_TAC]);;

print_string "NS_PF_LABELS_F1C_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Band ratio.  If the physical slow supports of two labels meet and both   *)
(* bands are past the threshold 8 mesh <= sqrt Xa (boxes away from R = 0),  *)
(* then 2^n' <= (36 Xb / Xa) 2^n.                                           *)
(* ------------------------------------------------------------------------- *)

let NS_PF_LABELS_KPHYS_SQ = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (m:real^3).
     m IN ns_Kphys c g lab
     ==> m$1 pow 2 = ns_bQ (ns_lband lab) * (ns_chart (ns69_h c) (ns_lband lab) m)$1 pow 2`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o CONJUNCT2 o MATCH_MP NS_PF_LABELS_KPHYS) THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_POW_MUL] THEN
  SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE; NS_PF_LABELS_BQ_POS]);;

let NS_PF_LABELS_BAND_RATIO = prove
 (`!(c:ns69ctx) (g:ns69geo) lab lab' (m:real^3).
     ns69_fixed c /\ ns_slow_partition (ns69g_sm g) /\
     lab IN ns_labels c g /\ lab' IN ns_labels c g /\
     &8 * ns_mesh (ns_lband lab) <= sqrt(ns69_Xa c) /\
     &8 * ns_mesh (ns_lband lab') <= sqrt(ns69_Xa c) /\
     m IN ns_Kphys c g lab /\ m IN ns_Kphys c g lab'
     ==> &2 pow (ns_lband lab') <= (&36 * ns69_Xb c / ns69_Xa c) * &2 pow (ns_lband lab)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_LABELS_FIXED_BASICS) THEN
  SUBGOAL_THEN
   `ns_chart (ns69_h c) (ns_lband lab) m IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
    ns_chart (ns69_h c) (ns_lband lab') m IN ns_sbox (&2) (ns_lband lab') (ns_lbox lab')`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `m:real^3`]
      NS_PF_LABELS_KPHYS_SBOX) THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab':num#(int#int#int)#bool`; `m:real^3`]
      NS_PF_LABELS_KPHYS_SBOX) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_bQ (ns_lband lab) * (ns_chart (ns69_h c) (ns_lband lab) m)$1 pow 2 =
    ns_bQ (ns_lband lab') * (ns_chart (ns69_h c) (ns_lband lab') m)$1 pow 2`
  MP_TAC THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab':num#(int#int#int)#bool`; `m:real^3`]
      NS_PF_LABELS_KPHYS_SQ) THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `m:real^3`]
      NS_PF_LABELS_KPHYS_SQ) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REFL_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                `ns_chart (ns69_h c) (ns_lband lab) m`] NS_PF_LABELS_LABEL_R2) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab':num#(int#int#int)#bool`;
                `ns_chart (ns69_h c) (ns_lband lab') m`] NS_PF_LABELS_LABEL_R2) THEN
  ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`(ns_chart (ns69_h c) (ns_lband lab) m)$1 pow 2`, `s:real`) THEN
  SPEC_TAC(`(ns_chart (ns69_h c) (ns_lband lab') m)$1 pow 2`, `s':real`) THEN
  REWRITE_TAC[ns_bQ] THEN
  MP_TAC(SPECL [`&2`; `ns_lband lab`] REAL_POW_LT) THEN
  MP_TAC(SPECL [`&2`; `ns_lband lab'`] REAL_POW_LT) THEN
  REWRITE_TAC[REAL_ARITH `&0 < &2`] THEN
  SPEC_TAC(`&2 pow ns_lband lab`, `P:real`) THEN
  SPEC_TAC(`&2 pow ns_lband lab'`, `P':real`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `P' * s = P * s'` ASSUME_TAC THENL
   [UNDISCH_TAC `inv P * s = inv P' * s'` THEN
    UNDISCH_TAC `&0 < P` THEN UNDISCH_TAC `&0 < P'` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `P' * (ns69_Xa c / &4) <= P * (&9 * ns69_Xb c)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `P' * s` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&36 * ns69_Xb c / ns69_Xa c) * P = (&36 * ns69_Xb c * P) / ns69_Xa c`
  SUBST1_TAC THENL [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC);;

(* 2^a <= L 2^b and L < 2^K give a < b + K.                                 *)
let NS_PF_LABELS_POW2_GAP = prove
 (`!a b K L. &2 pow a <= L * &2 pow b /\ L < &2 pow K ==> a < b + K`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&2 pow (b + K) <= &2 pow a` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_ADD] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&2 pow b * &2 pow K <= &2 pow b * L` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[REAL_LE_LMUL_EQ; REAL_POW_LT; REAL_ARITH `&0 < &2`] THEN
  ASM_REAL_ARITH_TAC);;

print_string "NS_PF_LABELS_F1_LOADED\n";;

(* ========================================================================= *)
(* Fragment f2: Lemma 6.3 (number of relevant labels).                       *)
(* (i) the number of labels whose physical slow support contains a point is *)
(* bounded uniformly in the point; (ii) the labels of one band whose doubled*)
(* box meets a radial segment number O(S^3).                                 *)
(* ========================================================================= *)

(* Two labels past the mesh threshold N1 whose physical supports meet have  *)
(* bands closer than K, where 36 Xb / Xa < 2^K.                             *)
let NS_PF_LABELS_BAND_CLOSE = prove
 (`!(c:ns69ctx) (g:ns69geo) K N1 lab lab' (m:real^3).
     ns69_fixed c /\ ns_slow_partition (ns69g_sm g) /\
     (!n. N1 <= n ==> ns_mesh n <= sqrt(ns69_Xa c) / &8) /\
     &36 * ns69_Xb c / ns69_Xa c < &2 pow K /\
     lab IN ns_labels c g /\ lab' IN ns_labels c g /\
     N1 <= ns_lband lab /\ N1 <= ns_lband lab' /\
     m IN ns_Kphys c g lab /\ m IN ns_Kphys c g lab'
     ==> ns_lband lab < ns_lband lab' + K /\ ns_lband lab' < ns_lband lab + K`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_LABELS_POW2_GAP THEN
  EXISTS_TAC `&36 * ns69_Xb c / ns69_Xa c` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_LABELS_BAND_RATIO THEN
  MAP_EVERY EXISTS_TAC [`g:ns69geo`; `m:real^3`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `x <= s / &8 ==> &8 * x <= s`) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let NS_PF_LABELS_POINT_COUNT = prove
 (`!(c:ns69ctx) (g:ns69geo).
     ns69_fixed c /\ ns_geo_base c g
     ==> ?C. !m:real^3. FINITE {lab | lab IN ns_labels c g /\ m IN ns_Kphys c g lab} /\
                        &(CARD {lab | lab IN ns_labels c g /\ m IN ns_Kphys c g lab}) <= C`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_LABELS_FIXED_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_LABELS_GEO_BASE_PARTS) THEN
  MP_TAC(SPEC `sqrt(ns69_Xa c) / &8` NS_PF_LABELS_MESH_SMALL) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[SQRT_POS_LT] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N1:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`&2`; `&36 * ns69_Xb c / ns69_Xa c`] REAL_ARCH_POW) THEN
  REWRITE_TAC[REAL_ARITH `&1 < &2`] THEN DISCH_THEN(X_CHOOSE_TAC `K:num`) THEN
  EXISTS_TAC `&(((N1 + 1) + (2 * K + 1)) * 686)` THEN
  X_GEN_TAC `m:real^3` THEN
  ABBREV_TAC `L = {lab | lab IN ns_labels c g /\ m IN ns_Kphys c g lab}` THEN
  SUBGOAL_THEN
   `!lab. lab IN (L:num#(int#int#int)#bool->bool) <=>
          lab IN ns_labels c g /\ m IN ns_Kphys c g lab`
  ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  (* The bands met at m lie in 0..N1 or in a window of radius K. *)
  SUBGOAL_THEN
   `?n1. IMAGE ns_lband (L:num#(int#int#int)#bool->bool) SUBSET
         (0..N1) UNION ((n1 - K)..(n1 + K))`
  (X_CHOOSE_TAC `n1:num`) THENL
   [ASM_CASES_TAC
     `?lab0. lab0 IN (L:num#(int#int#int)#bool->bool) /\ N1 <= ns_lband lab0` THENL
     [FIRST_X_ASSUM(X_CHOOSE_THEN `lab0:num#(int#int#int)#bool` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `ns_lband lab0` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNION; IN_NUMSEG] THEN
      X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
      ASM_CASES_TAC `ns_lband lab < N1` THENL [ASM_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `K:num`; `N1:num`;
                    `lab:num#(int#int#int)#bool`; `lab0:num#(int#int#int)#bool`; `m:real^3`]
        NS_PF_LABELS_BAND_CLOSE) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[NOT_LT]; ARITH_TAC];
      EXISTS_TAC `0` THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNION; IN_NUMSEG] THEN
      X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
      DISJ1_TAC THEN
      SUBGOAL_THEN `~(N1 <= ns_lband lab)` MP_TAC THENL
       [ASM_MESON_TAC[]; ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `FINITE (IMAGE ns_lband (L:num#(int#int#int)#bool->bool)) /\
    CARD (IMAGE ns_lband (L:num#(int#int#int)#bool->bool)) <= (N1 + 1) + (2 * K + 1)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `(0..N1) UNION ((n1 - K)..(n1 + K))` THEN
      ASM_REWRITE_TAC[FINITE_UNION; FINITE_NUMSEG];
      MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC `CARD((0..N1) UNION ((n1 - K)..(n1 + K)))` THEN CONJ_TAC THENL
       [MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[FINITE_UNION; FINITE_NUMSEG];
        MATCH_MP_TAC LE_TRANS THEN
        EXISTS_TAC `CARD(0..N1) + CARD((n1 - K)..(n1 + K))` THEN
        SIMP_TAC[CARD_UNION_LE; FINITE_NUMSEG] THEN REWRITE_TAC[CARD_NUMSEG] THEN
        ARITH_TAC]];
    ALL_TAC] THEN
  (* Each band contributes at most 686 labels. *)
  MP_TAC(ISPECL
   [`IMAGE ns_lband (L:num#(int#int#int)#bool->bool)`;
    `\n. {lab:num#(int#int#int)#bool | ns_lband lab = n /\
                                       ns_chart (ns69_h c) n (m:real^3) IN
                                       ns_sbox (&2) n (ns_lbox lab)}`;
    `(N1 + 1) + (2 * K + 1)`; `686`] FINITE_CARD_LE_UNIONS) THEN
  BETA_TAC THEN ASM_REWRITE_TAC[] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FORALL_IN_IMAGE] THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
    DISCH_TAC THEN MATCH_MP_TAC NS_PF_LABELS_LABELS_AT THEN
    SUBGOAL_THEN `ns69g_n0 g <= ns_lband lab` MP_TAC THENL
     [ASM_MESON_TAC[]; ASM_ARITH_TAC];
    STRIP_TAC] THEN
  SUBGOAL_THEN
   `(L:num#(int#int#int)#bool->bool) SUBSET
    UNIONS {{lab:num#(int#int#int)#bool | ns_lband lab = n /\
                                          ns_chart (ns69_h c) n (m:real^3) IN
                                          ns_sbox (&2) n (ns_lbox lab)} |
            n IN IMAGE ns_lband (L:num#(int#int#int)#bool->bool)}`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    REWRITE_TAC[IN_UNIONS; IN_ELIM_THM] THEN
    EXISTS_TAC
     `{lab':num#(int#int#int)#bool | ns_lband lab' = ns_lband lab /\
                                     ns_chart (ns69_h c) (ns_lband lab) (m:real^3) IN
                                     ns_sbox (&2) (ns_lband lab) (ns_lbox lab')}` THEN
    CONJ_TAC THENL
     [EXISTS_TAC `ns_lband lab` THEN ASM_SIMP_TAC[FUN_IN_IMAGE];
      REWRITE_TAC[IN_ELIM_THM] THEN
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `m:real^3`]
        NS_PF_LABELS_KPHYS_SBOX) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; SIMP_TAC[]]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC
     `UNIONS {{lab:num#(int#int#int)#bool | ns_lband lab = n /\
                                           ns_chart (ns69_h c) n (m:real^3) IN
                                           ns_sbox (&2) n (ns_lbox lab)} |
              n IN IMAGE ns_lband (L:num#(int#int#int)#bool->bool)}` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[REAL_OF_NUM_LE] THEN MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC
     `CARD(UNIONS {{lab:num#(int#int#int)#bool | ns_lband lab = n /\
                                                ns_chart (ns69_h c) n (m:real^3) IN
                                                ns_sbox (&2) n (ns_lbox lab)} |
                   n IN IMAGE ns_lband (L:num#(int#int#int)#bool->bool)})` THEN
    CONJ_TAC THENL [MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]]]);;

print_string "NS_PF_LABELS_F2A_LOADED\n";;

let NS_PF_LABELS_SEG_COUNT = prove
 (`!(c:ns69ctx) (g:ns69geo).
     ns69_fixed c /\ ns_geo_base c g
     ==> !R1. ?C. !n Z T0.
           FINITE {lab | lab IN ns_labels c g /\ ns_lband lab = n /\
                         ~(ns_sbox (&2) n (ns_lbox lab) INTER
                           {x:real^3 | &0 <= x$1 /\ x$1 <= R1 /\ x$2 = Z /\ x$3 = T0} = {})} /\
           &(CARD {lab | lab IN ns_labels c g /\ ns_lband lab = n /\
                         ~(ns_sbox (&2) n (ns_lbox lab) INTER
                           {x:real^3 | &0 <= x$1 /\ x$1 <= R1 /\ x$2 = Z /\ x$3 = T0} = {})})
           <= C * ns_bS n pow 3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_LABELS_GEO_BASE_PARTS) THEN
  X_GEN_TAC `R1:real` THEN EXISTS_TAC `&98 * (abs R1 + &7)` THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `Z:real`; `T0:real`] THEN
  ABBREV_TAC `seg = {x:real^3 | &0 <= x$1 /\ x$1 <= R1 /\ x$2 = Z /\ x$3 = T0}` THEN
  ASM_CASES_TAC `1 <= n` THENL
   [ALL_TAC;
    SUBGOAL_THEN `!lab. lab IN ns_labels c g ==> ~(ns_lband lab = n)` ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      SUBGOAL_THEN `ns69g_n0 g <= ns_lband lab` MP_TAC THENL
       [ASM_MESON_TAC[]; ASM_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `{lab | lab IN ns_labels c g /\ ns_lband lab = n /\
             ~(ns_sbox (&2) n (ns_lbox lab) INTER seg = {})} = {}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[FINITE_EMPTY; CARD_CLAUSES] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[ns_bS] THEN
      MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_POS]]] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_LABELS_MESH) THEN
  MP_TAC(SPECL [`n:num`; `R1:real`; `Z:real`; `T0:real`] NS_PF_LABELS_BOXES_SEG) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `A = {a:int#int#int | ~(ns_sbox (&2) n a INTER seg = {})}` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `{lab | lab IN ns_labels c g /\ ns_lband lab = n /\
           ~(ns_sbox (&2) n (ns_lbox lab) INTER seg = {})} SUBSET
    {n:num} CROSS ((A:int#int#int->bool) CROSS (:bool))`
  ASSUME_TAC THENL
   [EXPAND_TAC "A" THEN
    REWRITE_TAC[SUBSET; FORALL_PAIR_THM; IN_ELIM_THM; IN_CROSS; IN_SING; IN_UNIV;
                ns_lband; ns_lbox] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE ({n:num} CROSS ((A:int#int#int->bool) CROSS (:bool)))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS; FINITE_SING; FINITE_BOOL]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `{n:num} CROSS ((A:int#int#int->bool) CROSS (:bool))` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&(CARD ({n:num} CROSS ((A:int#int#int->bool) CROSS (:bool))))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN MATCH_MP_TAC CARD_SUBSET THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[CARD_CROSS; FINITE_CROSS; FINITE_SING; FINITE_BOOL; CARD_SING; CARD_BOOL;
               GSYM REAL_OF_NUM_MUL] THEN
  SUBGOAL_THEN `&1 <= ns_bS n pow 3` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= abs R1 * (ns_bS n pow 3 - &1)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

print_string "NS_PF_LABELS_F2B_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Lemma 6.3 of the paper.                                                   *)
(* ------------------------------------------------------------------------- *)

let NS_LEMMA_6_3 = prove
 (`!(c:ns69ctx) (g:ns69geo).
    ns69_fixed c /\ ns_geo_base c g
    ==> (?C. !m:real^3. FINITE {lab | lab IN ns_labels c g /\ m IN ns_Kphys c g lab} /\
                        &(CARD {lab | lab IN ns_labels c g /\ m IN ns_Kphys c g lab}) <= C) /\
        (!R1. ?C. !n Z T0.
           FINITE {lab | lab IN ns_labels c g /\ ns_lband lab = n /\
                         ~(ns_sbox (&2) n (ns_lbox lab) INTER
                           {x:real^3 | &0 <= x$1 /\ x$1 <= R1 /\ x$2 = Z /\ x$3 = T0} = {})} /\
           &(CARD {lab | lab IN ns_labels c g /\ ns_lband lab = n /\
                         ~(ns_sbox (&2) n (ns_lbox lab) INTER
                           {x:real^3 | &0 <= x$1 /\ x$1 <= R1 /\ x$2 = Z /\ x$3 = T0} = {})})
           <= C * ns_bS n pow 3)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_LABELS_POINT_COUNT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_LABELS_SEG_COUNT THEN ASM_REWRITE_TAC[]]);;

print_string "NS_PF_LABELS_F2_LOADED\n";;

(* ========================================================================= *)
(* Fragment f3: the covering level i(n) = ns_ilev h n (characterization for *)
(* n >= 4 and the bound |i(n) - i(n')| <= |n - n'|), and the powers of the  *)
(* covering matrix Jg = [[3,1],[1,5]] (linearity, composition, lattice,     *)
(* sup-norm growth 6^i, positivity on the first axis).                      *)
(* ========================================================================= *)

let NS_PF_LABELS_BQ_RPOW = prove
 (`!h n. ns_bQ n rpow (--(&1 + h)) = (&2 rpow (&1 + h)) pow n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_bQ; RPOW_INV; RPOW_NEG; REAL_INV_INV] THEN
  REWRITE_TAC[GSYM RPOW_POW] THEN
  SIMP_TAC[RPOW_RPOW; REAL_POS] THEN REWRITE_TAC[REAL_MUL_SYM]);;

let NS_PF_LABELS_GAMMA_BOUNDS = prove
 (`!h. &0 <= h /\ h <= &1 ==> &2 <= &2 rpow (&1 + h) /\ &2 rpow (&1 + h) <= &4`,
  GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 rpow &1` THEN CONJ_TAC THENL
     [REWRITE_TAC[RPOW_POW; REAL_POW_1; REAL_LE_REFL];
      MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 rpow &2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[RPOW_POW] THEN REAL_ARITH_TAC]]);;

let NS_PF_LABELS_TG = prove
 (`&4 <= ns_Tg /\ &1 < ns_Tg`,
  REWRITE_TAC[ns_Tg] THEN MP_TAC(SPEC `&2` SQRT_POS_LE) THEN REAL_ARITH_TAC);;

let NS_PF_LABELS_SQ_LE_2POW = prove
 (`!n. 4 <= n ==> n EXP 2 <= 2 EXP n`,
  INDUCT_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  ASM_CASES_TAC `n = 3` THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `4 <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `n EXP 2 <= 2 EXP n` MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `4 * n <= n * n` MP_TAC THENL
   [REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[EXP_2; EXP; ADD1] THEN ASM_ARITH_TAC);;

let NS_PF_LABELS_XN_GE1 = prove
 (`!h n. &0 <= h /\ h <= &1 /\ 4 <= n ==> &1 <= ns_bQ n rpow (--(&1 + h)) / ns_bS n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[NS_PF_LABELS_BQ_RPOW; ns_bS] THEN
  SUBGOAL_THEN `&0 < &n pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 pow n` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE] THEN
    MATCH_MP_TAC NS_PF_LABELS_SQ_LE_2POW THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_POW_LE2 THEN
    MP_TAC(SPEC `h:real` NS_PF_LABELS_GAMMA_BOUNDS) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC]);;

let NS_PF_LABELS_FLOORLOG = prove
 (`!x b. &1 <= x /\ &1 < b ==> ?i. b pow i <= x /\ x < b pow (SUC i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`b:real`; `x:real`] REAL_ARCH_POW) THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `i:num` SUBST_ALL_TAC)
    (SPEC `k:num` num_CASES) THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[real_pow]) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[GSYM REAL_NOT_LT] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC);;

let NS_PF_LABELS_ILEV = prove
 (`!h n. &0 <= h /\ h <= &1 /\ 4 <= n
     ==> ns_Tg pow (ns_ilev h n) <= ns_bQ n rpow (--(&1 + h)) / ns_bS n /\
         ns_bQ n rpow (--(&1 + h)) / ns_bS n < ns_Tg pow (SUC (ns_ilev h n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_ilev] THEN
  CONV_TAC SELECT_CONV THEN MATCH_MP_TAC NS_PF_LABELS_FLOORLOG THEN
  ASM_SIMP_TAC[NS_PF_LABELS_XN_GE1; NS_PF_LABELS_TG]);;

print_string "NS_PF_LABELS_F3A_LOADED\n";;

(* Two floor-logarithms of quantities within a factor b^d differ by <= d.    *)
let NS_PF_LABELS_FLOORLOG_LIP = prove
 (`!b x x' i i' d.
     &1 <= b /\ &0 <= x /\ &0 <= x' /\
     b pow i <= x /\ x < b pow (SUC i) /\ b pow i' <= x' /\ x' < b pow (SUC i') /\
     x' <= b pow d * x /\ x <= b pow d * x'
     ==> i' <= i + d /\ i <= i' + d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < b pow d` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!m n. b pow m < b pow n ==> m < n` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[GSYM NOT_LE] THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[REAL_NOT_LT] THEN
    DISCH_TAC THEN MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `i' < d + SUC i` MP_TAC THENL [ALL_TAC; ARITH_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[REAL_POW_ADD] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `b pow d * x` THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `i < d + SUC i'` MP_TAC THENL [ALL_TAC; ARITH_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[REAL_POW_ADD] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `b pow d * x'` THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[]]);;

let NS_PF_LABELS_DIV_LE = prove
 (`!A B C D. &0 < B /\ &0 < D /\ A * D <= C * B ==> A / B <= C / D`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  SUBGOAL_THEN `C / D * B = (C * B) / D` SUBST1_TAC THENL
   [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ]);;

let NS_PF_LABELS_XN_SCALE = prove
 (`!h n d. &0 <= h /\ h <= &1 /\ 1 <= n
     ==> ns_bQ (n + d) rpow (--(&1 + h)) / ns_bS (n + d) <=
         ns_Tg pow d * (ns_bQ n rpow (--(&1 + h)) / ns_bS n) /\
         ns_bQ n rpow (--(&1 + h)) / ns_bS n <=
         ns_Tg pow d * (ns_bQ (n + d) rpow (--(&1 + h)) / ns_bS (n + d))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[NS_PF_LABELS_BQ_RPOW; ns_bS; REAL_POW_ADD] THEN
  MP_TAC(SPEC `h:real` NS_PF_LABELS_GAMMA_BOUNDS) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC NS_PF_LABELS_TG THEN
  SPEC_TAC(`&2 rpow (&1 + h)`, `ga:real`) THEN SPEC_TAC(`ns_Tg`, `T0:real`) THEN
  REPEAT GEN_TAC THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&1 <= &n /\ &n <= &(n + d) /\ &(n + d) <= &2 pow d * &n` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE; REAL_OF_NUM_POW; REAL_OF_NUM_MUL] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `d:num` LT_POW2_REFL) THEN DISCH_TAC THEN
    SUBGOAL_THEN `(d + 1) * n <= 2 EXP d * n` MP_TAC THENL
     [REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `1 * d <= n * d` MP_TAC THENL
     [REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &n pow 2 /\ &0 < &(n + d) pow 2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ga pow n /\ ga pow d <= T0 pow d /\ &1 <= ga pow d /\
                &4 pow d <= T0 pow d /\ &n pow 2 <= &(n + d) pow 2 /\
                &(n + d) pow 2 <= &4 pow d * &n pow 2`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `&4 pow d * &n pow 2 = (&2 pow d * &n) pow 2` SUBST1_TAC THENL
       [REWRITE_TAC[REAL_POW_MUL; REAL_POW_POW] THEN
        SUBGOAL_THEN `&4 = &2 pow 2` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[REAL_POW_POW; MULT_SYM];
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `T0 pow d * ga pow n / &n pow 2 = (T0 pow d * ga pow n) / &n pow 2`
    SUBST1_TAC THENL [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_LABELS_DIV_LE THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ga pow n * (ga pow d * &n pow 2) <= ga pow n * (T0 pow d * &(n + d) pow 2)`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    SUBGOAL_THEN `T0 pow d * (ga pow n * ga pow d) / &(n + d) pow 2 =
                  (T0 pow d * (ga pow n * ga pow d)) / &(n + d) pow 2`
    SUBST1_TAC THENL [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_LABELS_DIV_LE THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&4 pow d * &1 <= T0 pow d * ga pow d` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN TRY(MATCH_MP_TAC REAL_POW_LE) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&(n + d) pow 2 <= (T0 pow d * ga pow d) * &n pow 2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&4 pow d * &n pow 2` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `ga pow n * &(n + d) pow 2 <= ga pow n * ((T0 pow d * ga pow d) * &n pow 2)`
    MP_TAC THENL [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC]]);;

let NS_PF_LABELS_ILEV_LIP = prove
 (`!h n n'. &0 <= h /\ h <= &1 /\ 4 <= n /\ n <= n'
     ==> ns_ilev h n' <= ns_ilev h n + (n' - n) /\ ns_ilev h n <= ns_ilev h n' + (n' - n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `d:num` SUBST_ALL_TAC o REWRITE_RULE[LE_EXISTS]) THEN
  REWRITE_TAC[ADD_SUB2] THEN
  MATCH_MP_TAC NS_PF_LABELS_FLOORLOG_LIP THEN
  MAP_EVERY EXISTS_TAC [`ns_Tg`; `ns_bQ n rpow (--(&1 + h)) / ns_bS n`;
                        `ns_bQ (n + d) rpow (--(&1 + h)) / ns_bS (n + d)`] THEN
  ASM_SIMP_TAC[NS_PF_LABELS_ILEV; ARITH_RULE `4 <= n ==> 4 <= n + d`;
               NS_PF_LABELS_XN_SCALE; ARITH_RULE `4 <= n ==> 1 <= n`;
               REAL_LT_IMP_LE; NS_PF_LABELS_TG] THEN
  CONJ_TAC THEN MATCH_MP_TAC(REAL_ARITH `&1 <= x ==> &0 <= x`) THEN
  MATCH_MP_TAC NS_PF_LABELS_XN_GE1 THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

print_string "NS_PF_LABELS_F3B_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Powers of the covering matrix.                                            *)
(* ------------------------------------------------------------------------- *)

let NS_PF_LABELS_JG_COMPONENTS = prove
 (`!y:real^2. (ns_Jg y)$1 = &3 * y$1 + y$2 /\ (ns_Jg y)$2 = y$1 + &5 * y$2`,
  REWRITE_TAC[ns_Jg; VECTOR_2]);;

let NS_PF_LABELS_JPOW_ADD = prove
 (`!i (x:real^2) y. ns_Jpow i (x + y) = ns_Jpow i x + ns_Jpow i y`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ns_Jpow] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; NS_PF_LABELS_JG_COMPONENTS;
              VECTOR_ADD_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_PF_LABELS_JPOW_SUB = prove
 (`!i (x:real^2) y. ns_Jpow i (x - y) = ns_Jpow i x - ns_Jpow i y`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ns_Jpow] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; NS_PF_LABELS_JG_COMPONENTS;
              VECTOR_SUB_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_PF_LABELS_JPOW_COMPOSE = prove
 (`!d i (y:real^2). ns_Jpow (d + i) y = ns_Jpow d (ns_Jpow i y)`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ns_Jpow; ADD_CLAUSES]);;

let NS_PF_LABELS_JPOW_ZVEC = prove
 (`!i (k:real^2). ns_zvec k ==> ns_zvec (ns_Jpow i k)`,
  INDUCT_TAC THEN ASM_SIMP_TAC[ns_Jpow] THEN
  REWRITE_TAC[ns_zvec; NS_PF_LABELS_JG_COMPONENTS] THEN
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:real^2`) THEN ASM_REWRITE_TAC[ns_zvec] THEN
  SIMP_TAC[INTEGER_CLOSED]);;

let NS_PF_LABELS_JPOW_BOUND = prove
 (`!i (y:real^2) M. abs(y$1) <= M /\ abs(y$2) <= M
     ==> abs((ns_Jpow i y)$1) <= &6 pow i * M /\ abs((ns_Jpow i y)$2) <= &6 pow i * M`,
  INDUCT_TAC THENL
   [SIMP_TAC[ns_Jpow; real_pow; REAL_MUL_LID]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`y:real^2`; `M:real`]) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_Jpow; real_pow; NS_PF_LABELS_JG_COMPONENTS] THEN REAL_ARITH_TAC);;

let NS_PF_LABELS_JPOW_E1 = prove
 (`!d th. &0 <= th
     ==> th <= (ns_Jpow d (vector[th; &0]:real^2))$1 /\
         &0 <= (ns_Jpow d (vector[th; &0]:real^2))$2 /\
         (1 <= d ==> th <= (ns_Jpow d (vector[th; &0]:real^2))$2)`,
  INDUCT_TAC THENL
   [SIMP_TAC[ns_Jpow; VECTOR_2; REAL_LE_REFL; ARITH]; ALL_TAC] THEN
  GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `th:real`) THEN
  ASM_REWRITE_TAC[ns_Jpow; NS_PF_LABELS_JG_COMPONENTS] THEN
  REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC);;

print_string "NS_PF_LABELS_F3_LOADED\n";;

(* ========================================================================= *)
(* Fragment f4: an explicit finite colouring of the labels (as in the Lean  *)
(* SlotColoring.colorData): band mod K, the three box coordinates mod 5,    *)
(* and the sign; it separates any two distinct labels whose bands differ by *)
(* less than K and whose boxes, in the same band, are within 4.             *)
(* ========================================================================= *)

let ns_pflab_col = new_definition
 `ns_pflab_col K (lab:num#(int#int#int)#bool) =
    num_of_int(&(ns_lband lab) rem &K) +
    K * (num_of_int(FST(ns_lbox lab) rem &5) +
         5 * (num_of_int(FST(SND(ns_lbox lab)) rem &5) +
              5 * (num_of_int(SND(SND(ns_lbox lab)) rem &5) +
                   5 * (if SND(SND lab) then 1 else 0))))`;;

let NS_PF_LABELS_REM_DIGIT = prove
 (`!(z:int) K. 0 < K ==> num_of_int(z rem &K) < K /\ &(num_of_int(z rem &K)) = z rem &K`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= z rem &K /\ z rem &K < &K` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC INT_REM_POS THEN REWRITE_TAC[INT_OF_NUM_EQ] THEN ASM_ARITH_TAC;
      MATCH_MP_TAC INT_LT_REM THEN REWRITE_TAC[INT_OF_NUM_LT] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INT_OF_NUM_OF_INT] THEN
  ONCE_REWRITE_TAC[GSYM INT_OF_NUM_LT] THEN ASM_SIMP_TAC[INT_OF_NUM_OF_INT]);;

let NS_PF_LABELS_REM_INJ = prove
 (`!(z:int) z' K. 0 < K /\ num_of_int(z rem &K) = num_of_int(z' rem &K) /\ abs(z - z') < &K
     ==> z = z'`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INT_CONG_IMP_EQ THEN EXISTS_TAC `&K:int` THEN
  ASM_REWRITE_TAC[GSYM INT_REM_EQ] THEN
  MP_TAC(SPECL [`z:int`; `K:num`] NS_PF_LABELS_REM_DIGIT) THEN
  MP_TAC(SPECL [`z':int`; `K:num`] NS_PF_LABELS_REM_DIGIT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_MESON_TAC[]);;

let NS_PF_LABELS_DIGIT_EQ = prove
 (`!K x y x' y'. (x:num) < K /\ x' < K /\ x + K * y = x' + K * y' ==> x = x' /\ y = y'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`(y:num) * K + x`; `K:num`; `y:num`; `x:num`] DIVMOD_UNIQ) THEN
  MP_TAC(SPECL [`(y':num) * K + x'`; `K:num`; `y':num`; `x':num`] DIVMOD_UNIQ) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(y:num) * K + x = y' * K + x'` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MESON_TAC[]);;

let NS_PF_LABELS_REM_DIGIT_LT = prove
 (`!(z:int) K. 0 < K ==> num_of_int(z rem &K) < K`,
  SIMP_TAC[NS_PF_LABELS_REM_DIGIT]);;

let NS_PF_LABELS_IF01 = prove
 (`!s s'. (if s then 1 else 0) = (if s' then 1 else 0) ==> s = s'`,
  REPEAT GEN_TAC THEN MAP_EVERY ASM_CASES_TAC [`s:bool`; `s':bool`] THEN
  ASM_REWRITE_TAC[ARITH]);;

let NS_PF_LABELS_NUM_CLOSE_INT = prove
 (`!n n' K. n < n' + K /\ n' < n + K ==> abs(&n - &n':int) < &K`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM INT_OF_NUM_LT; GSYM INT_OF_NUM_ADD] THEN
  INT_ARITH_TAC);;

let NS_PF_LABELS_COL_BOUND = prove
 (`!K (lab:num#(int#int#int)#bool). 0 < K ==> ns_pflab_col K lab < 250 * K`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_pflab_col] THEN
  MP_TAC(SPECL [`&(ns_lband lab):int`; `K:num`] NS_PF_LABELS_REM_DIGIT_LT) THEN
  MP_TAC(SPECL [`FST(ns_lbox lab)`; `5`] NS_PF_LABELS_REM_DIGIT_LT) THEN
  MP_TAC(SPECL [`FST(SND(ns_lbox lab))`; `5`] NS_PF_LABELS_REM_DIGIT_LT) THEN
  MP_TAC(SPECL [`SND(SND(ns_lbox lab))`; `5`] NS_PF_LABELS_REM_DIGIT_LT) THEN
  MP_TAC(prove(`(if SND(SND(lab:num#(int#int#int)#bool)) then 1 else 0) <= 1`,
               COND_CASES_TAC THEN ARITH_TAC)) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  SPEC_TAC(`num_of_int(&(ns_lband lab) rem &K)`, `x0:num`) THEN
  SPEC_TAC(`num_of_int(FST(ns_lbox lab) rem &5)`, `x1:num`) THEN
  SPEC_TAC(`num_of_int(FST(SND(ns_lbox lab)) rem &5)`, `x2:num`) THEN
  SPEC_TAC(`num_of_int(SND(SND(ns_lbox lab)) rem &5)`, `x3:num`) THEN
  SPEC_TAC(`if SND(SND(lab:num#(int#int#int)#bool)) then 1 else 0`, `b:num`) THEN
  REPEAT GEN_TAC THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `K * (x1 + 5 * (x2 + 5 * (x3 + 5 * b))) <= K * 249` MP_TAC THENL
   [REWRITE_TAC[LE_MULT_LCANCEL] THEN DISJ2_TAC THEN ASM_ARITH_TAC;
    ASM_ARITH_TAC]);;

let NS_PF_LABELS_DIGITS4 = prove
 (`!K x0 x1 x2 x3 b x0' x1' x2' x3' b'.
     x0 < K /\ x1 < 5 /\ x2 < 5 /\ x3 < 5 /\ x0' < K /\ x1' < 5 /\ x2' < 5 /\ x3' < 5 /\
     x0 + K * (x1 + 5 * (x2 + 5 * (x3 + 5 * b))) =
     x0' + K * (x1' + 5 * (x2' + 5 * (x3' + 5 * b')))
     ==> x0 = x0' /\ x1 = x1' /\ x2 = x2' /\ x3 = x3' /\ b = b'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`K:num`; `x0:num`; `x1 + 5 * (x2 + 5 * (x3 + 5 * b))`; `x0':num`;
                `x1' + 5 * (x2' + 5 * (x3' + 5 * b'))`] NS_PF_LABELS_DIGIT_EQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`5`; `x1:num`; `x2 + 5 * (x3 + 5 * b)`; `x1':num`;
                `x2' + 5 * (x3' + 5 * b')`] NS_PF_LABELS_DIGIT_EQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`5`; `x2:num`; `x3 + 5 * b`; `x2':num`; `x3' + 5 * b'`]
    NS_PF_LABELS_DIGIT_EQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`5`; `x3:num`; `b:num`; `x3':num`; `b':num`] NS_PF_LABELS_DIGIT_EQ) THEN
  ASM_REWRITE_TAC[] THEN MESON_TAC[]);;

let NS_PF_LABELS_COL_INJ = prove
 (`!K (lab:num#(int#int#int)#bool) lab'.
     0 < K /\ ns_pflab_col K lab = ns_pflab_col K lab' /\
     ns_lband lab < ns_lband lab' + K /\ ns_lband lab' < ns_lband lab + K /\
     (ns_lband lab = ns_lband lab'
      ==> abs(FST(ns_lbox lab) - FST(ns_lbox lab')) < &5 /\
          abs(FST(SND(ns_lbox lab)) - FST(SND(ns_lbox lab'))) < &5 /\
          abs(SND(SND(ns_lbox lab)) - SND(SND(ns_lbox lab'))) < &5)
     ==> lab = lab'`,
  GEN_TAC THEN
  REWRITE_TAC[FORALL_PAIR_THM; ns_pflab_col; ns_lband; ns_lbox; FST; SND; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `a1:int`; `a2:int`; `a3:int`; `s:bool`;
                       `n':num`; `a1':int`; `a2':int`; `a3':int`; `s':bool`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`K:num`; `num_of_int(&n rem &K)`; `num_of_int(a1 rem &5)`;
                `num_of_int(a2 rem &5)`; `num_of_int(a3 rem &5)`; `if s then 1 else 0`;
                `num_of_int(&n' rem &K)`; `num_of_int(a1' rem &5)`;
                `num_of_int(a2' rem &5)`; `num_of_int(a3' rem &5)`; `if s' then 1 else 0`]
    NS_PF_LABELS_DIGITS4) THEN
  ASM_SIMP_TAC[NS_PF_LABELS_REM_DIGIT_LT; ARITH] THEN STRIP_TAC THEN
  SUBGOAL_THEN `n:num = n'` SUBST_ALL_TAC THENL
   [REWRITE_TAC[GSYM INT_OF_NUM_EQ] THEN MATCH_MP_TAC NS_PF_LABELS_REM_INJ THEN
    EXISTS_TAC `K:num` THEN ASM_SIMP_TAC[NS_PF_LABELS_NUM_CLOSE_INT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_LABELS_REM_INJ THEN EXISTS_TAC `5` THEN ASM_REWRITE_TAC[ARITH];
    MATCH_MP_TAC NS_PF_LABELS_REM_INJ THEN EXISTS_TAC `5` THEN ASM_REWRITE_TAC[ARITH];
    MATCH_MP_TAC NS_PF_LABELS_REM_INJ THEN EXISTS_TAC `5` THEN ASM_REWRITE_TAC[ARITH];
    MATCH_MP_TAC NS_PF_LABELS_IF01 THEN ASM_REWRITE_TAC[]]);;

print_string "NS_PF_LABELS_F4_LOADED\n";;

(* ========================================================================= *)
(* Fragment f5: rational centres on the first axis, separation of lifted    *)
(* rectangles (Lean SlotGeometry.centers_avoid_covering, with the second    *)
(* coordinate argument for positive level gaps), and the embedding of small *)
(* parallelograms into the torus.                                           *)
(* ========================================================================= *)

let NS_PF_LABELS_BG = prove
 (`&0 < ns_bg /\ ns_bg < &1`,
  REWRITE_TAC[ns_bg] THEN
  MP_TAC(SPECL [`&1`; `&2`] SQRT_MONO_LT) THEN
  MP_TAC(SPECL [`&2`; `&4`] SQRT_MONO_LT) THEN
  REWRITE_TAC[SQRT_1] THEN
  SUBGOAL_THEN `sqrt(&4) = &2` SUBST1_TAC THENL
   [MATCH_MP_TAC SQRT_UNIQUE THEN CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  REAL_ARITH_TAC);;

let NS_PF_LABELS_RECT_COMP = prove
 (`!xi et. (xi % ns_vr + et % ns_vt)$1 = xi + et * ns_bg /\
           (xi % ns_vr + et % ns_vt)$2 = et - xi * ns_bg`,
  REWRITE_TAC[ns_vr; ns_vt; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; VECTOR_2] THEN
  REAL_ARITH_TAC);;

let NS_PF_LABELS_RECT_BOUND = prove
 (`!xi et w. abs xi < w /\ abs et < w
     ==> abs((xi % ns_vr + et % ns_vt)$1) < &2 * w /\
         abs((xi % ns_vr + et % ns_vt)$2) < &2 * w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[NS_PF_LABELS_RECT_COMP] THEN
  SUBGOAL_THEN `abs(et * ns_bg) <= abs et /\ abs(xi * ns_bg) <= abs xi` MP_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN
    MP_TAC NS_PF_LABELS_BG THEN STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < b ==> abs b = b`] THEN
    CONJ_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

let NS_PF_LABELS_INT_SMALL = prove
 (`!x. integer x /\ abs x < &1 ==> x = &0`,
  MESON_TAC[REAL_ABS_INTEGER_LEMMA; REAL_NOT_LT]);;

let NS_PF_LABELS_NO_INT = prove
 (`!x a e. integer x /\ abs(x - a) < e /\ e <= abs a /\ abs a + e <= &1 ==> F`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `x:real` REAL_ABS_INTEGER_LEMMA) THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `x = &0` THEN ASM_REWRITE_TAC[] THENL
   [UNDISCH_TAC `abs(x - a) < e` THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

print_string "NS_PF_LABELS_F5A_LOADED\n";;

(* The core separation: centres (th,0), (th',0) in [dl, (1-dl)/6^D], level  *)
(* gap d <= D, and distinct centres when d = 0.                             *)
let NS_PF_LABELS_SEP_CORE = prove
 (`!D d dl th th' r (p:real^2) (p':real^2) (k:real^2) (k':real^2).
     d <= D /\ &0 < dl /\ dl <= th /\ &6 pow D * th <= &1 - dl /\
     dl <= th' /\ &6 pow D * th' <= &1 - dl /\ (d = 0 ==> dl <= abs(th - th')) /\
     r * (&1 + &6 pow D) < dl /\
     abs(p$1) <= r /\ abs(p$2) <= r /\ abs(p'$1) <= r /\ abs(p'$2) <= r /\
     ns_zvec k /\ ns_zvec k' /\
     ns_Jpow d (vector[th; &0] + p + k) = vector[th'; &0] + p' + k'
     ==> F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= r /\ &1 <= &6 pow D` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_POW_LE_1 THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `th <= &6 pow D * th /\ th' <= &6 pow D * th' /\ r <= &6 pow D * r`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= (a - &1) * x ==> x <= a * x`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&6 pow d * r <= &6 pow D * r` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`d:num`; `p:real^2`; `r:real`] NS_PF_LABELS_JPOW_BOUND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `integer((k' - ns_Jpow d k:real^2)$1) /\ integer((k' - ns_Jpow d k:real^2)$2)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`d:num`; `k:real^2`] NS_PF_LABELS_JPOW_ZVEC) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ns_zvec k'` THEN REWRITE_TAC[ns_zvec; VECTOR_SUB_COMPONENT] THEN
    SIMP_TAC[INTEGER_CLOSED];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(k' - ns_Jpow d k:real^2)$1 =
      (ns_Jpow d (vector[th; &0]:real^2))$1 + (ns_Jpow d p)$1 - th' - (p':real^2)$1 /\
    (k' - ns_Jpow d k:real^2)$2 =
      (ns_Jpow d (vector[th; &0]:real^2))$2 + (ns_Jpow d p)$2 - (p':real^2)$2`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_Jpow d (vector[th; &0] + p + k) = vector[th'; &0] + p' + k'` THEN
    REWRITE_TAC[NS_PF_LABELS_JPOW_ADD; CART_EQ; DIMINDEX_2; FORALL_2;
                VECTOR_ADD_COMPONENT; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `d = 0` THENL
   [UNDISCH_TAC `d = 0` THEN DISCH_THEN SUBST_ALL_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ns_Jpow; VECTOR_2]) THEN
    MATCH_MP_TAC NS_PF_LABELS_NO_INT THEN
    MAP_EVERY EXISTS_TAC [`(k' - k:real^2)$1`; `th - th':real`; `dl:real`] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `th <= (ns_Jpow d (vector[th; &0]:real^2))$2 /\
    (ns_Jpow d (vector[th; &0]:real^2))$2 <= &6 pow D * th`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= th /\ abs th <= th /\ 1 <= d /\ &6 pow d * th <= &6 pow D * th`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; ASM_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
          ASM_REAL_ARITH_TAC]];
      ALL_TAC] THEN
    MP_TAC(SPECL [`d:num`; `th:real`] NS_PF_LABELS_JPOW_E1) THEN
    MP_TAC(SPECL [`d:num`; `vector[th; &0]:real^2`; `th:real`] NS_PF_LABELS_JPOW_BOUND) THEN
    ASM_REWRITE_TAC[VECTOR_2; REAL_ABS_0] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_LABELS_NO_INT THEN
  MAP_EVERY EXISTS_TAC [`(k' - ns_Jpow d k:real^2)$2`;
                        `(ns_Jpow d (vector[th; &0]:real^2))$2`; `dl:real`] THEN
  CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ASM_REAL_ARITH_TAC]);;

print_string "NS_PF_LABELS_F5B_LOADED\n";;

(* The same for lifted rectangle points: J^i Y and J^(d+i) Y in the two    *)
(* rectangles (radius 2 r0) give a contradiction.                            *)
let NS_PF_LABELS_SEP_RECT = prove
 (`!D d i dl th th' r0 (Y:real^2) xi et (k:real^2) xi' et' (k':real^2).
     d <= D /\ &0 < dl /\ dl <= th /\ &6 pow D * th <= &1 - dl /\
     dl <= th' /\ &6 pow D * th' <= &1 - dl /\ (d = 0 ==> dl <= abs(th - th')) /\
     &4 * r0 * (&1 + &6 pow D) < dl /\
     abs xi < &2 * r0 /\ abs et < &2 * r0 /\ ns_zvec k /\
     ns_Jpow i Y = vector[th; &0] + xi % ns_vr + et % ns_vt + k /\
     abs xi' < &2 * r0 /\ abs et' < &2 * r0 /\ ns_zvec k' /\
     ns_Jpow (d + i) Y = vector[th'; &0] + xi' % ns_vr + et' % ns_vt + k'
     ==> F`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`xi:real`; `et:real`; `&2 * r0`] NS_PF_LABELS_RECT_BOUND) THEN
  MP_TAC(SPECL [`xi':real`; `et':real`; `&2 * r0`] NS_PF_LABELS_RECT_BOUND) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_LABELS_SEP_CORE THEN
  MAP_EVERY EXISTS_TAC [`D:num`; `d:num`; `dl:real`; `th:real`; `th':real`; `&4 * r0`;
                        `xi % ns_vr + et % ns_vt`; `xi' % ns_vr + et' % ns_vt`;
                        `k:real^2`; `k':real^2`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[VECTOR_ARITH `(a:real^2) + (b + c) + d = a + b + c + d`] THEN
  UNDISCH_TAC `ns_Jpow (d + i) (Y:real^2) = vector[th'; &0] + xi' % ns_vr + et' % ns_vt + k'` THEN
  UNDISCH_TAC `ns_Jpow i (Y:real^2) = vector[th; &0] + xi % ns_vr + et % ns_vt + k` THEN
  REWRITE_TAC[NS_PF_LABELS_JPOW_COMPOSE] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN SIMP_TAC[]);;

(* Disjointness of the absolute enlarged rectangles of two labels.          *)
let NS_PF_LABELS_ARECT_SEP = prove
 (`!(c:ns69ctx) (g:ns69geo) D dl lab lab' th th'.
     ns69g_cen g lab = vector[th; &0] /\ ns69g_cen g lab' = vector[th'; &0] /\
     ns_ilev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab') /\
     ns_ilev (ns69_h c) (ns_lband lab') <= ns_ilev (ns69_h c) (ns_lband lab) + D /\
     &0 < dl /\ dl <= th /\ &6 pow D * th <= &1 - dl /\
     dl <= th' /\ &6 pow D * th' <= &1 - dl /\
     (ns_ilev (ns69_h c) (ns_lband lab) = ns_ilev (ns69_h c) (ns_lband lab')
      ==> dl <= abs(th - th')) /\
     &4 * ns69g_r0 g * (&1 + &6 pow D) < dl
     ==> ns_arect c g (&2 * ns69g_r0 g) lab INTER ns_arect c g (&2 * ns69g_r0 g) lab' = {}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_INTER; NOT_IN_EMPTY; ns_arect; IN_ELIM_THM] THEN
  X_GEN_TAC `Y:real^2` THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (X_CHOOSE_THEN `xi:real` (X_CHOOSE_THEN `et:real` (X_CHOOSE_THEN `k:real^2` STRIP_ASSUME_TAC)))
   (X_CHOOSE_THEN `xi':real` (X_CHOOSE_THEN `et':real` (X_CHOOSE_THEN `k':real^2`
     STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN
   `?d. ns_ilev (ns69_h c) (ns_lband lab') = d + ns_ilev (ns69_h c) (ns_lband lab)`
  (X_CHOOSE_TAC `d:num`) THENL
   [EXISTS_TAC `ns_ilev (ns69_h c) (ns_lband lab') - ns_ilev (ns69_h c) (ns_lband lab)` THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab)) Y =
      vector[th; &0] + xi % ns_vr + et % ns_vt + k /\
    ns_Jpow (d + ns_ilev (ns69_h c) (ns_lband lab)) Y =
      vector[th'; &0] + xi' % ns_vr + et' % ns_vt + k'`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab)) Y =
                   ns69g_cen g lab + xi % ns_vr + et % ns_vt + k` THEN
      ASM_REWRITE_TAC[];
      UNDISCH_TAC `ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab')) Y =
                   ns69g_cen g lab' + xi' % ns_vr + et' % ns_vt + k'` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `d <= D /\ (d = 0 ==> dl <= abs(th - th'))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_ARITH_TAC; DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_LABELS_SEP_RECT THEN
  MAP_EVERY EXISTS_TAC
   [`D:num`; `d:num`; `ns_ilev (ns69_h c) (ns_lband lab)`; `dl:real`; `th:real`; `th':real`;
    `ns69g_r0 g`; `Y:real^2`; `xi:real`; `et:real`; `k:real^2`; `xi':real`; `et':real`;
    `k':real^2`] THEN
  ASM_REWRITE_TAC[]);;

(* Small parallelograms embed in the torus.                                 *)
let NS_PF_LABELS_EMBED = prove
 (`!r0 d1 d2 (k:real^2).
     &8 * r0 <= &1 /\ abs d1 < &4 * r0 /\ abs d2 < &4 * r0 /\ ns_zvec k /\
     d1 % ns_vr + d2 % ns_vt = k
     ==> d1 = &0 /\ d2 = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM) THEN
  MP_TAC(SPECL [`d1:real`; `d2:real`; `&4 * r0`] NS_PF_LABELS_RECT_BOUND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  UNDISCH_TAC `ns_zvec (d1 % ns_vr + d2 % ns_vt)` THEN REWRITE_TAC[ns_zvec] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(d1 % ns_vr + d2 % ns_vt:real^2)$1 = &0 /\ (d1 % ns_vr + d2 % ns_vt:real^2)$2 = &0`
  MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_PF_LABELS_INT_SMALL THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[NS_PF_LABELS_RECT_COMP] THEN STRIP_TAC THEN
  SUBGOAL_THEN `d2 * (&1 + ns_bg pow 2) = &0` MP_TAC THENL
   [UNDISCH_TAC `d1 + d2 * ns_bg = &0` THEN UNDISCH_TAC `d2 - d1 * ns_bg = &0` THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ENTIRE] THEN MP_TAC(SPEC `ns_bg` REAL_LE_POW_2) THEN
  STRIP_TAC THEN STRIP_TAC THENL
   [CONJ_TAC THENL [UNDISCH_TAC `d1 + d2 * ns_bg = &0` THEN ASM_REWRITE_TAC[] THEN
                    REAL_ARITH_TAC; ASM_REWRITE_TAC[]];
    ASM_REAL_ARITH_TAC]);;

print_string "NS_PF_LABELS_F5_LOADED\n";;

(* ========================================================================= *)
(* Fragment f6: the slot system (Lemma 6.1) for first bands past a mesh      *)
(* threshold depending on Xa, and monotonicity of the geometry conditions    *)
(* under raising the first band.                                             *)
(*                                                                           *)
(* Why a threshold is needed: Lemma 6.1 for every first band n0 >= 4 fails   *)
(* here. The slow cutoff ns_lcut uses q_star = ns_q h Z T, an @-value with   *)
(* no root for T < 0, Z = 0 (and T = Z = 0); if chi is nonzero at that       *)
(* unspecified value and Xa < 2 mesh(n0)^2, a band-n0 label whose doubled    *)
(* box contains the chart origin has physical support meeting the supports   *)
(* of labels of every larger band (at physical times t > 1), and no slot     *)
(* system exists, since J^d of a fixed rectangle covers the torus for large  *)
(* d.                                                                        *)
(* ========================================================================= *)

let NS_PF_LABELS_ILEV_GAP = prove
 (`!h n n' K. &0 <= h /\ h <= &1 /\ 4 <= n /\ 4 <= n' /\ n < n' + K /\ n' < n + K
     ==> ns_ilev h n' <= ns_ilev h n + K /\ ns_ilev h n <= ns_ilev h n' + K`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  DISJ_CASES_TAC(ARITH_RULE `n <= n' \/ n' <= n:num`) THENL
   [MP_TAC(SPECL [`h:real`; `n:num`; `n':num`] NS_PF_LABELS_ILEV_LIP);
    MP_TAC(SPECL [`h:real`; `n':num`; `n:num`] NS_PF_LABELS_ILEV_LIP)] THEN
  ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let NS_PF_LABELS_SAME_BAND_BOXES = prove
 (`!n (x:real^3) (a:int#int#int) a'.
     1 <= n /\ x IN ns_sbox (&2) n a /\ x IN ns_sbox (&2) n a'
     ==> abs(FST a - FST a') < &5 /\ abs(FST(SND a) - FST(SND a')) < &5 /\
         abs(SND(SND a) - SND(SND a')) < &5`,
  GEN_TAC THEN GEN_TAC THEN REWRITE_TAC[FORALL_PAIR_THM] THEN
  MAP_EVERY X_GEN_TAC [`a1:int`; `a2:int`; `a3:int`; `b1:int`; `b2:int`; `b3:int`] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`n:num`; `a1:int`; `a2:int`; `a3:int`; `x:real^3`] NS_PF_LABELS_SBOX_ALT) THEN
  MP_TAC(SPECL [`n:num`; `b1:int`; `b2:int`; `b3:int`; `x:real^3`] NS_PF_LABELS_SBOX_ALT) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[FST; SND; int_lt; int_abs_th; int_sub_th; int_of_num_th] THEN
  REAL_ARITH_TAC);;

let NS_PF_LABELS_DL_SEP = prove
 (`!dl a b. &0 <= dl /\ ~(a = b) ==> dl <= abs(dl * &(a + 1) - dl * &(b + 1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_SUB_LDISTRIB; REAL_ABS_MUL] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_ABS_INTEGER_LEMMA THEN
  SIMP_TAC[INTEGER_CLOSED; REAL_SUB_0; REAL_OF_NUM_EQ] THEN ASM_ARITH_TAC);;

print_string "NS_PF_LABELS_F6A_LOADED\n";;

(* The slot construction for a geometry past the threshold N1 (the mesh is  *)
(* at most sqrt(Xa)/8 from N1 on) with 36 Xb / Xa < 2^K: rational centres   *)
(* (dl (col + 1), 0), dl = 1 / ((250 K + 1) 6^K), radius dl / (8 (1+6^K)).  *)
let NS_PF_LABELS_SLOTS_CORE = prove
 (`!(c:ns69ctx) (g:ns69geo) N1 K.
     ns69_fixed c /\ 4 <= ns69g_n0 g /\ ns_slow_partition (ns69g_sm g) /\ 1 <= K /\
     (!n. N1 <= n ==> ns_mesh n <= sqrt(ns69_Xa c) / &8) /\
     &36 * ns69_Xb c / ns69_Xa c < &2 pow K /\ N1 <= ns69g_n0 g
     ==> ns_slot_system c
           (ns69g_with_slots g
              (\lab. vector[inv(&(250 * K + 1) * &6 pow K) * &(ns_pflab_col K lab + 1); &0])
              (inv(&(250 * K + 1) * &6 pow K) / (&8 * (&1 + &6 pow K))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_LABELS_FIXED_BASICS) THEN
  SUBGOAL_THEN `!lab. lab IN ns_labels c g ==> ns69g_n0 g <= ns_lband lab` ASSUME_TAC THENL
   [SIMP_TAC[ns_labels; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= &6 pow K` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE_1 THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `dl = inv(&(250 * K + 1) * &6 pow K)` THEN
  SUBGOAL_THEN `&0 < dl /\ dl * &(250 * K + 1) * &6 pow K = &1 /\ dl <= &1`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&1 <= &(250 * K + 1) * &6 pow K` ASSUME_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
      ARITH_TAC;
      ALL_TAC] THEN
    EXPAND_TAC "dl" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_MUL_LINV THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the centres lie in [dl, (1 - dl) / 6^K] *)
  SUBGOAL_THEN
   `!l. dl <= dl * &(ns_pflab_col K l + 1) /\
        &6 pow K * (dl * &(ns_pflab_col K l + 1)) <= &1 - dl`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(SPECL [`K:num`; `l:num#(int#int#int)#bool`] NS_PF_LABELS_COL_BOUND) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN `&1 <= &(ns_pflab_col K l + 1) /\ &(ns_pflab_col K l + 1) <= &(250 * K)`
    STRIP_ASSUME_TAC THENL [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(&6 pow K * dl) * &(ns_pflab_col K l + 1) <= (&6 pow K * dl) * &(250 * K)`
    MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `dl <= &6 pow K * dl` MP_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    UNDISCH_TAC `dl * &(250 * K + 1) * &6 pow K = &1` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD; GSYM REAL_OF_NUM_MUL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&4 * (dl / (&8 * (&1 + &6 pow K))) * (&1 + &6 pow K) < dl` ASSUME_TAC THENL
   [SUBGOAL_THEN `&4 * (dl / (&8 * (&1 + &6 pow K))) * (&1 + &6 pow K) = dl / &2`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `~(&1 + &6 pow K = &0)` MP_TAC THENL
       [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[ns_slot_system; NS_PF_LABELS_WITH_SLOTS_SETS; NS_PF_LABELS_WITH_SLOTS] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
    REPEAT GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NS_PF_LABELS_EMBED THEN
    MAP_EVERY EXISTS_TAC [`dl / (&8 * (&1 + &6 pow K))`; `k:real^2`] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&8 * dl / (&8 * (&1 + &6 pow K)) = dl / (&1 + &6 pow K)` SUBST1_TAC THENL
     [SUBGOAL_THEN `~(&1 + &6 pow K = &0)` MP_TAC THENL
       [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD];
      ALL_TAC] THEN
    SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 <= x ==> &0 < &1 + x`; ASSUME `&1 <= &6 pow K`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `lab':num#(int#int#int)#bool`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:real^3` STRIP_ASSUME_TAC o
    REWRITE_RULE[GSYM MEMBER_NOT_EMPTY; IN_INTER]) THEN
  SUBGOAL_THEN
   `N1 <= ns_lband lab /\ N1 <= ns_lband lab' /\ 4 <= ns_lband lab /\ 4 <= ns_lband lab'`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ns69g_n0 g <= ns_lband lab /\ ns69g_n0 g <= ns_lband lab'` MP_TAC THENL
     [ASM_MESON_TAC[]; ASM_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `K:num`; `N1:num`; `lab:num#(int#int#int)#bool`;
                `lab':num#(int#int#int)#bool`; `m:real^3`] NS_PF_LABELS_BAND_CLOSE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`; `ns_lband lab'`; `K:num`] NS_PF_LABELS_ILEV_GAP) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `m:real^3`]
    NS_PF_LABELS_KPHYS_SBOX) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab':num#(int#int#int)#bool`; `m:real^3`]
    NS_PF_LABELS_KPHYS_SBOX) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `~(ns_pflab_col K lab = ns_pflab_col K lab')` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(lab:num#(int#int#int)#bool = lab')` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_LABELS_COL_INJ THEN EXISTS_TAC `K:num` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN SUBST_ALL_TAC THEN MATCH_MP_TAC NS_PF_LABELS_SAME_BAND_BOXES THEN
    MAP_EVERY EXISTS_TAC [`ns_lband lab'`; `ns_chart (ns69_h c) (ns_lband lab') m`] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `dl <= abs(dl * &(ns_pflab_col K lab + 1) - dl * &(ns_pflab_col K lab' + 1)) /\
    dl <= abs(dl * &(ns_pflab_col K lab' + 1) - dl * &(ns_pflab_col K lab + 1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_PF_LABELS_DL_SEP THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISJ_CASES_TAC(ARITH_RULE
   `ns_ilev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab') \/
    ns_ilev (ns69_h c) (ns_lband lab') <= ns_ilev (ns69_h c) (ns_lband lab)`) THENL
   [MP_TAC(ISPECL
     [`c:ns69ctx`;
      `ns69g_with_slots g (\lab. vector[dl * &(ns_pflab_col K lab + 1); &0]:real^2)
                          (dl / (&8 * (&1 + &6 pow K)))`;
      `K:num`; `dl:real`; `lab:num#(int#int#int)#bool`; `lab':num#(int#int#int)#bool`;
      `dl * &(ns_pflab_col K lab + 1)`; `dl * &(ns_pflab_col K lab' + 1)`]
     NS_PF_LABELS_ARECT_SEP);
    ONCE_REWRITE_TAC[INTER_COMM] THEN
    MP_TAC(ISPECL
     [`c:ns69ctx`;
      `ns69g_with_slots g (\lab. vector[dl * &(ns_pflab_col K lab + 1); &0]:real^2)
                          (dl / (&8 * (&1 + &6 pow K)))`;
      `K:num`; `dl:real`; `lab':num#(int#int#int)#bool`; `lab:num#(int#int#int)#bool`;
      `dl * &(ns_pflab_col K lab' + 1)`; `dl * &(ns_pflab_col K lab + 1)`]
     NS_PF_LABELS_ARECT_SEP)] THEN
  REWRITE_TAC[NS_PF_LABELS_WITH_SLOTS] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

print_string "NS_PF_LABELS_F6B_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Lemma 6.1 with a threshold: for every admissible context there is a       *)
(* first-band threshold N (depending on Xa, Xb only) past which slots exist. *)
(* ------------------------------------------------------------------------- *)

let NS_PF_LABELS_LEMMA_6_1_SP = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> ?N. !g:ns69geo. 4 <= ns69g_n0 g /\ ns_slow_partition (ns69g_sm g) /\ N <= ns69g_n0 g
             ==> ?(cen:num#(int#int#int)#bool->real^2) r0.
                   ns_slot_system c (ns69g_with_slots g cen r0)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_LABELS_FIXED_BASICS) THEN
  MP_TAC(SPEC `sqrt(ns69_Xa c) / &8` NS_PF_LABELS_MESH_SMALL) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[SQRT_POS_LT] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N1:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`&2`; `&36 * ns69_Xb c / ns69_Xa c`] REAL_ARCH_POW) THEN
  REWRITE_TAC[REAL_ARITH `&1 < &2`] THEN DISCH_THEN(X_CHOOSE_TAC `K0:num`) THEN
  EXISTS_TAC `N1:num` THEN X_GEN_TAC `g:ns69geo` THEN STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`\lab. vector[inv(&(250 * (K0 + 1) + 1) * &6 pow (K0 + 1)) *
                  &(ns_pflab_col (K0 + 1) lab + 1); &0]:real^2`;
    `inv(&(250 * (K0 + 1) + 1) * &6 pow (K0 + 1)) / (&8 * (&1 + &6 pow (K0 + 1)))`] THEN
  MATCH_MP_TAC NS_PF_LABELS_SLOTS_CORE THEN EXISTS_TAC `N1:num` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&2 pow K0` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL [REAL_ARITH_TAC; ARITH_TAC]);;

let NS_PF_LABELS_LEMMA_6_1_LARGE = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> ?N. !g:ns69geo. ns_geo_base c g /\ N <= ns69g_n0 g
             ==> ?(cen:num#(int#int#int)#bool->real^2) r0.
                   ns_slot_system c (ns69g_with_slots g cen r0)`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP NS_PF_LABELS_LEMMA_6_1_SP) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
  X_GEN_TAC `g:ns69geo` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_LABELS_GEO_BASE_PARTS) THEN
  ASM_REWRITE_TAC[]);;

(* The slot system depends only on the first band, chi, the masks, the      *)
(* centres and the radius (so chig, psi, x0 can be chosen afterwards).       *)
let NS_PF_LABELS_SLOT_SYSTEM_DEPS = prove
 (`!(c:ns69ctx) (g:ns69geo) (g':ns69geo).
     ns69g_n0 g' = ns69g_n0 g /\ ns69g_chi g' = ns69g_chi g /\ ns69g_sm g' = ns69g_sm g /\
     ns69g_cen g' = ns69g_cen g /\ ns69g_r0 g' = ns69g_r0 g
     ==> (ns_slot_system c g' <=> ns_slot_system c g)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_slot_system; ns_labels; ns_Kphys; ns_Kstar; ns_lcut; ns_arect] THEN
  ASM_REWRITE_TAC[]);;

(* Raising the first band keeps the base geometry and the slot system.      *)
let NS_PF_LABELS_LABELS_MONO = prove
 (`!(c:ns69ctx) (g:ns69geo) n1.
     ns69g_n0 g <= n1 ==> ns_labels c (ns69g_with_n0 g n1) SUBSET ns_labels c g`,
  REWRITE_TAC[ns_labels; NS_PF_LABELS_WITH_N0; SUBSET; IN_ELIM_THM] THEN
  MESON_TAC[LE_TRANS]);;

let NS_PF_LABELS_GEO_BASE_MONO = prove
 (`!(c:ns69ctx) (g:ns69geo) n1.
     ns_geo_base c g /\ ns69g_n0 g <= n1 ==> ns_geo_base c (ns69g_with_n0 g n1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `n1:num`] NS_PF_LABELS_LABELS_MONO) THEN
  ASM_REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
  UNDISCH_TAC `ns_geo_base c g` THEN REWRITE_TAC[ns_geo_base; NS_PF_LABELS_WITH_N0] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ASM_MESON_TAC[]]);;

let NS_PF_LABELS_SLOT_MONO = prove
 (`!(c:ns69ctx) (g:ns69geo) n1.
     ns_slot_system c g /\ ns69g_n0 g <= n1 ==> ns_slot_system c (ns69g_with_n0 g n1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `n1:num`] NS_PF_LABELS_LABELS_MONO) THEN
  ASM_REWRITE_TAC[SUBSET] THEN DISCH_TAC THEN
  UNDISCH_TAC `ns_slot_system c g` THEN
  REWRITE_TAC[ns_slot_system; ns_Kphys; ns_Kstar; ns_lcut; ns_arect; NS_PF_LABELS_WITH_N0] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

(* Lemma 6.1 with a threshold, in the "eventually" form of the base vocabulary. *)
let NS_PF_LABELS_LEMMA_6_1_EVENTUALLY = prove
 (`!(c:ns69ctx) (g:ns69geo).
     ns69_fixed c /\ ns_geo_base c g
     ==> ns_eventually_g g
           (\g'. ?(cen:num#(int#int#int)#bool->real^2) r0.
                   ns_slot_system c (ns69g_with_slots g' cen r0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_LABELS_LEMMA_6_1_LARGE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN REWRITE_TAC[ns_eventually_g] THEN
  EXISTS_TAC `MAX N (ns69g_n0 g)` THEN X_GEN_TAC `n1:num` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[NS_PF_LABELS_WITH_N0] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_LABELS_GEO_BASE_MONO THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `MAX N (ns69g_n0 g) <= n1` THEN ARITH_TAC;
    UNDISCH_TAC `MAX N (ns69g_n0 g) <= n1` THEN ARITH_TAC]);;

print_string "NS_PF_LABELS_F6_LOADED\n";;

(* ========================================================================= *)
(* Fragment f7: a slot system forces a bounded covering-level gap between    *)
(* labels whose physical slow supports meet.  For a level gap d with         *)
(* Lg^d 2 r0 > 2 the lifted rectangles of any two centres meet, since        *)
(* J^d stretches the vr and vt sides by Lg^d and Tg^d.  This is the formal   *)
(* half of the counterexample to Lemma 6.1 without a threshold (see f6).     *)
(* ========================================================================= *)

let NS_PF_LABELS_SQRT2 = prove
 (`sqrt(&2) pow 2 = &2 /\ &1 < sqrt(&2) /\ sqrt(&2) < &2`,
  MP_TAC NS_PF_LABELS_BG THEN REWRITE_TAC[ns_bg] THEN
  SIMP_TAC[SQRT_POW_2; REAL_POS] THEN REAL_ARITH_TAC);;

let NS_PF_LABELS_EIGEN = prove
 (`ns_Jg ns_vr = ns_Lg % ns_vr /\ ns_Jg ns_vt = ns_Tg % ns_vt`,
  MP_TAC(CONJUNCT1 NS_PF_LABELS_SQRT2) THEN
  REWRITE_TAC[ns_Jg; ns_vr; ns_vt; ns_Lg; ns_Tg; ns_bg; CART_EQ; DIMINDEX_2; FORALL_2;
              VECTOR_2; VECTOR_MUL_COMPONENT] THEN
  CONV_TAC REAL_RING);;

let NS_PF_LABELS_JPOW_CMUL = prove
 (`!i a (x:real^2). ns_Jpow i (a % x) = a % ns_Jpow i x`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ns_Jpow] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; NS_PF_LABELS_JG_COMPONENTS;
              VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_PF_LABELS_JG_CMUL = prove
 (`!a (x:real^2). ns_Jg (a % x) = a % ns_Jg x`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; NS_PF_LABELS_JG_COMPONENTS;
              VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_PF_LABELS_JPOW_EIGEN = prove
 (`!d. ns_Jpow d ns_vr = ns_Lg pow d % ns_vr /\ ns_Jpow d ns_vt = ns_Tg pow d % ns_vt`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ns_Jpow; real_pow; VECTOR_MUL_LID] THEN
  REWRITE_TAC[NS_PF_LABELS_JG_CMUL; NS_PF_LABELS_EIGEN; VECTOR_MUL_ASSOC] THEN
  REWRITE_TAC[REAL_MUL_SYM]);;

let NS_PF_LABELS_JPOW_JG = prove
 (`!i (x:real^2). ns_Jpow i (ns_Jg x) = ns_Jg (ns_Jpow i x)`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ns_Jpow]);;

let NS_PF_LABELS_JPOW_JIPOW = prove
 (`!i (y:real^2). ns_Jpow i (ns_Jipow i y) = y`,
  INDUCT_TAC THEN REWRITE_TAC[ns_Jpow; ns_Jipow] THEN GEN_TAC THEN
  REWRITE_TAC[GSYM NS_PF_LABELS_JPOW_JG] THEN
  SUBGOAL_THEN `!z:real^2. ns_Jg (ns_Jginv z) = z` (fun th -> ASM_REWRITE_TAC[th]) THEN
  REWRITE_TAC[ns_Jg; ns_Jginv; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
  REAL_ARITH_TAC);;

print_string "NS_PF_LABELS_F7A_LOADED\n";;

(* Every vector of the half-open unit square has (vr, vt) coordinates < 2.  *)
let NS_PF_LABELS_DECOMP = prove
 (`!u:real^2. &0 <= u$1 /\ u$1 < &1 /\ &0 <= u$2 /\ u$2 < &1
     ==> ?s t. abs s < &2 /\ abs t < &2 /\ u = s % ns_vr + t % ns_vt`,
  REPEAT STRIP_TAC THEN MP_TAC NS_PF_LABELS_BG THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= &1 + ns_bg pow 2` ASSUME_TAC THENL
   [MP_TAC(SPEC `ns_bg` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `((u:real^2)$1 - ns_bg * u$2) / (&1 + ns_bg pow 2)` THEN
  EXISTS_TAC `((u:real^2)$2 + ns_bg * u$1) / (&1 + ns_bg pow 2)` THEN
  SUBGOAL_THEN `&0 <= ns_bg * (u:real^2)$2 /\ ns_bg * (u:real^2)$2 <= &1 /\
                &0 <= ns_bg * (u:real^2)$1 /\ ns_bg * (u:real^2)$1 <= &1`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC) THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&1 <= x ==> abs x = x`;
                 REAL_LT_LDIV_EQ; REAL_ARITH `&1 <= x ==> &0 < x`] THEN
    ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&1 <= x ==> abs x = x`;
                 REAL_LT_LDIV_EQ; REAL_ARITH `&1 <= x ==> &0 < x`] THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; NS_PF_LABELS_RECT_COMP] THEN
    UNDISCH_TAC `&1 <= &1 + ns_bg pow 2` THEN CONV_TAC REAL_FIELD]);;

(* For a level gap d with Lg^d (2 r0) > 2, the lifted enlarged rectangles of *)
(* any two centres meet.                                                    *)
let NS_PF_LABELS_RECT_MEET = prove
 (`!r0 i d (cen:real^2) (cen':real^2).
     &2 < ns_Lg pow d * (&2 * r0)
     ==> ?Y. (?xi et k. abs xi < &2 * r0 /\ abs et < &2 * r0 /\ ns_zvec k /\
                        ns_Jpow i Y = cen + xi % ns_vr + et % ns_vt + k) /\
             (?xi et k. abs xi < &2 * r0 /\ abs et < &2 * r0 /\ ns_zvec k /\
                        ns_Jpow (d + i) Y = cen' + xi % ns_vr + et % ns_vt + k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 < ns_Lg /\ ns_Lg <= ns_Tg` STRIP_ASSUME_TAC THENL
   [MP_TAC NS_PF_LABELS_SQRT2 THEN REWRITE_TAC[ns_Lg; ns_Tg] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_Lg pow d /\ ns_Lg pow d <= ns_Tg pow d` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < r0` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `~(r0 <= &0) ==> &0 < r0`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= ns_Lg pow d * --(&2 * r0)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `w:real^2 = cen' - ns_Jpow d cen` THEN
  ABBREV_TAC `k0:real^2 = vector[floor((w:real^2)$1); floor((w:real^2)$2)]` THEN
  SUBGOAL_THEN `ns_zvec k0 /\ &0 <= (w - k0:real^2)$1 /\ (w - k0:real^2)$1 < &1 /\
                &0 <= (w - k0:real^2)$2 /\ (w - k0:real^2)$2 < &1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "k0" THEN REWRITE_TAC[ns_zvec; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
    MP_TAC(SPEC `(w:real^2)$1` FLOOR) THEN MP_TAC(SPEC `(w:real^2)$2` FLOOR) THEN
    SIMP_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `w - k0:real^2` NS_PF_LABELS_DECOMP) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:real` (X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `ns_Jipow i (cen + (s / ns_Lg pow d) % ns_vr + (t / ns_Tg pow d) % ns_vt):real^2` THEN
  REWRITE_TAC[NS_PF_LABELS_JPOW_JIPOW; NS_PF_LABELS_JPOW_COMPOSE] THEN
  SUBGOAL_THEN `abs(s / ns_Lg pow d) < &2 * r0 /\ abs(t / ns_Tg pow d) < &2 * r0`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < ns_Tg pow d` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`; REAL_LT_LDIV_EQ] THEN
    CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `ns_Lg pow d * (&2 * r0) <= ns_Tg pow d * (&2 * r0)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`s / ns_Lg pow d`; `t / ns_Tg pow d`; `vec 0:real^2`] THEN
    ASM_REWRITE_TAC[NS_TI_ZVEC_CLAUSES; VECTOR_ADD_RID];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`&0`; `&0`; `--k0:real^2`] THEN
  ASM_SIMP_TAC[NS_TI_ZVEC_CLAUSES; REAL_ABS_0; REAL_ARITH `&0 < r0 ==> &0 < &2 * r0`] THEN
  REWRITE_TAC[NS_PF_LABELS_JPOW_ADD; NS_PF_LABELS_JPOW_CMUL; NS_PF_LABELS_JPOW_EIGEN] THEN
  SUBGOAL_THEN `ns_Jpow d cen + (s / ns_Lg pow d) % ns_Lg pow d % ns_vr +
                (t / ns_Tg pow d) % ns_Tg pow d % ns_vt =
                ns_Jpow d cen + (s % ns_vr + t % ns_vt):real^2`
  SUBST1_TAC THENL
   [REWRITE_TAC[VECTOR_MUL_ASSOC] THEN
    SUBGOAL_THEN `s / ns_Lg pow d * ns_Lg pow d = s /\ t / ns_Tg pow d * ns_Tg pow d = t`
    (fun th -> REWRITE_TAC[th] THEN VECTOR_ARITH_TAC) THEN
    CONJ_TAC THEN MATCH_MP_TAC REAL_DIV_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl) o
    check (fun th -> can (find_term ((=) `s:real`)) (concl th))) THEN
  EXPAND_TAC "w" THEN VECTOR_ARITH_TAC);;

print_string "NS_PF_LABELS_F7B_LOADED\n";;

(* Hence every slot system bounds the covering-level gap of overlapping      *)
(* labels: a first band small enough for labels of unbounded level gap to   *)
(* overlap (possible for T <= 0 junk values of q and tiny Xa) admits none.  *)
let NS_PF_LABELS_SLOT_FORCES_GAP = prove
 (`!(c:ns69ctx) (g:ns69geo).
     ns_slot_system c g
     ==> ?D. !lab lab'.
           lab IN ns_labels c g /\ lab' IN ns_labels c g /\ ~(lab = lab') /\
           ~(ns_Kphys c g lab INTER ns_Kphys c g lab' = {})
           ==> ns_ilev (ns69_h c) (ns_lband lab') < ns_ilev (ns69_h c) (ns_lband lab) + D`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_slot_system] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 < ns_Lg` ASSUME_TAC THENL
   [MP_TAC NS_PF_LABELS_SQRT2 THEN REWRITE_TAC[ns_Lg] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`ns_Lg`; `&2 / (&2 * ns69g_r0 g)`] REAL_ARCH_POW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `D:num`) THEN
  EXISTS_TAC `D:num` THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `lab':num#(int#int#int)#bool`] THEN
  STRIP_TAC THEN REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `lab':num#(int#int#int)#bool`]) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTER; ns_arect; IN_ELIM_THM] THEN
  SUBGOAL_THEN
   `?d. ns_ilev (ns69_h c) (ns_lband lab') = d + ns_ilev (ns69_h c) (ns_lband lab) /\ D <= d`
  (X_CHOOSE_THEN `d:num` (CONJUNCTS_THEN2 SUBST1_TAC ASSUME_TAC)) THENL
   [EXISTS_TAC `ns_ilev (ns69_h c) (ns_lband lab') - ns_ilev (ns69_h c) (ns_lband lab)` THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_LABELS_RECT_MEET THEN
  SUBGOAL_THEN `ns_Lg pow D <= ns_Lg pow d` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `&2 / (&2 * ns69g_r0 g) < ns_Lg pow D` THEN
  SUBGOAL_THEN `&0 < &2 * ns69g_r0 g` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[REAL_LT_LDIV_EQ] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `ns_Lg pow D * (&2 * ns69g_r0 g) <= ns_Lg pow d * (&2 * ns69g_r0 g)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]);;

print_string "NS_PF_LABELS_F7_LOADED\n";;

