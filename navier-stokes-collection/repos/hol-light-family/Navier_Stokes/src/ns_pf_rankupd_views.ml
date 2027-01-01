(* ========================================================================= *)
(* ns_pf_rankupd_views.ml: chart compatibility for the Section 8 mean fields *)
(* (paper Sec. 8.7), split off the Lemma 8.8 unit ns_pf_rankupd.ml for use   *)
(* by the step units:                                                        *)
(*  - band readings of a regular state (mean correction, covariances, g_r,   *)
(*    the full mean residual) are band views of global lifted fields;        *)
(*  - Y-means, radial moments and the radial operators T_e of band views are *)
(*    band views of physical integrals (YMEAN_VIEW, RMOM_VIEW, TE_VIEW);     *)
(*  - the band pressures (8.12) are the views of one global field            *)
(*    (PM_RECON, PM_STEP), pmean is linear on band functions;               *)
(*  - chart compatibility of the band defects (DEFECT_COMPAT);              *)
(*  - a field Z^2-periodic in every band torus at all points is Y-constant   *)
(*    (NS_PF_RANKUPD_D22_YCONST).                                            *)
(* ========================================================================= *)

needs "src/ns_sec69_base.ml";;
needs "src/ns_pf_meanfix.ml";;
needs "src/ns_pf_torus.ml";;
needs "src/ns_pf_stagebounds_l97.ml";;

prioritize_real();;

type_invention_error := true;;

(* ========================================================================= *)
(* Fragment f0: basic facts on the fixed data, the band charts of physical  *)
(* (z, t) points, the physical scale q, and the physical targets.            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Fixed facts: the reserved patch [m1, m2] lies strictly inside (Xa, Xb).   *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RANKUPD_FIXED = prove
 (`!c:ns69ctx. ns69_fixed c
    ==> &0 < ns69_h c /\ ns69_h c < &1 / &100 /\ &0 < ns69_Xa c /\
        ns69_Xa c < ns69_m1 c /\ ns69_m1 c < ns69_m2 c /\ ns69_m2 c < ns69_Xb c /\
        &0 < ns69_lam c /\ &0 < ns69_cpatch c`,
  GEN_TAC THEN REWRITE_TAC[ns69_fixed; ns_leading_profiles] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Band scales.                                                              *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RANKUPD_BQ_POS = prove
 (`!n. &0 < ns_bQ n`,
  GEN_TAC THEN REWRITE_TAC[ns_bQ] THEN MATCH_MP_TAC REAL_LT_INV THEN
  MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC);;

let NS_PF_RANKUPD_BQ_RPOW_POS = prove
 (`!n e. &0 < ns_bQ n rpow e`,
  SIMP_TAC[RPOW_POS_LT; NS_PF_RANKUPD_BQ_POS]);;

(* ------------------------------------------------------------------------- *)
(* The band-n chart (Z, T) of a physical point w = (z, t), the physical      *)
(* scale q(z, t) = q(z, 1 - t), and the (z, t) part of a meridional point.   *)
(* ------------------------------------------------------------------------- *)

let ns_pfru_zt = new_definition
 `ns_pfru_zt h n (w:real^2) =
    vector[w$1 / ns_bQ n rpow ns_dexp h; (&1 - w$2) / ns_bQ n]:real^2`;;

let ns_pfru_q = new_definition
 `ns_pfru_q h (w:real^2) = ns_q h (w$1) (&1 - w$2)`;;

let ns_pfru_mzt = new_definition
 `ns_pfru_mzt (m:real^3) = vector[m$2; m$3]:real^2`;;

(* The physical region covered by the bands n >= n0.                        *)
let ns_pfru_reg = new_definition
 `ns_pfru_reg h n0 = {w:real^2 | ?n. n0 <= n /\ ns_pfru_zt h n w IN ns_ztdom h}`;;

(* Band-n normalization of a physical target triple (P, J_theta, J_z):      *)
(* the defects (8.15) of band n carry the powers Q^(2A), Q^(2A - 3/2) and    *)
(* Q^(2A - 1) of the physical radial moments.                               *)
let ns_pfru_scale = new_definition
 `ns_pfru_scale h n (v:real^3) =
    vector[ns_bQ n rpow (&2 * ns_aexp h) * v$1;
           ns_bQ n rpow (&2 * ns_aexp h - &3 / &2) * v$2;
           ns_bQ n rpow (&2 * ns_aexp h - &1) * v$3]:real^3`;;

let NS_PF_RANKUPD_MZT_UNCHART = prove
 (`!h n x:real^3.
     ns_pfru_mzt (ns_unchart h n x) = vector[ns_bQ n rpow ns_dexp h * x$2; &1 - ns_bQ n * x$3]`,
  REWRITE_TAC[ns_pfru_mzt; ns_unchart; VECTOR_3]);;

(* The chart (Z, T) of the physical point of a chart point is its own (Z,T). *)
let NS_PF_RANKUPD_ZT_UNCHART = prove
 (`!h n x:real^3.
     ns_pfru_zt h n (ns_pfru_mzt (ns_unchart h n x)) = vector[x$2; x$3]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NS_PF_RANKUPD_MZT_UNCHART; ns_pfru_zt; VECTOR_2] THEN
  MP_TAC(SPECL [`n:num`; `ns_dexp h`] NS_PF_RANKUPD_BQ_RPOW_POS) THEN
  MP_TAC(SPEC `n:num` NS_PF_RANKUPD_BQ_POS) THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
  CONV_TAC REAL_FIELD);;

(* The physical scale at the physical point of a band-n chart point.         *)
let NS_PF_RANKUPD_Q_UNCHART = prove
 (`!h n x:real^3.
     &0 < h /\ h < &1 / &2 /\ &0 < x$3
     ==> ns_pfru_q h (ns_pfru_mzt (ns_unchart h n x)) = ns_bQ n * ns_qs h x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_pfru_q; NS_PF_RANKUPD_MZT_UNCHART; VECTOR_2; ns_qs; ns_dexp] THEN
  REWRITE_TAC[REAL_ARITH `&1 - (&1 - a) = a`] THEN
  MATCH_MP_TAC NS_PF_MEANFIX_Q_SIM THEN ASM_REWRITE_TAC[NS_PF_RANKUPD_BQ_POS]);;

print_string "NS_PF_RANKUPD_F0_LOADED\n";;

(* ========================================================================= *)
(* Fragment f1: a field that is Z^2-periodic in every band torus at all      *)
(* points is Y-constant.  If every band view of a global lifted field were   *)
(* Z^2-periodic in the band torus variable at ALL points, then, since the    *)
(* view of band n reads G at Y = Jg^(-clev n) H, G(m, .) would be invariant  *)
(* under the lattices Jg^(-clev n) Z^2 for all n >= n0.  Their union is      *)
(* dense (Jg^(-1) contracts the max norm by 3/7 and clev n is unbounded), so *)
(* G(m, .) is constant wherever it is continuous, i.e. on every band chart   *)
(* region.  This is why ns_mcls asks periodicity on the chart domain only.   *)
(* NS_PF_RANKUPD_D22_YCONST states this without reference to ns_mcls.        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The inverse covering matrix contracts the max norm by 3 / 7.              *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RANKUPD_JGINV_BOUND = prove
 (`!(y:real^2) B. abs(y$1) <= B /\ abs(y$2) <= B
     ==> abs((ns_Jginv y)$1) <= &3 / &7 * B /\ abs((ns_Jginv y)$2) <= &3 / &7 * B`,
  REWRITE_TAC[ns_Jginv; VECTOR_2] THEN REAL_ARITH_TAC);;

let NS_PF_RANKUPD_JIPOW_BOUND = prove
 (`!i (y:real^2) B. abs(y$1) <= B /\ abs(y$2) <= B
     ==> abs((ns_Jipow i y)$1) <= (&3 / &7) pow i * B /\
         abs((ns_Jipow i y)$2) <= (&3 / &7) pow i * B`,
  INDUCT_TAC THEN REWRITE_TAC[ns_Jipow; real_pow; REAL_MUL_LID] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`y:real^2`; `B:real`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o MATCH_MP NS_PF_RANKUPD_JGINV_BOUND) THEN REWRITE_TAC[REAL_MUL_ASSOC]);;

let NS_PF_RANKUPD_JGINV_SUB = prove
 (`!x y:real^2. ns_Jginv (x - y) = ns_Jginv x - ns_Jginv y`,
  REWRITE_TAC[ns_Jginv; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_SUB_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_PF_RANKUPD_JGINV_ADD = prove
 (`!x y:real^2. ns_Jginv (x + y) = ns_Jginv x + ns_Jginv y`,
  REWRITE_TAC[ns_Jginv; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_PF_RANKUPD_JIPOW_SUB = prove
 (`!i x y:real^2. ns_Jipow i (x - y) = ns_Jipow i x - ns_Jipow i y`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ns_Jipow; NS_PF_RANKUPD_JGINV_SUB]);;

let NS_PF_RANKUPD_JIPOW_ADD = prove
 (`!i x y:real^2. ns_Jipow i (x + y) = ns_Jipow i x + ns_Jipow i y`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ns_Jipow; NS_PF_RANKUPD_JGINV_ADD]);;

(* Jipow i commutes with Jg, hence Jipow i inverts Jpow i.                  *)
let NS_PF_RANKUPD_JIPOW_JG = prove
 (`!i y:real^2. ns_Jipow i (ns_Jg y) = ns_Jg (ns_Jipow i y)`,
  INDUCT_TAC THEN REWRITE_TAC[ns_Jipow] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[NS_PF_CLASSES_JPOW_JIPOW] THEN
  GEN_TAC THEN
  MP_TAC(CONJUNCT1 NS_PF_CLASSES_JPOW_JIPOW) THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `ns_Jg (ns_Jginv (ns_Jipow i (y:real^2)))` th)) THEN
  REWRITE_TAC[NS_PF_CLASSES_JPOW_JIPOW]);;

let NS_PF_RANKUPD_JIPOW_JPOW = prove
 (`!i y:real^2. ns_Jipow i (ns_Jpow i y) = y`,
  INDUCT_TAC THEN REWRITE_TAC[ns_Jipow; ns_Jpow] THEN
  ASM_REWRITE_TAC[NS_PF_RANKUPD_JIPOW_JG; NS_PF_CLASSES_JPOW_JIPOW]);;

(* ------------------------------------------------------------------------- *)
(* Density: Y + Jg^(-i) k approximates any Y' once (3/7)^i < d / 2.         *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RANKUPD_LATTICE_DENSE = prove
 (`!i d (y:real^2) y'. &2 * (&3 / &7) pow i < d
     ==> ?k. ns_zvec k /\ norm(y + ns_Jipow i k - y') < d`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `v = ns_Jpow i (y' - y:real^2)` THEN
  EXISTS_TAC `vector[floor((v:real^2)$1); floor(v$2)]:real^2` THEN
  REWRITE_TAC[ns_zvec; VECTOR_2; FLOOR] THEN
  SUBGOAL_THEN `y + ns_Jipow i (vector[floor((v:real^2)$1); floor(v$2)]) - y' =
                ns_Jipow i (vector[floor(v$1); floor(v$2)] - v)` SUBST1_TAC THENL
   [REWRITE_TAC[NS_PF_RANKUPD_JIPOW_SUB] THEN EXPAND_TAC "v" THEN
    REWRITE_TAC[NS_PF_RANKUPD_JIPOW_JPOW] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`i:num`; `vector[floor((v:real^2)$1); floor(v$2)] - v:real^2`; `&1`]
    NS_PF_RANKUPD_JIPOW_BOUND) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[VECTOR_SUB_COMPONENT; VECTOR_2] THEN
    MP_TAC(SPEC `(v:real^2)$1` FLOOR) THEN MP_TAC(SPEC `(v:real^2)$2` FLOOR) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `sum(1..dimindex(:2)) (\j. abs((ns_Jipow i (vector[floor((v:real^2)$1); floor(v$2)] - v))$j))` THEN
  REWRITE_TAC[NORM_LE_L1; DIMINDEX_2] THEN
  CONV_TAC(ONCE_DEPTH_CONV NUMSEG_CONV) THEN
  SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY; ARITH] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The levels clev n are unbounded: 2^m >= m^3 (m >= 10) and the floor-log   *)
(* characterization of ilev for m with Q_m^(-1-h) / S_m >= 1.                *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RANKUPD_POW2_CUBE = prove
 (`!m. 10 <= m ==> &m pow 3 <= &2 pow m`,
  INDUCT_TAC THENL [ARITH_TAC; ALL_TAC] THEN DISCH_TAC THEN
  ASM_CASES_TAC `m = 9` THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN
                               CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `10 <= m` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_SUC; real_pow] THEN
  SUBGOAL_THEN `&10 <= &m` ASSUME_TAC THENL [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (&m - &10) * &m pow 2 /\ &0 <= (&m - &10) * &m` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
    REWRITE_TAC[REAL_LE_POW_2; REAL_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let NS_PF_RANKUPD_LEVEL_RATIO = prove
 (`!h m. &0 < h /\ 10 <= m ==> &m <= ns_bQ m rpow (--(&1 + h)) / ns_bS m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bQ; ns_bS; RPOW_INV; RPOW_NEG; REAL_INV_INV] THEN
  SUBGOAL_THEN `&0 < &m` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &m pow 2` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 pow m` THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM(CONJUNCT2 real_pow)] THEN
    SUBGOAL_THEN `SUC 2 = 3` SUBST1_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[NS_PF_RANKUPD_POW2_CUBE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= &2 pow m` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE_1 THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&2 pow m = (&2 pow m) rpow &1` (fun th -> GEN_REWRITE_TAC LAND_CONV [th]) THENL
   [REWRITE_TAC[RPOW_POW; REAL_POW_1]; ALL_TAC] THEN
  MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC);;

let NS_PF_RANKUPD_TG_GT1 = prove
 (`&1 < ns_Tg`,
  REWRITE_TAC[ns_Tg] THEN MP_TAC(SPEC `&2` SQRT_POS_LE) THEN REAL_ARITH_TAC);;

let NS_PF_RANKUPD_ILEV_GENUINE = prove
 (`!h n. &1 <= ns_bQ n rpow (--(&1 + h)) / ns_bS n
         ==> ns_Tg pow (ns_ilev h n) <= ns_bQ n rpow (--(&1 + h)) / ns_bS n /\
             ns_bQ n rpow (--(&1 + h)) / ns_bS n < ns_Tg pow (SUC(ns_ilev h n))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_ilev] THEN
  CONV_TAC SELECT_CONV THEN MATCH_MP_TAC NS_PF_MEANFIX_FLOORLOG THEN
  ASM_REWRITE_TAC[NS_PF_RANKUPD_TG_GT1]);;

let NS_PF_RANKUPD_CLEV_UNBOUNDED = prove
 (`!h n0 M. &0 < h ==> ?n. n0 <= n /\ M <= ns_clev h n`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `ns_Tg pow M` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `K:num`) THEN
  EXISTS_TAC `n0 + K + 12` THEN REWRITE_TAC[ns_clev; LE_ADD] THEN
  ABBREV_TAC `m = (n0 + K + 12) - 2` THEN
  SUBGOAL_THEN `10 <= m /\ K <= m` STRIP_ASSUME_TAC THENL [EXPAND_TAC "m" THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `m:num`] NS_PF_RANKUPD_LEVEL_RATIO) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `m:num`] NS_PF_RANKUPD_ILEV_GENUINE) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&m` THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN
  REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_Tg pow (SUC(ns_ilev h m)) <= ns_Tg pow M` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL
     [MP_TAC NS_PF_RANKUPD_TG_GT1 THEN REAL_ARITH_TAC; ASM_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&K <= &m` ASSUME_TAC THENL [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Charts are inverted by uncharts.                                          *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RANKUPD_UNCHART_CHART = prove
 (`!h n m:real^3. ns_unchart h n (ns_chart h n m) = m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_unchart; ns_chart; VECTOR_3] THEN
  SUBGOAL_THEN `~(sqrt(ns_bQ n) = &0) /\ ~(ns_bQ n rpow ns_dexp h = &0) /\ ~(ns_bQ n = &0)`
    STRIP_ASSUME_TAC THENL
   [SIMP_TAC[REAL_LT_IMP_NZ; SQRT_POS_LT; NS_PF_RANKUPD_BQ_POS; NS_PF_RANKUPD_BQ_RPOW_POS];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_ARITH `&1 - (&1 - a) = a`] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3]);;

(* ------------------------------------------------------------------------- *)
(* Y-constancy: if every band view n >= n0 of G is smooth on ldom and        *)
(* Z^2-periodic at all points, then G(m, .) is constant at every             *)
(* m = unchart_n x with x in the chart domain.                               *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RANKUPD_D22_YCONST = prove
 (`!h n0 a (G:real^(3,2)finite_sum->real^N) n x y y'.
     &0 < h /\
     (!n. n0 <= n ==> smooth_map_on (ns_ldom h) (ns_view h n a G) /\ ns_zper (ns_view h n a G)) /\
     n0 <= n /\ x IN ns_cdom h
     ==> G(pastecart (ns_unchart h n x) y) = G(pastecart (ns_unchart h n x) y')`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "views")
    STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `m = ns_unchart h n x` THEN
  SUBGOAL_THEN `!n' (Y:real^2) k. n0 <= n' /\ ns_zvec k
                  ==> (G:real^(3,2)finite_sum->real^N) (pastecart m (Y + ns_Jipow (ns_clev h n') k)) =
                      G(pastecart m Y)` (LABEL_TAC "inv") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "views" (MP_TAC o CONJUNCT2 o C MATCH_MP (ASSUME `n0 <= n':num`)) THEN
    REWRITE_TAC[ns_zper] THEN
    DISCH_THEN(MP_TAC o SPECL [`pastecart (ns_chart h n' m) (ns_Jpow (ns_clev h n') Y)`; `k:real^2`]) THEN
    ASM_REWRITE_TAC[ns_view; ns_tshift; FSTCART_PASTECART; SNDCART_PASTECART;
                    NS_PF_RANKUPD_UNCHART_CHART; NS_PF_RANKUPD_JIPOW_ADD; NS_PF_RANKUPD_JIPOW_JPOW] THEN
    REWRITE_TAC[VECTOR_MUL_LCANCEL] THEN
    MP_TAC(SPECL [`n':num`; `a:real`] NS_PF_RANKUPD_BQ_RPOW_POS) THEN
    MESON_TAC[REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\Y. (G:real^(3,2)finite_sum->real^N) (pastecart m Y)) continuous_on (:real^2)`
    ASSUME_TAC THENL
   [USE_THEN "views" (MP_TAC o MATCH_MP SMOOTH_MAP_ON_CONTINUOUS_ON o CONJUNCT1 o
                      C MATCH_MP (ASSUME `n0 <= n:num`)) THEN DISCH_TAC THEN
    SUBGOAL_THEN `(\Y. (G:real^(3,2)finite_sum->real^N) (pastecart m Y)) =
                  (\Y. inv(ns_bQ n rpow a) % ns_view h n a G (pastecart x Y)) o ns_Jpow (ns_clev h n)`
      SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_view; FSTCART_PASTECART; SNDCART_PASTECART;
                  NS_PF_RANKUPD_JIPOW_JPOW; VECTOR_MUL_ASSOC] THEN
      ASM_SIMP_TAC[REAL_MUL_LINV; NS_PF_RANKUPD_BQ_RPOW_POS; REAL_LT_IMP_NZ; VECTOR_MUL_LID];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
    SIMP_TAC[LINEAR_CONTINUOUS_ON; NS_PF_CLASSES_JPOW_LINEAR] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^2)` THEN
    REWRITE_TAC[SUBSET_UNIV] THEN MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN
    SUBGOAL_THEN `(\Y:real^2. ns_view h n a (G:real^(3,2)finite_sum->real^N) (pastecart x Y)) =
                  ns_view h n a G o (\Y. pastecart x Y)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
      REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `ns_ldom h` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ns_ldom; IN_ELIM_THM; FSTCART_PASTECART] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[DIST_NZ; REAL_LT_REFL]
    `(!e. &0 < e ==> dist((G:real^(3,2)finite_sum->real^N) (pastecart m y), G(pastecart m y')) < e)
     ==> G(pastecart m y) = G(pastecart m y')`) THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\Y. (G:real^(3,2)finite_sum->real^N) (pastecart m Y)`; `(:real^2)`]
    CONTINUOUS_ON_EQ_CONTINUOUS_AT) THEN
  REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `y':real^2`) THEN
  REWRITE_TAC[continuous_at; BETA_THM] THEN DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`&3 / &7`; `d / &2`] REAL_ARCH_POW_INV) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `i0:num`) THEN
  MP_TAC(SPECL [`h:real`; `n0:num`; `i0:num`] NS_PF_RANKUPD_CLEV_UNBOUNDED) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `n':num` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`ns_clev h n'`; `d:real`; `y:real^2`; `y':real^2`] NS_PF_RANKUPD_LATTICE_DENSE) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `&2 * (&3 / &7) pow i0` THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
    MATCH_MP_TAC REAL_POW_MONO_INV THEN ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:real^2` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y + ns_Jipow (ns_clev h n') k:real^2`) THEN
  ASM_REWRITE_TAC[dist] THEN
  USE_THEN "inv" (fun th -> SIMP_TAC[th; ASSUME `n0 <= n':num`; ASSUME `ns_zvec k`]) THEN
  ASM_REWRITE_TAC[dist; VECTOR_ARITH `((y:real^2) + a) - b = y + a - b`]);;

print_string "NS_PF_RANKUPD_F1_LOADED\n";;

(* ========================================================================= *)
(* Fragment f4: the realization (8.14) of an azimuthal stream potential.     *)
(* For a lifted scalar F that is Y-independent and smooth off the axis, the  *)
(* graph curl of the lifted Cartesian potential F(r, z, t) e_theta is        *)
(* (-d_z F) e_r + (d_r F + F / r) e_z: radial component -d_z F, no swirl,    *)
(* axial component (1/r) d_r (r F).                                          *)
(* ========================================================================= *)

(* A Y-independent lifted field has no graph term in its graph curl.        *)
let NS_PF_RANKUPD_GCURL_YCONST = prove
 (`!h (A:real^(3,1)finite_sum->real^2->real^3) z y.
     (!y'. A z y' = A z y) ==> ns_gcurl h A z y = ns_curl (\w. A w y) z`,
  REPEAT GEN_TAC THEN DISCH_THEN(LABEL_TAC "yc") THEN
  SUBGOAL_THEN `!v. frechet_derivative ((A:real^(3,1)finite_sum->real^2->real^3) z) (at y) v = vec 0`
    (LABEL_TAC "fd") THENL
   [SUBGOAL_THEN `(A:real^(3,1)finite_sum->real^2->real^3) z = (\y'. A z y)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN USE_THEN "yc" MATCH_ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[FRECHET_DERIVATIVE_CONST_AT];
    ALL_TAC] THEN
  REWRITE_TAC[ns_gcurl; ns_curl; ns_gpartial] THEN
  USE_THEN "fd" (fun th -> REWRITE_TAC[th; VECTOR_ADD_RID]));;

(* ------------------------------------------------------------------------- *)
(* The meridional map m(z) = (r, z, t) off the axis.                         *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RANKUPD_SQRT_LINE = prove
 (`!a b. &0 < a pow 2 + b
     ==> ((\s. sqrt((a + s) pow 2 + b)) has_real_derivative (a / sqrt(a pow 2 + b)))
         (atreal (&0))`,
  REPEAT STRIP_TAC THEN REAL_DIFF_TAC THEN
  REWRITE_TAC[REAL_ADD_RID; REAL_ADD_LID] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[REAL_POW_1; REAL_MUL_RID] THEN
  SUBGOAL_THEN `&0 < sqrt(a pow 2 + b)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT]; ASM_REWRITE_TAC[]] THEN
  UNDISCH_TAC `&0 < sqrt(a pow 2 + b)` THEN
  ABBREV_TAC `sq = sqrt(a pow 2 + b)` THEN CONV_TAC REAL_FIELD);;

let NS_PF_RANKUPD_MER_SMOOTH = prove
 (`smooth_map_on {z:real^(3,1)finite_sum | &0 < ns_rr2 z} ns_mer`,
  SUBGOAL_THEN `ns_mer = (\z:real^(3,1)finite_sum.
                  vector[sqrt(ns_rr2 z); fstcart z$3; drop(sndcart z)])` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_mer]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_SB_SMOOTH_VECTOR3 THEN
  REWRITE_TAC[NS_FL_OPEN_RR2_POS; NS_PF_GRAPH_SQRT_SMOOTH] THEN
  SIMP_TAC[NS_FL_OPEN_RR2_POS; NS_PF_SB_SMOOTH_FST_COMP; LIFT_DROP; ETA_AX] THEN
  REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN THEN
  REWRITE_TAC[NS_FL_OPEN_RR2_POS; LINEAR_SNDCART]);;

let NS_PF_RANKUPD_MER_DIFF = prove
 (`!z:real^(3,1)finite_sum. &0 < ns_rr2 z ==> ns_mer differentiable at z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
  EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < ns_rr2 z}` THEN
  ASM_REWRITE_TAC[NS_FL_OPEN_RR2_POS; NS_PF_RANKUPD_MER_SMOOTH; IN_ELIM_THM]);;

let NS_PF_RANKUPD_SQRT_RR2_PD = prove
 (`!(z:real^(3,1)finite_sum) i.
     &0 < ns_rr2 z
     ==> partial_derivative i (\x. lift(sqrt(ns_rr2 x))) z =
         lift(if i = 1 \/ i = 2 then fstcart z$i / sqrt(ns_rr2 z) else &0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_SIM_PD_LINE THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `{x:real^(3,1)finite_sum | &0 < ns_rr2 x}` THEN
    ASM_REWRITE_TAC[NS_FL_OPEN_RR2_POS; NS_PF_GRAPH_SQRT_SMOOTH; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[LIFT_DROP] THEN
  ASM_CASES_TAC `i = 1 \/ i = 2` THEN ASM_REWRITE_TAC[] THENL
   [FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC) THEN
    REWRITE_TAC[NS_SIM_LINE_FORMS; ARITH] THENL
     [SUBGOAL_THEN `ns_rr2 (z:real^(3,1)finite_sum) = fstcart z$1 pow 2 + fstcart z$2 pow 2`
        (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
       [REWRITE_TAC[ns_rr2]; ALL_TAC] THEN
      MATCH_MP_TAC NS_PF_RANKUPD_SQRT_LINE THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `ns_rr2 (z:real^(3,1)finite_sum) = fstcart z$2 pow 2 + fstcart z$1 pow 2`
        (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]) THEN REWRITE_TAC[th]) THENL
       [REWRITE_TAC[ns_rr2] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      ONCE_REWRITE_TAC[REAL_ADD_SYM] THEN
      MP_TAC(SPECL [`fstcart(z:real^(3,1)finite_sum)$2`; `fstcart(z:real^(3,1)finite_sum)$1 pow 2`]
        NS_PF_RANKUPD_SQRT_LINE) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[REAL_ADD_SYM]];
    ASM_SIMP_TAC[NS_PF_GRAPH_RR2_LINE0; HAS_REAL_DERIVATIVE_CONST]]);;

let NS_PF_RANKUPD_FST_LINE = prove
 (`!(z:real^(3,1)finite_sum) s i k.
     1 <= i /\ i <= 3 /\ 1 <= k /\ k <= 3
     ==> fstcart(z + s % basis i)$k = fstcart z$k + (if k = i then s else &0)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[FSTCART_ADD; FSTCART_CMUL; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
               NS_SIM_BASIS_SPACE; BASIS_COMPONENT; DIMINDEX_3] THEN
  COND_CASES_TAC THEN REAL_ARITH_TAC);;

let NS_PF_RANKUPD_MER_PD = prove
 (`!z:real^(3,1)finite_sum.
     &0 < ns_rr2 z
     ==> partial_derivative 1 ns_mer z = (fstcart z$1 / sqrt(ns_rr2 z)) % basis 1 /\
         partial_derivative 2 ns_mer z = (fstcart z$2 / sqrt(ns_rr2 z)) % basis 1 /\
         partial_derivative 3 ns_mer z = basis 2 /\
         partial_derivative 4 ns_mer z = basis 3`,
  GEN_TAC THEN DISCH_TAC THEN
  (SUBGOAL_THEN `!i k. partial_derivative i ns_mer (z:real^(3,1)finite_sum)$k =
                       drop(partial_derivative i (\w. lift(ns_mer w$k)) z)`
     (fun th -> REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; th]) THENL
    [ASM_SIMP_TAC[PARTIAL_DERIVATIVE_COMPONENT; NS_PF_RANKUPD_MER_DIFF; LIFT_DROP]; ALL_TAC]) THEN
  REWRITE_TAC[ns_mer; VECTOR_3; LIFT_DROP; ETA_AX] THEN
  ASM_SIMP_TAC[NS_PF_RANKUPD_SQRT_RR2_PD; LIFT_DROP; NS_PF_GRAPH_SNDCART_PD] THEN
  SIMP_TAC[PARTIAL_DERIVATIVE_LINEAR; NS_PF_SB_SMOOTH_FST_COMP] THEN
  SUBGOAL_THEN `linear (\w:real^(3,1)finite_sum. lift(fstcart w$3))` ASSUME_TAC THENL
   [REWRITE_TAC[linear; FSTCART_ADD; FSTCART_CMUL; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                LIFT_ADD; LIFT_CMUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_LINEAR; LIFT_DROP] THEN
  SIMP_TAC[NS_SIM_BASIS_SPACE; NS_SIM_BASIS_TIME; ARITH; VEC_COMPONENT; BASIS_COMPONENT; DIMINDEX_3;
           VECTOR_MUL_COMPONENT; DROP_VEC; LIFT_NUM] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_MUL_RID; REAL_MUL_RZERO]);;

print_string "NS_PF_RANKUPD_F4A_LOADED\n";;

print_string "NS_PF_RANKUPD_F4_LOADED\n";;

(* ========================================================================= *)
(* Fragment f5: joint smoothness of the lifted state fields on the region    *)
(* OM = {w = (z, y) | r(z) > 0, t < 1, q(z) < 4 Q_n0} that contains every   *)
(* chart reading of a band n >= n0 (ns_st_regular gives the                  *)
(* mean fields on ns_creg; the waves are smooth there by                     *)
(* NS_PF_SB_WAVE_FIELD_LIFT_SMOOTH).  Used to make the angular means of the  *)
(* band readings genuine (integrable) and hence views of global fields.     *)
(* ========================================================================= *)

let ns_pfru_om = new_definition
 `ns_pfru_om (c:ns69ctx) (g:ns69geo) =
    {w:real^((3,1)finite_sum,2)finite_sum |
       &0 < ns_rr2 (fstcart w) /\
       fstcart w IN ns_local_domain (ns69_h c) (&4 * ns_bQ (ns69g_n0 g))}`;;

let NS_PF_RANKUPD_OM_OPEN = prove
 (`!(c:ns69ctx) g. ns69_fixed c ==> open (ns_pfru_om c g)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  REWRITE_TAC[ns_pfru_om] THEN MATCH_MP_TAC NS_PF_SB_OPEN_LIFT THEN ASM_REWRITE_TAC[]);;

let NS_PF_RANKUPD_BASE_SMOOTH = prove
 (`!c:ns69ctx. ns69_fixed c
    ==> smooth_map_on {z | drop(sndcart z) < &1} (ns69_AB c) /\
        smooth_map_on {z | drop(sndcart z) < &1} (ns69_BB c) /\
        smooth_map_on {z | drop(sndcart z) < &1} (ns69_pB c) /\
        smooth_map_on {z | drop(sndcart z) < &1} (ns69_EB c)`,
  GEN_TAC THEN REWRITE_TAC[ns69_fixed; ns_base_field] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* The lifting map w = (z, y) |-> (m(z), y) into the lifted global space.    *)
let NS_PF_RANKUPD_LIFTMAP_SMOOTH = prove
 (`smooth_map_on {w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w)}
                 (\w. pastecart (ns_mer (fstcart w)) (sndcart w))`,
  MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN REWRITE_TAC[NS_PF_GRAPH_OPEN_FST] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `(\w:real^((3,1)finite_sum,2)finite_sum. ns_mer (fstcart w)) = ns_mer o fstcart`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < ns_rr2 z}` THEN
    REWRITE_TAC[NS_PF_GRAPH_OPEN_FST; NS_FL_OPEN_RR2_POS; NS_PF_RANKUPD_MER_SMOOTH] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN THEN
    REWRITE_TAC[NS_PF_GRAPH_OPEN_FST; LINEAR_FSTCART];
    REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN THEN
    REWRITE_TAC[NS_PF_GRAPH_OPEN_FST; LINEAR_SNDCART]]);;

let NS_PF_RANKUPD_LIFTMAP_CREG = prove
 (`!(c:ns69ctx) g w. w IN ns_pfru_om c g
     ==> pastecart (ns_mer (fstcart w)) (sndcart w) IN ns_creg c g`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_pfru_om; ns_creg; ns_local_domain; IN_ELIM_THM; FSTCART_PASTECART] THEN
  REWRITE_TAC[ns_mer; VECTOR_3; ns_qq] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SQRT_POS_LT]);;

(* The physical scale q(z, 1 - t) of lifted global points, and ns_creg.     *)
let NS_PF_RANKUPD_OPEN_FSTPRE = prove
 (`!t:real^3->bool. open t ==> open {p:real^(3,2)finite_sum | fstcart p IN t}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`fstcart:real^(3,2)finite_sum->real^3`; `(:real^(3,2)finite_sum)`; `t:real^3->bool`]
    CONTINUOUS_OPEN_PREIMAGE) THEN
  ASM_SIMP_TAC[OPEN_UNIV; LINEAR_CONTINUOUS_ON; LINEAR_FSTCART; IN_UNIV]);;

let NS_PF_RANKUPD_QPHYS_SMOOTH = prove
 (`!h. &0 < h /\ h < &1 / &2
       ==> smooth_map_on {p:real^(3,2)finite_sum | (fstcart p)$3 < &1}
             (\p. lift(ns_q h ((fstcart p)$2) (&1 - (fstcart p)$3)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `open {p:real^(3,2)finite_sum | (fstcart p)$3 < &1}` ASSUME_TAC THENL
   [MP_TAC(SPEC `{x:real^3 | x$3 < &1}` NS_PF_RANKUPD_OPEN_FSTPRE) THEN
    REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\p:real^(3,2)finite_sum. lift(ns_q h ((fstcart p)$2) (&1 - (fstcart p)$3))) =
                (\w:real^2. lift(ns_q h (w$1) (w$2))) o
                (\p. vector[(fstcart p)$2; &1 - (fstcart p)$3])` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; VECTOR_2]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `{w:real^2 | &0 < w$2}` THEN
  SUBGOAL_THEN `open {w:real^2 | &0 < w$2}` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]; ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (\p:real^(3,2)finite_sum. vector[(fstcart p)$2; &1 - (fstcart p)$3]:real^2)
                  {p | (fstcart p)$3 < &1} SUBSET {w:real^2 | &0 < w$2}` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; VECTOR_2] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {p:real^(3,2)finite_sum | (fstcart p)$3 < &1}
                  (\p. vector[(fstcart p)$2; &1 - (fstcart p)$3]:real^2)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_SMOOTH_VECTOR2 THEN
    ASM_SIMP_TAC[NS_PF_SB_SMOOTH_FST_COMP] THEN
    MATCH_MP_TAC NS_PF_SB_SM_SUB THEN ASM_SIMP_TAC[NS_PF_SB_SMOOTH_FST_COMP; NS_PF_SB_SM_CONST];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_Q_SMOOTH_2D]);;

let NS_PF_RANKUPD_CREG_OPEN = prove
 (`!(c:ns69ctx) g. ns69_fixed c ==> open (ns_creg c g)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  ABBREV_TAC `S = {p:real^(3,2)finite_sum | fstcart p IN {x:real^3 | &0 < x$1} INTER {x | x$3 < &1}}` THEN
  SUBGOAL_THEN `open (S:real^(3,2)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC NS_PF_RANKUPD_OPEN_FSTPRE THEN
    MATCH_MP_TAC OPEN_INTER THEN
    REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_creg c g =
                {p | p IN S /\ lift(ns_q (ns69_h c) ((fstcart p)$2) (&1 - (fstcart p)$3)) IN
                               {y:real^1 | y$1 < &4 * ns_bQ (ns69g_n0 g)}}` SUBST1_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[ns_creg; EXTENSION; IN_ELIM_THM; IN_INTER] THEN
    REWRITE_TAC[GSYM drop; LIFT_DROP] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
  ASM_REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
  EXISTS_TAC `{p:real^(3,2)finite_sum | (fstcart p)$3 < &1}` THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON; NS_PF_RANKUPD_QPHYS_SMOOTH] THEN
  EXPAND_TAC "S" THEN SET_TAC[]);;

(* A mean field smooth on ns_creg, lifted, and its azimuthal Cartesian form. *)
let NS_PF_RANKUPD_MEAN_LIFT = prove
 (`!(c:ns69ctx) g (G:real^(3,2)finite_sum->real^N).
     ns69_fixed c /\ smooth_map_on (ns_creg c g) G
     ==> smooth_map_on (ns_pfru_om c g) (\w. G(pastecart (ns_mer (fstcart w)) (sndcart w)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\w:real^((3,1)finite_sum,2)finite_sum. (G:real^(3,2)finite_sum->real^N)
                   (pastecart (ns_mer (fstcart w)) (sndcart w))) =
                G o (\w. pastecart (ns_mer (fstcart w)) (sndcart w))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_creg c g` THEN
  ASM_SIMP_TAC[NS_PF_RANKUPD_OM_OPEN] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[NS_PF_RANKUPD_CREG_OPEN]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; NS_PF_RANKUPD_LIFTMAP_CREG]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
  EXISTS_TAC `{w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w)}` THEN
  REWRITE_TAC[NS_PF_RANKUPD_LIFTMAP_SMOOTH] THEN
  REWRITE_TAC[SUBSET; ns_pfru_om; IN_ELIM_THM] THEN MESON_TAC[]);;

let NS_PF_RANKUPD_FST_LINEAR_SMOOTH = prove
 (`!s. open s ==> smooth_map_on s (fstcart:real^((3,1)finite_sum,2)finite_sum->real^(3,1)finite_sum)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN THEN ASM_REWRITE_TAC[LINEAR_FSTCART]);;

(* Fields of the space-time point only, smooth for t < 1 (the base).         *)
let NS_PF_RANKUPD_T1_LIFT = prove
 (`!(c:ns69ctx) g (B:real^(3,1)finite_sum->real^N).
     ns69_fixed c /\ smooth_map_on {z | drop(sndcart z) < &1} B
     ==> smooth_map_on (ns_pfru_om c g) (\w. B(fstcart w))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\w:real^((3,1)finite_sum,2)finite_sum. (B:real^(3,1)finite_sum->real^N) (fstcart w)) =
                B o fstcart` SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
  EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
  ASM_SIMP_TAC[NS_PF_RANKUPD_OM_OPEN; NS_PF_SB_OPEN_T1; NS_PF_RANKUPD_FST_LINEAR_SMOOTH] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ns_pfru_om; ns_local_domain; IN_ELIM_THM] THEN MESON_TAC[]);;

let NS_PF_RANKUPD_ETH_LIFT = prove
 (`!(c:ns69ctx) g. ns69_fixed c
     ==> smooth_map_on (ns_pfru_om c g) (\w. ns_eth (fstcart (fstcart w)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\w:real^((3,1)finite_sum,2)finite_sum. ns_eth (fstcart (fstcart w))) =
                (\z. ns_eth (fstcart z)) o fstcart` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
  EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < ns_rr2 z}` THEN
  ASM_SIMP_TAC[NS_PF_RANKUPD_OM_OPEN; NS_FL_OPEN_RR2_POS; NS_PF_RANKUPD_FST_LINEAR_SMOOTH;
               NS_PF_SB_ETH_SMOOTH] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ns_pfru_om; IN_ELIM_THM] THEN MESON_TAC[]);;

(* The azimuthal Cartesian form G e_theta of a mean field smooth on creg.    *)
let NS_PF_RANKUPD_MEAN_ETH_LIFT = prove
 (`!(c:ns69ctx) g (G:real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ smooth_map_on (ns_creg c g) G
     ==> smooth_map_on (ns_pfru_om c g)
           (\w. drop(G(pastecart (ns_mer (fstcart w)) (sndcart w))) % ns_eth (fstcart (fstcart w)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
  ASM_SIMP_TAC[NS_PF_RANKUPD_OM_OPEN; NS_PF_RANKUPD_MEAN_LIFT; NS_PF_RANKUPD_ETH_LIFT]);;

(* The lifted potential, velocity and pressure of a regular state.          *)
let NS_PF_RANKUPD_STPOT_SMOOTH = prove
 (`!(c:ns69ctx) g us Hs wpot wpr Psi vth pm.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm
     ==> smooth_map_on (ns_pfru_om c g)
           (\w. ns_st_pot c g us Hs wpot Psi (fstcart w) (sndcart w))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns69_setup; ns_st_regular] THEN
  REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RANKUPD_BASE_SMOOTH) THEN
  REWRITE_TAC[ns_st_pot] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[NS_PF_RANKUPD_OM_OPEN] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_RANKUPD_T1_LIFT THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[NS_PF_RANKUPD_OM_OPEN] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ns_wave_pot; ns_pfru_om] THEN
    MATCH_MP_TAC NS_PF_SB_WAVE_FIELD_LIFT_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `&0`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_RANKUPD_MEAN_ETH_LIFT THEN ASM_REWRITE_TAC[]]);;

let NS_PF_RANKUPD_STVEL_SMOOTH = prove
 (`!(c:ns69ctx) g us Hs wpot wpr Psi vth pm.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm
     ==> smooth_map_on (ns_pfru_om c g)
           (\w. ns_st_vel c g us Hs wpot Psi vth (fstcart w) (sndcart w))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(MATCH_MP NS_PF_RANKUPD_STPOT_SMOOTH (CONJ (ASSUME `ns69_setup c g us`)
    (ASSUME `ns_st_regular c g us Hs wpot wpr Psi vth pm`))) THEN DISCH_TAC THEN
  UNDISCH_TAC `ns69_setup c g us` THEN UNDISCH_TAC `ns_st_regular c g us Hs wpot wpr Psi vth pm` THEN
  REWRITE_TAC[ns69_setup; ns_st_regular] THEN
  REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RANKUPD_BASE_SMOOTH) THEN
  SUBGOAL_THEN `!i. smooth_map_on (ns_pfru_om c g)
                      (\w. ns_gpartial (ns69_h c) i (ns_st_pot c g us Hs wpot Psi) (fstcart w) (sndcart w))`
    ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`ns69_h c`; `ns_st_pot c g us Hs wpot Psi`; `i:num`; `ns_pfru_om c g`]
      NS_PF_GRAPH_GPARTIAL_SMOOTH_ON) THEN
    ASM_SIMP_TAC[NS_PF_RANKUPD_OM_OPEN] THEN
    SUBGOAL_THEN `ns_pfru_om c g INTER {w | &0 < ns_rr2 (fstcart w)} = ns_pfru_om c g`
      (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[ns_pfru_om] THEN SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_st_vel] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[NS_PF_RANKUPD_OM_OPEN] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ns_gcurl] THEN MATCH_MP_TAC NS_PF_SB_SMOOTH_VECTOR3 THEN
    ASM_SIMP_TAC[NS_PF_RANKUPD_OM_OPEN] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_PF_SB_SM_SUB THEN
    ASM_SIMP_TAC[NS_PF_RANKUPD_OM_OPEN] THEN CONJ_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_SIMP_TAC[NS_PF_RANKUPD_OM_OPEN];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[NS_PF_RANKUPD_OM_OPEN] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_RANKUPD_T1_LIFT THEN ASM_REWRITE_TAC[ETA_AX];
    MATCH_MP_TAC NS_PF_RANKUPD_MEAN_ETH_LIFT THEN ASM_REWRITE_TAC[]]);;

let NS_PF_RANKUPD_STPR_SMOOTH = prove
 (`!(c:ns69ctx) g us Hs wpot wpr Psi vth pm pm0.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     smooth_map_on (ns_creg c g) pm0
     ==> smooth_map_on (ns_pfru_om c g)
           (\w. ns_st_pr c g us Hs wpr pm0 (fstcart w) (sndcart w))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns69_setup; ns_st_regular] THEN
  REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RANKUPD_BASE_SMOOTH) THEN
  REWRITE_TAC[ns_st_pr] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[NS_PF_RANKUPD_OM_OPEN] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_RANKUPD_T1_LIFT THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[NS_PF_RANKUPD_OM_OPEN] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_RANKUPD_MEAN_LIFT THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ns_pfru_om] THEN MATCH_MP_TAC NS_PF_SB_WAVE_PR_LIFT_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `&0`] THEN ASM_REWRITE_TAC[]]);;

(* Graph partials of a jointly smooth field are jointly smooth on OM.        *)
let NS_PF_RANKUPD_GPARTIAL_OM = prove
 (`!(c:ns69ctx) g h i (U:real^(3,1)finite_sum->real^2->real^N).
     ns69_fixed c /\ smooth_map_on (ns_pfru_om c g) (\w. U (fstcart w) (sndcart w))
     ==> smooth_map_on (ns_pfru_om c g) (\w. ns_gpartial h i U (fstcart w) (sndcart w))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `U:real^(3,1)finite_sum->real^2->real^N`; `i:num`; `ns_pfru_om c g`]
    NS_PF_GRAPH_GPARTIAL_SMOOTH_ON) THEN
  ASM_SIMP_TAC[NS_PF_RANKUPD_OM_OPEN] THEN
  SUBGOAL_THEN `ns_pfru_om c g INTER {w | &0 < ns_rr2 (fstcart w)} = ns_pfru_om c g`
    (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[ns_pfru_om] THEN SET_TAC[]);;

let NS_PF_RANKUPD_LAMBDA3_SMOOTH = prove
 (`!s (f:num->real^M->real). open s /\ (!i. smooth_map_on s (\x. lift(f i x)))
     ==> smooth_map_on s (\x. (lambda i. f i x):real^3)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x. (lambda i. (f:num->real^M->real) i x):real^3) =
                (\x. vector[f 1 x; f 2 x; f 3 x])` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_3; ARITH];
    MATCH_MP_TAC NS_PF_SB_SMOOTH_VECTOR3 THEN ASM_REWRITE_TAC[]]);;

let NS_PF_RANKUPD_STRES_SMOOTH = prove
 (`!(c:ns69ctx) g us Hs wpot wpr Psi vth pm pm0.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     smooth_map_on (ns_creg c g) pm0
     ==> smooth_map_on (ns_pfru_om c g)
           (\w. ns_st_res c g us Hs wpot wpr Psi vth pm0 (fstcart w) (sndcart w))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL
   [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RANKUPD_BASE_SMOOTH) THEN
  MP_TAC(MATCH_MP NS_PF_RANKUPD_STVEL_SMOOTH (CONJ (ASSUME `ns69_setup c g us`)
    (ASSUME `ns_st_regular c g us Hs wpot wpr Psi vth pm`))) THEN DISCH_TAC THEN
  MP_TAC(MATCH_MP NS_PF_RANKUPD_STPR_SMOOTH (CONJ (ASSUME `ns69_setup c g us`)
    (CONJ (ASSUME `ns_st_regular c g us Hs wpot wpr Psi vth pm`)
          (ASSUME `smooth_map_on (ns_creg c g) (pm0:real^(3,2)finite_sum->real^1)`)))) THEN
  DISCH_TAC THEN
  ABBREV_TAC `U = ns_st_vel c g us Hs wpot Psi vth` THEN
  ABBREV_TAC `P = ns_st_pr c g us Hs wpr pm0` THEN
  SUBGOAL_THEN `ns_st_res c g us Hs wpot wpr Psi vth pm0 =
                \z y. ns_gresidual (ns69_h c) U P z y - ns69_EB c z` SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["U"; "P"] THEN REWRITE_TAC[ns_st_res]; ALL_TAC] THEN
  REWRITE_TAC[ns_gresidual] THEN
  SUBGOAL_THEN `!i. smooth_map_on (ns_pfru_om c g)
                      (\w. ns_gpartial (ns69_h c) i (U:real^(3,1)finite_sum->real^2->real^3)
                              (fstcart w) (sndcart w)) /\
                    smooth_map_on (ns_pfru_om c g)
                      (\w. ns_gpartial (ns69_h c) i (ns_gpartial (ns69_h c) i U) (fstcart w) (sndcart w)) /\
                    smooth_map_on (ns_pfru_om c g)
                      (\w. ns_gpartial (ns69_h c) i (P:real^(3,1)finite_sum->real^2->real^1)
                              (fstcart w) (sndcart w))`
    ASSUME_TAC THENL
   [GEN_TAC THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_GPARTIAL_OM THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_RANKUPD_GPARTIAL_OM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `open (ns_pfru_om c g)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_RANKUPD_OM_OPEN]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC NS_PF_RANKUPD_T1_LIFT THEN ASM_REWRITE_TAC[ETA_AX]] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN BETA_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(\w:real^((3,1)finite_sum,2)finite_sum.
         (U:real^(3,1)finite_sum->real^2->real^3) (fstcart w) (sndcart w)$j %
         ns_gpartial (ns69_h c) j U (fstcart w) (sndcart w)) =
      (\w. drop(lift(U (fstcart w) (sndcart w)$j)) %
           ns_gpartial (ns69_h c) j U (fstcart w) (sndcart w))` SUBST1_TAC THENL
     [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_RANKUPD_LAMBDA3_SMOOTH THEN ASM_REWRITE_TAC[LIFT_DROP; ETA_AX]]);;

print_string "NS_PF_RANKUPD_F5_LOADED\n";;

(* ========================================================================= *)
(* Fragment f6: chart compatibility of Y-means (paper Sec. 8.7, Lemma 6.2).  *)
(* The band-n Y-mean of the band-n view of a global lifted field G is Q_n^a  *)
(* times the ABSOLUTE Y-mean of G, provided the slice H |-> G(m, Jg^(-i) H)  *)
(* is Z^2-periodic and continuous (both come from the class clause           *)
(* "zper on ldom, smooth on ldom").                                         *)
(* ========================================================================= *)

(* Absolute Y-mean of a global lifted field at a meridional point.          *)
let ns_pfru_amean = new_definition
 `ns_pfru_amean (G:real^(3,2)finite_sum->real^N) (m:real^3) =
    integral (interval[vec 0:real^2,vec 1]) (\Y. G(pastecart m Y))`;;

let NS_PF_RANKUPD_YMEAN_VIEW = prove
 (`!h n a (G:real^(3,2)finite_sum->real^N) x.
     (!H k. ns_zvec k
            ==> G(pastecart (ns_unchart h n x) (ns_Jipow (ns_clev h n) (H + k))) =
                G(pastecart (ns_unchart h n x) (ns_Jipow (ns_clev h n) H))) /\
     (\H. G(pastecart (ns_unchart h n x) (ns_Jipow (ns_clev h n) H))) continuous_on (:real^2)
     ==> ns_ymean (ns_view h n a G) x = ns_bQ n rpow a % ns_pfru_amean G (ns_unchart h n x)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "per") (LABEL_TAC "cont")) THEN
  ABBREV_TAC `f = \H. (G:real^(3,2)finite_sum->real^N) (pastecart (ns_unchart h n x)
                                                           (ns_Jipow (ns_clev h n) H))` THEN
  REWRITE_TAC[ns_ymean; ns_view; FSTCART_PASTECART; SNDCART_PASTECART; ns_pfru_amean] THEN
  SUBGOAL_THEN `(\y:real^2. ns_bQ n rpow a %
                   (G:real^(3,2)finite_sum->real^N) (pastecart (ns_unchart h n x)
                                                       (ns_Jipow (ns_clev h n) y))) =
                (\y. ns_bQ n rpow a % f y)` SUBST1_TAC THENL
   [EXPAND_TAC "f" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:real^2->real^N) continuous_on (:real^2)` ASSUME_TAC THENL
   [USE_THEN "cont" MP_TAC THEN EXPAND_TAC "f" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:real^2->real^N) integrable_on interval[vec 0,vec 1]` ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^2)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_CMUL] THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`f:real^2->real^N`; `ns_clev h n`] (CONJUNCT1 NS_LEMMA_6_2)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN EXPAND_TAC "f" THEN REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN USE_THEN "per" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  EXPAND_TAC "f" THEN REWRITE_TAC[NS_PF_RANKUPD_JIPOW_JPOW]);;

(* ------------------------------------------------------------------------- *)
(* Global angular means: the rotated physical point of a lifted meridional   *)
(* point, the cylindrical reading of a lifted Cartesian field there, and its *)
(* angular mean (the band readings ns_ccyl / ns_cmean are their views).      *)
(* ------------------------------------------------------------------------- *)

let ns_pfru_rpt = new_definition
 `ns_pfru_rpt (q:real^(3,2)finite_sum) th =
    pastecart (vector[(fstcart q)$1 * cos th; (fstcart q)$1 * sin th; (fstcart q)$2]:real^3)
              (lift((fstcart q)$3))`;;

let ns_pfru_cyl = new_definition
 `ns_pfru_cyl (V:real^(3,1)finite_sum->real^2->real^3) (q:real^(3,2)finite_sum) th =
    vector[V (ns_pfru_rpt q th) (sndcart q) dot ns_er (fstcart (ns_pfru_rpt q th));
           V (ns_pfru_rpt q th) (sndcart q) dot ns_eth (fstcart (ns_pfru_rpt q th));
           V (ns_pfru_rpt q th) (sndcart q)$3]:real^3`;;

let ns_pfru_gm = new_definition
 `ns_pfru_gm (V:real^(3,1)finite_sum->real^2->real^3) (q:real^(3,2)finite_sum) =
    inv(&2 * pi) % integral (interval[lift(&0),lift(&2 * pi)]) (\s. ns_pfru_cyl V q (drop s))`;;

let NS_PF_RANKUPD_CCYL_EQ = prove
 (`!h n a (V:real^(3,1)finite_sum->real^2->real^3) p th.
     ns_ccyl h n a V p th =
     ns_bQ n rpow a %
     ns_pfru_cyl V (pastecart (ns_unchart h n (fstcart p)) (ns_Jipow (ns_clev h n) (sndcart p))) th`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_ccyl; ns_pfru_cyl; ns_pfru_rpt; ns_cpoint; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART]);;

(* The cylindrical frame at a rotated point with r > 0.                      *)
let NS_PF_RANKUPD_FRAME_RPT = prove
 (`!(q:real^(3,2)finite_sum) th.
     &0 < (fstcart q)$1
     ==> ns_er (fstcart (ns_pfru_rpt q th)) = vector[cos th; sin th; &0] /\
         ns_eth (fstcart (ns_pfru_rpt q th)) = vector[--(sin th); cos th; &0]`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ns_er; ns_eth; ns_pfru_rpt; FSTCART_PASTECART; VECTOR_3] THEN
  SUBGOAL_THEN `sqrt(((fstcart(q:real^(3,2)finite_sum))$1 * cos th) pow 2 +
                     ((fstcart q)$1 * sin th) pow 2) = (fstcart q)$1` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_MUL; GSYM REAL_ADD_LDISTRIB; SIN_CIRCLE] THEN
    ONCE_REWRITE_TAC[REAL_ADD_SYM] THEN REWRITE_TAC[SIN_CIRCLE; REAL_MUL_RID] THEN
    ASM_SIMP_TAC[POW_2_SQRT; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_MUL_COMPONENT; VECTOR_NEG_COMPONENT] THEN
  UNDISCH_TAC `&0 < (fstcart(q:real^(3,2)finite_sum))$1` THEN CONV_TAC REAL_FIELD);;

let NS_PF_RANKUPD_BQ_MONO = prove
 (`!m n. m <= n ==> ns_bQ n <= ns_bQ m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bQ] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
  CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* The lifted physical point of a chart point of band n >= n0 is in creg.    *)
let NS_PF_RANKUPD_LDOM_CREG = prove
 (`!(c:ns69ctx) g n (x:real^3) Y.
     ns69_fixed c /\ ns69g_n0 g <= n /\ x IN ns_cdom (ns69_h c)
     ==> pastecart (ns_unchart (ns69_h c) n x) Y IN ns_creg c g`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  UNDISCH_TAC `(x:real^3) IN ns_cdom (ns69_h c)` THEN
  REWRITE_TAC[ns_cdom; IN_ELIM_THM; ns_creg; FSTCART_PASTECART] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_unchart; VECTOR_3; REAL_ARITH `&1 - (&1 - a) = a`] THEN
  MP_TAC(SPEC `n:num` NS_PF_RANKUPD_BQ_POS) THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[SQRT_POS_LT];
    MATCH_MP_TAC(REAL_ARITH `&0 < a ==> &1 - a < &1`) THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[ns_dexp] THEN
    MP_TAC(SPECL [`ns69_h c`; `ns_bQ n`; `(x:real^3)$2`; `(x:real^3)$3`] NS_PF_MEANFIX_Q_SIM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(SPECL [`ns69g_n0 g`; `n:num`] NS_PF_RANKUPD_BQ_MONO) THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ns_qs (ns69_h c) x < &4` THEN REWRITE_TAC[ns_qs] THEN
    MP_TAC(SPEC `n:num` NS_PF_RANKUPD_BQ_POS) THEN
    SPEC_TAC(`ns_q (ns69_h c) ((x:real^3)$2) (x$3)`,`qq:real`) THEN
    SPEC_TAC(`ns_bQ n`,`Q:real`) THEN SPEC_TAC(`ns_bQ (ns69g_n0 g)`,`Q0:real`) THEN
    REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `Q * &4` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC]]);;

(* Rotated points of creg points are in OM.                                  *)
let NS_PF_RANKUPD_RPT_OM = prove
 (`!(c:ns69ctx) g q th.
     q IN ns_creg c g ==> pastecart (ns_pfru_rpt q th) (sndcart q) IN ns_pfru_om c g`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_creg; ns_pfru_om; ns_local_domain; IN_ELIM_THM; FSTCART_PASTECART;
              SNDCART_PASTECART; ns_pfru_rpt; ns_rr2; ns_qq; VECTOR_3; LIFT_DROP] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_POW_MUL; GSYM REAL_ADD_LDISTRIB] THEN
  ONCE_REWRITE_TAC[REAL_ADD_SYM] THEN REWRITE_TAC[SIN_CIRCLE; REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]);;

let NS_PF_RANKUPD_RPT_SMOOTH = prove
 (`!q:real^(3,2)finite_sum.
     smooth_map_on (:real^1) (\s. pastecart (ns_pfru_rpt q (drop s)) (sndcart q))`,
  GEN_TAC THEN REWRITE_TAC[ns_pfru_rpt] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN REWRITE_TAC[OPEN_UNIV; SMOOTH_MAP_ON_CONST] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN REWRITE_TAC[OPEN_UNIV; SMOOTH_MAP_ON_CONST] THEN
  MATCH_MP_TAC NS_PF_SB_SMOOTH_VECTOR3 THEN REWRITE_TAC[OPEN_UNIV; NS_PF_SB_SM_CONST] THEN
  CONJ_TAC THEN MATCH_MP_TAC NS_PF_SB_SM_MUL THEN REWRITE_TAC[OPEN_UNIV; NS_PF_SB_SM_CONST] THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COS; MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_SIN] THEN
  REWRITE_TAC[OPEN_UNIV; SMOOTH_MAP_ON_ID; ETA_AX]);;

let NS_PF_RANKUPD_CYL_SMOOTH = prove
 (`!(c:ns69ctx) g (V:real^(3,1)finite_sum->real^2->real^3) q.
     ns69_fixed c /\ smooth_map_on (ns_pfru_om c g) (\w. V (fstcart w) (sndcart w)) /\
     q IN ns_creg c g
     ==> smooth_map_on (:real^1) (\s. ns_pfru_cyl V q (drop s))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (fstcart(q:real^(3,2)finite_sum))$1` ASSUME_TAC THENL
   [UNDISCH_TAC `(q:real^(3,2)finite_sum) IN ns_creg c g` THEN
    REWRITE_TAC[ns_creg; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (:real^1)
                  (\s. (V:real^(3,1)finite_sum->real^2->real^3) (ns_pfru_rpt q (drop s)) (sndcart q))`
    ASSUME_TAC THENL
   [SUBGOAL_THEN `(\s. (V:real^(3,1)finite_sum->real^2->real^3) (ns_pfru_rpt q (drop s)) (sndcart q)) =
                  (\w. V (fstcart w) (sndcart w)) o (\s. pastecart (ns_pfru_rpt q (drop s)) (sndcart q))`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART];
                         ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_pfru_om c g` THEN
    ASM_SIMP_TAC[OPEN_UNIV; NS_PF_RANKUPD_OM_OPEN; NS_PF_RANKUPD_RPT_SMOOTH] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV] THEN ASM_SIMP_TAC[NS_PF_RANKUPD_RPT_OM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ns_pfru_cyl; NS_PF_RANKUPD_FRAME_RPT] THEN
  MATCH_MP_TAC NS_PF_SB_SMOOTH_VECTOR3 THEN REWRITE_TAC[OPEN_UNIV] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN; MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN;
    MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT] THEN
  ASM_REWRITE_TAC[OPEN_UNIV] THEN
  MATCH_MP_TAC NS_PF_SB_SMOOTH_VECTOR3 THEN REWRITE_TAC[OPEN_UNIV; NS_PF_SB_SM_CONST] THEN
  TRY(MATCH_MP_TAC NS_PF_SB_SM_NEG THEN REWRITE_TAC[OPEN_UNIV]) THEN
  SIMP_TAC[SMOOTH_MAP_ON_LIFT_COS; SMOOTH_MAP_ON_LIFT_SIN; OPEN_UNIV; SMOOTH_MAP_ON_ID; ETA_AX] THEN
  TRY(MATCH_MP_TAC NS_PF_SB_SM_NEG THEN REWRITE_TAC[OPEN_UNIV]) THEN
  SIMP_TAC[SMOOTH_MAP_ON_LIFT_COS; SMOOTH_MAP_ON_LIFT_SIN; OPEN_UNIV; SMOOTH_MAP_ON_ID; ETA_AX]);;

(* The band angular mean of a jointly smooth field is a band view.          *)
let NS_PF_RANKUPD_CMEAN_VIEW = prove
 (`!(c:ns69ctx) g n a (V:real^(3,1)finite_sum->real^2->real^3) p.
     ns69_fixed c /\ smooth_map_on (ns_pfru_om c g) (\w. V (fstcart w) (sndcart w)) /\
     ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
     ==> ns_cmean (ns69_h c) n a V p = ns_view (ns69_h c) n a (ns_pfru_gm V) p`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `q = pastecart (ns_unchart (ns69_h c) n (fstcart p))
                            (ns_Jipow (ns_clev (ns69_h c) n) (sndcart p))` THEN
  SUBGOAL_THEN `(q:real^(3,2)finite_sum) IN ns_creg c g` ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN MATCH_MP_TAC NS_PF_RANKUPD_LDOM_CREG THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `p IN ns_ldom (ns69_h c)` THEN
    REWRITE_TAC[ns_ldom; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\s. ns_pfru_cyl (V:real^(3,1)finite_sum->real^2->real^3) q (drop s))
                  integrable_on interval[lift(&0),lift(&2 * pi)]` ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `(:real^1)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    MATCH_MP_TAC NS_PF_RANKUPD_CYL_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_cmean; ns_thmean; NS_PF_RANKUPD_CCYL_EQ] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[INTEGRAL_CMUL] THEN
  REWRITE_TAC[ns_view; ns_pfru_gm] THEN ASM_REWRITE_TAC[VECTOR_MUL_ASSOC] THEN
  REWRITE_TAC[REAL_MUL_SYM]);;

print_string "NS_PF_RANKUPD_F6_LOADED\n";;

(* ========================================================================= *)
(* Fragment f7: radial moments of band views.  For a band function f that   *)
(* is the band-n view (exponent a) of a global lifted scalar G on ldom, and  *)
(* is smooth, Z^2-periodic and zero off the shell there, the moment          *)
(* ns_rmom e f at (Z, T) is Q_n^(a - (e + 1) / 2) times the PHYSICAL moment  *)
(* int_0^oo r^e <G>_Y(r, z, t) dr of the absolute Y-mean, at the physical    *)
(* (z, t) of (Z, T).  This is the chart compatibility of the defects (8.15)  *)
(* (paper Sec. 8.7).                                                          *)
(* ========================================================================= *)

let ns_pfru_zphys = new_definition
 `ns_pfru_zphys h n (y:real^2) =
    vector[ns_bQ n rpow ns_dexp h * y$1; &1 - ns_bQ n * y$2]:real^2`;;

let ns_pfru_phys = new_definition
 `ns_pfru_phys e (G:real^(3,2)finite_sum->real^1) (w:real^2) =
    real_integral {r | &0 <= r}
      (\r. if &0 < r then r pow e * drop(ns_pfru_amean G (vector[r; w$1; w$2])) else &0)`;;

(* The chart point (s, Z, T) is the physical point (sqrt(Q) s, z, t).         *)
let NS_PF_RANKUPD_UNCHART_RADIAL = prove
 (`!h n s (y:real^2).
     ns_unchart h n (vector[s; y$1; y$2]) =
     vector[sqrt(ns_bQ n) * s; ns_pfru_zphys h n y$1; ns_pfru_zphys h n y$2]`,
  REWRITE_TAC[ns_unchart; ns_pfru_zphys; VECTOR_2; VECTOR_3]);;

let NS_PF_RANKUPD_YMEAN_SMOOTH = prove
 (`!h (f:real^(3,2)finite_sum->real^N).
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ldom h) f
     ==> smooth_map_on (ns_cdom h) (\x. ns_ymean f x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_ymean] THEN
  MP_TAC(ISPECL [`ns_cdom h`; `ns_ldom h`; `vec 0:real^2`; `vec 1:real^2`;
                 `f:real^(3,2)finite_sum->real^N`] NS_PARAM_INTEGRAL_SMOOTH) THEN
  ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_CDOM; NS_PF_MEANFIX_OPEN_LDOM] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART] THEN MESON_TAC[]; SIMP_TAC[]]);;

let NS_PF_RANKUPD_YMEAN_AMEAN = prove
 (`!h n a (f:real^(3,2)finite_sum->real^N) G x.
     x IN ns_cdom h /\
     (!p. p IN ns_ldom h ==> f p = ns_view h n a G p) /\
     f continuous_on ns_ldom h /\
     (!p k. p IN ns_ldom h /\ ns_zvec k ==> f (ns_tshift k p) = f p)
     ==> ns_ymean f x = ns_bQ n rpow a % ns_pfru_amean G (ns_unchart h n x)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "view")
    (CONJUNCTS_THEN2 (LABEL_TAC "cont") (LABEL_TAC "per")))) THEN
  SUBGOAL_THEN `!H:real^2. pastecart (x:real^3) H IN ns_ldom h` (LABEL_TAC "inl") THENL
   [ASM_REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_ymean (f:real^(3,2)finite_sum->real^N) x = ns_ymean (ns_view h n a G) x`
    SUBST1_TAC THENL
   [REWRITE_TAC[ns_ymean] THEN MATCH_MP_TAC INTEGRAL_EQ THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN USE_THEN "view" MATCH_MP_TAC THEN
    USE_THEN "inl" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_RANKUPD_YMEAN_VIEW THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "per" (MP_TAC o SPECL [`pastecart (x:real^3) (H:real^2)`; `k:real^2`]) THEN
    USE_THEN "inl" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ns_tshift; FSTCART_PASTECART; SNDCART_PASTECART] THEN
    USE_THEN "view" (fun th -> REWRITE_TAC[MATCH_MP th (SPEC `H + k:real^2` (ASSUME
      `!H:real^2. pastecart (x:real^3) H IN ns_ldom h`)); MATCH_MP th (SPEC `H:real^2` (ASSUME
      `!H:real^2. pastecart (x:real^3) H IN ns_ldom h`))]) THEN
    REWRITE_TAC[ns_view; FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_MUL_LCANCEL] THEN
    MP_TAC(SPECL [`n:num`; `a:real`] NS_PF_RANKUPD_BQ_RPOW_POS) THEN MESON_TAC[REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\H. (G:real^(3,2)finite_sum->real^N)
                       (pastecart (ns_unchart h n x) (ns_Jipow (ns_clev h n) H))) =
                (\H. inv(ns_bQ n rpow a) % f(pastecart x H))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `H:real^2` THEN
    USE_THEN "view" (fun th -> REWRITE_TAC[MATCH_MP th (SPEC `H:real^2` (ASSUME
      `!H:real^2. pastecart (x:real^3) H IN ns_ldom h`))]) THEN
    REWRITE_TAC[ns_view; FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_MUL_ASSOC] THEN
    SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ; NS_PF_RANKUPD_BQ_RPOW_POS; VECTOR_MUL_LID];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN
  SUBGOAL_THEN `(\H:real^2. (f:real^(3,2)finite_sum->real^N) (pastecart x H)) =
                f o (\H. pastecart x H)` SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `ns_ldom h` THEN
    USE_THEN "cont" (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN USE_THEN "inl" (fun th -> REWRITE_TAC[th])]);;

(* Y-means of band functions vanish on fibres off the shell.                  *)
let NS_PF_RANKUPD_YMEAN_OFFSHELL = prove
 (`!h Xa Xb (f:real^(3,2)finite_sum->real^N) x.
     x IN ns_cdom h /\ ~(Xa < ns_Xc h x /\ ns_Xc h x < Xb) /\
     (!p. p IN ns_ldom h /\ ~(p IN ns_shell h Xa Xb) ==> f p = vec 0)
     ==> ns_ymean f x = vec 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_ymean] THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `integral (interval[vec 0:real^2,vec 1]) (\y. vec 0:real^N)` THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[INTEGRAL_0]] THEN
  MATCH_MP_TAC INTEGRAL_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[ns_ldom; ns_shell; IN_ELIM_THM; FSTCART_PASTECART]);;

(* (sqrt Q)^e = Q^(e/2) and the scaling constants.                            *)
let NS_PF_RANKUPD_SQRT_POW_RPOW = prove
 (`!Q e. &0 < Q ==> sqrt Q pow e = Q rpow (&e / &2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&e / &2 = &1 / &2 * &e` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RPOW_RPOW; REAL_LT_IMP_LE; RPOW_SQRT; RPOW_POW]);;

let NS_PF_RANKUPD_RMOM_VIEW = prove
 (`!h n a e (f:real^(3,2)finite_sum->real^1) (G:real^(3,2)finite_sum->real^1) Xa Xb (y:real^2).
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\ y IN ns_ztdom h /\
     (!p. p IN ns_ldom h ==> f p = ns_view h n a G p) /\
     smooth_map_on (ns_ldom h) f /\
     (!p k. p IN ns_ldom h /\ ns_zvec k ==> f (ns_tshift k p) = f p) /\
     (!p. p IN ns_ldom h /\ ~(p IN ns_shell h Xa Xb) ==> f p = vec 0)
     ==> ns_rmom e f y =
         ns_bQ n rpow (a - (&e + &1) / &2) * ns_pfru_phys e G (ns_pfru_zphys h n y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "view") (CONJUNCTS_THEN2 (LABEL_TAC "sm")
   (CONJUNCTS_THEN2 (LABEL_TAC "per") (LABEL_TAC "off"))))))))) THEN
  ABBREV_TAC `Q = ns_bQ n` THEN ABBREV_TAC `w = ns_pfru_zphys h n y` THEN
  ABBREV_TAC `q0 = ns_q h ((y:real^2)$1) (y$2)` THEN
  SUBGOAL_THEN `&0 < Q /\ &0 < sqrt Q` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN SIMP_TAC[NS_PF_RANKUPD_BQ_POS; SQRT_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (y:real^2)$2 /\ inv(&4) < q0 /\ q0 < &4` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(y:real^2) IN ns_ztdom h` THEN EXPAND_TAC "q0" THEN
    REWRITE_TAC[ns_ztdom; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!s. &0 < s ==> vector[s; (y:real^2)$1; y$2]:real^3 IN ns_cdom h` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_cdom; IN_ELIM_THM; ns_qs; VECTOR_3] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:real^(3,2)finite_sum->real^1) continuous_on ns_ldom h` ASSUME_TAC THENL
   [USE_THEN "sm" (ACCEPT_TAC o MATCH_MP SMOOTH_MAP_ON_CONTINUOUS_ON); ALL_TAC] THEN
  (* The Y-mean on the radial line in terms of the absolute mean.            *)
  SUBGOAL_THEN `!s. &0 < s
                    ==> ns_ymean (f:real^(3,2)finite_sum->real^1) (vector[s; (y:real^2)$1; y$2]) =
                        Q rpow a % ns_pfru_amean G (vector[sqrt Q * s; (w:real^2)$1; w$2])`
    (LABEL_TAC "ym") THENL
   [REPEAT STRIP_TAC THEN MAP_EVERY EXPAND_TAC ["Q"; "w"] THEN
    REWRITE_TAC[GSYM NS_PF_RANKUPD_UNCHART_RADIAL] THEN
    MATCH_MP_TAC NS_PF_RANKUPD_YMEAN_AMEAN THEN ASM_SIMP_TAC[] THEN
    CONJ_TAC THENL [USE_THEN "view" ACCEPT_TAC; USE_THEN "per" ACCEPT_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `Fn = \r. if &0 < r then r pow e * drop(ns_pfru_amean G (vector[r; (w:real^2)$1; w$2]))
                       else &0` THEN
  (* Step 2: the moment integrand is c0 Fn(s sqrt Q) off s = 0.               *)
  SUBGOAL_THEN
   `ns_rmom e (f:real^(3,2)finite_sum->real^1) y =
    real_integral {s | &0 <= s} (\s. Q rpow (a - &e / &2) * Fn(s / inv(sqrt Q)))`
    SUBST1_TAC THENL
   [REWRITE_TAC[ns_rmom] THEN MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN
    EXISTS_TAC `{&0}` THEN REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_ELIM_THM; IN_SING] THEN
    X_GEN_TAC `s:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < s` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "ym" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `&0 < s`)]) THEN
    EXPAND_TAC "Fn" THEN REWRITE_TAC[real_div; REAL_INV_INV] THEN
    SUBGOAL_THEN `&0 < s * sqrt Q` (fun th -> REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[DROP_CMUL; REAL_POW_MUL] THEN
    ASM_SIMP_TAC[NS_PF_RANKUPD_SQRT_POW_RPOW] THEN
    SUBGOAL_THEN `s * sqrt Q = sqrt Q * s` SUBST1_TAC THENL [REWRITE_TAC[REAL_MUL_SYM]; ALL_TAC] THEN
    SUBGOAL_THEN `Q rpow (a - &e * inv(&2)) * Q rpow (&e / &2) = Q rpow a` MP_TAC THENL
     [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  ABBREV_TAC `lo = sqrt(&2 * Q * q0 * Xa)` THEN ABBREV_TAC `hi = sqrt(&2 * Q * q0 * Xb)` THEN
  SUBGOAL_THEN `&0 < q0` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < lo /\ lo < hi` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["lo"; "hi"] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN
      REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_MONO_LT THEN
      REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LT_LMUL THEN
      ASM_REWRITE_TAC[] THEN REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* The absolute mean on (0, oo) through the band Y-mean.                    *)
  SUBGOAL_THEN `!r. &0 < r
                    ==> ns_pfru_amean (G:real^(3,2)finite_sum->real^1) (vector[r; (w:real^2)$1; w$2]) =
                        inv(Q rpow a) % ns_ymean f (vector[r * inv(sqrt Q); (y:real^2)$1; y$2])`
    (LABEL_TAC "am") THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&0 < r * inv(sqrt Q)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
    USE_THEN "ym" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `&0 < r * inv(sqrt Q)`)]) THEN
    REWRITE_TAC[VECTOR_MUL_ASSOC] THEN
    ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ; RPOW_POS_LT; VECTOR_MUL_LID] THEN
    SUBGOAL_THEN `sqrt Q * r * inv(sqrt Q) = r` (fun th -> REWRITE_TAC[th]) THEN
    UNDISCH_TAC `&0 < sqrt Q` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\s. Q rpow (a - &e / &2) * (Fn:real->real)(s / inv(sqrt Q))`; `Fn:real->real`;
                 `lo:real`; `hi:real`; `inv(sqrt Q)`; `Q rpow (a - &e / &2)`]
    NS_PF_MEANFIX_ROW_SCALE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_ON_EQ THEN
      EXISTS_TAC `\r. r pow e * drop(inv(Q rpow a) %
                      ns_ymean (f:real^(3,2)finite_sum->real^1) (vector[r * inv(sqrt Q); (y:real^2)$1; y$2]))` THEN
      CONJ_TAC THENL
       [X_GEN_TAC `r:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
        SUBGOAL_THEN `&0 < r` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        EXPAND_TAC "Fn" THEN ASM_REWRITE_TAC[] THEN
        USE_THEN "am" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `&0 < r`)]);
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN
      SIMP_TAC[REAL_CONTINUOUS_ON_POW; REAL_CONTINUOUS_ON_ID] THEN
      REWRITE_TAC[REAL_CONTINUOUS_ON; o_DEF; LIFT_DROP] THEN
      MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN
      SUBGOAL_THEN
       `(\v:real^1. ns_ymean (f:real^(3,2)finite_sum->real^1)
                      (vector[drop v * inv(sqrt Q); (y:real^2)$1; y$2])) =
        (\x. ns_ymean f x) o (\v. vector[drop v * inv(sqrt Q); y$1; y$2]:real^3)` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
        REWRITE_TAC[SUBSET_UNIV] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
        MATCH_MP_TAC NS_PF_SB_SMOOTH_VECTOR3 THEN REWRITE_TAC[OPEN_UNIV; NS_PF_SB_SM_CONST] THEN
        MATCH_MP_TAC NS_PF_SB_SM_MUL THEN
        REWRITE_TAC[OPEN_UNIV; NS_PF_SB_SM_CONST; LIFT_DROP; SMOOTH_MAP_ON_ID; ETA_AX];
        MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `ns_cdom h` THEN CONJ_TAC THENL
         [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
          MATCH_MP_TAC NS_PF_RANKUPD_YMEAN_SMOOTH THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_REAL_INTERVAL] THEN
          X_GEN_TAC `r:real` THEN STRIP_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN
          ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN ASM_REAL_ARITH_TAC]];
      X_GEN_TAC `r:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN DISCH_TAC THEN
      EXPAND_TAC "Fn" THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "am" (fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `&0 < r`)]) THEN
      SUBGOAL_THEN `ns_ymean (f:real^(3,2)finite_sum->real^1)
                      (vector[r * inv(sqrt Q); (y:real^2)$1; y$2]) = vec 0`
        (fun th -> REWRITE_TAC[th; VECTOR_MUL_RZERO; DROP_VEC; REAL_MUL_RZERO]) THEN
      MATCH_MP_TAC NS_PF_RANKUPD_YMEAN_OFFSHELL THEN
      MAP_EVERY EXISTS_TAC [`h:real`; `Xa:real`; `Xb:real`] THEN
      CONJ_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN
        ASM_REWRITE_TAC[REAL_LT_INV_EQ];
        ALL_TAC] THEN
      USE_THEN "off" (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[ns_Xc; ns_qs; VECTOR_3] THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(r * inv(sqrt Q)) pow 2 / (&2 * q0) = r pow 2 / (&2 * Q * q0)` SUBST1_TAC THENL
       [SUBGOAL_THEN `sqrt Q pow 2 = Q` MP_TAC THENL
         [ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
        MAP_EVERY (fun t -> MP_TAC(ASSUME t)) [`&0 < sqrt Q`; `&0 < q0`] THEN
        CONV_TAC REAL_FIELD;
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 < &2 * Q * q0` ASSUME_TAC THENL
       [REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_LT_RDIV_EQ] THEN
      SUBGOAL_THEN `r pow 2 < &2 * Q * q0 * Xa \/ &2 * Q * q0 * Xb < r pow 2` MP_TAC THENL
       [UNDISCH_TAC `~(lo <= r /\ r <= hi)` THEN MAP_EVERY EXPAND_TAC ["lo"; "hi"] THEN
        REWRITE_TAC[DE_MORGAN_THM; REAL_NOT_LE] THEN
        GEN_REWRITE_TAC (LAND_CONV o BINOP_CONV o ONCE_DEPTH_CONV)
          [GSYM(MATCH_MP POW_2_SQRT (MATCH_MP REAL_LT_IMP_LE (ASSUME `&0 < r`)))] THEN
        REWRITE_TAC[SQRT_MONO_LT_EQ];
        REAL_ARITH_TAC]];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `real_integral {s | &0 <= s} (Fn:real->real) = ns_pfru_phys e G w` SUBST1_TAC THENL
   [EXPAND_TAC "Fn" THEN REWRITE_TAC[ns_pfru_phys]; ALL_TAC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[GSYM RPOW_SQRT; REAL_LT_IMP_LE; GSYM RPOW_NEG; GSYM RPOW_ADD] THEN
  AP_TERM_TAC THEN REAL_ARITH_TAC);;

print_string "NS_PF_RANKUPD_F7_LOADED\n";;

(* ========================================================================= *)
(* Fragment f8: the band readings of a regular state are band views of      *)
(* global lifted fields (mean correction, covariance, radial row g_r), and  *)
(* hence (f7) the band defects (8.15) are the band normalizations of one     *)
(* physical defect field: chart compatibility (paper Sec. 8.7).              *)
(* ========================================================================= *)

(* Global angular covariance of the fluctuation of a lifted Cartesian field. *)
let ns_pfru_gcov = new_definition
 `ns_pfru_gcov (V:real^(3,1)finite_sum->real^2->real^3) i j (q:real^(3,2)finite_sum) =
    inv(&2 * pi) %
    integral (interval[lift(&0),lift(&2 * pi)])
      (\s. lift((ns_pfru_cyl V q (drop s) - ns_pfru_gm V q)$i *
                (ns_pfru_cyl V q (drop s) - ns_pfru_gm V q)$j))`;;

let NS_PF_RANKUPD_RPOW_SQ = prove
 (`!n a. ns_bQ n rpow a * ns_bQ n rpow a = ns_bQ n rpow (&2 * a)`,
  REPEAT GEN_TAC THEN SIMP_TAC[GSYM RPOW_ADD; NS_PF_RANKUPD_BQ_POS] THEN
  AP_TERM_TAC THEN REAL_ARITH_TAC);;

let NS_PF_RANKUPD_COV_VIEW = prove
 (`!(c:ns69ctx) g n a (V:real^(3,1)finite_sum->real^2->real^3) i j p.
     ns69_fixed c /\ smooth_map_on (ns_pfru_om c g) (\w. V (fstcart w) (sndcart w)) /\
     ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
     ==> ns_thmean (\q th. lift((ns_ccyl (ns69_h c) n a V q th - ns_cmean (ns69_h c) n a V q)$i *
                                (ns_ccyl (ns69_h c) n a V q th - ns_cmean (ns69_h c) n a V q)$j)) p =
         ns_view (ns69_h c) n (&2 * a) (ns_pfru_gcov V i j) p`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `qq = pastecart (ns_unchart (ns69_h c) n (fstcart p))
                             (ns_Jipow (ns_clev (ns69_h c) n) (sndcart p))` THEN
  SUBGOAL_THEN `(qq:real^(3,2)finite_sum) IN ns_creg c g` ASSUME_TAC THENL
   [EXPAND_TAC "qq" THEN MATCH_MP_TAC NS_PF_RANKUPD_LDOM_CREG THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `p IN ns_ldom (ns69_h c)` THEN
    REWRITE_TAC[ns_ldom; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `a:real`;
                 `V:real^(3,1)finite_sum->real^2->real^3`; `p:real^(3,2)finite_sum`]
    NS_PF_RANKUPD_CMEAN_VIEW) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[ns_thmean; NS_PF_RANKUPD_CCYL_EQ] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_view] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM VECTOR_SUB_LDISTRIB; VECTOR_MUL_COMPONENT] THEN
  REWRITE_TAC[REAL_ARITH `(a * x) * (a * y) = (a * a) * (x * y)`; NS_PF_RANKUPD_RPOW_SQ] THEN
  SUBGOAL_THEN
   `(\s. lift((ns_pfru_cyl (V:real^(3,1)finite_sum->real^2->real^3) qq (drop s) - ns_pfru_gm V qq)$i *
              (ns_pfru_cyl V qq (drop s) - ns_pfru_gm V qq)$j))
      integrable_on interval[lift(&0),lift(&2 * pi)]` ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `(:real^1)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    MATCH_MP_TAC NS_PF_SB_SM_MUL THEN REWRITE_TAC[OPEN_UNIV] THEN
    SUBGOAL_THEN `smooth_map_on (:real^1)
                    (\s. ns_pfru_cyl (V:real^(3,1)finite_sum->real^2->real^3) qq (drop s) -
                         ns_pfru_gm V qq)` ASSUME_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN REWRITE_TAC[OPEN_UNIV; SMOOTH_MAP_ON_CONST] THEN
      MATCH_MP_TAC NS_PF_RANKUPD_CYL_SMOOTH THEN
      MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[OPEN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\s. lift(ns_bQ n rpow (&2 * a) *
              (ns_pfru_cyl (V:real^(3,1)finite_sum->real^2->real^3) qq (drop s) - ns_pfru_gm V qq)$i *
              (ns_pfru_cyl V qq (drop s) - ns_pfru_gm V qq)$j)) =
    (\s. ns_bQ n rpow (&2 * a) %
         lift((ns_pfru_cyl V qq (drop s) - ns_pfru_gm V qq)$i *
              (ns_pfru_cyl V qq (drop s) - ns_pfru_gm V qq)$j))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN REWRITE_TAC[GSYM LIFT_CMUL]; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_CMUL] THEN
  REWRITE_TAC[ns_pfru_gcov; VECTOR_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[REAL_MUL_SYM]);;

(* ------------------------------------------------------------------------- *)
(* The readings of a regular state.                                          *)
(* ------------------------------------------------------------------------- *)

let ns_pfru_gmc = new_definition
 `ns_pfru_gmc (c:ns69ctx) (g:ns69geo) us Hs wpot Psi vth =
    \q:real^(3,2)finite_sum. ns_pfru_gm (ns_st_vel c g us Hs wpot Psi vth) q - ns_bcyl c (fstcart q)`;;

let ns_pfru_ggr = new_definition
 `ns_pfru_ggr (c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth =
    \q:real^(3,2)finite_sum.
      lift(--(ns_pfru_gm (ns_st_res c g us Hs wpot wpr Psi vth (\q. vec 0)) q$1))`;;

let NS_PF_RANKUPD_MEANC_VIEW = prove
 (`!(c:ns69ctx) g us Hs wpot wpr Psi vth pm n p.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
     ==> ns_st_meanc c g us Hs wpot Psi vth n p =
         ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (ns_pfru_gmc c g us Hs wpot Psi vth) p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  REWRITE_TAC[ns_st_meanc] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `ns_aexp (ns69_h c)`;
                 `ns_st_vel c g us Hs wpot Psi vth`; `p:real^(3,2)finite_sum`]
    NS_PF_RANKUPD_CMEAN_VIEW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_RANKUPD_STVEL_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                          `pm:real^(3,2)finite_sum->real^1`] THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ns_view; ns_pfru_gmc; ns_bchart; FSTCART_PASTECART; VECTOR_SUB_LDISTRIB]);;

let NS_PF_RANKUPD_STCOV_VIEW = prove
 (`!(c:ns69ctx) g us Hs wpot wpr Psi vth pm n i j p.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
     ==> ns_st_cov c g us Hs wpot Psi vth n i j p =
         ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c))
                 (ns_pfru_gcov (ns_st_vel c g us Hs wpot Psi vth) i j) p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  REWRITE_TAC[ns_st_cov] THEN MATCH_MP_TAC NS_PF_RANKUPD_COV_VIEW THEN
  EXISTS_TAC `g:ns69geo` THEN ASM_SIMP_TAC[NS_PF_RANKUPD_STVEL_SMOOTH] THEN
  MATCH_MP_TAC NS_PF_RANKUPD_STVEL_SMOOTH THEN
  MAP_EVERY EXISTS_TAC [`wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                        `pm:real^(3,2)finite_sum->real^1`] THEN ASM_REWRITE_TAC[]);;

let NS_PF_RANKUPD_GR_VIEW = prove
 (`!(c:ns69ctx) g us Hs wpot wpr Psi vth pm n p.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
     ==> ns_st_gr c g us Hs wpot wpr Psi vth n p =
         ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c) + &1 / &2)
                 (ns_pfru_ggr c g us Hs wpot wpr Psi vth) p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  REWRITE_TAC[ns_st_gr; ns_st_mres] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `&2 * ns_aexp (ns69_h c) + &1 / &2`;
                 `ns_st_res c g us Hs wpot wpr Psi vth (\q. vec 0)`; `p:real^(3,2)finite_sum`]
    NS_PF_RANKUPD_CMEAN_VIEW) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_RANKUPD_STRES_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`pm:real^(3,2)finite_sum->real^1`] THEN
    ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ns_view; ns_pfru_ggr; VECTOR_MUL_COMPONENT; GSYM LIFT_CMUL] THEN
  REWRITE_TAC[REAL_MUL_RNEG]);;

print_string "NS_PF_RANKUPD_F8_LOADED\n";;

(* ========================================================================= *)
(* Fragment f9: chart compatibility of the band defects.  "Band functions"  *)
(* (ns_pfru_bf: smooth, Z^2-periodic and zero off the shell on ldom, as the  *)
(* ns_mcls gives) whose values on ldom are band views have radial            *)
(* moments given by f7; the three defect integrands are such.               *)
(* ========================================================================= *)

let ns_pfru_bf = new_definition
 `ns_pfru_bf (c:ns69ctx) (f:real^(3,2)finite_sum->real^1) <=>
    smooth_map_on (ns_ldom (ns69_h c)) f /\
    (!p k. p IN ns_ldom (ns69_h c) /\ ns_zvec k ==> f (ns_tshift k p) = f p) /\
    (!p. p IN ns_ldom (ns69_h c) /\ ~(p IN ns_cshell c) ==> f p = vec 0)`;;

let NS_PF_RANKUPD_MCLS_BF = prove
 (`!(c:ns69ctx) n0 a (f:num->real^(3,2)finite_sum->real^1) n.
     ns_mcls c n0 a f /\ n0 <= n ==> ns_pfru_bf c (f n)`,
  REWRITE_TAC[ns_mcls; ns_pfru_bf] THEN MESON_TAC[]);;

let NS_PF_RANKUPD_RMOM_BF = prove
 (`!(c:ns69ctx) n a e (f:real^(3,2)finite_sum->real^1) (G:real^(3,2)finite_sum->real^1) (y:real^2).
     ns69_fixed c /\ y IN ns_ztdom (ns69_h c) /\
     (!p. p IN ns_ldom (ns69_h c) ==> f p = ns_view (ns69_h c) n a G p) /\ ns_pfru_bf c f
     ==> ns_rmom e f y =
         ns_bQ n rpow (a - (&e + &1) / &2) * ns_pfru_phys e G (ns_pfru_zphys (ns69_h c) n y)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MATCH_MP_TAC NS_PF_RANKUPD_RMOM_VIEW THEN
  MAP_EVERY EXISTS_TAC [`ns69_Xa c`; `ns69_Xb c`] THEN
  UNDISCH_TAC `ns_pfru_bf c (f:real^(3,2)finite_sum->real^1)` THEN
  REWRITE_TAC[ns_pfru_bf; ns_cshell] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]);;

(* Band functions: sums, and products with smooth periodic coefficients.     *)
let NS_PF_RANKUPD_BF_ADD = prove
 (`!(c:ns69ctx) (f:real^(3,2)finite_sum->real^1) g.
     ns69_fixed c /\ ns_pfru_bf c f /\ ns_pfru_bf c g ==> ns_pfru_bf c (\p. f p + g p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pfru_bf] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  ASM_SIMP_TAC[VECTOR_ADD_LID] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_LDOM]);;

let NS_PF_RANKUPD_BF_MUL = prove
 (`!(c:ns69ctx) (a:real^(3,2)finite_sum->real^1) (f:real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ smooth_map_on (ns_ldom (ns69_h c)) a /\
     (!p k. p IN ns_ldom (ns69_h c) /\ ns_zvec k ==> a (ns_tshift k p) = a p) /\
     ns_pfru_bf c f
     ==> ns_pfru_bf c (\p. lift(drop(a p) * drop(f p)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pfru_bf] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  ASM_SIMP_TAC[DROP_VEC; REAL_MUL_RZERO; LIFT_NUM] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_MUL_LIFT_OPEN THEN ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_LDOM]);;

(* The base chart velocity is smooth and Y-independent on ldom.               *)
let NS_PF_RANKUPD_BCHART_SMOOTH = prove
 (`!(c:ns69ctx) n. ns69_fixed c
     ==> smooth_map_on (ns_ldom (ns69_h c)) (\p. ns_bchart c n (fstcart p))`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  REWRITE_TAC[ns_bchart; ns_bcyl] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_LDOM] THEN
  SUBGOAL_THEN
   `(\p:real^(3,2)finite_sum. ns69_uB c (pastecart (vector[ns_unchart (ns69_h c) n (fstcart p)$1; &0;
                                                         ns_unchart (ns69_h c) n (fstcart p)$2])
                                                 (lift(ns_unchart (ns69_h c) n (fstcart p)$3)))) =
    ns69_uB c o
    (\p. pastecart (vector[ns_unchart (ns69_h c) n (fstcart p)$1; &0;
                          ns_unchart (ns69_h c) n (fstcart p)$2])
                   (lift(ns_unchart (ns69_h c) n (fstcart p)$3)))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
  EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
  ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_LDOM; NS_PF_SB_OPEN_T1; NS_PF_SB_UB_SMOOTH] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; SNDCART_PASTECART; LIFT_DROP] THEN
    REWRITE_TAC[ns_ldom; ns_cdom; IN_ELIM_THM; ns_unchart; VECTOR_3] THEN
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < a ==> &1 - a < &1`) THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REWRITE_TAC[NS_PF_RANKUPD_BQ_POS];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_LDOM] THEN
  REWRITE_TAC[ns_unchart; VECTOR_3] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_SMOOTH_VECTOR3 THEN
    ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_LDOM; NS_PF_SB_SM_CONST] THEN CONJ_TAC THEN
    MATCH_MP_TAC NS_PF_SB_SM_MUL THEN
    ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_LDOM; NS_PF_SB_SM_CONST; NS_PF_SB_SMOOTH_FST_COMP];
    REWRITE_TAC[GSYM drop; LIFT_DROP] THEN
    MATCH_MP_TAC NS_PF_SB_SM_SUB THEN
    ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_LDOM; NS_PF_SB_SM_CONST] THEN
    MATCH_MP_TAC NS_PF_SB_SM_MUL THEN
    ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_LDOM; NS_PF_SB_SM_CONST; NS_PF_SB_SMOOTH_FST_COMP]]);;

(* The global integrands of the flux defects and the physical defect field.  *)
let ns_pfru_gith = new_definition
 `ns_pfru_gith (c:ns69ctx) (g:ns69geo) us Hs wpot Psi vth =
    \q:real^(3,2)finite_sum.
      lift(ns_bcyl c (fstcart q)$3 * ns_pfru_gmc c g us Hs wpot Psi vth q$2 +
           ns_bcyl c (fstcart q)$2 * ns_pfru_gmc c g us Hs wpot Psi vth q$3 +
           ns_pfru_gmc c g us Hs wpot Psi vth q$3 * ns_pfru_gmc c g us Hs wpot Psi vth q$2 +
           drop(ns_pfru_gcov (ns_st_vel c g us Hs wpot Psi vth) 3 2 q))`;;

let ns_pfru_giz = new_definition
 `ns_pfru_giz (c:ns69ctx) (g:ns69geo) us Hs wpot Psi vth =
    \q:real^(3,2)finite_sum.
      lift(&2 * ns_bcyl c (fstcart q)$3 * ns_pfru_gmc c g us Hs wpot Psi vth q$3 +
           ns_pfru_gmc c g us Hs wpot Psi vth q$3 pow 2 +
           drop(ns_pfru_gcov (ns_st_vel c g us Hs wpot Psi vth) 3 3 q))`;;

let ns_pfru_dphys = new_definition
 `ns_pfru_dphys (c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth (w:real^2) =
    vector[ns_pfru_phys 0 (ns_pfru_ggr c g us Hs wpot wpr Psi vth) w;
           ns_pfru_phys 2 (ns_pfru_gith c g us Hs wpot Psi vth) w;
           ns_pfru_phys 1 (ns_pfru_giz c g us Hs wpot Psi vth) w -
           &1 / &2 * ns_pfru_phys 2 (ns_pfru_ggr c g us Hs wpot wpr Psi vth) w]:real^3`;;

let NS_PF_RANKUPD_ITH_VIEW = prove
 (`!(c:ns69ctx) g us Hs wpot wpr Psi vth pm n p.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
     ==> lift(ns_bchart c n (fstcart p)$3 * ns_st_meanc c g us Hs wpot Psi vth n p$2 +
              ns_bchart c n (fstcart p)$2 * ns_st_meanc c g us Hs wpot Psi vth n p$3 +
              ns_st_meanc c g us Hs wpot Psi vth n p$3 * ns_st_meanc c g us Hs wpot Psi vth n p$2 +
              drop(ns_st_cov c g us Hs wpot Psi vth n 3 2 p)) =
         ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) (ns_pfru_gith c g us Hs wpot Psi vth) p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL NS_PF_RANKUPD_MEANC_VIEW) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                `pm:real^(3,2)finite_sum->real^1`; `n:num`; `3`; `2`; `p:real^(3,2)finite_sum`]
    NS_PF_RANKUPD_STCOV_VIEW) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ns_view; ns_bchart; ns_pfru_gith; FSTCART_PASTECART; VECTOR_MUL_COMPONENT;
              DROP_CMUL; GSYM NS_PF_RANKUPD_RPOW_SQ] THEN
  REWRITE_TAC[GSYM LIFT_CMUL; LIFT_EQ] THEN REAL_ARITH_TAC);;

let NS_PF_RANKUPD_IZ_VIEW = prove
 (`!(c:ns69ctx) g us Hs wpot wpr Psi vth pm n p.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
     ==> lift(&2 * ns_bchart c n (fstcart p)$3 * ns_st_meanc c g us Hs wpot Psi vth n p$3 +
              ns_st_meanc c g us Hs wpot Psi vth n p$3 pow 2 +
              drop(ns_st_cov c g us Hs wpot Psi vth n 3 3 p)) =
         ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) (ns_pfru_giz c g us Hs wpot Psi vth) p`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC_ALL NS_PF_RANKUPD_MEANC_VIEW) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                `pm:real^(3,2)finite_sum->real^1`; `n:num`; `3`; `3`; `p:real^(3,2)finite_sum`]
    NS_PF_RANKUPD_STCOV_VIEW) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ns_view; ns_bchart; ns_pfru_giz; FSTCART_PASTECART; VECTOR_MUL_COMPONENT;
              DROP_CMUL; GSYM NS_PF_RANKUPD_RPOW_SQ] THEN
  REWRITE_TAC[GSYM LIFT_CMUL; LIFT_EQ] THEN REAL_ARITH_TAC);;

let NS_PF_RANKUPD_BCHART_COMP = prove
 (`!(c:ns69ctx) n k. ns69_fixed c
     ==> smooth_map_on (ns_ldom (ns69_h c)) (\p. lift(ns_bchart c n (fstcart p)$k)) /\
         (!p a. p IN ns_ldom (ns69_h c) /\ ns_zvec a
                ==> lift(ns_bchart c n (fstcart (ns_tshift a p))$k) = lift(ns_bchart c n (fstcart p)$k))`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
    ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_LDOM; NS_PF_RANKUPD_BCHART_SMOOTH];
    REWRITE_TAC[ns_tshift; FSTCART_PASTECART]]);;

let NS_PF_RANKUPD_BF_LIFTED = prove
 (`!(c:ns69ctx) (m:real^(3,2)finite_sum->real).
     ns_pfru_bf c (\p. lift(m p))
     ==> smooth_map_on (ns_ldom (ns69_h c)) (\p. lift(m p)) /\
         (!p k. p IN ns_ldom (ns69_h c) /\ ns_zvec k ==> lift(m (ns_tshift k p)) = lift(m p))`,
  REWRITE_TAC[ns_pfru_bf] THEN MESON_TAC[]);;

let NS_PF_RANKUPD_BF_MUL_REAL = prove
 (`!(c:ns69ctx) (a:real^(3,2)finite_sum->real) (m:real^(3,2)finite_sum->real).
     ns69_fixed c /\ smooth_map_on (ns_ldom (ns69_h c)) (\p. lift(a p)) /\
     (!p k. p IN ns_ldom (ns69_h c) /\ ns_zvec k ==> lift(a (ns_tshift k p)) = lift(a p)) /\
     ns_pfru_bf c (\p. lift(m p))
     ==> ns_pfru_bf c (\p. lift(a p * m p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `\p:real^(3,2)finite_sum. lift(a p)`; `\p:real^(3,2)finite_sum. lift(m p)`]
    NS_PF_RANKUPD_BF_MUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP; ETA_AX]);;

let NS_PF_RANKUPD_ITH_BF = prove
 (`!(c:ns69ctx) n (m2:real^(3,2)finite_sum->real) m3 (w:real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ ns_pfru_bf c (\p. lift(m2 p)) /\ ns_pfru_bf c (\p. lift(m3 p)) /\ ns_pfru_bf c w
     ==> ns_pfru_bf c (\p. lift(ns_bchart c n (fstcart p)$3 * m2 p + ns_bchart c n (fstcart p)$2 * m3 p +
                                m3 p * m2 p + drop(w p)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n:num`; `3`] NS_PF_RANKUPD_BCHART_COMP) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n:num`; `2`] NS_PF_RANKUPD_BCHART_COMP) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `m3:real^(3,2)finite_sum->real`] NS_PF_RANKUPD_BF_LIFTED) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[LIFT_ADD] THEN
  REPEAT(MATCH_MP_TAC NS_PF_RANKUPD_BF_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC) THEN
  REWRITE_TAC[LIFT_DROP; ETA_AX] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_RANKUPD_BF_MUL_REAL THEN ASM_REWRITE_TAC[]);;

let NS_PF_RANKUPD_IZ_BF = prove
 (`!(c:ns69ctx) n (m3:real^(3,2)finite_sum->real) (w:real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ ns_pfru_bf c (\p. lift(m3 p)) /\ ns_pfru_bf c w
     ==> ns_pfru_bf c (\p. lift(&2 * ns_bchart c n (fstcart p)$3 * m3 p + m3 p pow 2 + drop(w p)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n:num`; `3`] NS_PF_RANKUPD_BCHART_COMP) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `m3:real^(3,2)finite_sum->real`] NS_PF_RANKUPD_BF_LIFTED) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (ns_ldom (ns69_h c)) (\p. lift(&2 * ns_bchart c n (fstcart p)$3))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_SM_MUL THEN
    ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_LDOM; NS_PF_SB_SM_CONST]; ALL_TAC] THEN
  REWRITE_TAC[LIFT_ADD; REAL_POW_2; REAL_MUL_ASSOC] THEN
  REPEAT(MATCH_MP_TAC NS_PF_RANKUPD_BF_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC) THEN
  REWRITE_TAC[LIFT_DROP; ETA_AX] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_RANKUPD_BF_MUL_REAL THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_tshift; FSTCART_PASTECART]);;

(* CHART COMPATIBILITY OF THE DEFECTS: the band-n defects are the band-n     *)
(* normalization of one physical defect field.                               *)
let NS_PF_RANKUPD_DEFECT_COMPAT = prove
 (`!(c:ns69ctx) g us Hs wpot wpr Psi vth pm n (y:real^2).
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     (?a. ns_mcls c (ns69g_n0 g) a (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$2))) /\
     (?a. ns_mcls c (ns69g_n0 g) a (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3))) /\
     (?a. ns_mcls c (ns69g_n0 g) a (\n. ns_st_cov c g us Hs wpot Psi vth n 3 2)) /\
     (?a. ns_mcls c (ns69g_n0 g) a (\n. ns_st_cov c g us Hs wpot Psi vth n 3 3)) /\
     (?mu. ns_mcls c (ns69g_n0 g) mu (ns_st_gr c g us Hs wpot wpr Psi vth)) /\
     ns69g_n0 g <= n /\ y IN ns_ztdom (ns69_h c)
     ==> ns_st_defects c g us Hs wpot wpr Psi vth n y =
         ns_pfru_scale (ns69_h c) n
           (ns_pfru_dphys c g us Hs wpot wpr Psi vth (ns_pfru_zphys (ns69_h c) n y))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `a2:real`) (CONJUNCTS_THEN2 (X_CHOOSE_TAC `a3:real`)
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `b2:real`) (CONJUNCTS_THEN2 (X_CHOOSE_TAC `b3:real`)
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `mu:real`) STRIP_ASSUME_TAC))))))) THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  MAP_EVERY (fun t -> MP_TAC(BETA_RULE(MATCH_MP NS_PF_RANKUPD_MCLS_BF
                        (CONJ (ASSUME t) (ASSUME `ns69g_n0 g <= n`)))))
   [`ns_mcls c (ns69g_n0 g) a2 (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$2))`;
    `ns_mcls c (ns69g_n0 g) a3 (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3))`;
    `ns_mcls c (ns69g_n0 g) b2 (\n. ns_st_cov c g us Hs wpot Psi vth n 3 2)`;
    `ns_mcls c (ns69g_n0 g) b3 (\n. ns_st_cov c g us Hs wpot Psi vth n 3 3)`;
    `ns_mcls c (ns69g_n0 g) mu (ns_st_gr c g us Hs wpot wpr Psi vth)`] THEN
  REPEAT DISCH_TAC THEN
  REWRITE_TAC[ns_st_defects] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ns_rmom 0 (ns_st_gr c g us Hs wpot wpr Psi vth n) y =
    ns_bQ n rpow ((&2 * ns_aexp (ns69_h c) + &1 / &2) - (&0 + &1) / &2) *
    ns_pfru_phys 0 (ns_pfru_ggr c g us Hs wpot wpr Psi vth) (ns_pfru_zphys (ns69_h c) n y) /\
    ns_rmom 2 (ns_st_gr c g us Hs wpot wpr Psi vth n) y =
    ns_bQ n rpow ((&2 * ns_aexp (ns69_h c) + &1 / &2) - (&2 + &1) / &2) *
    ns_pfru_phys 2 (ns_pfru_ggr c g us Hs wpot wpr Psi vth) (ns_pfru_zphys (ns69_h c) n y)`
    (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_RMOM_BF THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_GR_VIEW THEN
    EXISTS_TAC `pm:real^(3,2)finite_sum->real^1` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_rmom 2 (\p. lift(ns_bchart c n (fstcart p)$3 * ns_st_meanc c g us Hs wpot Psi vth n p$2 +
                        ns_bchart c n (fstcart p)$2 * ns_st_meanc c g us Hs wpot Psi vth n p$3 +
                        ns_st_meanc c g us Hs wpot Psi vth n p$3 * ns_st_meanc c g us Hs wpot Psi vth n p$2 +
                        drop(ns_st_cov c g us Hs wpot Psi vth n 3 2 p))) y =
    ns_bQ n rpow (&2 * ns_aexp (ns69_h c) - (&2 + &1) / &2) *
    ns_pfru_phys 2 (ns_pfru_gith c g us Hs wpot Psi vth) (ns_pfru_zphys (ns69_h c) n y) /\
    ns_rmom 1 (\p. lift(&2 * ns_bchart c n (fstcart p)$3 * ns_st_meanc c g us Hs wpot Psi vth n p$3 +
                        ns_st_meanc c g us Hs wpot Psi vth n p$3 pow 2 +
                        drop(ns_st_cov c g us Hs wpot Psi vth n 3 3 p))) y =
    ns_bQ n rpow (&2 * ns_aexp (ns69_h c) - (&1 + &1) / &2) *
    ns_pfru_phys 1 (ns_pfru_giz c g us Hs wpot Psi vth) (ns_pfru_zphys (ns69_h c) n y)`
    (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_RMOM_BF THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_ITH_VIEW THEN
      MAP_EVERY EXISTS_TAC [`wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                            `pm:real^(3,2)finite_sum->real^1`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_RANKUPD_ITH_BF THEN ASM_REWRITE_TAC[ETA_AX];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_IZ_VIEW THEN
      MAP_EVERY EXISTS_TAC [`wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                            `pm:real^(3,2)finite_sum->real^1`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_RANKUPD_IZ_BF THEN ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pfru_scale; ns_pfru_dphys; VECTOR_3] THEN
  SUBGOAL_THEN `(&2 * ns_aexp (ns69_h c) + &1 / &2) - (&0 + &1) / &2 = &2 * ns_aexp (ns69_h c) /\
                &2 * ns_aexp (ns69_h c) - (&2 + &1) / &2 = &2 * ns_aexp (ns69_h c) - &3 / &2 /\
                &2 * ns_aexp (ns69_h c) - (&1 + &1) / &2 = &2 * ns_aexp (ns69_h c) - &1 /\
                (&2 * ns_aexp (ns69_h c) + &1 / &2) - (&2 + &1) / &2 = &2 * ns_aexp (ns69_h c) - &1`
    (fun th -> REWRITE_TAC[th]) THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN REAL_ARITH_TAC);;

print_string "NS_PF_RANKUPD_F9B_LOADED\n";;

print_string "NS_PF_RANKUPD_F9_LOADED\n";;

(* ========================================================================= *)
(* Fragment f10: the physical target field.  The band region (Z, T) <->      *)
(* physical (z, t), the physical region covered by the bands n >= n0 (it is  *)
(* t < 1, q(z, 1 - t) < 4 Q_n0, the (z, t)-shadow of ns_creg), and the       *)
(* smoothness of the physical defect field: near a point of band n it is the *)
(* band-n defect read back through the chart, which is smooth on ztdom by   *)
(* the moment class S_alpha.                                                 *)
(* ========================================================================= *)

let NS_PF_RANKUPD_ZT_ZPHYS = prove
 (`!h n (y:real^2) (w:real^2).
     ns_pfru_zt h n (ns_pfru_zphys h n y) = y /\ ns_pfru_zphys h n (ns_pfru_zt h n w) = w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pfru_zt; ns_pfru_zphys; VECTOR_2] THEN
  MP_TAC(SPECL [`n:num`; `ns_dexp h`] NS_PF_RANKUPD_BQ_RPOW_POS) THEN
  MP_TAC(SPEC `n:num` NS_PF_RANKUPD_BQ_POS) THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2] THEN CONV_TAC REAL_FIELD);;

let NS_PF_RANKUPD_OPEN_ZTDOM = prove
 (`!h. &0 < h /\ h < &1 / &2 ==> open (ns_ztdom h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_ztdom h =
                {y:real^2 | y IN {w:real^2 | &0 < w$2} /\
                            lift(ns_q h (y$1) (y$2)) IN
                            {v:real^1 | inv(&4) < v$1} INTER {v:real^1 | v$1 < &4}}`
    SUBST1_TAC THENL
   [REWRITE_TAC[ns_ztdom; EXTENSION; IN_ELIM_THM; IN_INTER; GSYM drop; LIFT_DROP];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_SIMP_TAC[NS_Q_SMOOTH_2D];
    REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
    MATCH_MP_TAC OPEN_INTER THEN
    REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT]]);;

let NS_PF_RANKUPD_ZT_CONT = prove
 (`!h n. (ns_pfru_zt h n) continuous_on (:real^2)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
  SUBGOAL_THEN `ns_pfru_zt h n =
                (\w:real^2. vector[w$1 / ns_bQ n rpow ns_dexp h; (&1 - w$2) / ns_bQ n]:real^2)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_pfru_zt]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_SB_SMOOTH_VECTOR2 THEN REWRITE_TAC[OPEN_UNIV] THEN
  REWRITE_TAC[real_div] THEN CONJ_TAC THEN MATCH_MP_TAC NS_PF_SB_SM_MUL THEN
  SIMP_TAC[OPEN_UNIV; NS_PF_SB_SM_CONST; SMOOTH_MAP_ON_LIFT_COORDINATE] THEN
  MATCH_MP_TAC NS_PF_SB_SM_SUB THEN
  SIMP_TAC[OPEN_UNIV; NS_PF_SB_SM_CONST; SMOOTH_MAP_ON_LIFT_COORDINATE]);;

let NS_PF_RANKUPD_OPEN_ZTPRE = prove
 (`!h n. &0 < h /\ h < &1 / &2 ==> open {w:real^2 | ns_pfru_zt h n w IN ns_ztdom h}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_pfru_zt h n`; `(:real^2)`; `ns_ztdom h`] CONTINUOUS_OPEN_PREIMAGE) THEN
  ASM_SIMP_TAC[OPEN_UNIV; NS_PF_RANKUPD_ZT_CONT; NS_PF_RANKUPD_OPEN_ZTDOM; IN_UNIV]);;

let NS_PF_RANKUPD_OPEN_REG = prove
 (`!h n0. &0 < h /\ h < &1 / &2 ==> open (ns_pfru_reg h n0)`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[OPEN_SUBOPEN] THEN
  REWRITE_TAC[ns_pfru_reg; IN_ELIM_THM] THEN X_GEN_TAC `w:real^2` THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `{w:real^2 | ns_pfru_zt h n w IN ns_ztdom h}` THEN
  ASM_SIMP_TAC[NS_PF_RANKUPD_OPEN_ZTPRE; IN_ELIM_THM; SUBSET] THEN
  X_GEN_TAC `v:real^2` THEN DISCH_TAC THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[]);;

(* The hypotheses of the compatibility theorem, packaged.                     *)
let ns_pfru_comp = new_definition
 `ns_pfru_comp (c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm <=>
    ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
    (?a. ns_mcls c (ns69g_n0 g) a (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$2))) /\
    (?a. ns_mcls c (ns69g_n0 g) a (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3))) /\
    (?a. ns_mcls c (ns69g_n0 g) a (\n. ns_st_cov c g us Hs wpot Psi vth n 3 2)) /\
    (?a. ns_mcls c (ns69g_n0 g) a (\n. ns_st_cov c g us Hs wpot Psi vth n 3 3)) /\
    (?mu. ns_mcls c (ns69g_n0 g) mu (ns_st_gr c g us Hs wpot wpr Psi vth))`;;

let ns_pfru_unscale = new_definition
 `ns_pfru_unscale h n (v:real^3) =
    vector[inv(ns_bQ n rpow (&2 * ns_aexp h)) * v$1;
           inv(ns_bQ n rpow (&2 * ns_aexp h - &3 / &2)) * v$2;
           inv(ns_bQ n rpow (&2 * ns_aexp h - &1)) * v$3]:real^3`;;

let NS_PF_RANKUPD_UNSCALE_SCALE = prove
 (`!h n v. ns_pfru_unscale h n (ns_pfru_scale h n v) = v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pfru_unscale; ns_pfru_scale; VECTOR_3] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; REAL_MUL_ASSOC] THEN
  SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ; NS_PF_RANKUPD_BQ_RPOW_POS; REAL_MUL_LID]);;

let NS_PF_RANKUPD_DP_LOCAL = prove
 (`!(c:ns69ctx) g us Hs wpot wpr Psi vth pm n (w:real^2).
     ns_pfru_comp c g us Hs wpot wpr Psi vth pm /\ ns69g_n0 g <= n /\
     ns_pfru_zt (ns69_h c) n w IN ns_ztdom (ns69_h c)
     ==> ns_pfru_dphys c g us Hs wpot wpr Psi vth w =
         ns_pfru_unscale (ns69_h c) n
           (ns_st_defects c g us Hs wpot wpr Psi vth n (ns_pfru_zt (ns69_h c) n w))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pfru_comp] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                `pm:real^(3,2)finite_sum->real^1`; `n:num`;
                `ns_pfru_zt (ns69_h c) n w`] NS_PF_RANKUPD_DEFECT_COMPAT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NS_PF_RANKUPD_UNSCALE_SCALE; NS_PF_RANKUPD_ZT_ZPHYS]);;

let NS_PF_RANKUPD_DP_SMOOTH = prove
 (`!(c:ns69ctx) g us Hs wpot wpr Psi vth pm.
     ns_pfru_comp c g us Hs wpot wpr Psi vth pm /\
     (!n. ns69g_n0 g <= n
          ==> smooth_map_on (ns_ztdom (ns69_h c)) (ns_st_defects c g us Hs wpot wpr Psi vth n))
     ==> smooth_map_on (ns_pfru_reg (ns69_h c) (ns69g_n0 g))
                       (ns_pfru_dphys c g us Hs wpot wpr Psi vth)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_pfru_comp; ns69_setup]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MATCH_MP_TAC NS_QSCALE_SMOOTH_LOCAL THEN ASM_SIMP_TAC[NS_PF_RANKUPD_OPEN_REG] THEN
  X_GEN_TAC `w0:real^2` THEN REWRITE_TAC[ns_pfru_reg; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `{w:real^2 | ns_pfru_zt (ns69_h c) n w IN ns_ztdom (ns69_h c)}` THEN
  ASM_SIMP_TAC[NS_PF_RANKUPD_OPEN_ZTPRE; IN_ELIM_THM] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `v:real^2` THEN DISCH_TAC THEN
    EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC `\w:real^2. ns_pfru_unscale (ns69_h c) n
                (ns_st_defects c g us Hs wpot wpr Psi vth n (ns_pfru_zt (ns69_h c) n w))` THEN
  ASM_SIMP_TAC[NS_PF_RANKUPD_OPEN_ZTPRE; IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `v:real^2` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN BETA_TAC THEN
    MATCH_MP_TAC NS_PF_RANKUPD_DP_LOCAL THEN
    EXISTS_TAC `pm:real^(3,2)finite_sum->real^1` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\w:real^2. ns_pfru_unscale (ns69_h c) n
                  (ns_st_defects c g us Hs wpot wpr Psi vth n (ns_pfru_zt (ns69_h c) n w))) =
    (\v. ns_pfru_unscale (ns69_h c) n v) o
    (ns_st_defects c g us Hs wpot wpr Psi vth n o ns_pfru_zt (ns69_h c) n)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^3)` THEN
  ASM_SIMP_TAC[NS_PF_RANKUPD_OPEN_ZTPRE; OPEN_UNIV; SUBSET_UNIV] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_ztdom (ns69_h c)` THEN
    ASM_SIMP_TAC[NS_PF_RANKUPD_OPEN_ZTPRE; NS_PF_RANKUPD_OPEN_ZTDOM] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^2)` THEN
    REWRITE_TAC[SUBSET_UNIV] THEN
    SUBGOAL_THEN `ns_pfru_zt (ns69_h c) n =
                  (\w:real^2. vector[w$1 / ns_bQ n rpow ns_dexp (ns69_h c); (&1 - w$2) / ns_bQ n]:real^2)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_pfru_zt]; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_SB_SMOOTH_VECTOR2 THEN REWRITE_TAC[OPEN_UNIV] THEN
    REWRITE_TAC[real_div] THEN CONJ_TAC THEN MATCH_MP_TAC NS_PF_SB_SM_MUL THEN
    SIMP_TAC[OPEN_UNIV; NS_PF_SB_SM_CONST; SMOOTH_MAP_ON_LIFT_COORDINATE] THEN
    MATCH_MP_TAC NS_PF_SB_SM_SUB THEN
    SIMP_TAC[OPEN_UNIV; NS_PF_SB_SM_CONST; SMOOTH_MAP_ON_LIFT_COORDINATE];
    REWRITE_TAC[ns_pfru_unscale] THEN MATCH_MP_TAC NS_PF_SB_SMOOTH_VECTOR3 THEN
    REWRITE_TAC[OPEN_UNIV] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_PF_SB_SM_MUL THEN
    SIMP_TAC[OPEN_UNIV; NS_PF_SB_SM_CONST; SMOOTH_MAP_ON_LIFT_COORDINATE]]);;

print_string "NS_PF_RANKUPD_F10_LOADED\n";;

(* ========================================================================= *)
(* Fragment vg: general facts on band views: smoothness of views of fields *)
(* smooth on creg, Y-independence and torus translations of views, line    *)
(* slots, radial moments of band functions (congruence, integrability on   *)
(* the half-line, additivity), Y-means of Y-independent functions.         *)
(* ========================================================================= *)

let NS_PF_RANKUPD_OPEN_POS1 = prove
 (`open {x:real^1 | &0 < drop x}`,
  REWRITE_TAC[drop; GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]);;

let NS_PF_RANKUPD_JIPOW_CMUL = prove
 (`!i c (x:real^2). ns_Jipow i (c % x) = c % ns_Jipow i x`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ns_Jipow] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_Jginv; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_PF_RANKUPD_JIPOW_SND_LINEAR = prove
 (`!i. linear (\p:real^(3,2)finite_sum. ns_Jipow i (sndcart p))`,
  GEN_TAC THEN REWRITE_TAC[linear; SNDCART_ADD; SNDCART_CMUL;
    NS_PF_RANKUPD_JIPOW_ADD; NS_PF_RANKUPD_JIPOW_CMUL]);;

(* Band views of fields smooth on creg are smooth on ldom.                   *)

let NS_PF_RANKUPD_VIEW_SMOOTH = prove
 (`!(c:ns69ctx) g n a (G:real^(3,2)finite_sum->real^N).
     ns69_fixed c /\ ns69g_n0 g <= n /\ smooth_map_on (ns_creg c g) G
     ==> smooth_map_on (ns_ldom (ns69_h c)) (ns_view (ns69_h c) n a G)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  REWRITE_TAC[ns_view] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN
  ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_LDOM] THEN
  SUBGOAL_THEN
   `(\p:real^(3,2)finite_sum. (G:real^(3,2)finite_sum->real^N)
       (pastecart (ns_unchart (ns69_h c) n (fstcart p)) (ns_Jipow (ns_clev (ns69_h c) n) (sndcart p)))) =
    G o (\p. pastecart (ns_unchart (ns69_h c) n (fstcart p)) (ns_Jipow (ns_clev (ns69_h c) n) (sndcart p)))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_creg c g` THEN
  ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_LDOM; NS_PF_RANKUPD_CREG_OPEN] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN
    REWRITE_TAC[ns_ldom; IN_ELIM_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC NS_PF_RANKUPD_LDOM_CREG THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_LDOM] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ns_unchart] THEN MATCH_MP_TAC NS_PF_SB_SMOOTH_VECTOR3 THEN
    ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_LDOM] THEN REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC NS_PF_SB_SM_SUB THEN ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_LDOM; NS_PF_SB_SM_CONST]) THEN
    MATCH_MP_TAC NS_PF_SB_SM_MUL THEN
    ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_LDOM; NS_PF_SB_SM_CONST; NS_PF_SB_SMOOTH_FST_COMP];
    REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN THEN
    ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_LDOM] THEN
    REWRITE_TAC[NS_PF_RANKUPD_JIPOW_SND_LINEAR]]);;

(* Line forms in the lifted chart space.                                     *)
let NS_PF_RANKUPD_LINE_SLOT = prove
 (`!(p:real^(3,2)finite_sum) s.
     p + s % basis 1 = pastecart (fstcart p + s % basis 1) (sndcart p) /\
     p + s % basis 4 = pastecart (fstcart p) (sndcart p + s % basis 1) /\
     p + s % basis 5 = pastecart (fstcart p) (sndcart p + s % basis 2)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `basis 1:real^(3,2)finite_sum = pastecart (basis 1) (vec 0) /\
                basis 4:real^(3,2)finite_sum = pastecart (vec 0) (basis 1) /\
                basis 5:real^(3,2)finite_sum = pastecart (vec 0) (basis 2)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(SPEC `1` (CONJUNCT1 NS_TI_BASIS_SLOTS));
      MP_TAC(SPEC `1` (CONJUNCT2 NS_TI_BASIS_SLOTS));
      MP_TAC(SPEC `2` (CONJUNCT2 NS_TI_BASIS_SLOTS))] THEN
    CONV_TAC NUM_REDUCE_CONV THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[PASTECART_EQ; FSTCART_ADD; SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL;
              FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_MUL_RZERO; VECTOR_ADD_RID]);;

let NS_PF_RANKUPD_VIEW_YINDEP = prove
 (`!h n a (G:real^(3,2)finite_sum->real^N) x H H'.
     (!q b. G(ns_tshift b q) = G q)
     ==> ns_view h n a G (pastecart x H) = ns_view h n a G (pastecart x H')`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_view; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  AP_TERM_TAC THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(ISPECL
    [`pastecart (ns_unchart h n x) (ns_Jipow (ns_clev h n) H'):real^(3,2)finite_sum`;
     `ns_Jipow (ns_clev h n) H - ns_Jipow (ns_clev h n) H'`] th)) THEN
  REWRITE_TAC[ns_tshift; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  REWRITE_TAC[VECTOR_ARITH `b + a - b:real^2 = a`]);;

let NS_PF_RANKUPD_YMEAN_YCONST = prove
 (`!(f:real^(3,2)finite_sum->real^N) x H0.
     (!H. f(pastecart x H) = f(pastecart x H0)) ==> ns_ymean f x = f(pastecart x H0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_ymean] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `integral (interval[vec 0:real^2,vec 1]) (\y. (f:real^(3,2)finite_sum->real^N) (pastecart x H0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_EQ THEN GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    FIRST_ASSUM MATCH_ACCEPT_TAC;
    REWRITE_TAC[INTEGRAL_CONST; CONTENT_UNIT; VECTOR_MUL_LID]]);;

let NS_PF_RANKUPD_RMOM_CONG = prove
 (`!h e (f:real^(3,2)finite_sum->real^1) g (y:real^2).
     y IN ns_ztdom h /\ (!p. p IN ns_ldom h ==> f p = g p)
     ==> ns_rmom e f y = ns_rmom e g y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_rmom] THEN
  MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `{&0}` THEN
  REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `s:real` THEN STRIP_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[ns_ymean] THEN MATCH_MP_TAC INTEGRAL_EQ THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[] THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `(y:real^2) IN ns_ztdom h` THEN
  REWRITE_TAC[ns_ztdom; ns_ldom; ns_cdom; IN_ELIM_THM; FSTCART_PASTECART; ns_qs; VECTOR_3] THEN
  ASM_REAL_ARITH_TAC);;

(* The moment integrand of a band function is integrable on the half-line.  *)

let NS_PF_RANKUPD_BF_RMOM_INT = prove
 (`!(c:ns69ctx) e (f:real^(3,2)finite_sum->real^1) (y:real^2).
     ns69_fixed c /\ ns_pfru_bf c f /\ y IN ns_ztdom (ns69_h c)
     ==> (\s. s pow e * drop(ns_ymean f (vector[s; y$1; y$2]))) real_integrable_on {s | &0 <= s}`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  UNDISCH_TAC `ns_pfru_bf c (f:real^(3,2)finite_sum->real^1)` THEN
  REWRITE_TAC[ns_pfru_bf] THEN STRIP_TAC THEN
  ABBREV_TAC `q0 = ns_q (ns69_h c) ((y:real^2)$1) (y$2)` THEN
  SUBGOAL_THEN `&0 < (y:real^2)$2 /\ inv(&4) < q0 /\ q0 < &4` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(y:real^2) IN ns_ztdom (ns69_h c)` THEN EXPAND_TAC "q0" THEN
    REWRITE_TAC[ns_ztdom; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!s. &0 < s ==> vector[s; (y:real^2)$1; y$2]:real^3 IN ns_cdom (ns69_h c)` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_cdom; IN_ELIM_THM; ns_qs; VECTOR_3] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `Fn = \s. if &0 < s then s pow e * drop(ns_ymean (f:real^(3,2)finite_sum->real^1)
                                                         (vector[s; (y:real^2)$1; y$2]))
                     else &0` THEN
  ABBREV_TAC `lo = sqrt(&2 * q0 * ns69_Xa c)` THEN ABBREV_TAC `hi = sqrt(&2 * q0 * ns69_Xb c)` THEN
  SUBGOAL_THEN `&0 < q0` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < lo /\ lo < hi` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["lo"; "hi"] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN
      REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_MONO_LT THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Fn:real->real`; `lo:real`; `hi:real`; `&1`] NS_PF_MEANFIX_HALFLINE_SCALE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_ON_EQ THEN
      EXISTS_TAC `\s. s pow e * drop(ns_ymean (f:real^(3,2)finite_sum->real^1)
                                        (vector[s; (y:real^2)$1; y$2]))` THEN
      CONJ_TAC THENL
       [X_GEN_TAC `s:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
        EXPAND_TAC "Fn" THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN
      SIMP_TAC[REAL_CONTINUOUS_ON_POW; REAL_CONTINUOUS_ON_ID] THEN
      REWRITE_TAC[REAL_CONTINUOUS_ON; o_DEF; LIFT_DROP] THEN
      SUBGOAL_THEN
       `(\v:real^1. ns_ymean (f:real^(3,2)finite_sum->real^1) (vector[drop v; (y:real^2)$1; y$2])) =
        (\x. ns_ymean f x) o (\v. vector[drop v; y$1; y$2]:real^3)` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
        REWRITE_TAC[SUBSET_UNIV] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
        MATCH_MP_TAC NS_PF_SB_SMOOTH_VECTOR3 THEN
        REWRITE_TAC[OPEN_UNIV; NS_PF_SB_SM_CONST; LIFT_DROP; SMOOTH_MAP_ON_ID; ETA_AX];
        MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `ns_cdom (ns69_h c)` THEN CONJ_TAC THENL
         [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
          MATCH_MP_TAC NS_PF_RANKUPD_YMEAN_SMOOTH THEN ASM_REWRITE_TAC[];
          REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_REAL_INTERVAL] THEN
          X_GEN_TAC `s:real` THEN STRIP_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]];
      ALL_TAC] THEN
    X_GEN_TAC `s:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN DISCH_TAC THEN
    EXPAND_TAC "Fn" THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `ns_ymean (f:real^(3,2)finite_sum->real^1) (vector[s; (y:real^2)$1; y$2]) = vec 0`
      (fun th -> REWRITE_TAC[th; DROP_VEC; REAL_MUL_RZERO]) THEN
    MATCH_MP_TAC NS_PF_RANKUPD_YMEAN_OFFSHELL THEN
    MAP_EVERY EXISTS_TAC [`ns69_h c`; `ns69_Xa c`; `ns69_Xb c`] THEN
    ASM_SIMP_TAC[] THEN
    CONJ_TAC THENL [ALL_TAC; RULE_ASSUM_TAC(REWRITE_RULE[ns_cshell]) THEN ASM_REWRITE_TAC[]] THEN
    REWRITE_TAC[ns_Xc; ns_qs; VECTOR_3] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < &2 * q0` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_LT_RDIV_EQ] THEN
    SUBGOAL_THEN `s pow 2 < &2 * q0 * ns69_Xa c \/ &2 * q0 * ns69_Xb c < s pow 2` MP_TAC THENL
     [UNDISCH_TAC `~(lo <= s /\ s <= hi)` THEN MAP_EVERY EXPAND_TAC ["lo"; "hi"] THEN
      REWRITE_TAC[DE_MORGAN_THM; REAL_NOT_LE] THEN
      GEN_REWRITE_TAC (LAND_CONV o BINOP_CONV o ONCE_DEPTH_CONV)
        [GSYM(MATCH_MP POW_2_SQRT (MATCH_MP REAL_LT_IMP_LE (ASSUME `&0 < s`)))] THEN
      REWRITE_TAC[SQRT_MONO_LT_EQ];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[real_integrable_on] THEN
  EXISTS_TAC `real_integral (real_interval[lo,hi]) (Fn:real->real)` THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `Fn:real->real` THEN EXISTS_TAC `{&0}` THEN
  ASM_REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `s:real` THEN STRIP_TAC THEN EXPAND_TAC "Fn" THEN
  SUBGOAL_THEN `&0 < s` (fun th -> REWRITE_TAC[th]) THEN ASM_REAL_ARITH_TAC);;

let NS_PF_RANKUPD_SLICE_INTEGRABLE = prove
 (`!h (f:real^(3,2)finite_sum->real^N) x.
     smooth_map_on (ns_ldom h) f /\ x IN ns_cdom h
     ==> (\y. f(pastecart x y)) integrable_on interval[vec 0:real^2,vec 1]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
  SUBGOAL_THEN `(\y:real^2. (f:real^(3,2)finite_sum->real^N) (pastecart x y)) = f o (\y. pastecart x y)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `ns_ldom h` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ns_ldom; IN_ELIM_THM; FSTCART_PASTECART] THEN
    ASM_REWRITE_TAC[]]);;

let NS_PF_RANKUPD_RMOM_ADD = prove
 (`!(c:ns69ctx) e (f:real^(3,2)finite_sum->real^1) g (y:real^2).
     ns69_fixed c /\ ns_pfru_bf c f /\ ns_pfru_bf c g /\ y IN ns_ztdom (ns69_h c)
     ==> ns_rmom e (\p. f p + g p) y = ns_rmom e f y + ns_rmom e g y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (ns_ldom (ns69_h c)) (f:real^(3,2)finite_sum->real^1) /\
                smooth_map_on (ns_ldom (ns69_h c)) (g:real^(3,2)finite_sum->real^1)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_pfru_bf]; ALL_TAC] THEN
  REWRITE_TAC[ns_rmom] THEN
  W(fun (asl,w) -> MP_TAC(ISPECL [`c:ns69ctx`; `e:num`] NS_PF_RANKUPD_BF_RMOM_INT)) THEN
  DISCH_THEN(fun th -> MP_TAC(SPECL [`f:real^(3,2)finite_sum->real^1`; `y:real^2`] th) THEN
                       MP_TAC(SPECL [`g:real^(3,2)finite_sum->real^1`; `y:real^2`] th)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM REAL_INTEGRAL_ADD] THEN
  MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `{&0}` THEN
  REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `s:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `vector[s; (y:real^2)$1; y$2]:real^3 IN ns_cdom (ns69_h c)` ASSUME_TAC THENL
   [UNDISCH_TAC `(y:real^2) IN ns_ztdom (ns69_h c)` THEN
    REWRITE_TAC[ns_ztdom; ns_cdom; IN_ELIM_THM; ns_qs; VECTOR_3] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_ymean] THEN
  MP_TAC(BETA_RULE(ISPECL
    [`\y':real^2. (f:real^(3,2)finite_sum->real^1) (pastecart (vector[s; (y:real^2)$1; y$2]) y')`;
     `\y':real^2. (g:real^(3,2)finite_sum->real^1) (pastecart (vector[s; (y:real^2)$1; y$2]) y')`;
     `interval[vec 0:real^2,vec 1]`] INTEGRAL_ADD)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_SLICE_INTEGRABLE THEN
    EXISTS_TAC `ns69_h c` THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[DROP_ADD] THEN REAL_ARITH_TAC);;

(* The bumps vanish off the reserved patch, hence off the shell.             *)

let NS_PF_RANKUPD_VIEW_TSHIFT = prove
 (`!h n a (G:real^(3,2)finite_sum->real^N) p k.
     (!q b. G(ns_tshift b q) = G q)
     ==> ns_view h n a G (ns_tshift k p) = ns_view h n a G p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_view; ns_tshift; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  AP_TERM_TAC THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(ISPECL
    [`pastecart (ns_unchart h n (fstcart (p:real^(3,2)finite_sum)))
                (ns_Jipow (ns_clev h n) (sndcart p)):real^(3,2)finite_sum`;
     `ns_Jipow (ns_clev h n) (sndcart (p:real^(3,2)finite_sum) + (k:real^2)) -
      ns_Jipow (ns_clev h n) (sndcart p)`] th)) THEN
  REWRITE_TAC[ns_tshift; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  REWRITE_TAC[VECTOR_ARITH `b + a - b:real^2 = a`]);;

print_string "NS_PF_RANKUPD_VG_LOADED\n";;

(* ========================================================================= *)
(* Fragment v1: the full mean residual (with the mean pressure) is a band   *)
(* view of one global lifted field, as g_r is (NS_PF_RANKUPD_GR_VIEW).       *)
(* ========================================================================= *)

let NS_PF_RANKUPD_MRES_VIEW = prove
 (`!(c:ns69ctx) g us Hs wpot wpr Psi vth pm n p.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
     ==> ns_st_mres c g us Hs wpot wpr Psi vth pm n p =
         ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c) + &1 / &2)
                 (ns_pfru_gm (ns_st_res c g us Hs wpot wpr Psi vth pm)) p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  REWRITE_TAC[ns_st_mres] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `&2 * ns_aexp (ns69_h c) + &1 / &2`;
                 `ns_st_res c g us Hs wpot wpr Psi vth pm`; `p:real^(3,2)finite_sum`]
    NS_PF_RANKUPD_CMEAN_VIEW) THEN
  DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_RANKUPD_STRES_SMOOTH THEN
  EXISTS_TAC `pm:real^(3,2)finite_sum->real^1` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ns_st_regular c g us Hs wpot wpr Psi vth pm` THEN
  REWRITE_TAC[ns_st_regular; FORALL_IN_INSERT; NOT_IN_EMPTY] THEN SIMP_TAC[]);;

print_string "NS_PF_RANKUPD_V1_LOADED\n";;

(* ========================================================================= *)
(* Fragment v2: chart compatibility of the radial operators T_e (8.6).  The  *)
(* band-n operator ns_Te of the band-n view (exponent a) of a global lifted  *)
(* scalar G is the band-n view (exponent a - 1/2) of ONE physical radial     *)
(* integral ns_pfru_te: the phase-following shift H + Mfac (s^d - R^d) v_r  *)
(* is (rho^d - r^d) v_r in absolute torus coordinates (Jg v_r = Lg v_r) and  *)
(* the radial integrals over [0, R] and [0, oo) rescale by r = sqrt(Q) R.    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Real-line facts: functions continuous on [lo, hi] and zero elsewhere on   *)
(* (0, oo); their integrals on [0, R] and [0, oo) and under stretching.      *)
(* ------------------------------------------------------------------------- *)

let NS_PF_RANKUPD_LINE_FN = prove
 (`!(psi:real->real) lo hi.
     &0 < lo /\ psi real_continuous_on real_interval[lo,hi] /\
     (!s. &0 < s /\ ~(s IN real_interval[lo,hi]) ==> psi s = &0)
     ==> (\s. if &0 < s then psi s else &0) real_continuous_on real_interval[lo,hi] /\
         (!s. ~(s IN real_interval[lo,hi]) ==> (\s. if &0 < s then psi s else &0) s = &0) /\
         (!s. &0 < s ==> (\s. if &0 < s then psi s else &0) s = psi s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_EQ THEN EXISTS_TAC `psi:real->real` THEN
    ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN X_GEN_TAC `s:real` THEN STRIP_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `s:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[];
    SIMP_TAC[]]);;

let NS_PF_RANKUPD_LINE_INT = prove
 (`!(psi:real->real) lo hi R.
     &0 < lo /\ lo < hi /\ psi real_continuous_on real_interval[lo,hi] /\
     (!s. &0 < s /\ ~(s IN real_interval[lo,hi]) ==> psi s = &0)
     ==> psi real_integrable_on real_interval[&0,R] /\ psi real_integrable_on {s | &0 <= s}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`psi:real->real`; `lo:real`; `hi:real`] NS_PF_RANKUPD_LINE_FN) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `Fn = \s. if &0 < s then (psi:real->real) s else &0` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Fn:real->real`; `lo:real`; `hi:real`; `&1`] NS_PF_MEANFIX_HALFLINE_SCALE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_01]; DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `(Fn:real->real) real_integrable_on real_interval[&0,R]` MP_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_SUBINTERVAL THEN
      MAP_EVERY EXISTS_TAC [`&0`; `max R hi`] THEN CONJ_TAC THENL
       [REWRITE_TAC[real_integrable_on] THEN
        EXISTS_TAC `real_integral (real_interval[lo,hi]) (Fn:real->real)` THEN
        MATCH_MP_TAC HAS_REAL_INTEGRAL_ON_SUPERSET THEN
        EXISTS_TAC `real_interval[lo,hi]` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [REWRITE_TAC[SUBSET; IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
          REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN
          MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN ASM_REWRITE_TAC[]];
        REWRITE_TAC[SUBSET; IN_REAL_INTERVAL] THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[real_integrable_on] THEN DISCH_THEN(X_CHOOSE_TAC `J:real`) THEN
    EXISTS_TAC `J:real` THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_SPIKE THEN
    MAP_EVERY EXISTS_TAC [`Fn:real->real`; `{&0}`] THEN
    ASM_REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING; IN_REAL_INTERVAL] THEN
    X_GEN_TAC `s:real` THEN STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[real_integrable_on] THEN
    EXISTS_TAC `real_integral (real_interval[lo,hi]) (Fn:real->real)` THEN
    MATCH_MP_TAC HAS_REAL_INTEGRAL_SPIKE THEN
    MAP_EVERY EXISTS_TAC [`Fn:real->real`; `{&0}`] THEN
    ASM_REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING; IN_ELIM_THM] THEN
    X_GEN_TAC `s:real` THEN STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]);;

print_string "NS_PF_RANKUPD_V2A_LOADED\n";;

let NS_PF_RANKUPD_STRETCH_LINE = prove
 (`!(psi:real->real) phi k sg lo hi R.
     &0 < sg /\ &0 < lo /\ lo < hi /\ &0 <= R /\
     psi real_continuous_on real_interval[lo,hi] /\
     (!s. &0 < s /\ ~(s IN real_interval[lo,hi]) ==> psi s = &0) /\
     (!s. &0 < s ==> phi (sg * s) = k * psi s)
     ==> real_integral (real_interval[&0,sg * R]) phi =
         k * sg * real_integral (real_interval[&0,R]) psi /\
         real_integral {s | &0 <= s} phi = k * sg * real_integral {s | &0 <= s} psi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x. &0 < x ==> (phi:real->real) x = k * psi(inv sg * x)` ASSUME_TAC THENL
   [X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `inv sg * x`) THEN
    ANTS_TAC THENL [MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_LT_INV]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_LT_IMP_NZ; REAL_MUL_LID];
    ALL_TAC] THEN
  MP_TAC(SPECL [`psi:real->real`; `lo:real`; `hi:real`] NS_PF_RANKUPD_LINE_FN) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `Fn = \s. if &0 < s then (psi:real->real) s else &0` THEN STRIP_TAC THEN
  SUBGOAL_THEN `!t. t SUBSET {s | &0 <= s}
                    ==> real_integral t (psi:real->real) = real_integral t Fn /\
                        real_integral t (phi:real->real) = real_integral t (\x. k * Fn(inv sg * x))`
    ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_TAC THEN
    CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `{&0}` THEN
    REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING] THEN
    X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    (SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
      [FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
       ALL_TAC]) THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `&0 < inv sg * x` (fun th -> ASM_SIMP_TAC[th]) THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_LT_INV];
    ALL_TAC] THEN
  SUBGOAL_THEN `real_interval[&0,sg * R] SUBSET {s | &0 <= s} /\
                real_interval[&0,R] SUBSET {s | &0 <= s} /\
                {s:real | &0 <= s} SUBSET {s | &0 <= s}` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL [`Fn:real->real`; `lo:real`; `hi:real`; `R:real`] NS_PF_RANKUPD_LINE_INT) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`Fn:real->real`; `lo:real`; `hi:real`; `sg:real`] NS_PF_MEANFIX_HALFLINE_SCALE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN
    MP_TAC(ISPECL [`Fn:real->real`; `real_integral (real_interval[&0,R]) Fn`; `&0`; `R:real`;
                   `inv sg`] HAS_REAL_INTEGRAL_STRETCH) THEN
    ASM_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN
    ASM_SIMP_TAC[REAL_INV_EQ_0; REAL_LT_IMP_NZ] THEN
    ASM_SIMP_TAC[REAL_INV_INV; REAL_ABS_INV; REAL_ARITH `&0 < sg ==> abs sg = sg`] THEN
    REWRITE_TAC[IMAGE_STRETCH_REAL_INTERVAL; REAL_INTERVAL_EQ_EMPTY] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= R ==> ~(R < &0)`; REAL_LT_IMP_LE; REAL_MUL_RZERO];
    MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
    SUBGOAL_THEN `real_integral {s | &0 <= s} (Fn:real->real) = real_integral (real_interval[lo,hi]) Fn`
      SUBST1_TAC THENL [MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term ((=) `( / )`)) (concl th))) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; real_div] THEN REWRITE_TAC[REAL_MUL_SYM]]);;

print_string "NS_PF_RANKUPD_V2B_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* The phase-following shift in absolute torus coordinates.                  *)
(* ------------------------------------------------------------------------- *)

let ns_pfru_prshift = new_definition
 `ns_pfru_prshift h (w:real^(3,2)finite_sum) s =
    pastecart (vector[s; (fstcart w)$2; (fstcart w)$3]:real^3)
              (sndcart w + (s rpow ns_dr h - (fstcart w)$1 rpow ns_dr h) % ns_vr)`;;

let NS_PF_RANKUPD_JGINV_CMUL = prove
 (`!a (x:real^2). ns_Jginv (a % x) = a % ns_Jginv x`,
  REWRITE_TAC[ns_Jginv; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_PF_RANKUPD_LG_NZ = prove
 (`&0 < ns_Lg /\ ~(ns_Lg = &0)`,
  REWRITE_TAC[ns_Lg] THEN MP_TAC NS_PF_LABELS_SQRT2 THEN REAL_ARITH_TAC);;

let NS_PF_RANKUPD_JGINV_VR = prove
 (`ns_Jginv ns_vr = inv(ns_Lg) % ns_vr`,
  SUBGOAL_THEN `sqrt(&2) pow 2 = &2 /\ ~(&4 - sqrt(&2) = &0)` MP_TAC THENL
   [MP_TAC NS_PF_LABELS_SQRT2 THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_Jginv; ns_vr; ns_Lg; ns_bg; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
              VECTOR_MUL_COMPONENT] THEN
  CONV_TAC REAL_FIELD);;

let NS_PF_RANKUPD_JIPOW_VR = prove
 (`!i. ns_Jipow i ns_vr = inv(ns_Lg) pow i % ns_vr`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ns_Jipow; real_pow; VECTOR_MUL_LID] THEN
  REWRITE_TAC[NS_PF_RANKUPD_JGINV_CMUL; NS_PF_RANKUPD_JGINV_VR; VECTOR_MUL_ASSOC] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[REAL_MUL_AC]);;

let NS_PF_RANKUPD_RSHIFT_FST = prove
 (`!h n (p:real^(3,2)finite_sum) s.
     fstcart (ns_rshift h n p s) = vector[s; (fstcart p)$2; (fstcart p)$3]`,
  REWRITE_TAC[ns_rshift; FSTCART_PASTECART]);;

let NS_PF_RANKUPD_UNCHART_1 = prove
 (`!h n (x:real^3). (ns_unchart h n x)$1 = sqrt(ns_bQ n) * x$1`,
  REWRITE_TAC[ns_unchart; VECTOR_3]);;

(* The band shift read in absolute coordinates: rho = sqrt(Q) s.             *)
let NS_PF_RANKUPD_RSHIFT_VIEW = prove
 (`!h n (p:real^(3,2)finite_sum) s.
     pastecart (ns_unchart h n (fstcart (ns_rshift h n p s)))
               (ns_Jipow (ns_clev h n) (sndcart (ns_rshift h n p s))) =
     ns_pfru_prshift h (pastecart (ns_unchart h n (fstcart p)) (ns_Jipow (ns_clev h n) (sndcart p)))
                     (sqrt(ns_bQ n) * s)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_rshift; ns_pfru_prshift; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  REWRITE_TAC[ns_unchart; VECTOR_3] THEN AP_TERM_TAC THEN
  REWRITE_TAC[NS_PF_RANKUPD_JIPOW_ADD; NS_PF_RANKUPD_JIPOW_CMUL; NS_PF_RANKUPD_JIPOW_VR;
              VECTOR_MUL_ASSOC] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[RPOW_MUL; ns_Mfac] THEN
  SUBGOAL_THEN `sqrt(ns_bQ n) rpow ns_dr h = ns_bQ n rpow (ns_dr h / &2)` SUBST1_TAC THENL
   [SIMP_TAC[GSYM RPOW_SQRT; NS_PF_RANKUPD_BQ_POS; REAL_LT_IMP_LE; RPOW_RPOW] THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_Lg pow ns_clev h n * inv ns_Lg pow ns_clev h n = &1` MP_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_MUL] THEN
    SIMP_TAC[REAL_MUL_RINV; NS_PF_RANKUPD_LG_NZ; REAL_POW_ONE];
    ALL_TAC] THEN
  CONV_TAC REAL_RING);;

let NS_PF_RANKUPD_RSHIFT_LDOM = prove
 (`!h n (p:real^(3,2)finite_sum) s.
     p IN ns_ldom h /\ &0 < s ==> ns_rshift h n p s IN ns_ldom h`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_ldom; ns_cdom; IN_ELIM_THM; NS_PF_RANKUPD_RSHIFT_FST; ns_qs; VECTOR_3] THEN
  SIMP_TAC[]);;

(* The band line s |-> rshift p s is smooth on s > 0.                        *)
let NS_PF_RANKUPD_RSHIFT_SMOOTH = prove
 (`!h n (p:real^(3,2)finite_sum).
     smooth_map_on {v:real^1 | &0 < drop v} (\v. ns_rshift h n p (drop v))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_rshift] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN REWRITE_TAC[NS_PF_RANKUPD_OPEN_POS1] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_SMOOTH_VECTOR3 THEN
    REWRITE_TAC[NS_PF_RANKUPD_OPEN_POS1; NS_PF_SB_SM_CONST; LIFT_DROP; SMOOTH_MAP_ON_ID; ETA_AX];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN
  REWRITE_TAC[NS_PF_RANKUPD_OPEN_POS1; SMOOTH_MAP_ON_CONST] THEN
  SUBGOAL_THEN
   `(\v:real^1. (ns_Mfac h n * (drop v rpow ns_dr h - (fstcart (p:real^(3,2)finite_sum))$1 rpow ns_dr h)) %
                ns_vr) =
    (\v. drop(lift(ns_Mfac h n * (drop v rpow ns_dr h - (fstcart p)$1 rpow ns_dr h))) %
         (\v:real^1. ns_vr) v)` SUBST1_TAC THENL
   [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
  REWRITE_TAC[NS_PF_RANKUPD_OPEN_POS1; SMOOTH_MAP_ON_CONST] THEN
  MATCH_MP_TAC NS_PF_SB_SM_MUL THEN REWRITE_TAC[NS_PF_RANKUPD_OPEN_POS1; NS_PF_SB_SM_CONST] THEN
  MATCH_MP_TAC NS_PF_SB_SM_SUB THEN REWRITE_TAC[NS_PF_RANKUPD_OPEN_POS1; NS_PF_SB_SM_CONST] THEN
  MATCH_MP_TAC NS_PF_SB_SM_RPOW THEN
  REWRITE_TAC[NS_PF_RANKUPD_OPEN_POS1; IN_ELIM_THM; LIFT_DROP; SMOOTH_MAP_ON_ID; ETA_AX]);;

(* Line facts for a function continuous on ldom and zero off the shell.      *)
let NS_PF_RANKUPD_CONT_LINE = prove
 (`!h n (f:real^(3,2)finite_sum->real^1) p.
     f continuous_on ns_ldom h /\ p IN ns_ldom h
     ==> (\s. drop(f(ns_rshift h n p s))) real_continuous_on {s | &0 < s}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_CONTINUOUS_ON] THEN
  SUBGOAL_THEN `IMAGE lift {s | &0 < s} = {v:real^1 | &0 < drop v}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE_LIFT_DROP; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `lift o (\s. drop((f:real^(3,2)finite_sum->real^1) (ns_rshift h n p s))) o drop =
                f o (\v. ns_rshift h n p (drop v))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN REWRITE_TAC[NS_PF_RANKUPD_RSHIFT_SMOOTH];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `ns_ldom h` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NS_PF_RANKUPD_RSHIFT_LDOM THEN ASM_REWRITE_TAC[]]);;

let NS_PF_RANKUPD_BF_LINE = prove
 (`!(c:ns69ctx) n (f:real^(3,2)finite_sum->real^1) p.
     ns69_fixed c /\ ns_pfru_bf c f /\ p IN ns_ldom (ns69_h c)
     ==> (\s. drop(f(ns_rshift (ns69_h c) n p s))) real_continuous_on {s | &0 < s} /\
         (!s. &0 < s /\
              ~(ns69_Xa c < ns_Xc (ns69_h c) (vector[s; (fstcart p)$2; (fstcart p)$3]) /\
                ns_Xc (ns69_h c) (vector[s; (fstcart p)$2; (fstcart p)$3]) < ns69_Xb c)
              ==> f (ns_rshift (ns69_h c) n p s) = vec 0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pfru_bf] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_RANKUPD_CONT_LINE THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[NS_PF_RANKUPD_RSHIFT_LDOM] THEN
    ASM_REWRITE_TAC[ns_cshell; ns_shell; IN_ELIM_THM; NS_PF_RANKUPD_RSHIFT_FST]]);;

(* s outside [sqrt(2 qs Xa), sqrt(2 qs Xb)] is outside the shell.            *)
let NS_PF_RANKUPD_SHELL_LINE = prove
 (`!qs Xa Xb s.
     &0 < qs /\ &0 < s /\ ~(sqrt(&2 * qs * Xa) <= s /\ s <= sqrt(&2 * qs * Xb))
     ==> ~(Xa < s pow 2 / (&2 * qs) /\ s pow 2 / (&2 * qs) < Xb)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &2 * qs` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_LT_RDIV_EQ] THEN
  SUBGOAL_THEN `s pow 2 < &2 * qs * Xa \/ &2 * qs * Xb < s pow 2` MP_TAC THENL
   [UNDISCH_TAC `~(sqrt(&2 * qs * Xa) <= s /\ s <= sqrt(&2 * qs * Xb))` THEN
    REWRITE_TAC[DE_MORGAN_THM; REAL_NOT_LE] THEN
    GEN_REWRITE_TAC (LAND_CONV o BINOP_CONV o ONCE_DEPTH_CONV)
      [GSYM(MATCH_MP POW_2_SQRT (MATCH_MP REAL_LT_IMP_LE (ASSUME `&0 < s`)))] THEN
    REWRITE_TAC[SQRT_MONO_LT_EQ];
    REAL_ARITH_TAC]);;

print_string "NS_PF_RANKUPD_V2C_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* The physical radial operator: for w = (m, Y) with r = m$1,                *)
(* r^-e [int_0^r rho^e G(rho, z, t, Y + (rho^d - r^d) v_r) d rho             *)
(*        - chi_m(r^2 / (2 q)) int_0^oo (same)],  q = q(z, 1 - t).          *)
(* ------------------------------------------------------------------------- *)

let ns_pfru_te = new_definition
 `ns_pfru_te (c:ns69ctx) (g:ns69geo) e (G:real^(3,2)finite_sum->real^1) (w:real^(3,2)finite_sum) =
    lift(inv((fstcart w)$1 pow e) *
         (real_integral (real_interval[&0,(fstcart w)$1])
            (\s. s pow e * drop(G(ns_pfru_prshift (ns69_h c) w s))) -
          ns69g_chim g ((fstcart w)$1 pow 2 /
                        (&2 * ns_pfru_q (ns69_h c) (ns_pfru_mzt (fstcart w)))) *
          real_integral {s | &0 <= s}
            (\s. s pow e * drop(G(ns_pfru_prshift (ns69_h c) w s)))))`;;

let NS_PF_RANKUPD_TE_ALG = prove
 (`!U V sg se re I1 I2 C.
     U * sg = V /\ ~(U = &0) /\ ~(sg = &0) /\ ~(se = &0) /\ ~(re = &0)
     ==> inv re * (I1 - C * I2) =
         U * (inv(se * re) * ((se * inv V) * sg * I1 - C * ((se * inv V) * sg * I2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (is_eq o concl)) THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN CONV_TAC REAL_FIELD);;

let NS_PF_RANKUPD_TE_SCALE = prove
 (`!A B Cc D. ~(D = &0) ==> (A * B) * Cc = (A * inv D) * (B * (D * Cc))`,
  REPEAT STRIP_TAC THEN POP_ASSUM MP_TAC THEN CONV_TAC REAL_FIELD);;

(* Chart compatibility of T_e, line form: only the values of f on the band  *)
(* line through p (s > 0) enter.                                            *)
let NS_PF_RANKUPD_TE_VIEW_LINE = prove
 (`!(c:ns69ctx) (g:ns69geo) n e a (G:real^(3,2)finite_sum->real^1)
    (f:real^(3,2)finite_sum->real^1) p.
     ns69_fixed c /\ p IN ns_ldom (ns69_h c) /\
     (!s. &0 < s ==> f (ns_rshift (ns69_h c) n p s) =
                     ns_view (ns69_h c) n a G (ns_rshift (ns69_h c) n p s)) /\
     (\s. drop(f(ns_rshift (ns69_h c) n p s))) real_continuous_on {s | &0 < s} /\
     (!s. &0 < s /\
          ~(ns69_Xa c < ns_Xc (ns69_h c) (vector[s; (fstcart p)$2; (fstcart p)$3]) /\
            ns_Xc (ns69_h c) (vector[s; (fstcart p)$2; (fstcart p)$3]) < ns69_Xb c)
          ==> f (ns_rshift (ns69_h c) n p s) = vec 0)
     ==> ns_Te c g n e f p = ns_view (ns69_h c) n (a - &1 / &2) (ns_pfru_te c g e G) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `&0 < (fstcart (p:real^(3,2)finite_sum))$1 /\ &0 < (fstcart p)$3 /\
                inv(&4) < ns_qs (ns69_h c) (fstcart p) /\ ns_qs (ns69_h c) (fstcart p) < &4`
    STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
    REWRITE_TAC[ns_ldom; ns_cdom; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_bQ n /\ &0 < sqrt(ns_bQ n) /\ sqrt(ns_bQ n) pow 2 = ns_bQ n /\
                ns_bQ n rpow (a - &1 / &2) * sqrt(ns_bQ n) = ns_bQ n rpow a /\
                ~(ns_bQ n rpow a = &0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_PF_RANKUPD_BQ_POS] THEN
    SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE; NS_PF_RANKUPD_BQ_POS;
             REAL_LT_IMP_NZ; NS_PF_RANKUPD_BQ_RPOW_POS] THEN
    SIMP_TAC[GSYM RPOW_SQRT; REAL_LT_IMP_LE; NS_PF_RANKUPD_BQ_POS; GSYM RPOW_ADD] THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `qs = ns_qs (ns69_h c) (fstcart (p:real^(3,2)finite_sum))` THEN
  ABBREV_TAC `lo = sqrt(&2 * qs * ns69_Xa c)` THEN ABBREV_TAC `hi = sqrt(&2 * qs * ns69_Xb c)` THEN
  SUBGOAL_THEN `&0 < qs` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < lo /\ lo < hi` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["lo"; "hi"] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN
      REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_MONO_LT THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `w = pastecart (ns_unchart (ns69_h c) n (fstcart (p:real^(3,2)finite_sum)))
                            (ns_Jipow (ns_clev (ns69_h c) n) (sndcart p))` THEN
  (* the stretch relation between the physical and the chart integrands *)
  MP_TAC(ISPECL
   [`\s. s pow e * drop((f:real^(3,2)finite_sum->real^1) (ns_rshift (ns69_h c) n p s))`;
    `\s. s pow e * drop((G:real^(3,2)finite_sum->real^1) (ns_pfru_prshift (ns69_h c) w s))`;
    `sqrt(ns_bQ n) pow e * inv(ns_bQ n rpow a)`; `sqrt(ns_bQ n)`; `lo:real`; `hi:real`;
    `(fstcart (p:real^(3,2)finite_sum))$1`] NS_PF_RANKUPD_STRETCH_LINE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN
      SIMP_TAC[REAL_CONTINUOUS_ON_POW; REAL_CONTINUOUS_ON_ID] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `{s:real | &0 < s}` THEN
      ASM_REWRITE_TAC[SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
      X_GEN_TAC `s:real` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `(f:real^(3,2)finite_sum->real^1) (ns_rshift (ns69_h c) n p s) = vec 0`
        (fun th -> REWRITE_TAC[th; DROP_VEC; REAL_MUL_RZERO]) THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ns_Xc; ns_qs; VECTOR_3] THEN REWRITE_TAC[GSYM ns_qs] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_PF_RANKUPD_SHELL_LINE THEN
      UNDISCH_TAC `~(s IN real_interval[lo,hi])` THEN
      MAP_EVERY EXPAND_TAC ["lo"; "hi"] THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL];
      X_GEN_TAC `s:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM(fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `&0 < s`)]) THEN
      REWRITE_TAC[ns_view; NS_PF_RANKUPD_RSHIFT_VIEW; DROP_CMUL] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[REAL_POW_MUL] THEN
      MATCH_MP_TAC NS_PF_RANKUPD_TE_SCALE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  STRIP_TAC THEN
  (* unfold both sides *)
  REWRITE_TAC[ns_Te; ns_rIc; ns_rI; ns_rJ; NS_PF_RANKUPD_RSHIFT_FST; VECTOR_3; DROP_CMUL] THEN
  REWRITE_TAC[ns_view] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_pfru_te] THEN
  SUBGOAL_THEN `fstcart (w:real^(3,2)finite_sum) = ns_unchart (ns69_h c) n (fstcart (p:real^(3,2)finite_sum))`
    SUBST1_TAC THENL [EXPAND_TAC "w" THEN REWRITE_TAC[FSTCART_PASTECART]; ALL_TAC] THEN
  REWRITE_TAC[NS_PF_RANKUPD_UNCHART_1] THEN
  ASM_SIMP_TAC[NS_PF_RANKUPD_Q_UNCHART] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(sqrt(ns_bQ n) * (fstcart (p:real^(3,2)finite_sum))$1) pow 2 / (&2 * ns_bQ n * qs) =
                ns_Xc (ns69_h c) (fstcart p)` SUBST1_TAC THENL
   [REWRITE_TAC[ns_Xc; REAL_POW_MUL] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&0 < ns_bQ n` THEN UNDISCH_TAC `&0 < qs` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM LIFT_CMUL; LIFT_EQ; REAL_POW_MUL] THEN
  MATCH_MP_TAC NS_PF_RANKUPD_TE_ALG THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[REAL_POW_NZ; REAL_LT_IMP_NZ; NS_PF_RANKUPD_BQ_RPOW_POS]);;

print_string "NS_PF_RANKUPD_V2D_LOADED\n";;

(* Chart compatibility of T_e for band families (the exported form).        *)
let NS_PF_RANKUPD_TE_VIEW = prove
 (`!(c:ns69ctx) g us e a (G:real^(3,2)finite_sum->real^1) (f:num->real^(3,2)finite_sum->real^1).
     ns69_setup c g us /\ ns_geo_mean c g /\
     (!n. ns69g_n0 g <= n
          ==> ns_pfru_bf c (f n) /\
              (!p. p IN ns_ldom (ns69_h c) ==> f n p = ns_view (ns69_h c) n a G p))
     ==> !n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
               ==> ns_Te c g n e (f n) p =
                   ns_view (ns69_h c) n (a - &1 / &2) (ns_pfru_te c g e G) p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n:num`; `(f:num->real^(3,2)finite_sum->real^1) n`;
                `p:real^(3,2)finite_sum`] NS_PF_RANKUPD_BF_LINE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_RANKUPD_TE_VIEW_LINE THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM MATCH_ACCEPT_TAC) THEN
  X_GEN_TAC `s:real` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC NS_PF_RANKUPD_RSHIFT_LDOM THEN ASM_REWRITE_TAC[]);;

print_string "NS_PF_RANKUPD_V2E_LOADED\n";;

(* ========================================================================= *)
(* Fragment v3: the global mean pressure.  For a band family gr_n that is    *)
(* the band view (exponent 2A + 1/2) of one global lifted scalar GR, the     *)
(* band pressures p_m = T_0(g_r - rho P) of (8.12) are the band views        *)
(* (exponent 2A) of one global field (NS_PF_RANKUPD_PM_RECON); pmean is      *)
(* linear on band functions; and the step form NS_PF_RANKUPD_PM_STEP.        *)
(* ========================================================================= *)

let NS_PF_RANKUPD_GEO_RHOB = prove
 (`!(c:ns69ctx) g. ns_geo_mean c g
     ==> smooth_map_on (:real^1) (lift o ns69g_rhob g o drop) /\
         (!x. ~(ns69g_rhob g x = &0) ==> sqrt(&2 * ns69_m1 c) < x /\ x < sqrt(&2 * ns69_m2 c))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_geo_mean] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[FORALL_IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC[]);;

(* A profile of x = r / sqrt q supported in (sqrt(2 m1), sqrt(2 m2)) vanishes  *)
(* off the shell.                                                            *)
let NS_PF_RANKUPD_SUPP_OFFSHELL = prove
 (`!(c:ns69ctx) (b:real->real) (x:real^3).
     ns69_fixed c /\
     (!u. ~(b u = &0) ==> sqrt(&2 * ns69_m1 c) < u /\ u < sqrt(&2 * ns69_m2 c)) /\
     &0 < x$1 /\ &0 < ns_qs (ns69_h c) x /\
     ~(ns69_Xa c < ns_Xc (ns69_h c) x /\ ns_Xc (ns69_h c) x < ns69_Xb c)
     ==> b (x$1 / sqrt(ns_qs (ns69_h c) x)) = &0`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RANKUPD_FIXED) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(x:real^3)$1 / sqrt(ns_qs (ns69_h c) x)`) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < sqrt(ns_qs (ns69_h c) x)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_Xc (ns69_h c) x = ((x:real^3)$1 / sqrt(ns_qs (ns69_h c) x)) pow 2 / &2`
    SUBST_ALL_TAC THENL
   [REWRITE_TAC[ns_Xc; REAL_POW_DIV] THEN ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE] THEN
    UNDISCH_TAC `&0 < ns_qs (ns69_h c) x` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ABBREV_TAC `u = (x:real^3)$1 / sqrt(ns_qs (ns69_h c) x)` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sqrt(&2 * ns69_m1 c)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&2 * ns69_m1 c < u pow 2 /\ u pow 2 < &2 * ns69_m2 c` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `sqrt(&2 * ns69_m1 c) pow 2 = &2 * ns69_m1 c /\
                  sqrt(&2 * ns69_m2 c) pow 2 = &2 * ns69_m2 c` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC LAND_CONV [GSYM th]) THEN
      MATCH_MP_TAC REAL_POW_LT2 THEN REWRITE_TAC[ARITH] THEN ASM_SIMP_TAC[SQRT_POS_LE] THEN
      ASM_REAL_ARITH_TAC;
      FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [GSYM th]) THEN
      MATCH_MP_TAC REAL_POW_LT2 THEN REWRITE_TAC[ARITH] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  UNDISCH_TAC `~(ns69_Xa c < u pow 2 / &2 /\ u pow 2 / &2 < ns69_Xb c)` THEN
  ASM_REAL_ARITH_TAC);;

let NS_PF_RANKUPD_LDOM_ZT = prove
 (`!h (p:real^(3,2)finite_sum).
     p IN ns_ldom h ==> vector[(fstcart p)$2; (fstcart p)$3]:real^2 IN ns_ztdom h`,
  REWRITE_TAC[ns_ldom; ns_cdom; ns_ztdom; IN_ELIM_THM; ns_qs; VECTOR_2] THEN SIMP_TAC[]);;

(* The pressure bump along a band line.                                      *)
let NS_PF_RANKUPD_RHOC_LINE = prove
 (`!(c:ns69ctx) g (p:real^(3,2)finite_sum).
     ns69_fixed c /\ ns_geo_mean c g /\ p IN ns_ldom (ns69_h c)
     ==> (\s. ns_rhoc c g (vector[s; (fstcart p)$2; (fstcart p)$3])) real_continuous_on {s | &0 < s} /\
         (!s. &0 < s /\
              ~(ns69_Xa c < ns_Xc (ns69_h c) (vector[s; (fstcart p)$2; (fstcart p)$3]) /\
                ns_Xc (ns69_h c) (vector[s; (fstcart p)$2; (fstcart p)$3]) < ns69_Xb c)
              ==> ns_rhoc c g (vector[s; (fstcart p)$2; (fstcart p)$3]) = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RANKUPD_GEO_RHOB) THEN
  SUBGOAL_THEN `&0 < ns_qs (ns69_h c) (fstcart (p:real^(3,2)finite_sum))` ASSUME_TAC THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
    REWRITE_TAC[ns_ldom; ns_cdom; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!s. ns_qs (ns69_h c) (vector[s; (fstcart (p:real^(3,2)finite_sum))$2; (fstcart p)$3]) =
                    ns_qs (ns69_h c) (fstcart p)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_qs; VECTOR_3]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ns_rhoc] THEN ASM_REWRITE_TAC[VECTOR_3] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN
    SUBGOAL_THEN `(\s. ns69g_rhob g (s / sqrt(ns_qs (ns69_h c) (fstcart (p:real^(3,2)finite_sum))))) =
                  ns69g_rhob g o (\s. inv(sqrt(ns_qs (ns69_h c) (fstcart p))) * s)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; real_div; REAL_MUL_SYM]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN
    SIMP_TAC[REAL_CONTINUOUS_ON_LMUL; REAL_CONTINUOUS_ON_ID] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real)` THEN
    REWRITE_TAC[SUBSET_UNIV; REAL_CONTINUOUS_ON; IMAGE_LIFT_UNIV] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[ns_rhoc] THEN
    MP_TAC(SPECL [`c:ns69ctx`; `ns69g_rhob g`;
                  `vector[s; (fstcart (p:real^(3,2)finite_sum))$2; (fstcart p)$3]:real^3`]
      NS_PF_RANKUPD_SUPP_OFFSHELL) THEN
    ASM_REWRITE_TAC[VECTOR_3] THEN SIMP_TAC[REAL_MUL_RZERO]]);;

let NS_PF_RANKUPD_RMOM_SUB = prove
 (`!(c:ns69ctx) e (f:real^(3,2)finite_sum->real^1) g (y:real^2).
     ns69_fixed c /\ ns_pfru_bf c f /\ ns_pfru_bf c g /\ y IN ns_ztdom (ns69_h c)
     ==> ns_rmom e (\p. f p - g p) y = ns_rmom e f y - ns_rmom e g y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (ns_ldom (ns69_h c)) (f:real^(3,2)finite_sum->real^1) /\
                smooth_map_on (ns_ldom (ns69_h c)) (g:real^(3,2)finite_sum->real^1)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_pfru_bf]; ALL_TAC] THEN
  REWRITE_TAC[ns_rmom] THEN
  W(fun (asl,w) -> MP_TAC(ISPECL [`c:ns69ctx`; `e:num`] NS_PF_RANKUPD_BF_RMOM_INT)) THEN
  DISCH_THEN(fun th -> MP_TAC(SPECL [`f:real^(3,2)finite_sum->real^1`; `y:real^2`] th) THEN
                       MP_TAC(SPECL [`g:real^(3,2)finite_sum->real^1`; `y:real^2`] th)) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM REAL_INTEGRAL_SUB] THEN
  MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `{&0}` THEN
  REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_ELIM_THM; IN_SING] THEN
  X_GEN_TAC `s:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `vector[s; (y:real^2)$1; y$2]:real^3 IN ns_cdom (ns69_h c)` ASSUME_TAC THENL
   [UNDISCH_TAC `(y:real^2) IN ns_ztdom (ns69_h c)` THEN
    REWRITE_TAC[ns_ztdom; ns_cdom; IN_ELIM_THM; ns_qs; VECTOR_3] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_ymean] THEN
  MP_TAC(BETA_RULE(ISPECL
    [`\y':real^2. (f:real^(3,2)finite_sum->real^1) (pastecart (vector[s; (y:real^2)$1; y$2]) y')`;
     `\y':real^2. (g:real^(3,2)finite_sum->real^1) (pastecart (vector[s; (y:real^2)$1; y$2]) y')`;
     `interval[vec 0:real^2,vec 1]`] INTEGRAL_SUB)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_SLICE_INTEGRABLE THEN
    EXISTS_TAC `ns69_h c` THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[DROP_SUB] THEN REAL_ARITH_TAC);;

print_string "NS_PF_RANKUPD_V3A_LOADED\n";;

(* Integrability of the T_e integrands under the line hypotheses.            *)
let NS_PF_RANKUPD_LINE_PSI = prove
 (`!(c:ns69ctx) n e (f:real^(3,2)finite_sum->real^1) p.
     ns69_fixed c /\ p IN ns_ldom (ns69_h c) /\
     (\s. drop(f(ns_rshift (ns69_h c) n p s))) real_continuous_on {s | &0 < s} /\
     (!s. &0 < s /\
          ~(ns69_Xa c < ns_Xc (ns69_h c) (vector[s; (fstcart p)$2; (fstcart p)$3]) /\
            ns_Xc (ns69_h c) (vector[s; (fstcart p)$2; (fstcart p)$3]) < ns69_Xb c)
          ==> f (ns_rshift (ns69_h c) n p s) = vec 0)
     ==> (\s. s pow e * drop(f(ns_rshift (ns69_h c) n p s))) real_integrable_on
           real_interval[&0,(fstcart p)$1] /\
         (\s. s pow e * drop(f(ns_rshift (ns69_h c) n p s))) real_integrable_on {s | &0 <= s}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `&0 < ns_qs (ns69_h c) (fstcart (p:real^(3,2)finite_sum))` ASSUME_TAC THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
    REWRITE_TAC[ns_ldom; ns_cdom; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `qs = ns_qs (ns69_h c) (fstcart (p:real^(3,2)finite_sum))` THEN
  ABBREV_TAC `lo = sqrt(&2 * qs * ns69_Xa c)` THEN ABBREV_TAC `hi = sqrt(&2 * qs * ns69_Xb c)` THEN
  SUBGOAL_THEN `&0 < lo /\ lo < hi` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["lo"; "hi"] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN
      REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_MONO_LT THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_RANKUPD_LINE_INT THEN
  MAP_EVERY EXISTS_TAC [`lo:real`; `hi:real`] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN
    SIMP_TAC[REAL_CONTINUOUS_ON_POW; REAL_CONTINUOUS_ON_ID] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `{s:real | &0 < s}` THEN
    ASM_REWRITE_TAC[SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `s:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(f:real^(3,2)finite_sum->real^1) (ns_rshift (ns69_h c) n p s) = vec 0`
      (fun th -> REWRITE_TAC[th; DROP_VEC; REAL_MUL_RZERO]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ns_Xc; ns_qs; VECTOR_3] THEN REWRITE_TAC[GSYM ns_qs] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_RANKUPD_SHELL_LINE THEN
    UNDISCH_TAC `~(s IN real_interval[lo,hi])` THEN
    MAP_EVERY EXPAND_TAC ["lo"; "hi"] THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL]]);;

(* Linearity of T_e under the line hypotheses.                               *)
let NS_PF_RANKUPD_TE_SUB = prove
 (`!(c:ns69ctx) g n e (f:real^(3,2)finite_sum->real^1) f1 f2 p.
     ns69_fixed c /\ p IN ns_ldom (ns69_h c) /\
     (!s. &0 < s ==> f (ns_rshift (ns69_h c) n p s) =
                     f1 (ns_rshift (ns69_h c) n p s) - f2 (ns_rshift (ns69_h c) n p s)) /\
     (\s. drop(f1(ns_rshift (ns69_h c) n p s))) real_continuous_on {s | &0 < s} /\
     (\s. drop(f2(ns_rshift (ns69_h c) n p s))) real_continuous_on {s | &0 < s} /\
     (!s. &0 < s /\
          ~(ns69_Xa c < ns_Xc (ns69_h c) (vector[s; (fstcart p)$2; (fstcart p)$3]) /\
            ns_Xc (ns69_h c) (vector[s; (fstcart p)$2; (fstcart p)$3]) < ns69_Xb c)
          ==> f1 (ns_rshift (ns69_h c) n p s) = vec 0 /\ f2 (ns_rshift (ns69_h c) n p s) = vec 0)
     ==> ns_Te c g n e f p = ns_Te c g n e f1 p - ns_Te c g n e f2 p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n:num`; `e:num`; `f1:real^(3,2)finite_sum->real^1`;
                `p:real^(3,2)finite_sum`] NS_PF_RANKUPD_LINE_PSI) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n:num`; `e:num`; `f2:real^(3,2)finite_sum->real^1`;
                `p:real^(3,2)finite_sum`] NS_PF_RANKUPD_LINE_PSI) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!t. t SUBSET {s | &0 <= s}
        ==> real_integral t (\s. s pow e * drop((f:real^(3,2)finite_sum->real^1) (ns_rshift (ns69_h c) n p s))) =
            real_integral t (\s. s pow e * drop((f1:real^(3,2)finite_sum->real^1) (ns_rshift (ns69_h c) n p s)) -
                                 s pow e * drop((f2:real^(3,2)finite_sum->real^1) (ns_rshift (ns69_h c) n p s)))`
    ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `{&0}` THEN
    REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING] THEN
    X_GEN_TAC `s:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < s` (fun th -> ASM_SIMP_TAC[th]) THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `s:real`) THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[DROP_SUB] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[ns_Te; ns_rIc; ns_rI; ns_rJ; NS_PF_RANKUPD_RSHIFT_FST; VECTOR_3; DROP_CMUL] THEN
  SUBGOAL_THEN `real_interval[&0,(fstcart (p:real^(3,2)finite_sum))$1] SUBSET {s | &0 <= s} /\
                {s:real | &0 <= s} SUBSET {s | &0 <= s}` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_INTEGRAL_SUB] THEN
  REWRITE_TAC[GSYM LIFT_CMUL; GSYM LIFT_SUB; LIFT_EQ] THEN REAL_ARITH_TAC);;

(* The pmean integrand of a band function along a band line.                 *)
let NS_PF_RANKUPD_PIN_LINE = prove
 (`!(c:ns69ctx) g n (gr:real^(3,2)finite_sum->real^1) p.
     ns69_fixed c /\ ns_geo_mean c g /\ ns_pfru_bf c gr /\ p IN ns_ldom (ns69_h c)
     ==> (\s. drop(gr (ns_rshift (ns69_h c) n p s) -
                   (ns_rhoc c g (vector[s; (fstcart p)$2; (fstcart p)$3]) *
                    ns_rmom 0 gr (vector[(fstcart p)$2; (fstcart p)$3])) % vec 1))
           real_continuous_on {s | &0 < s} /\
         (!s. &0 < s /\
              ~(ns69_Xa c < ns_Xc (ns69_h c) (vector[s; (fstcart p)$2; (fstcart p)$3]) /\
                ns_Xc (ns69_h c) (vector[s; (fstcart p)$2; (fstcart p)$3]) < ns69_Xb c)
              ==> gr (ns_rshift (ns69_h c) n p s) -
                  (ns_rhoc c g (vector[s; (fstcart p)$2; (fstcart p)$3]) *
                   ns_rmom 0 gr (vector[(fstcart p)$2; (fstcart p)$3])) % vec 1 = vec 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n:num`; `gr:real^(3,2)finite_sum->real^1`; `p:real^(3,2)finite_sum`]
    NS_PF_RANKUPD_BF_LINE) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `p:real^(3,2)finite_sum`] NS_PF_RANKUPD_RHOC_LINE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
   [REWRITE_TAC[DROP_SUB; DROP_CMUL; DROP_VEC; REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_RMUL THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[REAL_MUL_LZERO; VECTOR_MUL_LZERO; VECTOR_SUB_RZERO]]);;

let NS_PF_RANKUPD_PMEAN_SUB = prove
 (`!(c:ns69ctx) g n (gr1:real^(3,2)finite_sum->real^1) gr2 p.
     ns69_fixed c /\ ns_geo_mean c g /\ ns_pfru_bf c gr1 /\ ns_pfru_bf c gr2 /\
     p IN ns_ldom (ns69_h c)
     ==> ns_pmean c g n (\q. gr1 q - gr2 q) p = ns_pmean c g n gr1 p - ns_pmean c g n gr2 p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pmean] THEN
  MATCH_MP_TAC NS_PF_RANKUPD_TE_SUB THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[NS_PF_RANKUPD_RSHIFT_FST; VECTOR_3] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `gr1:real^(3,2)finite_sum->real^1`;
                `p:real^(3,2)finite_sum`] NS_PF_RANKUPD_PIN_LINE) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `gr2:real^(3,2)finite_sum->real^1`;
                `p:real^(3,2)finite_sum`] NS_PF_RANKUPD_PIN_LINE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `0`; `gr1:real^(3,2)finite_sum->real^1`; `gr2:real^(3,2)finite_sum->real^1`;
                `vector[(fstcart (p:real^(3,2)finite_sum))$2; (fstcart p)$3]:real^2`]
    NS_PF_RANKUPD_RMOM_SUB) THEN
  ASM_SIMP_TAC[NS_PF_RANKUPD_LDOM_ZT] THEN DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[REAL_SUB_LDISTRIB; VECTOR_SUB_RDISTRIB] THEN VECTOR_ARITH_TAC);;

print_string "NS_PF_RANKUPD_V3B_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* The physical pressure integrand and the global mean pressure.             *)
(* ------------------------------------------------------------------------- *)

let ns_pfru_rhop = new_definition
 `ns_pfru_rhop (c:ns69ctx) (g:ns69geo) (m:real^3) =
    inv(sqrt(ns_pfru_q (ns69_h c) (ns_pfru_mzt m))) *
    ns69g_rhob g (m$1 / sqrt(ns_pfru_q (ns69_h c) (ns_pfru_mzt m)))`;;

let ns_pfru_pin = new_definition
 `ns_pfru_pin (c:ns69ctx) (g:ns69geo) (GR:real^(3,2)finite_sum->real^1) =
    \w:real^(3,2)finite_sum.
      GR w - (ns_pfru_rhop c g (fstcart w) * ns_pfru_phys 0 GR (ns_pfru_mzt (fstcart w))) % vec 1`;;

let ns_pfru_pmphys = new_definition
 `ns_pfru_pmphys (c:ns69ctx) (g:ns69geo) (GR:real^(3,2)finite_sum->real^1) =
    \w:real^(3,2)finite_sum.
      if w IN ns_creg c g then ns_pfru_te c g 0 (ns_pfru_pin c g GR) w else vec 0`;;

let NS_PF_RANKUPD_RHOC_VIEW = prove
 (`!(c:ns69ctx) g n (x:real^3).
     ns69_fixed c /\ x IN ns_cdom (ns69_h c)
     ==> ns_rhoc c g x = sqrt(ns_bQ n) * ns_pfru_rhop c g (ns_unchart (ns69_h c) n x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_cdom; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  REWRITE_TAC[ns_rhoc; ns_pfru_rhop] THEN
  ASM_SIMP_TAC[NS_PF_RANKUPD_Q_UNCHART; NS_PF_RANKUPD_UNCHART_1; SQRT_MUL] THEN
  SUBGOAL_THEN `&0 < sqrt(ns_bQ n) /\ &0 < sqrt(ns_qs (ns69_h c) x)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SQRT_POS_LT THEN
    REWRITE_TAC[NS_PF_RANKUPD_BQ_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(sqrt(ns_bQ n) * (x:real^3)$1) / (sqrt(ns_bQ n) * sqrt(ns_qs (ns69_h c) x)) =
                x$1 / sqrt(ns_qs (ns69_h c) x)` SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`&0 < sqrt(ns_bQ n)`; `&0 < sqrt(ns_qs (ns69_h c) x)`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_INV_MUL; REAL_MUL_ASSOC] THEN
  ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ; REAL_MUL_LID]);;

(* The pmean integrand of a band view is the band view of ns_pfru_pin.        *)
let NS_PF_RANKUPD_PIN_VIEW = prove
 (`!(c:ns69ctx) g n (GR:real^(3,2)finite_sum->real^1) (gr:real^(3,2)finite_sum->real^1) p.
     ns69_fixed c /\ ns_pfru_bf c gr /\
     (!p. p IN ns_ldom (ns69_h c)
          ==> gr p = ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c) + &1 / &2) GR p) /\
     p IN ns_ldom (ns69_h c)
     ==> gr p - (ns_rhoc c g (fstcart p) *
                 ns_rmom 0 gr (vector[(fstcart p)$2; (fstcart p)$3])) % vec 1 =
         ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c) + &1 / &2) (ns_pfru_pin c g GR) p`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `fstcart (p:real^(3,2)finite_sum) IN ns_cdom (ns69_h c)` ASSUME_TAC THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
    REWRITE_TAC[ns_ldom; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n:num`; `&2 * ns_aexp (ns69_h c) + &1 / &2`; `0`;
                `gr:real^(3,2)finite_sum->real^1`; `GR:real^(3,2)finite_sum->real^1`;
                `vector[(fstcart (p:real^(3,2)finite_sum))$2; (fstcart p)$3]:real^2`]
    NS_PF_RANKUPD_RMOM_BF) THEN
  ASM_SIMP_TAC[NS_PF_RANKUPD_LDOM_ZT] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[NS_PF_RANKUPD_RHOC_VIEW] THEN
  SUBGOAL_THEN `ns_pfru_zphys (ns69_h c) n (vector[(fstcart (p:real^(3,2)finite_sum))$2; (fstcart p)$3]) =
                ns_pfru_mzt (ns_unchart (ns69_h c) n (fstcart p))` SUBST1_TAC THENL
   [REWRITE_TAC[ns_pfru_zphys; NS_PF_RANKUPD_MZT_UNCHART; VECTOR_2]; ALL_TAC] THEN
  REWRITE_TAC[ns_view; ns_pfru_pin; FSTCART_PASTECART] THEN
  REWRITE_TAC[VECTOR_SUB_LDISTRIB; VECTOR_MUL_ASSOC] THEN AP_TERM_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `ns_bQ n rpow ((&2 * ns_aexp (ns69_h c) + &1 / &2) - (&0 + &1) / &2) =
                ns_bQ n rpow (&2 * ns_aexp (ns69_h c))` SUBST1_TAC THENL
   [AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(ns_bQ n) * ns_bQ n rpow (&2 * ns_aexp (ns69_h c)) =
                ns_bQ n rpow (&2 * ns_aexp (ns69_h c) + &1 / &2)` MP_TAC THENL
   [SIMP_TAC[GSYM RPOW_SQRT; REAL_LT_IMP_LE; NS_PF_RANKUPD_BQ_POS; GSYM RPOW_ADD] THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC REAL_RING);;

print_string "NS_PF_RANKUPD_V3C_LOADED\n";;

(* Global pressure reconstruction (8.12).                                    *)
let NS_PF_RANKUPD_PM_RECON = prove
 (`!(c:ns69ctx) g us (GR:real^(3,2)finite_sum->real^1) (gr:num->real^(3,2)finite_sum->real^1).
     ns69_setup c g us /\ ns_geo_mean c g /\
     (!n. ns69g_n0 g <= n
          ==> ns_pfru_bf c (gr n) /\
              (!p. p IN ns_ldom (ns69_h c)
                   ==> gr n p = ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c) + &1 / &2) GR p))
     ==> ?PM. (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
                     ==> ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) PM p =
                         ns_pmean c g n (gr n) p) /\
              (!p. ~(p IN ns_creg c g) ==> PM p = vec 0)`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `ns_pfru_pmphys c g GR` THEN
  CONJ_TAC THENL [ALL_TAC; SIMP_TAC[ns_pfru_pmphys]] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) (ns_pfru_pmphys c g GR) p =
    ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) (ns_pfru_te c g 0 (ns_pfru_pin c g GR)) p`
    SUBST1_TAC THENL
   [REWRITE_TAC[ns_view; ns_pfru_pmphys] THEN
    SUBGOAL_THEN `pastecart (ns_unchart (ns69_h c) n (fstcart (p:real^(3,2)finite_sum)))
                            (ns_Jipow (ns_clev (ns69_h c) n) (sndcart p)) IN ns_creg c g`
      (fun th -> REWRITE_TAC[th]) THEN
    MATCH_MP_TAC NS_PF_RANKUPD_LDOM_CREG THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
    REWRITE_TAC[ns_ldom; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 * ns_aexp (ns69_h c) = (&2 * ns_aexp (ns69_h c) + &1 / &2) - &1 / &2`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN REWRITE_TAC[ns_pmean] THEN
  MATCH_MP_TAC NS_PF_RANKUPD_TE_VIEW_LINE THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `(gr:num->real^(3,2)finite_sum->real^1) n`;
                `p:real^(3,2)finite_sum`] NS_PF_RANKUPD_PIN_LINE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC NS_PF_RANKUPD_PIN_VIEW THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_RANKUPD_RSHIFT_LDOM THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[NS_PF_RANKUPD_RSHIFT_FST; VECTOR_3] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[NS_PF_RANKUPD_RSHIFT_FST; VECTOR_3] THEN ASM_SIMP_TAC[]]);;

let NS_PF_RANKUPD_VIEW_ADD = prove
 (`!h n a (G1:real^(3,2)finite_sum->real^N) G2 p.
     ns_view h n a (\w. G1 w + G2 w) p = ns_view h n a G1 p + ns_view h n a G2 p`,
  REWRITE_TAC[ns_view; VECTOR_ADD_LDISTRIB]);;

let NS_PF_RANKUPD_VIEW_SUB = prove
 (`!h n a (G1:real^(3,2)finite_sum->real^N) G2 p.
     ns_view h n a (\w. G1 w - G2 w) p = ns_view h n a G1 p - ns_view h n a G2 p`,
  REWRITE_TAC[ns_view; VECTOR_SUB_LDISTRIB]);;

let NS_PF_RANKUPD_BF_SUB = prove
 (`!(c:ns69ctx) (f:real^(3,2)finite_sum->real^1) g.
     ns69_fixed c /\ ns_pfru_bf c f /\ ns_pfru_bf c g ==> ns_pfru_bf c (\p. f p - g p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pfru_bf] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  ASM_SIMP_TAC[VECTOR_SUB_REFL] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_SIMP_TAC[NS_PF_MEANFIX_OPEN_LDOM]);;

(* The step form: a new g_r reading gets a new global pressure pm' with the  *)
(* band identity (P), pm' - pm the global pressure of the g_r change, and    *)
(* pm' zero on the axis (and equal to pm off ns_creg).                       *)
let NS_PF_RANKUPD_PM_STEP = prove
 (`!(c:ns69ctx) g us Hs wpot wpr Psi vth pm Hs' wpot' wpr' Psi' vth' pm0.
     ns69_setup c g us /\ ns_geo_mean c g /\
     ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns_st_regular c g us Hs' wpot' wpr' Psi' vth' pm0 /\
     (?mu. ns_mcls c (ns69g_n0 g) mu (ns_st_gr c g us Hs wpot wpr Psi vth)) /\
     (?mu. ns_mcls c (ns69g_n0 g) mu (ns_st_gr c g us Hs' wpot' wpr' Psi' vth')) /\
     (!p. (fstcart p)$1 = &0 ==> pm p = vec 0) /\
     (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
            ==> ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) pm p =
                ns_pmean c g n (ns_st_gr c g us Hs wpot wpr Psi vth n) p)
     ==> ?pm'. (!p. (fstcart p)$1 = &0 ==> pm' p = vec 0) /\
               (!p. ~(p IN ns_creg c g) ==> pm' p = pm p) /\
               (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
                      ==> ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) pm' p =
                          ns_pmean c g n (ns_st_gr c g us Hs' wpot' wpr' Psi' vth' n) p) /\
               (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
                      ==> ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) (\p. pm' p - pm p) p =
                          ns_pmean c g n (\q. ns_st_gr c g us Hs' wpot' wpr' Psi' vth' n q -
                                              ns_st_gr c g us Hs wpot wpr Psi vth n q) p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  ABBREV_TAC `gr0 = ns_st_gr c g us Hs wpot wpr Psi vth` THEN
  ABBREV_TAC `gr1 = ns_st_gr c g us Hs' wpot' wpr' Psi' vth'` THEN
  SUBGOAL_THEN `!n. ns69g_n0 g <= n ==> ns_pfru_bf c (gr0 n) /\ ns_pfru_bf c (gr1 n)`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_MCLS_BF THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                 `\w. ns_pfru_ggr c g us Hs' wpot' wpr' Psi' vth' w - ns_pfru_ggr c g us Hs wpot wpr Psi vth w`;
                 `\n q. (gr1:num->real^(3,2)finite_sum->real^1) n q - gr0 n q`] NS_PF_RANKUPD_PM_RECON) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_RANKUPD_BF_SUB THEN ASM_SIMP_TAC[ETA_AX]; ALL_TAC] THEN
    X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    REWRITE_TAC[NS_PF_RANKUPD_VIEW_SUB] THEN
    MAP_EVERY EXPAND_TAC ["gr0"; "gr1"] THEN
    BINOP_TAC THEN REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC NS_PF_RANKUPD_GR_VIEW THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `PM:real^(3,2)finite_sum->real^1` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\p. (pm:real^(3,2)finite_sum->real^1) p + PM p` THEN
  REWRITE_TAC[VECTOR_ARITH `(a + b) - a:real^N = b`; ETA_AX] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~((p:real^(3,2)finite_sum) IN ns_creg c g)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ns_creg; IN_ELIM_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[VECTOR_ADD_LID];
    ASM_SIMP_TAC[VECTOR_ADD_RID];
    REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_RANKUPD_VIEW_ADD] THEN ASM_SIMP_TAC[] THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `(gr1:num->real^(3,2)finite_sum->real^1) n`;
                  `(gr0:num->real^(3,2)finite_sum->real^1) n`; `p:real^(3,2)finite_sum`]
      NS_PF_RANKUPD_PMEAN_SUB) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN VECTOR_ARITH_TAC]);;

print_string "NS_PF_RANKUPD_V3D_LOADED\n";;

