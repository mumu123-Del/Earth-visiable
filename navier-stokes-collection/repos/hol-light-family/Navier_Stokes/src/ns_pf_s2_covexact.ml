(* ========================================================================= *)
(* Unit ns_pf_s2_covexact: the signed covariance identity of Step 2:         *)
(*   NS_PF_S2_COV_EXACT: for bands n >= n0 + 2 and k = 1, 2, the torus mean  *)
(*   of the label sums bil(w0_1, lsig_(k+1)) + bil(lsig_1, w0_(k+1)) is      *)
(*   Sg n p$k.                                                               *)
(* Route (as for NS_PF_BST_PS_YMEAN): the per-label harmonic term is         *)
(* SIGNED_COV's rtcov cross term; on a fibre it is a constant times          *)
(* rtcov(bhat, 0)$k, so the torus transfer reduces to bhat; then the near    *)
(* labels, the sign pairing, SIGNED_COV per box, the view scaling and the    *)
(* partition of unity.  Helpers NS_PF_S2CE_ / ns_pf_s2ce_.                   *)
(*                                                                           *)
(* Fragment g0: header.                                                      *)
(* ========================================================================= *)

needs "src/ns_sec69_base.ml";;
needs "src/ns_pf_cycle_core.ml";;
needs "src/ns_pf_cov_defs.ml";;
needs "src/ns_pf_step1.ml";;

(* bhat: smoothness on ldom and shift invariance.                            *)
needs "src/ns_pf_cov_bhat.ml";;

(* Torus means across bands, near labels, sign pairing, partition of unity. *)
needs "src/ns_pf_bstress_cov.ml";;

prioritize_real();;

type_invention_error := true;;

print_string "NS_PF_S2CE_G0_LOADED\n";;

(* ========================================================================= *)
(* Fragment g1: the per-label term.  The harmonic sum over m = +1, -1 of     *)
(* Re(w0_1 cnj lsig_(k+1)) + Re(lsig_1 cnj w0_(k+1)) is SIGNED_COV's rtcov   *)
(* cross term; at a fixed chart point it is a constant kap times            *)
(* rtcov(bhat, 0)$k; the two bil label sums add to one label sum.           *)
(* ========================================================================= *)

let ns_pf_s2ce_lt = new_definition
 `ns_pf_s2ce_lt (c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
                (Sg:num->real^(3,2)finite_sum->real^2) (lab:num#(int#int#int)#bool) k
                (q:real^(3,2)finite_sum) =
    sum {&1, --(&1)}
        (\m:int. Re(ns_pf_cov_w0 c g th lab m 1 q * cnj(ns_pf_core_lsig c g th Sg lab m (k + 1) q)) +
                 Re(ns_pf_core_lsig c g th Sg lab m 1 q * cnj(ns_pf_cov_w0 c g th lab m (k + 1) q)))`;;

(* The fibre constant of the per-label term (zero off the open shell).      *)
let ns_pf_s2ce_kap = new_definition
 `ns_pf_s2ce_kap (c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
                 (Sg:num->real^(3,2)finite_sum->real^2) (lab:num#(int#int#int)#bool) (x:real^3) =
    if x IN ns_cdom (ns69_h c) /\ ns69_Xa c < ns_Xc (ns69_h c) x /\ ns_Xc (ns69_h c) x < ns69_Xb c
    then &8 * (sqrt(ns_beps (ns69_h c) (ns_lband lab)) / &2 * ns_lcut c g (ns_lband lab,ns_lbox lab,T) x *
               sqrt(ns_cramer (ns_pf_cov_H c g th (ns_lband lab) (ns_lbox lab) (pastecart x (vec 0)))
                              (ns_T0star c x)$(if SND(SND lab) then 1 else 2))) *
              (sqrt(ns_beps (ns69_h c) (ns_lband lab)) / &2 * ns_lcut c g (ns_lband lab,ns_lbox lab,T) x *
               ns_incr (ns_pf_cov_H c g th (ns_lband lab) (ns_lbox lab) (pastecart x (vec 0))) (ns_T0star c x)
                       (inv(ns_beps (ns69_h c) (ns_lband lab)) % Sg (ns_lband lab) (pastecart x (vec 0)))$
                       (if SND(SND lab) then 1 else 2))
    else &0`;;

let NS_PF_S2CE_LCUT_SIGN = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (x:real^3).
     ns_lcut c g (ns_lband lab,ns_lbox lab,T) x = ns_lcut c g lab x`,
  REWRITE_TAC[ns_lcut; ns_lband; ns_lbox; FST; SND]);;

let NS_PF_S2CE_PM1 = prove
 (`~(&1:int = --(&1))`,
  INT_ARITH_TAC);;

(* The per-label term vanishes off the open shell and where lcut = 0.        *)
let NS_PF_S2CE_LT_OFF = prove
 (`!(c:ns69ctx) (g:ns69geo) th (Sg:num->real^(3,2)finite_sum->real^2) lab k (q:real^(3,2)finite_sum).
     ~(q IN ns_cshell c) \/ ns_lcut c g lab (fstcart q) = &0
     ==> ns_pf_s2ce_lt c g th Sg lab k q = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_s2ce_lt; ns_pf_cov_w0; ns_pf_core_lsig; NS_PF_S2CE_LCUT_SIGN] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; COND_ID; COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO;
                  CNJ_CX; RE_CX; REAL_ADD_LID; SUM_0]);;

(* The per-label term is SIGNED_COV's cross term.                            *)
let NS_PF_S2CE_LT_CROSS = prove
 (`!(c:ns69ctx) (g:ns69geo) th (Sg:num->real^(3,2)finite_sum->real^2) lab k (q:real^(3,2)finite_sum).
     k = 1 \/ k = 2
     ==> ns_pf_s2ce_lt c g th Sg lab k q =
         (ns_rtcov (&2 % ns_revec (\i p. ns_pf_cov_w0 c g th lab (&1) i p +
                                         ns_pf_core_lsig c g th Sg lab (&1) i p) q)
                   (&2 % ns_imvec (\i p. ns_pf_cov_w0 c g th lab (&1) i p +
                                         ns_pf_core_lsig c g th Sg lab (&1) i p) q) -
          ns_rtcov (&2 % ns_revec (ns_pf_cov_w0 c g th lab (&1)) q)
                   (&2 % ns_imvec (ns_pf_cov_w0 c g th lab (&1)) q) -
          ns_rtcov (&2 % ns_revec (ns_pf_core_lsig c g th Sg lab (&1)) q)
                   (&2 % ns_imvec (ns_pf_core_lsig c g th Sg lab (&1)) q))$k`,
  REPEAT GEN_TAC THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN
  SIMP_TAC[ns_pf_s2ce_lt; SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY;
           NS_PF_S2CE_PM1; REAL_ADD_RID] THEN
  REWRITE_TAC[ns_rtcov; ns_revec; ns_imvec; ARITH_RULE `1 + 1 = 2 /\ 2 + 1 = 3`] THEN
  REWRITE_TAC[ns_pf_cov_w0; ns_pf_core_lsig] THEN
  ASM_CASES_TAC `(q:real^(3,2)finite_sum) IN ns_cshell c` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT; VECTOR_2; VECTOR_3;
              RE_ADD; IM_ADD; RE_CX; IM_CX; CNJ_CX; GSYM CX_MUL; COMPLEX_ADD_LID] THEN
  REAL_ARITH_TAC);;

print_string "NS_PF_S2CE_G1A_LOADED\n";;

(* At a point of a fibre the per-label term is kap times rtcov(bhat, 0)$k.   *)
let NS_PF_S2CE_LT_POINT = prove
 (`!(c:ns69ctx) (g:ns69geo) th (Sg:num->real^(3,2)finite_sum->real^2) lab k (x:real^3) (y:real^2).
     (!p q. fstcart p = fstcart q ==> Sg (ns_lband lab) p = Sg (ns_lband lab) q) /\ (k = 1 \/ k = 2)
     ==> ns_pf_s2ce_lt c g th Sg lab k (pastecart x y) =
         ns_pf_s2ce_kap c g th Sg lab x * ns_rtcov (ns_pf_cov_bhat c g th lab (pastecart x y)) (vec 0)$k`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  REWRITE_TAC[ns_pf_s2ce_kap] THEN COND_CASES_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[REAL_MUL_LZERO] THEN MATCH_MP_TAC NS_PF_S2CE_LT_OFF THEN DISJ1_TAC THEN
    ASM_REWRITE_TAC[ns_cshell; ns_shell; IN_ELIM_THM; FSTCART_PASTECART]] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `lab:num#(int#int#int)#bool` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num` (X_CHOOSE_THEN `r:(int#int#int)#bool` SUBST_ALL_TAC)) THEN
  MP_TAC(ISPEC `r:(int#int#int)#bool` PAIR_SURJECTIVE) THEN
  DISCH_THEN(X_CHOOSE_THEN `a:int#int#int` (X_CHOOSE_THEN `s:bool` SUBST_ALL_TAC)) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ns_lband; ns_lbox; FST; SND]) THEN
  REWRITE_TAC[ns_lband; ns_lbox; FST; SND] THEN
  ASM_SIMP_TAC[NS_PF_S2CE_LT_CROSS] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                 `Sg:num->real^(3,2)finite_sum->real^2`; `l:num`; `a:int#int#int`; `s:bool`;
                 `x:real^3`; `y:real^2`] NS_PF_CORE_SIGNED_POINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[VECTOR_MUL_COMPONENT]);;

(* The two bil label sums add to one label sum of the per-label term.         *)
let NS_PF_S2CE_BIL_SUM = prove
 (`!(c:ns69ctx) (g:ns69geo) th (Sg:num->real^(3,2)finite_sum->real^2) n k (q:real^(3,2)finite_sum).
     ns69_fixed c /\ 1 <= ns69g_n0 g
     ==> ns_pf_s1_bil c g n {&1, --(&1)} (\lab m. ns_pf_cov_w0 c g th lab m 1)
                                         (\lab m. ns_pf_core_lsig c g th Sg lab m (k + 1)) q +
         ns_pf_s1_bil c g n {&1, --(&1)} (\lab m. ns_pf_core_lsig c g th Sg lab m 1)
                                         (\lab m. ns_pf_cov_w0 c g th lab m (k + 1)) q =
         lift(sum (ns_pf_s1_la c g n q)
                  (\lab. ns_pf_bst_fac (ns69_h c) n (ns_lband lab) *
                         ns_pf_s2ce_lt c g th Sg lab k (ns_pf_s1_lp c n lab q)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (ns_pf_s1_la c g n q)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pf_s1_la] THEN MATCH_MP_TAC NS_PF_CORE_LABS_AT_FINITE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ns_pf_s1_bil; GSYM LIFT_ADD] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[GSYM SUM_ADD] THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN BETA_TAC THEN
  REWRITE_TAC[ns_pf_bst_fac; ns_pf_s2ce_lt; GSYM REAL_ADD_LDISTRIB] THEN AP_TERM_TAC THEN
  SIMP_TAC[GSYM SUM_ADD; FINITE_INSERT; FINITE_EMPTY]);;

print_string "NS_PF_S2CE_G1B_LOADED\n";;

(* ========================================================================= *)
(* Fragment g2: the torus transfer of the per-label term.  rtcov(bhat, 0)   *)
(* is smooth on the chart domain; cut off to the chart domain it satisfies   *)
(* the hypotheses of NS_PF_BST_YMEAN_TRANSFER, and on a fibre the per-label  *)
(* term is the constant kap times it.                                        *)
(* ========================================================================= *)

let NS_PF_S2CE_RT_EQ = prove
 (`!B:real^3. ns_rtcov B (vec 0) = (&1 / &2) % vector[B$1 * B$2; B$1 * B$3]:real^2`,
  REWRITE_TAC[ns_rtcov; VEC_COMPONENT; REAL_MUL_LZERO; REAL_ADD_RID]);;

let NS_PF_S2CE_RTB_BILINEAR = prove
 (`bilinear (\(u:real^3) (v:real^3). (&1 / &2) % vector[u$1 * v$2; u$1 * v$3]:real^2)`,
  REWRITE_TAC[bilinear; linear] THEN BETA_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; VECTOR_2] THEN
  REAL_ARITH_TAC);;

(* rtcov(bhat, 0) is smooth on the chart domain.                              *)
let NS_PF_S2CE_RT_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab.
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us Cp c1 th /\ lab IN ns_labels c g
     ==> smooth_map_on (ns_ldom (ns69_h c)) (\q. ns_rtcov (ns_pf_cov_bhat c g th lab q) (vec 0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ns69_setup]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN `open(ns_ldom(ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_ldom (ns69_h c)) (ns_pf_cov_bhat c g th lab)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CE_BHAT_SMOOTH THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ns_pf_cov_hpulse c g us Cp c1 th` THEN REWRITE_TAC[ns_pf_cov_hpulse] THEN
    DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o CONJUNCT1) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[NS_PF_S2CE_RT_EQ] THEN
  MP_TAC(ISPECL [`ns_ldom(ns69_h c)`;
                 `\(u:real^3) (v:real^3). (&1 / &2) % vector[u$1 * v$2; u$1 * v$3]:real^2`;
                 `ns_pf_cov_bhat c g th lab`; `ns_pf_cov_bhat c g th lab`] SMOOTH_MAP_ON_BILINEAR_OPEN) THEN
  ASM_REWRITE_TAC[NS_PF_S2CE_RTB_BILINEAR]);;

(* On a fibre of the chart domain, rtcov(bhat, 0) is continuous and          *)
(* integrable over the unit square.                                          *)
let NS_PF_S2CE_RT_FIBRE = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab (X:real^3).
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us Cp c1 th /\ lab IN ns_labels c g /\
     X IN ns_cdom (ns69_h c)
     ==> (\y. ns_rtcov (ns_pf_cov_bhat c g th lab (pastecart X y)) (vec 0)) continuous_on (:real^2) /\
         (\y. ns_rtcov (ns_pf_cov_bhat c g th lab (pastecart X y)) (vec 0))
           integrable_on interval[vec 0,vec 1]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ns69_setup]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN `(\y. ns_rtcov (ns_pf_cov_bhat c g th lab (pastecart X y)) (vec 0)) continuous_on (:real^2)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\q. ns_rtcov (ns_pf_cov_bhat c g th lab q) (vec 0)`; `ns_ldom(ns69_h c)`;
                   `X:real^3`; `\y:real^2. y`] NS_PF_BST_FIBRE_CONT) THEN
    REWRITE_TAC[LINEAR_ID] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART] THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM ns_ldom] THEN MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[GSYM ns_ldom] THEN MATCH_MP_TAC NS_PF_S2CE_RT_SMOOTH THEN
      MAP_EVERY EXISTS_TAC [`us:real`; `Cp:real`; `c1:real`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^2)` THEN
  ASM_REWRITE_TAC[SUBSET_UNIV]);;

print_string "NS_PF_S2CE_G2A_LOADED\n";;

(* The k-th entry of rtcov(bhat, 0), cut off to the chart domain.            *)
let ns_pf_s2ce_gb = new_definition
 `ns_pf_s2ce_gb (c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
                (lab:num#(int#int#int)#bool) k (q:real^(3,2)finite_sum) =
    if q IN ns_ldom (ns69_h c) then lift(ns_rtcov (ns_pf_cov_bhat c g th lab q) (vec 0)$k) else vec 0`;;

let NS_PF_S2CE_GB_PROPS = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab k.
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us Cp c1 th /\ lab IN ns_labels c g /\ 8 <= ns_lband lab
     ==> smooth_map_on (ns_ldom (ns69_h c)) (ns_pf_s2ce_gb c g th lab k) /\
         ns_zper (ns_pf_s2ce_gb c g th lab k) /\
         ns_cdesc c lab (ns_pf_s2ce_gb c g th lab k) /\
         (!q. ~(q IN ns_ldom (ns69_h c)) ==> ns_pf_s2ce_gb c g th lab k q = vec 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ns69_setup]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN `open(ns_ldom(ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!d (q:real^(3,2)finite_sum). (ns_tshift d q IN ns_ldom (ns69_h c) <=> q IN ns_ldom (ns69_h c))`
  ASSUME_TAC THENL [REWRITE_TAC[ns_ldom; IN_ELIM_THM; NS_PF_COV_FST_TSHIFT]; ALL_TAC] THEN
  (* shifts with an integral image preserve the function *)
  SUBGOAL_THEN `!d (q:real^(3,2)finite_sum). ns_zvec(ns_Jpow (ns_pf_cov_dl c lab) d)
                      ==> ns_pf_s2ce_gb c g th lab k (ns_tshift d q) = ns_pf_s2ce_gb c g th lab k q`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ns_pf_s2ce_gb] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `ns_pf_cov_bhat c g th lab (ns_tshift d q) = ns_pf_cov_bhat c g th lab q` SUBST1_TAC THENL
     [MATCH_MP_TAC NS_PF_CE_BHAT_TSHIFT THEN
      MAP_EVERY EXISTS_TAC [`us:real`; `Cp:real`; `c1:real`] THEN ASM_REWRITE_TAC[];
      REFL_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `\q. lift(ns_rtcov (ns_pf_cov_bhat c g th lab q) (vec 0)$k)` THEN
    ASM_SIMP_TAC[ns_pf_s2ce_gb] THEN
    SUBGOAL_THEN `(\q. lift(ns_rtcov (ns_pf_cov_bhat c g th lab q) (vec 0)$k)) =
                  (\v:real^2. lift(v$k)) o (\q. ns_rtcov (ns_pf_cov_bhat c g th lab q) (vec 0))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LINEAR_O THEN ASM_REWRITE_TAC[LINEAR_LIFT_COMPONENT] THEN
    MATCH_MP_TAC NS_PF_S2CE_RT_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`us:real`; `Cp:real`; `c1:real`] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ns_zper] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_ZVEC_JPOW];
    REWRITE_TAC[ns_cdesc] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[ns_pf_cov_dl] THEN MATCH_MP_TAC NS_PF_COV_DECK_ZVEC THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    SIMP_TAC[ns_pf_s2ce_gb]]);;

print_string "NS_PF_S2CE_G2B_LOADED\n";;

(* Key lemma of g2: the per-label term moves from the band-n torus to the    *)
(* label's torus.                                                            *)
let NS_PF_S2CE_LT_TRANSFER = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (Sg:num->real^(3,2)finite_sum->real^2) n k lab (x:real^3).
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us Cp c1 th /\ 8 <= ns69g_n0 g /\
     (!n p q. fstcart p = fstcart q ==> Sg n p = Sg n q) /\ (k = 1 \/ k = 2) /\
     lab IN ns_pf_bst_near c g n /\ x IN ns_cdom (ns69_h c)
     ==> (\y. lift(ns_pf_s2ce_lt c g th Sg lab k (ns_pf_s1_lp c n lab (pastecart x y))))
           integrable_on interval[vec 0,vec 1] /\
         ns_ymean (\q. lift(ns_pf_s2ce_lt c g th Sg lab k (ns_pf_s1_lp c n lab q))) x =
         ns_ymean (\q. lift(ns_pf_s2ce_lt c g th Sg lab k q))
                  (ns_chart (ns69_h c) (ns_lband lab) (ns_unchart (ns69_h c) n x))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ns69_setup]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  UNDISCH_TAC `(lab:num#(int#int#int)#bool) IN ns_pf_bst_near c g n` THEN
  REWRITE_TAC[ns_pf_bst_near; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `8 <= ns_lband lab` ASSUME_TAC THENL
   [UNDISCH_TAC `(lab:num#(int#int#int)#bool) IN ns_labels c g` THEN
    REWRITE_TAC[ns_labels; IN_ELIM_THM] THEN UNDISCH_TAC `8 <= ns69g_n0 g` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (x:real^3)$1` ASSUME_TAC THENL
   [UNDISCH_TAC `(x:real^3) IN ns_cdom (ns69_h c)` THEN REWRITE_TAC[ns_cdom; IN_ELIM_THM] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `X = ns_chart (ns69_h c) (ns_lband lab) (ns_unchart (ns69_h c) n x)` THEN
  SUBGOAL_THEN
   `!y. ns_lpt2 (ns69_h c) (ns_lband lab) (ns_cpoint (ns69_h c) n (pastecart x y) (&0))
                (ns_Jipow (ns_clev (ns69_h c) n) y) =
        pastecart X (ns_Jpow (ns_clev (ns69_h c) (ns_lband lab)) (ns_Jipow (ns_clev (ns69_h c) n) y)) /\
        ns_pf_s1_lp c n lab (pastecart x y) =
        pastecart X (ns_Jpow (ns_clev (ns69_h c) (ns_lband lab)) (ns_Jipow (ns_clev (ns69_h c) n) y))`
  (LABEL_TAC "lp") THENL
   [GEN_TAC THEN REWRITE_TAC[ns_pf_s1_lp] THEN
    MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns_lband lab`; `pastecart (x:real^3) (y:real^2)`]
           NS_PF_BST_LPT2_CPOINT) THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `(X:real^3) IN ns_cdom (ns69_h c)` THENL
   [ALL_TAC;
    (* off the chart domain the per-label term vanishes on the fibre *)
    SUBGOAL_THEN `!z. ns_pf_s2ce_lt c g th Sg lab k (pastecart X z) = &0` ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC NS_PF_S2CE_LT_OFF THEN DISJ1_TAC THEN
      ASM_REWRITE_TAC[ns_cshell; ns_shell; IN_ELIM_THM; FSTCART_PASTECART];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[LIFT_NUM; INTEGRABLE_0] THEN
    MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `vec 0:real^1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_BST_YMEAN_ZERO THEN ASM_REWRITE_TAC[LIFT_NUM];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_PF_BST_YMEAN_ZERO THEN ASM_REWRITE_TAC[LIFT_NUM]]] THEN
  (* on the chart domain: kap times the cut-off covariance entry *)
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Cp:real`; `c1:real`;
                `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                `lab:num#(int#int#int)#bool`; `k:num`] NS_PF_S2CE_GB_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `kp = ns_pf_s2ce_kap c g th Sg lab X` THEN
  ABBREV_TAC `Fb = \q:real^(3,2)finite_sum. kp % ns_pf_s2ce_gb c g th lab k q` THEN
  SUBGOAL_THEN `!z. (Fb:real^(3,2)finite_sum->real^1) (pastecart X z) =
                    lift(ns_pf_s2ce_lt c g th Sg lab k (pastecart X z))`
  (LABEL_TAC "fib") THENL
   [GEN_TAC THEN EXPAND_TAC "Fb" THEN EXPAND_TAC "kp" THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                  `Sg:num->real^(3,2)finite_sum->real^2`; `lab:num#(int#int#int)#bool`; `k:num`;
                  `X:real^3`; `z:real^2`] NS_PF_S2CE_LT_POINT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_REWRITE_TAC[ns_pf_s2ce_gb; ns_ldom; IN_ELIM_THM; FSTCART_PASTECART; LIFT_CMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_ldom (ns69_h c)) (Fb:real^(3,2)finite_sum->real^1) /\
                ns_zper Fb /\ ns_cdesc c lab Fb /\ (!q. ~(q IN ns_ldom (ns69_h c)) ==> Fb q = vec 0)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Fb" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC;
      UNDISCH_TAC `ns_zper (ns_pf_s2ce_gb c g th lab k)` THEN REWRITE_TAC[ns_zper] THEN SIMP_TAC[];
      UNDISCH_TAC `ns_cdesc c lab (ns_pf_s2ce_gb c g th lab k)` THEN REWRITE_TAC[ns_cdesc] THEN SIMP_TAC[];
      ASM_SIMP_TAC[VECTOR_MUL_RZERO]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. lift(ns_pf_s2ce_lt c g th Sg lab k (ns_pf_s1_lp c n lab (pastecart x y))) =
        (Fb:real^(3,2)finite_sum->real^1)
          (ns_lpt2 (ns69_h c) (ns_lband lab) (ns_cpoint (ns69_h c) n (pastecart x y) (&0))
                   (ns_Jipow (ns_clev (ns69_h c) n) y))`
  (LABEL_TAC "pt") THENL
   [GEN_TAC THEN USE_THEN "lp" (fun th -> REWRITE_TAC[th]) THEN USE_THEN "fib" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "pt" (fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `ns_lband lab`; `n:num`; `Fb:real^(3,2)finite_sum->real^1`; `x:real^3`]
           NS_PF_BST_TR_INTEGRABLE) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `ns_ymean (\p. (Fb:real^(3,2)finite_sum->real^1)
                             (ns_lpt2 (ns69_h c) (ns_lband lab) (ns_cpoint (ns69_h c) n p (&0))
                                      (ns_Jipow (ns_clev (ns69_h c) n) (sndcart p)))) x` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ns_ymean; SNDCART_PASTECART] THEN USE_THEN "pt" (fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `lab:num#(int#int#int)#bool`; `n:num`; `Fb:real^(3,2)finite_sum->real^1`;
                 `x:real^3`] NS_PF_BST_YMEAN_TRANSFER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ns_ymean] THEN USE_THEN "fib" (fun th -> REWRITE_TAC[th]));;

print_string "NS_PF_S2CE_G2C_LOADED\n";;

(* ========================================================================= *)
(* Fragment g3: the near labels.  A nonzero per-label term at the lifted     *)
(* point of a band-n point comes from a label present at the point and with *)
(* band within 2 of n; so the label sum is a sum over ns_pf_bst_near.        *)
(* ========================================================================= *)

(* Where the per-label term does not vanish: the open shell, lcut <> 0 and   *)
(* bhat <> 0.                                                                *)
let NS_PF_S2CE_LT_SUPP = prove
 (`!(c:ns69ctx) (g:ns69geo) th (Sg:num->real^(3,2)finite_sum->real^2) lab k (q:real^(3,2)finite_sum).
     ~(ns_pf_s2ce_lt c g th Sg lab k q = &0)
     ==> q IN ns_cshell c /\ ~(ns_lcut c g lab (fstcart q) = &0) /\
         ~(ns_pf_cov_bhat c g th lab q = vec 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `q IN ns_cshell c /\ ~(ns_lcut c g lab (fstcart q) = &0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_PF_S2CE_LT_OFF]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  UNDISCH_TAC `~(ns_pf_s2ce_lt c g th Sg lab k q = &0)` THEN REWRITE_TAC[] THEN
  ASM_REWRITE_TAC[ns_pf_s2ce_lt; ns_pf_cov_w0; ns_pf_core_lsig; VEC_COMPONENT; REAL_MUL_RZERO; COND_ID;
                  COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; CNJ_CX; RE_CX; REAL_ADD_LID; SUM_0]);;

(* A nonzero term at the lifted point: the label is present and near.       *)
let NS_PF_S2CE_LT_NEAR = prove
 (`!(c:ns69ctx) (g:ns69geo) us th (Sg:num->real^(3,2)finite_sum->real^2) n k lab (q:real^(3,2)finite_sum).
     ns69_setup c g us /\ fstcart q IN ns_cdom (ns69_h c) /\ lab IN ns_labels c g /\
     ~(ns_pf_s2ce_lt c g th Sg lab k (ns_pf_s1_lp c n lab q) = &0)
     ==> lab IN ns_pf_s1_la c g n q /\ lab IN ns_pf_bst_near c g n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ns69_setup]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_S2CE_LT_SUPP) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL [ASM_MESON_TAC[ns_slot_system]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (fstcart(q:real^(3,2)finite_sum))$1` ASSUME_TAC THENL
   [UNDISCH_TAC `fstcart(q:real^(3,2)finite_sum) IN ns_cdom (ns69_h c)` THEN
    REWRITE_TAC[ns_cdom; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_pf_s1_lp c n lab q =
                pastecart (ns_chart (ns69_h c) (ns_lband lab) (ns_unchart (ns69_h c) n (fstcart q)))
                          (ns_Jpow (ns_clev (ns69_h c) (ns_lband lab)) (ns_Jipow (ns_clev (ns69_h c) n) (sndcart q)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_pf_s1_lp] THEN MATCH_MP_TAC NS_PF_BST_LPT2_CPOINT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ns_pf_s1_la; ns_labs_at; IN_ELIM_THM; GSYM ns_pf_s1_lp] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    REWRITE_TAC[ns_Edom; IN_ELIM_THM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REWRITE_RULE[SUBSET] NS_PF_CLASSES_CSHELL_LDOM) THEN FIRST_ASSUM ACCEPT_TAC;
      FIRST_X_ASSUM(MP_TAC o MATCH_MP NS_PF_CE_BHAT_SUPPORT) THEN STRIP_TAC THEN
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_RECT_ORECT) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[SUBSET]] THEN
      DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pf_bst_near; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_BST_BAND_NEAR THEN
  MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`; `us:real`; `fstcart(q:real^(3,2)finite_sum)`] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_Kstar] THEN MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_SUBSET) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN
  UNDISCH_TAC `~(ns_lcut c g lab (fstcart (ns_pf_s1_lp c n lab q)) = &0)` THEN
  ASM_REWRITE_TAC[FSTCART_PASTECART]);;

(* The label sum reduces to the near labels.                                 *)
let NS_PF_S2CE_REDUCE = prove
 (`!(c:ns69ctx) (g:ns69geo) us th (Sg:num->real^(3,2)finite_sum->real^2) n k (q:real^(3,2)finite_sum).
     ns69_setup c g us /\ fstcart q IN ns_cdom (ns69_h c)
     ==> sum (ns_pf_s1_la c g n q)
             (\lab. ns_pf_bst_fac (ns69_h c) n (ns_lband lab) *
                    ns_pf_s2ce_lt c g th Sg lab k (ns_pf_s1_lp c n lab q)) =
         sum (ns_pf_bst_near c g n)
             (\lab. ns_pf_bst_fac (ns69_h c) n (ns_lband lab) *
                    ns_pf_s2ce_lt c g th Sg lab k (ns_pf_s1_lp c n lab q))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ns69_setup]) THEN
  ABBREV_TAC `f = \lab. ns_pf_bst_fac (ns69_h c) n (ns_lband lab) *
                        ns_pf_s2ce_lt c g th Sg lab k (ns_pf_s1_lp c n lab (q:real^(3,2)finite_sum))` THEN
  SUBGOAL_THEN `!(lab:num#(int#int#int)#bool). ~((f:num#(int#int#int)#bool->real) lab = &0) /\
                       (lab IN ns_pf_s1_la c g n q \/ lab IN ns_pf_bst_near c g n)
                       ==> lab IN ns_pf_s1_la c g n q INTER ns_pf_bst_near c g n`
  ASSUME_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN
    REWRITE_TAC[IN_INTER] THEN MATCH_MP_TAC NS_PF_S2CE_LT_NEAR THEN
    MAP_EVERY EXISTS_TAC [`us:real`; `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                          `Sg:num->real^(3,2)finite_sum->real^2`; `k:num`] THEN
    UNDISCH_TAC `~((f:num#(int#int#int)#bool->real) lab = &0)` THEN EXPAND_TAC "f" THEN
    REWRITE_TAC[REAL_ENTIRE; DE_MORGAN_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(lab:num#(int#int#int)#bool) IN ns_pf_s1_la c g n q \/ lab IN ns_pf_bst_near c g n` THEN
    REWRITE_TAC[ns_pf_s1_la; ns_labs_at; ns_pf_bst_near; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `sum (ns_pf_s1_la c g n q INTER ns_pf_bst_near c g n) (f:num#(int#int#int)#bool->real)` THEN
  CONJ_TAC THENL [ALL_TAC; CONV_TAC SYM_CONV] THEN
  MATCH_MP_TAC SUM_SUPERSET THEN REWRITE_TAC[INTER_SUBSET] THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[]);;

print_string "NS_PF_S2CE_G3_LOADED\n";;

(* ========================================================================= *)
(* Fragment g4: one slow box.  The torus means of the per-label terms of the *)
(* two signs of a box add to lcut^2 Sg$k (NS_PF_CORE_SIGNED_COV where lcut  *)
(* <> 0 on the open shell; both sides vanish elsewhere), and the band view   *)
(* of Sg rescales to band n.                                                 *)
(* ========================================================================= *)

(* SIGNED_COV's summand.                                                     *)
let ns_pf_s2ce_cross = new_definition
 `ns_pf_s2ce_cross (c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
                   (Sg:num->real^(3,2)finite_sum->real^2) (lab:num#(int#int#int)#bool)
                   (q:real^(3,2)finite_sum) =
    ns_rtcov (&2 % ns_revec (\i p. ns_pf_cov_w0 c g th lab (&1) i p +
                                    ns_pf_core_lsig c g th Sg lab (&1) i p) q)
             (&2 % ns_imvec (\i p. ns_pf_cov_w0 c g th lab (&1) i p +
                                    ns_pf_core_lsig c g th Sg lab (&1) i p) q) -
    ns_rtcov (&2 % ns_revec (ns_pf_cov_w0 c g th lab (&1)) q)
             (&2 % ns_imvec (ns_pf_cov_w0 c g th lab (&1)) q) -
    ns_rtcov (&2 % ns_revec (ns_pf_core_lsig c g th Sg lab (&1)) q)
             (&2 % ns_imvec (ns_pf_core_lsig c g th Sg lab (&1)) q)`;;

let NS_PF_S2CE_CROSS_LT = prove
 (`!(c:ns69ctx) (g:ns69geo) th (Sg:num->real^(3,2)finite_sum->real^2) lab k (q:real^(3,2)finite_sum).
     k = 1 \/ k = 2
     ==> ns_pf_s2ce_cross c g th Sg lab q$k = ns_pf_s2ce_lt c g th Sg lab k q`,
  SIMP_TAC[NS_PF_S2CE_LT_CROSS; ns_pf_s2ce_cross]);;

(* A nonzero slow cutoff at a chart point with positive radial and time     *)
(* coordinates puts the point in the chart domain.                           *)
let NS_PF_S2CE_LCUT_CDOM = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (X:real^3).
     ns_geo_base c g /\ &0 < X$1 /\ &0 < X$3 /\ ~(ns_lcut c g lab X = &0)
     ==> X IN ns_cdom (ns69_h c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `~(ns_lcut c g lab X = &0)` THEN REWRITE_TAC[ns_lcut; REAL_ENTIRE; DE_MORGAN_THM] THEN
  STRIP_TAC THEN
  MP_TAC(MATCH_MP NS_PF_BST_GEO_FACTS (ASSUME `ns_geo_base c g`)) THEN
  DISCH_THEN(MP_TAC o SPEC `ns_qs (ns69_h c) X` o CONJUNCT1 o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_cdom; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_S2CE_FAC_RPOW = prove
 (`!x y A. &0 < x /\ &0 < y ==> (x rpow A * y rpow (--A)) pow 2 * y rpow (&2 * A) = x rpow (&2 * A)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&2 * A = A + A` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RPOW_ADD; RPOW_NEG] THEN
  SUBGOAL_THEN `&0 < y rpow A` ASSUME_TAC THENL [ASM_SIMP_TAC[RPOW_POS_LT]; ALL_TAC] THEN
  UNDISCH_TAC `&0 < y rpow A` THEN CONV_TAC REAL_FIELD);;

(* The band views of one global stress rescale between bands.              *)
let NS_PF_S2CE_VIEW = prove
 (`!(c:ns69ctx) (g:ns69geo) (Sg:num->real^(3,2)finite_sum->real^2) (GS:real^(3,2)finite_sum->real^2)
    n l (p:real^(3,2)finite_sum).
     (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
            ==> Sg n p = ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) GS p) /\
     (!n p q. fstcart p = fstcart q ==> Sg n p = Sg n q) /\
     ns69g_n0 g <= n /\ ns69g_n0 g <= l /\ p IN ns_ldom (ns69_h c) /\
     ns_chart (ns69_h c) l (ns_unchart (ns69_h c) n (fstcart p)) IN ns_cdom (ns69_h c)
     ==> ns_pf_bst_fac (ns69_h c) n l %
         Sg l (pastecart (ns_chart (ns69_h c) l (ns_unchart (ns69_h c) n (fstcart p))) (vec 0)) =
         Sg n p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(Sg:num->real^(3,2)finite_sum->real^2) n p = Sg n (pastecart (fstcart p) (vec 0))`
  SUBST1_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[FSTCART_PASTECART]; ALL_TAC] THEN
  SUBGOAL_THEN `pastecart (fstcart(p:real^(3,2)finite_sum)) (vec 0:real^2) IN ns_ldom (ns69_h c) /\
                pastecart (ns_chart (ns69_h c) l (ns_unchart (ns69_h c) n (fstcart(p:real^(3,2)finite_sum))))
                          (vec 0:real^2) IN ns_ldom (ns69_h c)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
    ASM_REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN
  REWRITE_TAC[ns_view; FSTCART_PASTECART; SNDCART_PASTECART; NS_PF_RANKUPD_UNCHART_CHART] THEN
  REWRITE_TAC[MATCH_MP LINEAR_0 (SPEC_ALL NS_PF_POLAR_JIPOW_LINEAR)] THEN
  REWRITE_TAC[VECTOR_MUL_ASSOC; ns_pf_bst_fac] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC NS_PF_S2CE_FAC_RPOW THEN REWRITE_TAC[NS_PF_POLAR_BQ_POS]);;

print_string "NS_PF_S2CE_G4A_LOADED\n";;

(* Key lemma of g4: the two signs of one slow box.                           *)
let NS_PF_S2CE_BOX = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (Sg:num->real^(3,2)finite_sum->real^2) alpha l (a:int#int#int) k (X:real^3).
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us Cp c1 th /\ ns_covmat_ok c g (ns_pf_cov_H c g th) /\
     ns_mcls c (ns69g_n0 g) alpha Sg /\ (!n p q. fstcart p = fstcart q ==> Sg n p = Sg n q) /\
     (k = 1 \/ k = 2) /\ (l,a,T) IN ns_labels c g /\ &0 < X$1 /\ &0 < X$3
     ==> drop(ns_ymean (\q. lift(ns_pf_s2ce_lt c g th Sg (l,a,T) k q)) X) +
         drop(ns_ymean (\q. lift(ns_pf_s2ce_lt c g th Sg (l,a,F) k q)) X) =
         ns_lcut c g (l,a,T) X pow 2 * Sg l (pastecart X (vec 0))$k`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ns69_setup]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN `!s. (l,a,s) IN ns_labels c g` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_BST_LABEL_SIGN THEN EXISTS_TAC `T` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ns69g_n0 g <= l` ASSUME_TAC THENL
   [UNDISCH_TAC `(l,a,T) IN ns_labels c g` THEN REWRITE_TAC[ns_labels; IN_ELIM_THM; ns_lband; FST] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  (* lcut = 0: both sides vanish *)
  ASM_CASES_TAC `ns_lcut c g (l,a,T) X = &0` THENL
   [SUBGOAL_THEN `!s. ns_ymean (\q. lift(ns_pf_s2ce_lt c g th Sg (l,a,s) k q)) X = vec 0` ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC NS_PF_BST_YMEAN_ZERO THEN GEN_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `ns_pf_s2ce_lt c g th Sg (l,a,s) k (pastecart X y) = &0` (fun th -> REWRITE_TAC[th; LIFT_NUM]) THEN
      MATCH_MP_TAC NS_PF_S2CE_LT_OFF THEN DISJ2_TAC THEN
      UNDISCH_TAC `ns_lcut c g (l,a,T) X = &0` THEN
      REWRITE_TAC[ns_lcut; ns_lband; ns_lbox; FST; SND; FSTCART_PASTECART];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[DROP_VEC] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `X IN ns_cdom (ns69_h c)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_S2CE_LCUT_CDOM THEN EXISTS_TAC `g:ns69geo` THEN
    EXISTS_TAC `(l,a,T):num#(int#int#int)#bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* off the open shell: both sides vanish *)
  ASM_CASES_TAC `ns69_Xa c < ns_Xc (ns69_h c) X /\ ns_Xc (ns69_h c) X < ns69_Xb c` THENL
   [ALL_TAC;
    SUBGOAL_THEN `!s. ns_ymean (\q. lift(ns_pf_s2ce_lt c g th Sg (l,a,s) k q)) X = vec 0` ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC NS_PF_BST_YMEAN_ZERO THEN GEN_TAC THEN REWRITE_TAC[] THEN
      SUBGOAL_THEN `ns_pf_s2ce_lt c g th Sg (l,a,s) k (pastecart X y) = &0` (fun th -> REWRITE_TAC[th; LIFT_NUM]) THEN
      MATCH_MP_TAC NS_PF_S2CE_LT_OFF THEN DISJ1_TAC THEN
      ASM_REWRITE_TAC[ns_cshell; ns_shell; IN_ELIM_THM; FSTCART_PASTECART];
      ALL_TAC] THEN
    SUBGOAL_THEN `(Sg:num->real^(3,2)finite_sum->real^2) l (pastecart X (vec 0)) = vec 0` SUBST1_TAC THENL
     [UNDISCH_TAC `ns_mcls c (ns69g_n0 g) alpha (Sg:num->real^(3,2)finite_sum->real^2)` THEN
      REWRITE_TAC[ns_mcls] THEN DISCH_THEN(MP_TAC o SPEC `l:num` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
      ASM_REWRITE_TAC[ns_ldom; ns_cshell; ns_shell; IN_ELIM_THM; FSTCART_PASTECART];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[DROP_VEC; VEC_COMPONENT] THEN REAL_ARITH_TAC] THEN
  (* the per-label terms are integrable on the fibre *)
  SUBGOAL_THEN `!s. (\y. lift(ns_pf_s2ce_lt c g th Sg (l,a,s) k (pastecart X y)))
                      integrable_on interval[vec 0,vec 1]`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Cp:real`; `c1:real`;
                  `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                  `(l,a,s):num#(int#int#int)#bool`; `X:real^3`] NS_PF_S2CE_RT_FIBRE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `k:num` o GEN_REWRITE_RULE I [INTEGRABLE_COMPONENTWISE] o CONJUNCT2) THEN
    ANTS_TAC THENL [REWRITE_TAC[DIMINDEX_2] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `ns_pf_s2ce_kap c g th Sg (l,a,s) X` o MATCH_MP INTEGRABLE_CMUL) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `y:real^2` THEN REWRITE_TAC[GSYM LIFT_CMUL] THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_PF_S2CE_LT_POINT THEN ASM_REWRITE_TAC[ns_lband; FST];
    ALL_TAC] THEN
  (* SIGNED_COV *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                 `Sg:num->real^(3,2)finite_sum->real^2`; `l:num`; `a:int#int#int`; `X:real^3`; `k:num`]
         NS_PF_CORE_SIGNED_COV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [UNDISCH_TAC `ns_covmat_ok c g (ns_pf_cov_H c g th)` THEN REWRITE_TAC[ns_covmat_ok] THEN
      CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
      DISCH_THEN(X_CHOOSE_THEN `e1:real` (X_CHOOSE_THEN `E1:real` (MP_TAC o CONJUNCT2)) o CONJUNCT1) THEN
      DISCH_THEN(MP_TAC o SPECL [`l:num`; `a:int#int#int`; `pastecart (X:real^3) (vec 0:real^2)`]) THEN
      REWRITE_TAC[IN_ELIM_THM; FST; SND; FSTCART_PASTECART] THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[ns_cshell; ns_shell; IN_ELIM_THM; FSTCART_PASTECART]; SIMP_TAC[]];
      GEN_TAC THEN
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Cp:real`; `c1:real`;
                    `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                    `(l,a,s):num#(int#int#int)#bool`; `X:real^3`] NS_PF_S2CE_RT_FIBRE) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM ns_pf_s2ce_cross; NS_PF_CORE_SUM_TF; LIFT_ADD] THEN
  ASM_SIMP_TAC[NS_PF_S2CE_CROSS_LT] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`\q. lift(ns_pf_s2ce_lt c g th Sg (l,a,T) k q)`;
                 `\q. lift(ns_pf_s2ce_lt c g th Sg (l,a,F) k q)`; `X:real^3`] NS_PF_BST_YMEAN_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[DROP_ADD]);;

print_string "NS_PF_S2CE_G4B_LOADED\n";;

(* ========================================================================= *)
(* Fragment g5: the signed covariance identity summed over the labels.       *)
(* The mean of the label sum is the weighted sum over the near labels of the *)
(* label-torus means; the signs pair into slow boxes (NS_PF_S2CE_BOX); the   *)
(* view scaling turns each box into lcut^2 Sg n p$k; the squared cutoffs sum *)
(* to one on the open shell, and Sg n p vanishes off it.                     *)
(* ========================================================================= *)

let NS_PF_S2_COV_EXACT = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    (Sg:num->real^(3,2)finite_sum->real^2) alpha (GS:real^(3,2)finite_sum->real^2) n k
    (p:real^(3,2)finite_sum).
     ns69_setup c g us /\ ns_geo_mean c g /\ 8 <= ns69g_n0 g /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     &0 < c1 /\ ns_pf_cov_hpulse c g us Cp c1 th /\ ns_covmat_ok c g (ns_pf_cov_H c g th) /\
     ns_mcls c (ns69g_n0 g) alpha Sg /\
     (!n p q. fstcart p = fstcart q ==> Sg n p = Sg n q) /\
     (!n p. ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
            ==> Sg n p = ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) GS p) /\
     ns69g_n0 g + 2 <= n /\ p IN ns_ldom (ns69_h c) /\ (k = 1 \/ k = 2)
     ==> ns_ymean (\q. ns_pf_s1_bil c g n {&1, --(&1)}
                         (\lab m. ns_pf_cov_w0 c g th lab m 1)
                         (\lab m. ns_pf_core_lsig c g th Sg lab m (k + 1)) q +
                       ns_pf_s1_bil c g n {&1, --(&1)}
                         (\lab m. ns_pf_core_lsig c g th Sg lab m 1)
                         (\lab m. ns_pf_cov_w0 c g th lab m (k + 1)) q)
                  (fstcart p) =
         lift(Sg n p$k)`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [ns69_setup]) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  ABBREV_TAC `x = fstcart(p:real^(3,2)finite_sum)` THEN
  SUBGOAL_THEN `(x:real^3) IN ns_cdom (ns69_h c)` ASSUME_TAC THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
    ASM_REWRITE_TAC[ns_ldom; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (x:real^3)$1 /\ &0 < x$3` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(x:real^3) IN ns_cdom (ns69_h c)` THEN REWRITE_TAC[ns_cdom; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (ns_pf_bst_near c g n)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_BST_NEAR_FINITE THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  (* 1: the mean of the label sum is the weighted sum of the transferred means *)
  SUBGOAL_THEN
   `ns_ymean (\q. ns_pf_s1_bil c g n {&1, --(&1)}
                    (\lab m. ns_pf_cov_w0 c g th lab m 1)
                    (\lab m. ns_pf_core_lsig c g th Sg lab m (k + 1)) q +
                  ns_pf_s1_bil c g n {&1, --(&1)}
                    (\lab m. ns_pf_core_lsig c g th Sg lab m 1)
                    (\lab m. ns_pf_cov_w0 c g th lab m (k + 1)) q) x =
    vsum (ns_pf_bst_near c g n)
         (\lab. ns_pf_bst_fac (ns69_h c) n (ns_lband lab) %
                ns_ymean (\q. lift(ns_pf_s2ce_lt c g th Sg lab k q))
                         (ns_chart (ns69_h c) (ns_lband lab) (ns_unchart (ns69_h c) n x)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `ns_ymean (\q. vsum (ns_pf_bst_near c g n)
                     (\lab. ns_pf_bst_fac (ns69_h c) n (ns_lband lab) %
                            lift(ns_pf_s2ce_lt c g th Sg lab k (ns_pf_s1_lp c n lab q)))) x` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ns_ymean] THEN MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`; `Sg:num->real^(3,2)finite_sum->real^2`; `n:num`; `k:num`; `pastecart (x:real^3) (y:real^2)`]
             NS_PF_S2CE_BIL_SUM) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`; `Sg:num->real^(3,2)finite_sum->real^2`; `n:num`; `k:num`;
                    `pastecart (x:real^3) (y:real^2)`] NS_PF_S2CE_REDUCE) THEN
      ASM_REWRITE_TAC[FSTCART_PASTECART] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[LIFT_SUM; o_DEF; LIFT_CMUL];
      ALL_TAC] THEN
    MP_TAC(BETA_RULE(ISPECL
      [`\(lab:num#(int#int#int)#bool) (q:real^(3,2)finite_sum).
           ns_pf_bst_fac (ns69_h c) n (ns_lband lab) %
           lift(ns_pf_s2ce_lt c g th Sg lab k (ns_pf_s1_lp c n lab q))`;
       `ns_pf_bst_near c g n`; `x:real^3`] NS_PF_BST_YMEAN_VSUM)) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC INTEGRABLE_CMUL THEN
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Cp:real`; `c1:real`; `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`; `Sg:num->real^(3,2)finite_sum->real^2`; `n:num`; `k:num`;
                    `lab:num#(int#int#int)#bool`; `x:real^3`] NS_PF_S2CE_LT_TRANSFER) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Cp:real`; `c1:real`; `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`; `Sg:num->real^(3,2)finite_sum->real^2`; `n:num`; `k:num`;
                  `lab:num#(int#int#int)#bool`; `x:real^3`] NS_PF_S2CE_LT_TRANSFER) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL
      [`\q:real^(3,2)finite_sum. lift(ns_pf_s2ce_lt c g th Sg lab k (ns_pf_s1_lp c n lab q))`;
       `ns_pf_bst_fac (ns69_h c) n (ns_lband lab)`; `x:real^3`] NS_PF_BST_YMEAN_CMUL)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* 2: drop to reals *)
  MATCH_MP_TAC(MESON[LIFT_DROP] `drop a = b ==> a = lift b`) THEN
  REWRITE_TAC[DROP_VSUM; o_DEF; DROP_CMUL] THEN
  (* 3: pair the signs *)
  W(MP_TAC o PART_MATCH (lhand o rand) NS_PF_BST_SUM_SIGNS o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_pf_bst_near; IN_ELIM_THM; ns_lband; FST] THEN
    MESON_TAC[NS_PF_BST_LABEL_SIGN];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]] THEN
  (* 4: each box gives lcut^2 Sg n p$k *)
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `sum {lab | lab IN ns_pf_bst_near c g n /\ SND(SND lab)}
                  (\lab. (Sg:num->real^(3,2)finite_sum->real^2) n p$k *
                         ns_lcut c g lab (ns_chart (ns69_h c) (ns_lband lab) (ns_unchart (ns69_h c) n x)) pow 2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(ISPEC `lab:num#(int#int#int)#bool` PAIR_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `l1:num` (X_CHOOSE_THEN `r:(int#int#int)#bool` SUBST_ALL_TAC)) THEN
    MP_TAC(ISPEC `r:(int#int#int)#bool` PAIR_SURJECTIVE) THEN
    DISCH_THEN(X_CHOOSE_THEN `a1:int#int#int` (X_CHOOSE_THEN `b1:bool` SUBST_ALL_TAC)) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[FST; SND]) THEN ASM_REWRITE_TAC[FST; SND; ns_lband] THEN
    SUBGOAL_THEN `(l1,a1,T) IN ns_labels c g /\ n <= l1 + 2 /\ l1 <= n + 2` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(l1,a1,b1) IN ns_pf_bst_near c g n` THEN
      ASM_REWRITE_TAC[ns_pf_bst_near; IN_ELIM_THM; ns_lband; FST] THEN SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `ns69g_n0 g <= l1` ASSUME_TAC THENL
     [UNDISCH_TAC `(l1,a1,T) IN ns_labels c g` THEN REWRITE_TAC[ns_labels; IN_ELIM_THM; ns_lband; FST] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`ns69_h c`; `n:num`; `l1:num`; `x:real^3`] NS_PF_BST_XL_POS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Cp:real`; `c1:real`; `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`; `Sg:num->real^(3,2)finite_sum->real^2`; `alpha:real`;
                  `l1:num`; `a1:int#int#int`; `k:num`;
                  `ns_chart (ns69_h c) l1 (ns_unchart (ns69_h c) n x)`] NS_PF_S2CE_BOX) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM REAL_ADD_LDISTRIB] THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `ns_lcut c g (l1,a1,T) (ns_chart (ns69_h c) l1 (ns_unchart (ns69_h c) n x)) = &0` THENL
     [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `ns_chart (ns69_h c) l1 (ns_unchart (ns69_h c) n x) IN ns_cdom (ns69_h c)` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_PF_S2CE_LCUT_CDOM THEN EXISTS_TAC `g:ns69geo` THEN
      EXISTS_TAC `(l1,a1,T):num#(int#int#int)#bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `Sg:num->real^(3,2)finite_sum->real^2`; `GS:real^(3,2)finite_sum->real^2`; `n:num`; `l1:num`;
                  `p:real^(3,2)finite_sum`] NS_PF_S2CE_VIEW) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\v:real^2. v$k`) THEN REWRITE_TAC[VECTOR_MUL_COMPONENT] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  (* 5: the squared cutoffs sum to one on the open shell; off it Sg n p = 0 *)
  REWRITE_TAC[SUM_LMUL] THEN
  ASM_CASES_TAC `ns69_Xa c < ns_Xc (ns69_h c) x /\ ns_Xc (ns69_h c) x < ns69_Xb c` THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `x:real^3`] NS_PF_BST_PART_ONE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Sg:num->real^(3,2)finite_sum->real^2) n p = vec 0` SUBST1_TAC THENL
   [UNDISCH_TAC `ns_mcls c (ns69g_n0 g) alpha (Sg:num->real^(3,2)finite_sum->real^2)` THEN
    REWRITE_TAC[ns_mcls] THEN DISCH_THEN(MP_TAC o SPEC `n:num` o CONJUNCT1) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
    ASM_REWRITE_TAC[ns_cshell; ns_shell; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[VEC_COMPONENT; REAL_MUL_LZERO]);;

print_string "NS_PF_S2CE_G5_LOADED\n";;

