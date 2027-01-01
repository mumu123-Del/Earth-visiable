(* ========================================================================= *)
(* File ns_pf_s1_resupd.ml: the residual of a state after an                 *)
(* arbitrary wave update (new harmonics Hs' containing Hs, added wave        *)
(* potentials NP and pressures NPR in some cut class, any new mean pressure  *)
(* smooth on the chart region), off the axis:                                *)
(*   res' = res + glin(new wave velocity; new wave pressure)                  *)
(*          + grad(pm' - pm) + X(old waves, new waves) + X(new waves, means)  *)
(*          + 1/2 X(new waves, new waves)    (NS_PF_S1_RES_UPDATE),          *)
(* with X(A, B) = (A.grad)B + (B.grad)A and glin the linearized residual    *)
(* about the base flow.  Fragment f0: wave fields                           *)
(* and wave pressures are linear in the amplitudes, see only supported      *)
(* harmonics and split into conjugate pairs.                                 *)
(* ========================================================================= *)

needs "src/ns_pf_cycle_core.ml";;
needs "src/ns_pf_state_p81.ml";;
needs "src/ns_pf_rankupd_views.ml";;
needs "src/ns_pf_wavecurl_f0.ml";;
needs "src/ns_pf_meanc_rows.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Finite sums over a symmetric harmonic set, by positive representatives.  *)
(* ------------------------------------------------------------------------- *)

let NS_PF_S1_HS_SPLIT = prove
 (`!Hs:int->bool.
     ~(&0 IN Hs) /\ (!m. m IN Hs ==> --m IN Hs)
     ==> Hs = {m | m IN Hs /\ &0 < m} UNION IMAGE (--) {m | m IN Hs /\ &0 < m} /\
         DISJOINT {m | m IN Hs /\ &0 < m} (IMAGE (--) {m | m IN Hs /\ &0 < m}) /\
         (!x y. x IN {m | m IN Hs /\ &0 < m} /\ y IN {m | m IN Hs /\ &0 < m} /\ --x = --y ==> x = y)`,
  GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_IMAGE; IN_ELIM_THM] THEN X_GEN_TAC `k:int` THEN
    EQ_TAC THENL
     [DISCH_TAC THEN ASM_CASES_TAC `&0 < (k:int)` THEN ASM_REWRITE_TAC[] THEN
      EXISTS_TAC `--k:int` THEN ASM_SIMP_TAC[INT_NEG_NEG] THEN
      SUBGOAL_THEN `~(k = &0:int)` MP_TAC THENL [ASM_MESON_TAC[]; ASM_INT_ARITH_TAC];
      STRIP_TAC THEN ASM_SIMP_TAC[]];
    REWRITE_TAC[DISJOINT; EXTENSION; IN_INTER; IN_IMAGE; IN_ELIM_THM; NOT_IN_EMPTY] THEN
    INT_ARITH_TAC;
    INT_ARITH_TAC]);;

let NS_PF_S1_VSUM_PAIRS = prove
 (`!(Hs:int->bool) (G:int->real^N).
     FINITE Hs /\ ~(&0 IN Hs) /\ (!m. m IN Hs ==> --m IN Hs)
     ==> vsum Hs G = vsum {m | m IN Hs /\ &0 < m} (\m. G m + G (--m))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `Hs:int->bool` NS_PF_S1_HS_SPLIT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `FINITE {m:int | m IN Hs /\ &0 < m}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `Hs:int->bool` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_UNION; FINITE_IMAGE; VSUM_ADD] THEN
  MP_TAC(ISPECL [`(--):int->int`; `G:int->real^N`; `{m:int | m IN Hs /\ &0 < m}`] VSUM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]);;

let NS_PF_S1_SUM_PAIRS = prove
 (`!(Hs:int->bool) (G:int->real).
     FINITE Hs /\ ~(&0 IN Hs) /\ (!m. m IN Hs ==> --m IN Hs)
     ==> sum Hs G = sum {m | m IN Hs /\ &0 < m} (\m. G m + G (--m))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `Hs:int->bool` NS_PF_S1_HS_SPLIT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [th]) STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `FINITE {m:int | m IN Hs /\ &0 < m}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `Hs:int->bool` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_UNION; FINITE_IMAGE; SUM_ADD] THEN
  MP_TAC(ISPECL [`(--):int->int`; `G:int->real`; `{m:int | m IN Hs /\ &0 < m}`] SUM_IMAGE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF]);;

(* ------------------------------------------------------------------------- *)
(* Wave fields and wave pressures are linear in the amplitudes and do not    *)
(* see harmonics with zero amplitude.                                        *)
(* ------------------------------------------------------------------------- *)

let NS_PF_S1_WAVE_TERM_ADD = prove
 (`!Phi (a:num->complex) b (x:real^3).
     ns_wave_term Phi (\i. a i + b i) x = ns_wave_term Phi a x + ns_wave_term Phi b x`,
  REWRITE_TAC[ns_wave_term; ns_cyl2cart; VECTOR_3; COMPLEX_ADD_RDISTRIB; RE_ADD] THEN
  VECTOR_ARITH_TAC);;

let NS_PF_S1_WAVE_TERM_CMUL = prove
 (`!Phi k (a:num->complex) (x:real^3).
     ns_wave_term Phi (\i. Cx k * a i) x = k % ns_wave_term Phi a x`,
  REWRITE_TAC[ns_wave_term; ns_cyl2cart; VECTOR_3; GSYM COMPLEX_MUL_ASSOC; RE_MUL_CX] THEN
  VECTOR_ARITH_TAC);;

let NS_PF_S1_WAVE_FIELD_ADD = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) a
    (f1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) f2 z y.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ FINITE Hs
     ==> ns_wave_field c g us Hs a (\lab m i p. f1 lab m i p + f2 lab m i p) z y =
         ns_wave_field c g us Hs a f1 z y + ns_wave_field c g us Hs a f2 z y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_wave_field; NS_PF_S1_WAVE_TERM_ADD] THEN
  ASM_SIMP_TAC[NS_PF_CORE_LABS_AT_FINITE; VSUM_ADD; VECTOR_ADD_LDISTRIB]);;

let NS_PF_S1_WAVE_FIELD_CMUL = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) a k
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) z y.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ FINITE Hs
     ==> ns_wave_field c g us Hs a (\lab m i p. Cx k * f lab m i p) z y =
         k % ns_wave_field c g us Hs a f z y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_wave_field; NS_PF_S1_WAVE_TERM_CMUL] THEN
  ASM_SIMP_TAC[VSUM_LMUL; NS_PF_CORE_LABS_AT_FINITE] THEN
  REWRITE_TAC[VECTOR_ARITH `(a:real) % (b % (x:real^3)) = b % (a % x)`] THEN
  ASM_SIMP_TAC[VSUM_LMUL; NS_PF_CORE_LABS_AT_FINITE]);;

let NS_PF_S1_WAVE_FIELD_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) a
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) f' z y.
     (!lab m i p. m IN Hs ==> f' lab m i p = f lab m i p)
     ==> ns_wave_field c g us Hs a f' z y = ns_wave_field c g us Hs a f z y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_wave_field] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `m:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[ETA_AX]);;

let NS_PF_S1_WAVE_FIELD_SUPERSET = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) Hs' a
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) z y.
     Hs SUBSET Hs' /\ (!lab m i p. ~(m IN Hs) ==> f lab m i p = Cx(&0))
     ==> ns_wave_field c g us Hs' a f z y = ns_wave_field c g us Hs a f z y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_wave_field] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN MATCH_MP_TAC VSUM_SUPERSET THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `m:int` THEN STRIP_TAC THEN MATCH_MP_TAC NS_PF_SB_WAVE_TERM_ZERO THEN
  ASM_SIMP_TAC[COMPLEX_VEC_0]);;

let NS_PF_S1_WAVE_FIELD_PAIRS = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) a
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) z y.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ FINITE Hs /\ ~(&0 IN Hs) /\ (!m. m IN Hs ==> --m IN Hs)
     ==> ns_wave_field c g us Hs a f z y =
         vsum {m | m IN Hs /\ &0 < m} (\m. ns_wave_field c g us {m, --m} a f z y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {m:int | m IN Hs /\ &0 < m}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `Hs:int->bool` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_wave_field] THEN
  SUBGOAL_THEN
   `!lab. vsum Hs (\m. ns_wave_term (ns_kmphase c g us lab m z y)
                         (\i. (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
                                lab m i (ns_lpt2 (ns69_h c) (ns_lband lab) z y)) (fstcart z)) =
          vsum {m | m IN Hs /\ &0 < m}
               (\m. vsum {m, --m} (\k. ns_wave_term (ns_kmphase c g us lab k z y)
                         (\i. f lab k i (ns_lpt2 (ns69_h c) (ns_lband lab) z y)) (fstcart z)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN ASM_SIMP_TAC[NS_PF_S1_VSUM_PAIRS] THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `m:int` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(m = --m:int)` ASSUME_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[VSUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY; VECTOR_ADD_RID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM VSUM_LMUL] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) VSUM_SWAP o lhs o snd) THEN
  ASM_SIMP_TAC[NS_PF_CORE_LABS_AT_FINITE]);;

let NS_PF_S1_WAVE_PR_ADD = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
    (w1:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) w2 z y.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ FINITE Hs
     ==> ns_wave_pr c g us Hs (\lab m p. w1 lab m p + w2 lab m p) z y =
         ns_wave_pr c g us Hs w1 z y + ns_wave_pr c g us Hs w2 z y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_wave_pr; GSYM LIFT_ADD] THEN AP_TERM_TAC THEN
  REWRITE_TAC[COMPLEX_ADD_RDISTRIB; RE_ADD] THEN
  ASM_SIMP_TAC[SUM_ADD; NS_PF_CORE_LABS_AT_FINITE; REAL_ADD_LDISTRIB]);;

let NS_PF_S1_WAVE_PR_SUPERSET = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) Hs'
    (w:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) z y.
     Hs SUBSET Hs' /\ (!lab m p. ~(m IN Hs) ==> w lab m p = Cx(&0))
     ==> ns_wave_pr c g us Hs' w z y = ns_wave_pr c g us Hs w z y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_wave_pr] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN AP_TERM_TAC THEN MATCH_MP_TAC SUM_SUPERSET THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `m:int` THEN STRIP_TAC THEN ASM_SIMP_TAC[COMPLEX_MUL_LZERO; RE_CX]);;

let NS_PF_S1_WAVE_PR_PAIRS = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
    (w:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) z y.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ FINITE Hs /\ ~(&0 IN Hs) /\ (!m. m IN Hs ==> --m IN Hs)
     ==> ns_wave_pr c g us Hs w z y =
         vsum {m | m IN Hs /\ &0 < m} (\m. ns_wave_pr c g us {m, --m} w z y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE {m:int | m IN Hs /\ &0 < m}` ASSUME_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `Hs:int->bool` THEN ASM_REWRITE_TAC[] THEN SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_wave_pr; GSYM(REWRITE_RULE[o_DEF] LIFT_SUM)] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `!lab. sum Hs (\m. Re((w:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
                           lab m (ns_lpt2 (ns69_h c) (ns_lband lab) z y) *
                         cexp(ii * Cx(ns_kmphase c g us lab m z y)))) =
          sum {m | m IN Hs /\ &0 < m}
              (\m. sum {m, --m} (\k. Re(w lab k (ns_lpt2 (ns69_h c) (ns_lband lab) z y) *
                                        cexp(ii * Cx(ns_kmphase c g us lab k z y)))))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN ASM_SIMP_TAC[NS_PF_S1_SUM_PAIRS] THEN MATCH_MP_TAC SUM_EQ THEN
    X_GEN_TAC `m:int` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(m = --m:int)` ASSUME_TAC THENL [ASM_INT_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[SUM_CLAUSES; FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY; REAL_ADD_RID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM SUM_LMUL] THEN
  W(MP_TAC o PART_MATCH (lhs o rand) SUM_SWAP o lhs o snd) THEN
  ASM_SIMP_TAC[NS_PF_CORE_LABS_AT_FINITE]);;

(* The lifted potential and pressure of the new state (wave update).        *)
let NS_PF_S1_POT_NEW = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) Hs'
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) NP
    (Psi:real^(3,2)finite_sum->real^1) z y.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ FINITE Hs' /\ Hs SUBSET Hs' /\
     (!lab m i p. ~(m IN Hs) ==> wpot lab m i p = Cx(&0) /\ NP lab m i p = Cx(&0))
     ==> ns_st_pot c g us Hs' (\lab m i p. wpot lab m i p + NP lab m i p) Psi z y =
         ns_st_pot c g us Hs wpot Psi z y + ns_wave_pot c g us Hs NP z y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_st_pot; ns_wave_pot] THEN
  ASM_SIMP_TAC[NS_PF_S1_WAVE_FIELD_ADD] THEN
  SUBGOAL_THEN
   `ns_wave_field c g us Hs' (ns_aexp (ns69_h c) - &1 / &2) wpot z y =
    ns_wave_field c g us Hs (ns_aexp (ns69_h c) - &1 / &2) wpot z y /\
    ns_wave_field c g us Hs' (ns_aexp (ns69_h c) - &1 / &2) NP z y =
    ns_wave_field c g us Hs (ns_aexp (ns69_h c) - &1 / &2) NP z y`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_PF_S1_WAVE_FIELD_SUPERSET THEN ASM_SIMP_TAC[];
    VECTOR_ARITH_TAC]);;

let NS_PF_S1_PR_NEW = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) Hs'
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) NPR
    (pm:real^(3,2)finite_sum->real^1) pm' z y.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ FINITE Hs' /\ Hs SUBSET Hs' /\
     (!lab m p. ~(m IN Hs) ==> wpr lab m p = Cx(&0) /\ NPR lab m p = Cx(&0))
     ==> ns_st_pr c g us Hs' (\lab m p. wpr lab m p + NPR lab m p) pm' z y =
         ns_st_pr c g us Hs wpr pm z y + ns_wave_pr c g us Hs NPR z y +
         (pm' (pastecart (ns_mer z) y) - pm (pastecart (ns_mer z) y))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_st_pr] THEN
  ASM_SIMP_TAC[NS_PF_S1_WAVE_PR_ADD] THEN
  SUBGOAL_THEN
   `ns_wave_pr c g us Hs' wpr z y = ns_wave_pr c g us Hs wpr z y /\
    ns_wave_pr c g us Hs' NPR z y = ns_wave_pr c g us Hs NPR z y`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_PF_S1_WAVE_PR_SUPERSET THEN ASM_SIMP_TAC[];
    VECTOR_ARITH_TAC]);;

print_string "NS_PF_S1_RESUPD_F0_LOADED\n";;

(* ========================================================================= *)
(* Fragment f1: lifted-field calculus off the axis (the linearized graph     *)
(* residual as an explicit linear operator, its additivity and pressure      *)
(* independence, locality of the residual, the velocity split base + old     *)
(* waves + means) and the residual of the state after the wave update.       *)
(* ========================================================================= *)

(* The linearized graph residual as an explicit linear operator in (W, Q). *)
let NS_PF_S1_GLIN_FORMULA = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^3) (P:real^(3,1)finite_sum->real^2->real^1) W Q
    (S:real^((3,1)finite_sum,2)finite_sum->bool) z y.
     open S /\ pastecart z y IN S /\ (!w. w IN S ==> &0 < ns_rr2 (fstcart w)) /\
     smooth_map_on S (\w. U (fstcart w) (sndcart w)) /\ smooth_map_on S (\w. W (fstcart w) (sndcart w)) /\
     smooth_map_on S (\w. P (fstcart w) (sndcart w)) /\ smooth_map_on S (\w. Q (fstcart w) (sndcart w))
     ==> ns_glin h U P W Q z y =
         ns_gpartial h 4 W z y +
         vsum(1..3) (\j. U z y$j % ns_gpartial h j W z y) +
         vsum(1..3) (\j. W z y$j % ns_gpartial h j U z y) -
         vsum(1..3) (\j. ns_gpartial h j (ns_gpartial h j W) z y) +
         (lambda i. drop(ns_gpartial h i Q z y)):real^3`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\w. (U:real^(3,1)finite_sum->real^2->real^3) (fstcart w) (sndcart w))
      differentiable (at (pastecart (z:real^(3,1)finite_sum) (y:real^2))) /\
    (\w. (W:real^(3,1)finite_sum->real^2->real^3) (fstcart w) (sndcart w)) differentiable (at (pastecart z y)) /\
    (\w. (P:real^(3,1)finite_sum->real^2->real^1) (fstcart w) (sndcart w)) differentiable (at (pastecart z y)) /\
    (\w. (Q:real^(3,1)finite_sum->real^2->real^1) (fstcart w) (sndcart w)) differentiable (at (pastecart z y))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. ns_gpartial h k (ns_gpartial h k (\z y. (U:real^(3,1)finite_sum->real^2->real^3) z y +
                                                 (W:real^(3,1)finite_sum->real^2->real^3) z y)) z y =
        ns_gpartial h k (ns_gpartial h k U) z y + ns_gpartial h k (ns_gpartial h k W) z y`
  (fun th -> REWRITE_TAC[ns_glin; ns_gresidual; th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_CORE_GP2_ADD THEN
    EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_CORE_GP_ADD; ETA_AX] THEN
  REWRITE_TAC[VSUM_3; VECTOR_ADD_COMPONENT] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_3; FORALL_3; VECTOR_ADD_COMPONENT; VECTOR_SUB_COMPONENT;
           VECTOR_MUL_COMPONENT; DROP_ADD] THEN
  CONV_TAC REAL_RING);;

(* Consequences: no dependence on the background pressure, additivity in    *)
(* the perturbation, the pressure part.                                      *)
let NS_PF_S1_GLIN_PINDEP = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^3) (P:real^(3,1)finite_sum->real^2->real^1) P' W Q
    (S:real^((3,1)finite_sum,2)finite_sum->bool) z y.
     open S /\ pastecart z y IN S /\ (!w. w IN S ==> &0 < ns_rr2 (fstcart w)) /\
     smooth_map_on S (\w. U (fstcart w) (sndcart w)) /\ smooth_map_on S (\w. W (fstcart w) (sndcart w)) /\
     smooth_map_on S (\w. P (fstcart w) (sndcart w)) /\ smooth_map_on S (\w. P' (fstcart w) (sndcart w)) /\
     smooth_map_on S (\w. Q (fstcart w) (sndcart w))
     ==> ns_glin h U P W Q z y = ns_glin h U P' W Q z y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `U:real^(3,1)finite_sum->real^2->real^3`; `P:real^(3,1)finite_sum->real^2->real^1`;
                 `W:real^(3,1)finite_sum->real^2->real^3`; `Q:real^(3,1)finite_sum->real^2->real^1`;
                 `S:real^((3,1)finite_sum,2)finite_sum->bool`; `z:real^(3,1)finite_sum`; `y:real^2`]
         NS_PF_S1_GLIN_FORMULA) THEN
  MP_TAC(ISPECL [`h:real`; `U:real^(3,1)finite_sum->real^2->real^3`; `P':real^(3,1)finite_sum->real^2->real^1`;
                 `W:real^(3,1)finite_sum->real^2->real^3`; `Q:real^(3,1)finite_sum->real^2->real^1`;
                 `S:real^((3,1)finite_sum,2)finite_sum->bool`; `z:real^(3,1)finite_sum`; `y:real^2`]
         NS_PF_S1_GLIN_FORMULA) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN REFL_TAC);;

let NS_PF_S1_GLIN_WADD = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^3) (P:real^(3,1)finite_sum->real^2->real^1) W1 W2 Q1 Q2
    (S:real^((3,1)finite_sum,2)finite_sum->bool) z y.
     open S /\ pastecart z y IN S /\ (!w. w IN S ==> &0 < ns_rr2 (fstcart w)) /\
     smooth_map_on S (\w. U (fstcart w) (sndcart w)) /\ smooth_map_on S (\w. P (fstcart w) (sndcart w)) /\
     smooth_map_on S (\w. W1 (fstcart w) (sndcart w)) /\ smooth_map_on S (\w. W2 (fstcart w) (sndcart w)) /\
     smooth_map_on S (\w. Q1 (fstcart w) (sndcart w)) /\ smooth_map_on S (\w. Q2 (fstcart w) (sndcart w))
     ==> ns_glin h U P (\z y. W1 z y + W2 z y) (\z y. Q1 z y + Q2 z y) z y =
         ns_glin h U P W1 Q1 z y + ns_glin h U P W2 Q2 z y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `smooth_map_on S (\w. (\z y. (W1:real^(3,1)finite_sum->real^2->real^3) z y + W2 z y) (fstcart w) (sndcart w)) /\
    smooth_map_on S (\w. (\z y. (Q1:real^(3,1)finite_sum->real^2->real^1) z y + Q2 z y) (fstcart w) (sndcart w))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `U:real^(3,1)finite_sum->real^2->real^3`; `P:real^(3,1)finite_sum->real^2->real^1`;
                 `\z y. (W1:real^(3,1)finite_sum->real^2->real^3) z y + W2 z y`;
                 `\z y. (Q1:real^(3,1)finite_sum->real^2->real^1) z y + Q2 z y`;
                 `S:real^((3,1)finite_sum,2)finite_sum->bool`; `z:real^(3,1)finite_sum`; `y:real^2`]
         NS_PF_S1_GLIN_FORMULA) THEN
  MP_TAC(ISPECL [`h:real`; `U:real^(3,1)finite_sum->real^2->real^3`; `P:real^(3,1)finite_sum->real^2->real^1`;
                 `W1:real^(3,1)finite_sum->real^2->real^3`; `Q1:real^(3,1)finite_sum->real^2->real^1`;
                 `S:real^((3,1)finite_sum,2)finite_sum->bool`; `z:real^(3,1)finite_sum`; `y:real^2`]
         NS_PF_S1_GLIN_FORMULA) THEN
  MP_TAC(ISPECL [`h:real`; `U:real^(3,1)finite_sum->real^2->real^3`; `P:real^(3,1)finite_sum->real^2->real^1`;
                 `W2:real^(3,1)finite_sum->real^2->real^3`; `Q2:real^(3,1)finite_sum->real^2->real^1`;
                 `S:real^((3,1)finite_sum,2)finite_sum->bool`; `z:real^(3,1)finite_sum`; `y:real^2`]
         NS_PF_S1_GLIN_FORMULA) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  SUBGOAL_THEN
   `(\w. (W1:real^(3,1)finite_sum->real^2->real^3) (fstcart w) (sndcart w))
      differentiable (at (pastecart (z:real^(3,1)finite_sum) (y:real^2))) /\
    (\w. (W2:real^(3,1)finite_sum->real^2->real^3) (fstcart w) (sndcart w)) differentiable (at (pastecart z y)) /\
    (\w. (Q1:real^(3,1)finite_sum->real^2->real^1) (fstcart w) (sndcart w)) differentiable (at (pastecart z y)) /\
    (\w. (Q2:real^(3,1)finite_sum->real^2->real^1) (fstcart w) (sndcart w)) differentiable (at (pastecart z y))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. ns_gpartial h k (ns_gpartial h k (\z y. (W1:real^(3,1)finite_sum->real^2->real^3) z y +
                                                 (W2:real^(3,1)finite_sum->real^2->real^3) z y)) z y =
        ns_gpartial h k (ns_gpartial h k W1) z y + ns_gpartial h k (ns_gpartial h k W2) z y`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_CORE_GP2_ADD THEN
    EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_CORE_GP_ADD; ETA_AX] THEN
  REWRITE_TAC[VSUM_3; VECTOR_ADD_COMPONENT] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_3; FORALL_3; VECTOR_ADD_COMPONENT; VECTOR_SUB_COMPONENT;
           VECTOR_MUL_COMPONENT; DROP_ADD] THEN
  CONV_TAC REAL_RING);;

let NS_PF_S1_GLIN_QADD = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^3) (P:real^(3,1)finite_sum->real^2->real^1) W Q1 Q2
    (S:real^((3,1)finite_sum,2)finite_sum->bool) z y.
     open S /\ pastecart z y IN S /\ (!w. w IN S ==> &0 < ns_rr2 (fstcart w)) /\
     smooth_map_on S (\w. U (fstcart w) (sndcart w)) /\ smooth_map_on S (\w. P (fstcart w) (sndcart w)) /\
     smooth_map_on S (\w. W (fstcart w) (sndcart w)) /\
     smooth_map_on S (\w. Q1 (fstcart w) (sndcart w)) /\ smooth_map_on S (\w. Q2 (fstcart w) (sndcart w))
     ==> ns_glin h U P W (\z y. Q1 z y + Q2 z y) z y =
         ns_glin h U P W Q1 z y + (lambda i. drop(ns_gpartial h i Q2 z y)):real^3`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `smooth_map_on S (\w. (\z y. (Q1:real^(3,1)finite_sum->real^2->real^1) z y + Q2 z y) (fstcart w) (sndcart w))`
  ASSUME_TAC THENL
   [REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `U:real^(3,1)finite_sum->real^2->real^3`; `P:real^(3,1)finite_sum->real^2->real^1`;
                 `W:real^(3,1)finite_sum->real^2->real^3`;
                 `\z y. (Q1:real^(3,1)finite_sum->real^2->real^1) z y + Q2 z y`;
                 `S:real^((3,1)finite_sum,2)finite_sum->bool`; `z:real^(3,1)finite_sum`; `y:real^2`]
         NS_PF_S1_GLIN_FORMULA) THEN
  MP_TAC(ISPECL [`h:real`; `U:real^(3,1)finite_sum->real^2->real^3`; `P:real^(3,1)finite_sum->real^2->real^1`;
                 `W:real^(3,1)finite_sum->real^2->real^3`; `Q1:real^(3,1)finite_sum->real^2->real^1`;
                 `S:real^((3,1)finite_sum,2)finite_sum->bool`; `z:real^(3,1)finite_sum`; `y:real^2`]
         NS_PF_S1_GLIN_FORMULA) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  SUBGOAL_THEN
   `(\w. (Q1:real^(3,1)finite_sum->real^2->real^1) (fstcart w) (sndcart w))
      differentiable (at (pastecart (z:real^(3,1)finite_sum) (y:real^2))) /\
    (\w. (Q2:real^(3,1)finite_sum->real^2->real^1) (fstcart w) (sndcart w)) differentiable (at (pastecart z y))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_CORE_GP_ADD; ETA_AX] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_3; FORALL_3; VECTOR_ADD_COMPONENT; VECTOR_SUB_COMPONENT;
           DROP_ADD] THEN
  REAL_ARITH_TAC);;

let NS_PF_S1_GLIN_ZERO = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^3) (P:real^(3,1)finite_sum->real^2->real^1) z y.
     ns_glin h U P (\z y. vec 0) (\z y. vec 0) z y = vec 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_glin; VECTOR_ADD_RID; ETA_AX] THEN
  REWRITE_TAC[VEC_COMPONENT; VECTOR_MUL_LZERO; VSUM_0; VECTOR_SUB_REFL; VECTOR_SUB_RZERO]);;

let NS_PF_S1_GLIN_VSUM = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^3) (P:real^(3,1)finite_sum->real^2->real^1)
    (W:A->real^(3,1)finite_sum->real^2->real^3) (Q:A->real^(3,1)finite_sum->real^2->real^1)
    (S:real^((3,1)finite_sum,2)finite_sum->bool) z y s.
     FINITE s /\ open S /\ pastecart z y IN S /\ (!w. w IN S ==> &0 < ns_rr2 (fstcart w)) /\
     smooth_map_on S (\w. U (fstcart w) (sndcart w)) /\ smooth_map_on S (\w. P (fstcart w) (sndcart w)) /\
     (!k. k IN s ==> smooth_map_on S (\w. W k (fstcart w) (sndcart w)) /\
                     smooth_map_on S (\w. Q k (fstcart w) (sndcart w)))
     ==> ns_glin h U P (\z y. vsum s (\k. W k z y)) (\z y. vsum s (\k. Q k z y)) z y =
         vsum s (\k. ns_glin h U P (W k) (Q k) z y)`,
  REPLICATE_TAC 8 GEN_TAC THEN
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [REWRITE_TAC[VSUM_CLAUSES; NS_PF_S1_GLIN_ZERO]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `s:A->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  REPEAT DISCH_TAC THEN ASM_SIMP_TAC[VSUM_CLAUSES] THEN
  SUBGOAL_THEN
   `smooth_map_on S (\w. vsum s (\k. (W:A->real^(3,1)finite_sum->real^2->real^3) k (fstcart w) (sndcart w))) /\
    smooth_map_on S (\w. vsum s (\k. (Q:A->real^(3,1)finite_sum->real^2->real^1) k (fstcart w) (sndcart w)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_SIMP_TAC[IN_INSERT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `U:real^(3,1)finite_sum->real^2->real^3`; `P:real^(3,1)finite_sum->real^2->real^1`;
                 `(W:A->real^(3,1)finite_sum->real^2->real^3) x`;
                 `\z y. vsum s (\k. (W:A->real^(3,1)finite_sum->real^2->real^3) k z y)`;
                 `(Q:A->real^(3,1)finite_sum->real^2->real^1) x`;
                 `\z y. vsum s (\k. (Q:A->real^(3,1)finite_sum->real^2->real^1) k z y)`;
                 `S:real^((3,1)finite_sum,2)finite_sum->bool`; `z:real^(3,1)finite_sum`; `y:real^2`]
         NS_PF_S1_GLIN_WADD) THEN
  ASM_SIMP_TAC[IN_INSERT; ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  USE_THEN "ih" (MP_TAC o SPECL [`z:real^(3,1)finite_sum`; `y:real^2`]) THEN
  ASM_SIMP_TAC[IN_INSERT]);;

(* The graph residual only depends on the fields near the point.            *)
let NS_PF_S1_GRES_LOCAL = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^3) U' (P:real^(3,1)finite_sum->real^2->real^1) P'
    (S:real^((3,1)finite_sum,2)finite_sum->bool) z y.
     open S /\ pastecart z y IN S /\
     (!w. w IN S ==> U (fstcart w) (sndcart w) = U' (fstcart w) (sndcart w)) /\
     (!w. w IN S ==> P (fstcart w) (sndcart w) = P' (fstcart w) (sndcart w))
     ==> ns_gresidual h U P z y = ns_gresidual h U' P' z y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i w. w IN S ==> ns_gpartial h i (U:real^(3,1)finite_sum->real^2->real^3) (fstcart w) (sndcart w) =
                                 ns_gpartial h i U' (fstcart w) (sndcart w)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_WC_GPARTIAL_LOCAL THEN
    EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_REWRITE_TAC[PASTECART_FST_SND];
    ALL_TAC] THEN
  REWRITE_TAC[ns_gresidual] THEN
  SUBGOAL_THEN `(U:real^(3,1)finite_sum->real^2->real^3) z y = U' z y` SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `pastecart (z:real^(3,1)finite_sum) (y:real^2)` o
      check (fun th -> can (find_term (fun t -> t = `U':real^(3,1)finite_sum->real^2->real^3`)) (concl th) &&
                       not (can (find_term (fun t -> t = `ns_gpartial`)) (concl th)))) THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. ns_gpartial h i (U:real^(3,1)finite_sum->real^2->real^3) z y = ns_gpartial h i U' z y /\
                    ns_gpartial h i (ns_gpartial h i U) z y = ns_gpartial h i (ns_gpartial h i U') z y /\
                    ns_gpartial h i (P:real^(3,1)finite_sum->real^2->real^1) z y = ns_gpartial h i P' z y`
  (fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_PF_WC_GPARTIAL_LOCAL THEN
  EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_SIMP_TAC[]);;

(* The open off-axis domain ns_pfru_om of the rank update                    *)
(* (ns_pf_rankupd_views.ml) is invariant under rotations and contains the    *)
(* off-axis local domain.                                                    *)
let NS_PF_S1_OM_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo).
     ns69_fixed c
     ==> open (ns_pfru_om c g) /\
         (!w. w IN ns_pfru_om c g ==> &0 < ns_rr2 (fstcart w)) /\
         (!z y. &0 < ns_rr2 z /\ z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)
                ==> pastecart z y IN ns_pfru_om c g)`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC NS_PF_RANKUPD_OM_OPEN THEN ASM_REWRITE_TAC[];
    POP_ASSUM MP_TAC THEN SIMP_TAC[ns_pfru_om; IN_ELIM_THM];
    REWRITE_TAC[ns_pfru_om; IN_ELIM_THM; FSTCART_PASTECART] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)` THEN
    REWRITE_TAC[ns_local_domain; IN_ELIM_THM] THEN
    SUBGOAL_THEN `&0 < ns_bQ (ns69g_n0 g)` MP_TAC THENL
     [REWRITE_TAC[ns_bQ; REAL_LT_INV_EQ] THEN MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC]]);;

(* The mean velocity correction field of the (Psi, vth) of a state.         *)
let ns_pf_s1_V = new_definition
 `ns_pf_s1_V (c:ns69ctx) (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1) =
    \z y. ns_gcurl (ns69_h c) (\z y. drop(Psi(pastecart (ns_mer z) y)) % ns_eth (fstcart z)) z y +
          drop(vth(pastecart (ns_mer z) y)) % ns_eth (fstcart z)`;;

(* Lifted wave fields of cut amplitudes are smooth on the rank-update domain. *)
let NS_PF_S1_WAVE_OM = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) a P alpha
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex).
     ns69_setup c g us /\ FINITE Hs /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g P alpha (\lab. f lab m i))
     ==> smooth_map_on (ns_pfru_om c g) (\w. ns_wave_field c g us Hs a f (fstcart w) (sndcart w))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns69_setup; ns_pfru_om] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_SB_WAVE_FIELD_LIFT_SMOOTH THEN
  MAP_EVERY EXISTS_TAC [`P:num#(int#int#int)#bool->real->real`; `alpha:real`] THEN ASM_REWRITE_TAC[]);;

let NS_PF_S1_WAVE_PR_OM = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) P alpha
    (w:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex).
     ns69_setup c g us /\ FINITE Hs /\
     (!m. m IN Hs ==> ns_wcls_cut c g P alpha (\lab. w lab m))
     ==> smooth_map_on (ns_pfru_om c g) (\v. ns_wave_pr c g us Hs w (fstcart v) (sndcart v))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns69_setup; ns_pfru_om] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_SB_WAVE_PR_LIFT_SMOOTH THEN
  MAP_EVERY EXISTS_TAC [`P:num#(int#int#int)#bool->real->real`; `alpha:real`] THEN ASM_REWRITE_TAC[]);;

(* Regular-state facts used on the rank-update domain.                       *)
let NS_PF_S1_REG_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm
     ==> ns69_fixed c /\ 1 <= ns69g_n0 g /\ FINITE Hs /\ ~(&0 IN Hs) /\
         (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) (&0) (\lab. wpot lab m i)) /\
         (!m. m IN Hs ==> ns_wcls_cut c g (ns_lenv c g us) (&0) (\lab. wpr lab m)) /\
         smooth_map_on (ns_creg c g) Psi /\ smooth_map_on (ns_creg c g) vth /\ smooth_map_on (ns_creg c g) pm /\
         smooth_map_on (ns_pfru_om c g) (\w. ns_wave_pot c g us Hs wpot (fstcart w) (sndcart w)) /\
         smooth_map_on (ns_pfru_om c g) (\w. ns_st_pot c g us Hs wpot Psi (fstcart w) (sndcart w)) /\
         smooth_map_on (ns_pfru_om c g) (\w. ns_st_vel c g us Hs wpot Psi vth (fstcart w) (sndcart w)) /\
         smooth_map_on (ns_pfru_om c g) (\w. ns_st_pr c g us Hs wpr pm (fstcart w) (sndcart w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ 1 <= ns69g_n0 g` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_setup c g us` THEN SIMP_TAC[ns69_setup; ns_geo_base] THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(REWRITE_RULE[ns_st_regular; IN_INSERT; NOT_IN_EMPTY]
           (ASSUME `ns_st_regular c g us Hs wpot wpr Psi vth pm`)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "G"))))) THEN
  USE_THEN "G" (MP_TAC o SPEC `Psi:real^(3,2)finite_sum->real^1`) THEN
  USE_THEN "G" (MP_TAC o SPEC `vth:real^(3,2)finite_sum->real^1`) THEN
  USE_THEN "G" (MP_TAC o SPEC `pm:real^(3,2)finite_sum->real^1`) THEN
  REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ns_wave_pot] THEN MATCH_MP_TAC NS_PF_S1_WAVE_OM THEN
    MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `&0`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_RANKUPD_STPOT_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                          `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_RANKUPD_STVEL_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                          `pm:real^(3,2)finite_sum->real^1`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_RANKUPD_STPR_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                          `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                          `pm:real^(3,2)finite_sum->real^1`] THEN
    ASM_REWRITE_TAC[]]);;

(* The velocity of a regular state off the axis: base + old waves + means.  *)
let NS_PF_S1_VEL_SPLIT = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm z y.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     pastecart z y IN ns_pfru_om c g
     ==> ns_st_vel c g us Hs wpot Psi vth z y =
         ns69_uB c z + ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs wpot) z y + ns_pf_s1_V c Psi vth z y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_S1_REG_FACTS o CONJ (ASSUME `ns69_setup c g us`)) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_S1_OM_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_BASE_FACTS) THEN
  SUBGOAL_THEN
   `(\w. ns69_AB c (fstcart w)) differentiable (at (pastecart (z:real^(3,1)finite_sum) (y:real^2))) /\
    (\w. ns_wave_pot c g us Hs wpot (fstcart w) (sndcart w)) differentiable (at (pastecart z y)) /\
    (\w. drop((Psi:real^(3,2)finite_sum->real^1)(pastecart (ns_mer (fstcart w)) (sndcart w))) %
         ns_eth (fstcart (fstcart w))) differentiable (at (pastecart z y))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `(\w:real^((3,1)finite_sum,2)finite_sum. ns69_AB c (fstcart w)) = ns69_AB c o fstcart`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN
      SIMP_TAC[DIFFERENTIABLE_LINEAR; LINEAR_FSTCART; FSTCART_PASTECART] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
      ASM_REWRITE_TAC[NS_PF_SB_OPEN_T1; IN_ELIM_THM] THEN
      UNDISCH_TAC `pastecart (z:real^(3,1)finite_sum) (y:real^2) IN ns_pfru_om c g` THEN
      SIMP_TAC[ns_pfru_om; ns_local_domain; IN_ELIM_THM; FSTCART_PASTECART];
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `ns_pfru_om c g` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `ns_pfru_om c g` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_PF_RANKUPD_MEAN_ETH_LIFT THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_st_vel; ns_st_pot; ns_pf_s1_V] THEN
  MP_TAC(ISPECL [`ns69_h c`; `\z:real^(3,1)finite_sum. \y:real^2. ns69_AB c z`;
                 `\z y. ns_wave_pot c g us Hs wpot z y +
                        drop((Psi:real^(3,2)finite_sum->real^1)(pastecart (ns_mer z) y)) % ns_eth (fstcart z)`;
                 `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_MR_GCURL_ADD) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIFFERENTIABLE_ADD THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns_wave_pot c g us Hs wpot`;
                 `\z y. drop((Psi:real^(3,2)finite_sum->real^1)(pastecart (ns_mer z) y)) % ns_eth (fstcart z)`;
                 `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_MR_GCURL_ADD) THEN
  REWRITE_TAC[ETA_AX] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[NS_PF_MR_GCURL_ZFIELD; ETA_AX; ns69_uB] THEN VECTOR_ARITH_TAC);;

let NS_PF_S1_VEL_NEW = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs Hs' wpot wpr Psi vth pm
    (NP:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) P alpha z y.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     FINITE Hs' /\ Hs SUBSET Hs' /\
     (!lab m i p. ~(m IN Hs) ==> wpot lab m i p = Cx(&0) /\ NP lab m i p = Cx(&0)) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g P alpha (\lab. NP lab m i)) /\
     pastecart z y IN ns_pfru_om c g
     ==> ns_st_vel c g us Hs' (\lab m i p. wpot lab m i p + NP lab m i p) Psi vth z y =
         ns_st_vel c g us Hs wpot Psi vth z y + ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs NP) z y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_S1_REG_FACTS o CONJ (ASSUME `ns69_setup c g us`)) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ns_st_pot c g us Hs' (\lab m i p. wpot lab m i p + NP lab m i p) Psi =
                (\z y. ns_st_pot c g us Hs wpot Psi z y + ns_wave_pot c g us Hs NP z y)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN MATCH_MP_TAC NS_PF_S1_POT_NEW THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_st_vel] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns_st_pot c g us Hs wpot Psi`; `ns_wave_pot c g us Hs NP`;
                 `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_MR_GCURL_ADD) THEN
  REWRITE_TAC[ETA_AX] THEN ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `ns_pfru_om c g` THEN ASM_SIMP_TAC[NS_PF_RANKUPD_OM_OPEN] THEN
    REWRITE_TAC[ns_wave_pot] THEN MATCH_MP_TAC NS_PF_S1_WAVE_OM THEN
    MAP_EVERY EXISTS_TAC [`P:num#(int#int#int)#bool->real->real`; `alpha:real`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `Hs':int->bool` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC THEN VECTOR_ARITH_TAC]);;

(* The cross terms of a perturbation with a sum of two fields.             *)
let NS_PF_S1_CROSS_ADD = prove
 (`!h (W:real^(3,1)finite_sum->real^2->real^3) A B D (S:real^((3,1)finite_sum,2)finite_sum->bool) z y.
     open S /\ pastecart z y IN S /\
     (!w. w IN S ==> D (fstcart w) (sndcart w) = A (fstcart w) (sndcart w) + B (fstcart w) (sndcart w)) /\
     smooth_map_on S (\w. A (fstcart w) (sndcart w)) /\ smooth_map_on S (\w. B (fstcart w) (sndcart w))
     ==> vsum(1..3) (\j. W z y$j % ns_gpartial h j D z y) + vsum(1..3) (\j. D z y$j % ns_gpartial h j W z y) =
         (vsum(1..3) (\j. A z y$j % ns_gpartial h j W z y) + vsum(1..3) (\j. W z y$j % ns_gpartial h j A z y)) +
         (vsum(1..3) (\j. W z y$j % ns_gpartial h j B z y) + vsum(1..3) (\j. B z y$j % ns_gpartial h j W z y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!j. ns_gpartial h j (D:real^(3,1)finite_sum->real^2->real^3) z y =
                    ns_gpartial h j A z y + ns_gpartial h j B z y`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    TRANS_TAC EQ_TRANS `ns_gpartial h j (\z y. (A:real^(3,1)finite_sum->real^2->real^3) z y + B z y) z y` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_WC_GPARTIAL_LOCAL THEN
      EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_PF_CORE_GP_ADD THEN CONJ_TAC THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(D:real^(3,1)finite_sum->real^2->real^3) z y = A z y + B z y` SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `pastecart (z:real^(3,1)finite_sum) (y:real^2)` o
      check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART];
    ALL_TAC] THEN
  REWRITE_TAC[VSUM_3; VECTOR_ADD_COMPONENT] THEN VECTOR_ARITH_TAC);;

let NS_PF_S1_V_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) (Psi:real^(3,2)finite_sum->real^1) vth.
     ns69_fixed c /\ smooth_map_on (ns_creg c g) Psi /\ smooth_map_on (ns_creg c g) vth
     ==> smooth_map_on (ns_pfru_om c g) (\w. ns_pf_s1_V c Psi vth (fstcart w) (sndcart w))`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_S1_OM_FACTS) THEN
  REWRITE_TAC[ns_pf_s1_V] THEN MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_STATE_GCURL_SMOOTH THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_RANKUPD_MEAN_ETH_LIFT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_RANKUPD_MEAN_ETH_LIFT THEN ASM_REWRITE_TAC[]]);;

(* Lifted base fields are smooth on the rank-update domain.                 *)
let NS_PF_S1_FST_COMPOSE_OM = prove
 (`!(c:ns69ctx) (g:ns69geo) (F0:real^(3,1)finite_sum->real^N).
     ns69_fixed c /\ smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} F0
     ==> smooth_map_on (ns_pfru_om c g) (\w. F0 (fstcart w))`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_S1_OM_FACTS) THEN
  SUBGOAL_THEN `(\w:real^((3,1)finite_sum,2)finite_sum. (F0:real^(3,1)finite_sum->real^N) (fstcart w)) =
                F0 o fstcart` SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
  EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
  ASM_REWRITE_TAC[NS_PF_SB_OPEN_T1] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_IMAGE; ns_pfru_om; ns_local_domain; IN_ELIM_THM] THEN MESON_TAC[];
    SUBGOAL_THEN `(fstcart:real^((3,1)finite_sum,2)finite_sum->real^(3,1)finite_sum) = fstcart o (\x. x)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LINEAR_O THEN ASM_REWRITE_TAC[LINEAR_FSTCART; SMOOTH_MAP_ON_ID]]);;

let NS_PF_S1_BASE_OM = prove
 (`!(c:ns69ctx) (g:ns69geo).
     ns69_fixed c
     ==> smooth_map_on (ns_pfru_om c g) (\w. ns69_uB c (fstcart w)) /\
         smooth_map_on (ns_pfru_om c g) (\w. ns69_pB c (fstcart w))`,
  GEN_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_BASE_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_SB_UB_SMOOTH) THEN
  CONJ_TAC THEN MATCH_MP_TAC NS_PF_S1_FST_COMPOSE_OM THEN ASM_REWRITE_TAC[ETA_AX]);;

(* The symmetrized advection of two lifted fields.                          *)
let ns_pf_s1_X = new_definition
 `ns_pf_s1_X h (A:real^(3,1)finite_sum->real^2->real^3) (B:real^(3,1)finite_sum->real^2->real^3) =
    \z y. vsum(1..3) (\j. A z y$j % ns_gpartial h j B z y) +
          vsum(1..3) (\j. B z y$j % ns_gpartial h j A z y)`;;

(* The residual of the state after the wave update, off the axis.           *)
let NS_PF_S1_RES_UPDATE = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs Hs' wpot wpr Psi vth pm
    (NP:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (NPR:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (pm':real^(3,2)finite_sum->real^1) P alpha z y.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     FINITE Hs' /\ Hs SUBSET Hs' /\
     (!lab m i p. ~(m IN Hs) ==> wpot lab m i p = Cx(&0) /\ NP lab m i p = Cx(&0)) /\
     (!lab m p. ~(m IN Hs) ==> wpr lab m p = Cx(&0) /\ NPR lab m p = Cx(&0)) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g P alpha (\lab. NP lab m i)) /\
     (!m. m IN Hs ==> ns_wcls_cut c g P alpha (\lab. NPR lab m)) /\
     smooth_map_on (ns_creg c g) pm' /\
     pastecart z y IN ns_pfru_om c g
     ==> ns_st_res c g us Hs' (\lab m i p. wpot lab m i p + NP lab m i p)
                   (\lab m p. wpr lab m p + NPR lab m p) Psi vth pm' z y =
         ns_st_res c g us Hs wpot wpr Psi vth pm z y +
         ns_glin (ns69_h c) (\z y. ns69_uB c z) (\z y. ns69_pB c z)
                 (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs NP)) (ns_wave_pr c g us Hs NPR) z y +
         ((lambda i. drop(ns_gpartial (ns69_h c) i
                            (\z y. pm'(pastecart (ns_mer z) y) - pm(pastecart (ns_mer z) y)) z y)):real^3) +
         ns_pf_s1_X (ns69_h c) (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs wpot))
                    (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs NP)) z y +
         ns_pf_s1_X (ns69_h c) (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs NP)) (ns_pf_s1_V c Psi vth) z y +
         (&1 / &2) % ns_pf_s1_X (ns69_h c) (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs NP))
                                (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs NP)) z y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_S1_REG_FACTS o CONJ (ASSUME `ns69_setup c g us`)) THEN
  STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_S1_OM_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_S1_BASE_OM) THEN
  SUBGOAL_THEN `FINITE (Hs:int->bool)` ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* smoothness on the rank-update domain *)
  SUBGOAL_THEN
   `smooth_map_on (ns_pfru_om c g)
      (\w. ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs NP) (fstcart w) (sndcart w)) /\
    smooth_map_on (ns_pfru_om c g)
      (\w. ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs wpot) (fstcart w) (sndcart w)) /\
    smooth_map_on (ns_pfru_om c g) (\w. ns_pf_s1_V c Psi vth (fstcart w) (sndcart w)) /\
    smooth_map_on (ns_pfru_om c g) (\w. ns_wave_pr c g us Hs NPR (fstcart w) (sndcart w)) /\
    smooth_map_on (ns_pfru_om c g)
      (\w. (\z y. (pm':real^(3,2)finite_sum->real^1)(pastecart (ns_mer z) y) -
                  (pm:real^(3,2)finite_sum->real^1)(pastecart (ns_mer z) y)) (fstcart w) (sndcart w))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_STATE_GCURL_SMOOTH THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[ns_wave_pot] THEN MATCH_MP_TAC NS_PF_S1_WAVE_OM THEN
      MAP_EVERY EXISTS_TAC [`P:num#(int#int#int)#bool->real->real`; `alpha:real`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_STATE_GCURL_SMOOTH THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_S1_V_SMOOTH THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_S1_WAVE_PR_OM THEN
      MAP_EVERY EXISTS_TAC [`P:num#(int#int#int)#bool->real->real`; `alpha:real`] THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN MATCH_MP_TAC NS_PF_RANKUPD_MEAN_LIFT THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (ns_pfru_om c g)
      (\w. (\z y. ns_wave_pr c g us Hs NPR z y +
                  ((pm':real^(3,2)finite_sum->real^1)(pastecart (ns_mer z) y) -
                   (pm:real^(3,2)finite_sum->real^1)(pastecart (ns_mer z) y))) (fstcart w) (sndcart w))`
  ASSUME_TAC THENL
   [REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `smooth_map_on (ns_pfru_om c g)
      (\w. (\z y. (pm':real^(3,2)finite_sum->real^1)(pastecart (ns_mer z) y) -
                  (pm:real^(3,2)finite_sum->real^1)(pastecart (ns_mer z) y)) (fstcart w) (sndcart w))` THEN
    REWRITE_TAC[];
    ALL_TAC] THEN
  (* the new velocity and pressure *)
  SUBGOAL_THEN
   `!w. w IN ns_pfru_om c g
        ==> ns_st_vel c g us Hs' (\lab m i p. wpot lab m i p + NP lab m i p) Psi vth (fstcart w) (sndcart w) =
            (\z y. ns_st_vel c g us Hs wpot Psi vth z y + ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs NP) z y)
            (fstcart w) (sndcart w)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_S1_VEL_NEW THEN
    MAP_EVERY EXISTS_TAC [`wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                          `pm:real^(3,2)finite_sum->real^1`;
                          `P:num#(int#int#int)#bool->real->real`; `alpha:real`] THEN
    ASM_REWRITE_TAC[PASTECART_FST_SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_st_pr c g us Hs' (\lab m p. wpr lab m p + NPR lab m p) (pm':real^(3,2)finite_sum->real^1) =
    (\z y. ns_st_pr c g us Hs wpr pm z y +
           (ns_wave_pr c g us Hs NPR z y +
            (pm'(pastecart (ns_mer z) y) - (pm:real^(3,2)finite_sum->real^1)(pastecart (ns_mer z) y))))`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `Hs':int->bool`;
                   `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                   `NPR:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                   `pm:real^(3,2)finite_sum->real^1`; `pm':real^(3,2)finite_sum->real^1`;
                   `x:real^(3,1)finite_sum`; `x':real^2`] NS_PF_S1_PR_NEW) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_st_res] THEN ASM_REWRITE_TAC[] THEN
  (* localize the new velocity *)
  SUBGOAL_THEN
   `ns_gresidual (ns69_h c) (ns_st_vel c g us Hs' (\lab m i p. wpot lab m i p + NP lab m i p) Psi vth)
      (\z y. ns_st_pr c g us Hs wpr pm z y +
             (ns_wave_pr c g us Hs NPR z y +
              ((pm':real^(3,2)finite_sum->real^1)(pastecart (ns_mer z) y) -
               (pm:real^(3,2)finite_sum->real^1)(pastecart (ns_mer z) y)))) z y =
    ns_gresidual (ns69_h c)
      (\z y. ns_st_vel c g us Hs wpot Psi vth z y + ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs NP) z y)
      (\z y. ns_st_pr c g us Hs wpr pm z y +
             (ns_wave_pr c g us Hs NPR z y +
              (pm'(pastecart (ns_mer z) y) - pm(pastecart (ns_mer z) y)))) z y`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_S1_GRES_LOCAL THEN EXISTS_TAC `ns_pfru_om c g` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the definition of the linearized residual *)
  SUBGOAL_THEN
   `ns_gresidual (ns69_h c)
      (\z y. ns_st_vel c g us Hs wpot Psi vth z y + ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs NP) z y)
      (\z y. ns_st_pr c g us Hs wpr pm z y +
             (ns_wave_pr c g us Hs NPR z y +
              ((pm':real^(3,2)finite_sum->real^1)(pastecart (ns_mer z) y) -
               (pm:real^(3,2)finite_sum->real^1)(pastecart (ns_mer z) y)))) z y =
    ns_gresidual (ns69_h c) (ns_st_vel c g us Hs wpot Psi vth) (ns_st_pr c g us Hs wpr pm) z y +
    ns_glin (ns69_h c) (ns_st_vel c g us Hs wpot Psi vth) (ns_st_pr c g us Hs wpr pm)
            (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs NP))
            (\z y. ns_wave_pr c g us Hs NPR z y + (pm'(pastecart (ns_mer z) y) - pm(pastecart (ns_mer z) y))) z y +
    vsum(1..3) (\j. ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs NP) z y$j %
                    ns_gpartial (ns69_h c) j (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs NP)) z y)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_glin] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
  (* split the background velocity: base + (old waves + means) *)
  SUBGOAL_THEN
   `(\z y. ns69_uB c z + (ns_st_vel c g us Hs wpot Psi vth z y - ns69_uB c z)) =
    ns_st_vel c g us Hs wpot Psi vth`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (ns_pfru_om c g)
      (\w. (\z y. ns_st_vel c g us Hs wpot Psi vth z y - ns69_uB c z) (fstcart w) (sndcart w))`
  ASSUME_TAC THENL
   [REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`ns69_h c`; `\z:real^(3,1)finite_sum. \y:real^2. ns69_uB c z`;
    `\z y. ns_st_vel c g us Hs wpot Psi vth z y - ns69_uB c z`;
    `ns_st_pr c g us Hs wpr pm`; `ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs NP)`;
    `\z y. ns_wave_pr c g us Hs NPR z y +
           ((pm':real^(3,2)finite_sum->real^1)(pastecart (ns_mer z) y) -
            (pm:real^(3,2)finite_sum->real^1)(pastecart (ns_mer z) y))`;
    `ns_pfru_om c g`; `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_CORE_GLIN_SPLIT) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
  (* the pressure change and the background pressure *)
  MP_TAC(ISPECL
   [`ns69_h c`; `\z:real^(3,1)finite_sum. \y:real^2. ns69_uB c z`;
    `ns_st_pr c g us Hs wpr pm`; `ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs NP)`;
    `ns_wave_pr c g us Hs NPR`;
    `\z y. (pm':real^(3,2)finite_sum->real^1)(pastecart (ns_mer z) y) -
           (pm:real^(3,2)finite_sum->real^1)(pastecart (ns_mer z) y)`;
    `ns_pfru_om c g`; `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_S1_GLIN_QADD) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL
   [`ns69_h c`; `\z:real^(3,1)finite_sum. \y:real^2. ns69_uB c z`;
    `ns_st_pr c g us Hs wpr pm`; `\z:real^(3,1)finite_sum. \y:real^2. ns69_pB c z`;
    `ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs NP)`; `ns_wave_pr c g us Hs NPR`;
    `ns_pfru_om c g`; `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_S1_GLIN_PINDEP) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
  (* the cross terms: old waves and mean fields *)
  MP_TAC(ISPECL
   [`ns69_h c`; `ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs NP)`;
    `ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs wpot)`; `ns_pf_s1_V c Psi vth`;
    `\z y. ns_st_vel c g us Hs wpot Psi vth z y - ns69_uB c z`;
    `ns_pfru_om c g`; `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_S1_CROSS_ADD) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                   `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                   `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                   `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                   `pm:real^(3,2)finite_sum->real^1`; `fstcart(w:real^((3,1)finite_sum,2)finite_sum)`;
                   `sndcart(w:real^((3,1)finite_sum,2)finite_sum)`] NS_PF_S1_VEL_SPLIT) THEN
    ASM_REWRITE_TAC[PASTECART_FST_SND] THEN DISCH_THEN SUBST1_TAC THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ns_pf_s1_X] THEN VECTOR_ARITH_TAC);;

print_string "NS_PF_S1_RESUPD_LOADED\n";;

