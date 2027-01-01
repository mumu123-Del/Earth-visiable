(* ========================================================================= *)
(* ns_pf_state_p81.ml: Proposition 8.1 (the exact mean balances (8.3)) and   *)
(* the mean updates of the Section 8 states.                                 *)
(*                                                                           *)
(* Contents: Proposition 8.1 in the forms NS_PROP_8_1 (cshell),              *)
(* NS_PF_STATE_PROP_8_1_LDOM, NS_PF_STATE_PROP_8_1_RADIAL; the mean updates  *)
(* NS_PF_STATE_CCYL_CHANGE, NS_PF_STATE_MEANC_CHANGE,                        *)
(* NS_PF_STATE_COV_INVARIANT; NS_PF_STATE_ROWS, NS_PF_STATE_GRAPH_RELS and   *)
(* helpers (names NS_PF_STATE_, constants ns_pfst_).                         *)
(*                                                                           *)
(* The generic layers (polar calculus, angular means of the NS residual,     *)
(* torus shifts, chart readings along graphs) are in ns_pf_polar.ml (names   *)
(* NS_PF_POLAR_). The wave-field smoothness layer is reused from             *)
(* ns_pf_stagebounds_l97.ml (names NS_PF_SB_).                               *)
(* ========================================================================= *)

needs "src/ns_sec69_base.ml";;
needs "src/ns_pf_graph.ml";;
needs "src/ns_pf_classes.ml";;
needs "src/ns_pf_labels.ml";;
needs "src/ns_pf_stagebounds_l97.ml";;
needs "src/ns_pf_polar.ml";;

prioritize_real();;

type_invention_error := true;;

(* ========================================================================= *)
(* Fragment f1: base facts (smoothness on t < 1, divergence-free base       *)
(* velocity, base residual = stress divergence + flat error off the axis,   *)
(* rotation equivariance), rotation of the polar map, rotation invariance  *)
(* of cylindrical components and of scalar fields, and theta-independence  *)
(* of the polar derivatives of theta-independent cylindrical components.    *)
(* ========================================================================= *)

let NS_PF_STATE_BASE_FACTS = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> smooth_map_on {z | drop(sndcart z) < &1} (ns69_AB c) /\
         smooth_map_on {z | drop(sndcart z) < &1} (ns69_BB c) /\
         smooth_map_on {z | drop(sndcart z) < &1} (ns69_pB c) /\
         smooth_map_on {z | drop(sndcart z) < &1} (ns69_Tth c) /\
         smooth_map_on {z | drop(sndcart z) < &1} (ns69_Tz c) /\
         smooth_map_on {z | drop(sndcart z) < &1} (ns69_EB c) /\
         smooth_map_on {z | drop(sndcart z) < &1} (ns69_uB c) /\
         (!z. drop(sndcart z) < &1 ==> ns_div (ns69_uB c) z = &0) /\
         (!z. drop(sndcart z) < &1 /\ &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2
              ==> ns_residual (&1) (ns69_uB c) (ns69_pB c) z =
                  ns_stress_div (ns69_Tth c) (ns69_Tz c) z + ns69_EB c z) /\
         (!cc s z. cc pow 2 + s pow 2 = &1 /\ drop(sndcart z) < &1
                   ==> ns69_AB c (ns_rot cc s z) = ns_rot3 cc s (ns69_AB c z) /\
                       ns69_BB c (ns_rot cc s z) = ns_rot3 cc s (ns69_BB c z) /\
                       ns69_EB c (ns_rot cc s z) = ns_rot3 cc s (ns69_EB c z) /\
                       ns69_pB c (ns_rot cc s z) = ns69_pB c z /\
                       ns69_Tth c (ns_rot cc s z) = ns69_Tth c z /\
                       ns69_Tz c (ns_rot cc s z) = ns69_Tz c z)`,
  GEN_TAC THEN REWRITE_TAC[ns69_fixed; ns_base_field] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_uB c = (\z. ns_curl (ns69_AB c) z + ns69_BB c z)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns69_uB]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `smooth_map_on {z | drop(sndcart z) < &1} (\z. ns_curl (ns69_AB c) z + ns69_BB c z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN
    ASM_SIMP_TAC[NS_PF_SB_OPEN_T1; SMOOTH_MAP_ON_NS_CURL; ETA_AX];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ns_curl (ns69_AB c)`; `ns69_BB c`; `z:real^(3,1)finite_sum`] NS_PF_SB_DIV_ADD) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
      ASM_SIMP_TAC[NS_PF_SB_OPEN_T1; SMOOTH_MAP_ON_NS_CURL; IN_ELIM_THM];
      REWRITE_TAC[ETA_AX] THEN DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`; `ns69_AB c`; `z:real^(3,1)finite_sum`]
                  NS_DIV_CURL) THEN
    ASM_SIMP_TAC[NS_PF_SB_OPEN_T1; IN_ELIM_THM; REAL_ADD_LID]);;

let NS_PF_STATE_POL_ROT = prove
 (`!(m:real^3) th.
     ns_pfpol_pol(pastecart m (lift th)) = ns_rot (cos th) (sin th) (ns_pfpol_pol(pastecart m (lift(&0))))`,
  REWRITE_TAC[ns_pfpol_pol; ns_rot; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP; VECTOR_3;
              COS_0; SIN_0; PASTECART_INJ] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN REAL_ARITH_TAC);;

let NS_PF_STATE_ROT3_DOT = prove
 (`!c s (u:real^3) v. c pow 2 + s pow 2 = &1
       ==> ns_rot3 c s u dot ns_rot3 c s v = u dot v /\ (ns_rot3 c s v)$3 = v$3`,
  REWRITE_TAC[ns_rot3; DOT_3; VECTOR_3] THEN CONV_TAC REAL_RING);;

let NS_PF_STATE_FRAME_ROT = prove
 (`!th. ns_pfpol_er th = ns_rot3 (cos th) (sin th) (basis 1) /\
        ns_pfpol_eth th = ns_rot3 (cos th) (sin th) (basis 2)`,
  GEN_TAC THEN REWRITE_TAC[ns_pfpol_er; ns_pfpol_eth; ns_rot3] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH; CART_EQ; FORALL_3; VECTOR_3] THEN REAL_ARITH_TAC);;

let NS_PF_STATE_CYL_ROT_INV = prove
 (`!(F1:real^(3,1)finite_sum->real^3) (m:real^3) s.
     (!cc ss z. cc pow 2 + ss pow 2 = &1 /\ drop(sndcart z) < &1
                ==> F1(ns_rot cc ss z) = ns_rot3 cc ss (F1 z)) /\ m$3 < &1
     ==> ns_pfpol_cyl F1 (pastecart m s) = ns_pfpol_cyl F1 (pastecart m (lift(&0)))`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM(ISPEC `s:real^1` (CONJUNCT1 LIFT_DROP))] THEN
  ABBREV_TAC `th = drop(s:real^1)` THEN
  REWRITE_TAC[ns_pfpol_cyl; SNDCART_PASTECART; LIFT_DROP; NS_PF_STATE_FRAME_ROT; COS_0; SIN_0] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [NS_PF_STATE_POL_ROT] THEN
  SUBGOAL_THEN `drop(sndcart(ns_pfpol_pol(pastecart (m:real^3) (lift(&0))))) < &1` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NS_PF_POLAR_POL_COMPONENTS; FSTCART_PASTECART]; ALL_TAC] THEN
  ASM_SIMP_TAC[SIN_CIRCLE; REAL_ADD_SYM] THEN
  MP_TAC(SPEC `th:real` SIN_CIRCLE) THEN ONCE_REWRITE_TAC[REAL_ADD_SYM] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[NS_PF_STATE_ROT3_DOT] THEN
  REWRITE_TAC[ns_rot3; VECTOR_3] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN
  SIMP_TAC[DOT_BASIS; DIMINDEX_3; ARITH; DOT_3; VECTOR_3] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN REAL_ARITH_TAC);;

let NS_PF_STATE_SCALAR_ROT_INV = prove
 (`!(f:real^(3,1)finite_sum->real^N) (m:real^3) s.
     (!cc ss z. cc pow 2 + ss pow 2 = &1 /\ drop(sndcart z) < &1 ==> f(ns_rot cc ss z) = f z) /\ m$3 < &1
     ==> f(ns_pfpol_pol(pastecart m s)) = f(ns_pfpol_pol(pastecart m (lift(&0))))`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[GSYM(ISPEC `s:real^1` (CONJUNCT1 LIFT_DROP))] THEN
  GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [NS_PF_STATE_POL_ROT] THEN
  REWRITE_TAC[LIFT_DROP] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[SIN_CIRCLE; NS_PF_POLAR_POL_COMPONENTS; FSTCART_PASTECART] THEN
  ONCE_REWRITE_TAC[REAL_ADD_SYM] THEN ASM_REWRITE_TAC[SIN_CIRCLE]);;

let NS_PF_STATE_OPEN_WP = prove
 (`open {w:real^(3,1)finite_sum | &0 < (fstcart w)$1 /\ (fstcart w)$3 < &1}`,
  SUBGOAL_THEN `{w:real^(3,1)finite_sum | &0 < (fstcart w)$1 /\ (fstcart w)$3 < &1} =
                {w | fstcart w IN {m:real^3 | &0 < m$1 /\ m$3 < &1}}` SUBST1_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART; NS_PF_POLAR_OPEN_N3]);;

let NS_PF_STATE_TI_CD = prove
 (`!(u:real^(3,1)finite_sum->real^3) w i k.
     smooth_map_on {z | drop(sndcart z) < &1} u /\
     (!m s. &0 < m$1 /\ m$3 < &1 ==> ns_pfpol_cyl u (pastecart m s) = ns_pfpol_cyl u (pastecart m (lift(&0)))) /\
     &0 < (fstcart w)$1 /\ (fstcart w)$3 < &1 /\ 1 <= k /\ k <= 3
     ==> ns_pfpol_cd u 4 k w = &0 /\
         (1 <= i /\ i <= 3 ==> ns_pfpol_cd u i k w = ns_pfpol_cd u i k (pastecart (fstcart w) (lift(&0))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `g = \m:real^3. lift(ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) (pastecart m (lift(&0)))$k)` THEN
  SUBGOAL_THEN `smooth_map_on {m:real^3 | &0 < m$1 /\ m$3 < &1} (g:real^3->real^1)` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN
    SUBGOAL_THEN `(\m:real^3. lift(ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) (pastecart m (lift(&0)))$k)) =
                  (\w. lift(ns_pfpol_cyl u w$k)) o (\m. pastecart m (lift(&0)))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
    EXISTS_TAC `{w | ns_pfpol_pol w IN {z:real^(3,1)finite_sum | drop(sndcart z) < &1}}` THEN
    ASM_SIMP_TAC[NS_PF_POLAR_OPEN_N3; NS_PF_POLAR_OPEN_TUBE; NS_PF_SB_OPEN_T1; NS_PF_POLAR_CYL_SMOOTH] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; NS_PF_POLAR_POL_COMPONENTS; FSTCART_PASTECART] THEN
      SIMP_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN
      REWRITE_TAC[NS_PF_POLAR_OPEN_N3; SMOOTH_MAP_ON_CONST] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^3)` THEN
      REWRITE_TAC[SUBSET_UNIV; SMOOTH_MAP_ON_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!v:real^(3,1)finite_sum. &0 < (fstcart v)$1 /\ (fstcart v)$3 < &1
                ==> !j. ns_pfpol_cd u j k v = drop(partial_derivative j ((g:real^3->real^1) o fstcart) v)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfpol_cd] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `{w:real^(3,1)finite_sum | &0 < (fstcart w)$1 /\ (fstcart w)$3 < &1}` THEN
    ASM_REWRITE_TAC[NS_PF_STATE_OPEN_WP; IN_ELIM_THM; o_THM] THEN EXPAND_TAC "g" THEN
    REPEAT STRIP_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`fstcart(y:real^(3,1)finite_sum)`; `sndcart(y:real^(3,1)finite_sum)`]) THEN
    ASM_REWRITE_TAC[PASTECART_FST_SND];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j (v:real^(3,1)finite_sum). &0 < (fstcart v)$1 /\ (fstcart v)$3 < &1
                  ==> partial_derivative j ((g:real^3->real^1) o fstcart) v =
                      frechet_derivative g (at (fstcart v)) (fstcart(basis j:real^(3,1)finite_sum))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(g:real^3->real^1) differentiable (at (fstcart(v:real^(3,1)finite_sum)))` ASSUME_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `{m:real^3 | &0 < m$1 /\ m$3 < &1}` THEN
      ASM_REWRITE_TAC[NS_PF_POLAR_OPEN_N3; IN_ELIM_THM];
      ALL_TAC] THEN
    ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CHAIN; DIFFERENTIABLE_LINEAR; LINEAR_FSTCART; PARTIAL_DERIVATIVE_LINEAR];
    ALL_TAC] THEN
  ASM_SIMP_TAC[FSTCART_PASTECART] THEN
  REWRITE_TAC[NS_SIM_BASIS_TIME] THEN
  MP_TAC(ISPECL [`g:real^3->real^1`; `fstcart(w:real^(3,1)finite_sum)`] NS_PF_POLAR_FD_LINEAR) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `{m:real^3 | &0 < m$1 /\ m$3 < &1}` THEN
    ASM_REWRITE_TAC[NS_PF_POLAR_OPEN_N3; IN_ELIM_THM];
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP LINEAR_0 th; DROP_VEC])]);;


(* ========================================================================= *)
(* Fragment f2: the radial rows of the angular-mean identities (generic):    *)
(* cylindrical radial components of grad and transport, the radial means of *)
(* d_t u, (u . grad) u, grad P, Laplacian u, and the radial row of the      *)
(* averaged Navier-Stokes residual of a divergence-free field (companion of *)
(* NS_PF_POLAR_MEAN_RESIDUAL, which has the theta and z rows).              *)
(* ========================================================================= *)

let NS_PF_STATE_K_GRAD_R = prove
 (`!(P:real^(3,1)finite_sum->real^1) w.
     P differentiable (at (ns_pfpol_pol w)) /\ ~(fstcart w$1 = &0)
     ==> ns_grad P (ns_pfpol_pol w) dot ns_pfpol_er(drop(sndcart w)) =
           drop(partial_derivative 1 (\w. P(ns_pfpol_pol w)) w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`P:real^(3,1)finite_sum->real^1`; `w:real^(3,1)finite_sum`] NS_PF_POLAR_POL_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SIMP_TAC[ns_grad; LAMBDA_BETA; DIMINDEX_3; ARITH; DOT_3; ns_pfpol_er; VECTOR_3] THEN
  ASM_REWRITE_TAC[DROP_ADD; DROP_SUB; DROP_CMUL] THEN
  MP_TAC(SPEC `drop(sndcart(w:real^(3,1)finite_sum))` SIN_CIRCLE) THEN
  UNDISCH_TAC `~(fstcart(w:real^(3,1)finite_sum)$1 = &0)` THEN
  CONV_TAC REAL_FIELD);;

let NS_PF_STATE_K_TRANS_R = prove
 (`!(u:real^(3,1)finite_sum->real^3) w.
     u differentiable (at (ns_pfpol_pol w)) /\ ~(fstcart w$1 = &0)
     ==> vsum(1..3) (\j. u (ns_pfpol_pol w)$j % partial_derivative j u (ns_pfpol_pol w))
           dot ns_pfpol_er(drop(sndcart w)) =
           ns_pfpol_cyl u w$1 * ns_pfpol_cd u 1 1 w +
           ns_pfpol_cyl u w$2 / fstcart w$1 * (ns_pfpol_cd u 4 1 w - ns_pfpol_cyl u w$2) +
           ns_pfpol_cyl u w$3 * ns_pfpol_cd u 2 1 w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`u:real^(3,1)finite_sum->real^3`; `w:real^(3,1)finite_sum`] NS_PF_POLAR_POL_INV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NS_PF_POLAR_CD; VSUM_3; ARITH] THEN NS_PF_POLAR_POLAR_TAC);;

let NS_PF_STATE_RAVG_LIN5 = prove
 (`!(f:real^(3,1)finite_sum->real) f1 f2 f3 f4 f5 a1 a2 a3 a4 a5 m.
     (!s. s IN interval[lift(&0),lift(&2 * pi)]
          ==> f(pastecart m s) = a1 * f1(pastecart m s) + a2 * f2(pastecart m s) +
                                 a3 * f3(pastecart m s) + a4 * f4(pastecart m s) +
                                 a5 * f5(pastecart m s)) /\
     (\s. lift(f1(pastecart m s))) integrable_on interval[lift(&0),lift(&2 * pi)] /\
     (\s. lift(f2(pastecart m s))) integrable_on interval[lift(&0),lift(&2 * pi)] /\
     (\s. lift(f3(pastecart m s))) integrable_on interval[lift(&0),lift(&2 * pi)] /\
     (\s. lift(f4(pastecart m s))) integrable_on interval[lift(&0),lift(&2 * pi)] /\
     (\s. lift(f5(pastecart m s))) integrable_on interval[lift(&0),lift(&2 * pi)]
     ==> ns_pfpol_ravg f m = a1 * ns_pfpol_ravg f1 m + a2 * ns_pfpol_ravg f2 m +
                            a3 * ns_pfpol_ravg f3 m + a4 * ns_pfpol_ravg f4 m +
                            a5 * ns_pfpol_ravg f5 m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfpol_ravg; ns_pfpol_avg] THEN
  SUBGOAL_THEN
   `integral (interval[lift(&0),lift(&2 * pi)]) (\s. lift((f:real^(3,1)finite_sum->real)(pastecart m s))) =
    integral (interval[lift(&0),lift(&2 * pi)])
      (\s. a1 % lift(f1(pastecart m s)) + a2 % lift(f2(pastecart m s)) +
           a3 % lift(f3(pastecart m s)) + a4 % lift(f4(pastecart m s)) +
           a5 % lift(f5(pastecart m s)))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC INTEGRAL_EQ THEN ASM_SIMP_TAC[GSYM LIFT_CMUL; GSYM LIFT_ADD];
    ALL_TAC] THEN
  NS_AX_ASM_SIMP_TAC[INTEGRAL_ADD; INTEGRAL_CMUL; INTEGRABLE_ADD; INTEGRABLE_CMUL] THEN
  REWRITE_TAC[DROP_ADD; DROP_CMUL] THEN REAL_ARITH_TAC);;

let NS_PF_STATE_LIN5_TAC tms =
  MP_TAC(ISPECL (tms @ [`m:real^3`]) NS_PF_STATE_RAVG_LIN5) THEN
  BETA_TAC THEN ANTS_TAC;;

let NS_PF_STATE_MEAN_GRAD_R = prove
 (`!S V (P:real^(3,1)finite_sum->real^1) m.
     ns_pfpol_tube S V /\ smooth_map_on S P /\ m IN V
     ==> ns_pfpol_ravg (\w. ns_grad P (ns_pfpol_pol w) dot ns_pfpol_er(drop(sndcart w))) m =
           ns_d1 1 (ns_pfpol_ravg (\w. drop(P(ns_pfpol_pol w)))) m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on {w | ns_pfpol_pol w IN S} (\w. (P:real^(3,1)finite_sum->real^1)(ns_pfpol_pol w))`
  ASSUME_TAC THENL [ASM_MESON_TAC[NS_PF_POLAR_TUBE_SMOOTH]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ns_pfpol_ravg (\w. drop(partial_derivative 1 (\w. lift(drop((P:real^(3,1)finite_sum->real^1)
                                                                   (ns_pfpol_pol w)))) w)) m` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_POLAR_RAVG_EQ THEN REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
    MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `P:real^(3,1)finite_sum->real^1`;
                   `m:real^3`; `s:real^1`] NS_PF_POLAR_TUBE_POINT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[NS_PF_STATE_K_GRAD_R];
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_PF_POLAR_RAVG_D1 THEN
    MAP_EVERY EXISTS_TAC [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`] THEN
    ASM_REWRITE_TAC[LIFT_DROP; ETA_AX; ARITH]]);;

let NS_PF_STATE_MEAN_T_R = prove
 (`!S V (u:real^(3,1)finite_sum->real^3) m.
     ns_pfpol_tube S V /\ smooth_map_on S u /\ m IN V
     ==> ns_pfpol_ravg (\w. partial_derivative 4 u (ns_pfpol_pol w) dot ns_pfpol_er(drop(sndcart w))) m =
           ns_d1 3 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1)) m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                 `m:real^3`] NS_PF_POLAR_CD_RAVG) THEN
  ASM_SIMP_TAC[ARITH; LE_REFL] THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS `ns_pfpol_ravg (ns_pfpol_cd (u:real^(3,1)finite_sum->real^3) 3 1) m` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_POLAR_RAVG_EQ THEN NS_PF_POLAR_POINT_TAC THEN ASM_SIMP_TAC[NS_PF_POLAR_K_T];
    ASM_SIMP_TAC[ARITH; LE_REFL]]);;

let NS_PF_STATE_MEAN_TRANS_R = prove
 (`!S V (u:real^(3,1)finite_sum->real^3) m.
     ns_pfpol_tube S V /\ smooth_map_on S u /\ m IN V /\ (!z. z IN S ==> ns_div u z = &0)
     ==> ns_pfpol_ravg (\w. vsum(1..3) (\j. u (ns_pfpol_pol w)$j % partial_derivative j u (ns_pfpol_pol w))
                           dot ns_pfpol_er(drop(sndcart w))) m =
           ns_d1 1 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1 * ns_pfpol_cyl u w$1)) m +
           ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1 * ns_pfpol_cyl u w$1) m / m$1 -
           ns_pfpol_ravg (\w. ns_pfpol_cyl u w$2 * ns_pfpol_cyl u w$2) m / m$1 +
           ns_d1 2 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$3 * ns_pfpol_cyl u w$1)) m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!s. s IN interval[lift(&0),lift(&2 * pi)]
        ==> ns_pfpol_cd (u:real^(3,1)finite_sum->real^3) 1 1 (pastecart m s) +
            ns_pfpol_cyl u (pastecart m s)$1 / m$1 +
            ns_pfpol_cd u 4 2 (pastecart m s) / m$1 + ns_pfpol_cd u 2 3 (pastecart m s) = &0`
  ASSUME_TAC THENL
   [NS_PF_POLAR_POINT_TAC THEN
    MP_TAC(ISPECL [`u:real^(3,1)finite_sum->real^3`; `pastecart (m:real^3) (s:real^1)`] NS_PF_POLAR_K_DIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_MESON_TAC[ns_pfpol_tube];
    ALL_TAC] THEN
  NS_PF_STATE_LIN5_TAC
   [`\w. vsum(1..3) (\j. (u:real^(3,1)finite_sum->real^3) (ns_pfpol_pol w)$j %
                        partial_derivative j u (ns_pfpol_pol w)) dot ns_pfpol_er(drop(sndcart w))`;
    `\w. drop(partial_derivative 1 (\w. lift(ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$1 *
                                              ns_pfpol_cyl u w$1)) w)`;
    `\w. ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$1 * ns_pfpol_cyl u w$1`;
    `\w. ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$2 * ns_pfpol_cyl u w$2`;
    `\w. drop(partial_derivative 4 (\w. lift(ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$2 *
                                              ns_pfpol_cyl u w$1)) w)`;
    `\w. drop(partial_derivative 2 (\w. lift(ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$3 *
                                              ns_pfpol_cyl u w$1)) w)`;
    `&1`; `inv((m:real^3)$1)`; `--inv((m:real^3)$1)`; `inv((m:real^3)$1)`; `&1`] THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `s:real^1`) THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                     `m:real^3`; `s:real^1`] NS_PF_POLAR_TUBE_POINT) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[NS_PF_STATE_K_TRANS_R; NS_PF_POLAR_CD_MUL; ARITH] THEN
      UNDISCH_TAC `~(fstcart(pastecart (m:real^3) (s:real^1))$1 = &0)` THEN ASM_REWRITE_TAC[] THEN
      CONV_TAC REAL_FIELD;
      NS_PF_POLAR_PRODT_TAC `1` `1` `1`; NS_PF_POLAR_PRODT_TAC `1` `1` `1`;
      NS_PF_POLAR_PRODT_TAC `1` `2` `2`;
      NS_PF_POLAR_PRODT_TAC `4` `2` `1`; NS_PF_POLAR_PRODT_TAC `2` `3` `1`];
    DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                   `m:real^3`] NS_PF_POLAR_PROD_RAVG) THEN
    ASM_SIMP_TAC[ARITH; LE_REFL] THEN DISCH_THEN(K ALL_TAC) THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

let NS_PF_STATE_MEAN_LAPL_PRE_R = prove
 (`!S V (u:real^(3,1)finite_sum->real^3) m.
     ns_pfpol_tube S V /\ smooth_map_on S u /\ m IN V
     ==> ns_pfpol_ravg (\w. ns_laplacian u (ns_pfpol_pol w) dot ns_pfpol_er(drop(sndcart w))) m =
           ns_d1 1 (ns_pfpol_ravg (\w. ns_div u (ns_pfpol_pol w))) m +
           ns_d1 2 (ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_curl u) w$2)) m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `om = ns_curl (u:real^(3,1)finite_sum->real^3)` THEN
  SUBGOAL_THEN `open (S:real^(3,1)finite_sum->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_pfpol_tube]; ALL_TAC] THEN
  SUBGOAL_THEN `open {w | ns_pfpol_pol w IN (S:real^(3,1)finite_sum->bool)}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_POLAR_OPEN_TUBE]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on S (om:real^(3,1)finite_sum->real^3)` ASSUME_TAC THENL
   [EXPAND_TAC "om" THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_NS_CURL]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on S (\z. lift(ns_div (u:real^(3,1)finite_sum->real^3) z))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_POLAR_DIV_SMOOTH]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {w | ns_pfpol_pol w IN S}
                  (\w. lift(ns_div (u:real^(3,1)finite_sum->real^3) (ns_pfpol_pol w)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`;
                   `\z. lift(ns_div (u:real^(3,1)finite_sum->real^3) z)`] NS_PF_POLAR_TUBE_SMOOTH) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. smooth_map_on {w | ns_pfpol_pol w IN S}
                  (\w. lift(drop(partial_derivative i
                     (\w. lift(ns_div (u:real^(3,1)finite_sum->real^3) (ns_pfpol_pol w))) w)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN interval[lift(&0),lift(&2 * pi)]
        ==> ns_laplacian u (ns_pfpol_pol (pastecart m s)) =
            ns_grad (\z. lift(ns_div (u:real^(3,1)finite_sum->real^3) z)) (ns_pfpol_pol (pastecart m s)) -
            ns_curl om (ns_pfpol_pol (pastecart m s)) /\
            (\z. lift(ns_div u z)) differentiable (at (ns_pfpol_pol (pastecart m s))) /\
            om differentiable (at (ns_pfpol_pol (pastecart m s))) /\
            ~(fstcart(pastecart m s)$1 = &0) /\ fstcart(pastecart m s) = m`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `om:real^(3,1)finite_sum->real^3`;
                   `m:real^3`; `s:real^1`] NS_PF_POLAR_TUBE_POINT) THEN
    MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`;
                   `\z. lift(ns_div (u:real^(3,1)finite_sum->real^3) z)`;
                   `m:real^3`; `s:real^1`] NS_PF_POLAR_TUBE_POINT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN DISCH_THEN(STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "om" THEN MATCH_MP_TAC NS_PF_POLAR_LAPLACIAN_CURL THEN
    EXISTS_TAC `S:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ns_pfpol_tube]) THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `om:real^(3,1)finite_sum->real^3`;
                 `m:real^3`] NS_PF_POLAR_CD_RAVG) THEN
  ASM_SIMP_TAC[ARITH; LE_REFL] THEN DISCH_TAC THEN
  NS_PF_POLAR_LIN4_TAC
   [`\w. ns_laplacian (u:real^(3,1)finite_sum->real^3) (ns_pfpol_pol w) dot ns_pfpol_er(drop(sndcart w))`;
    `\w. drop(partial_derivative 1 (\w. lift(ns_div (u:real^(3,1)finite_sum->real^3) (ns_pfpol_pol w))) w)`;
    `ns_pfpol_cd (om:real^(3,1)finite_sum->real^3) 4 3`; `ns_pfpol_cd (om:real^(3,1)finite_sum->real^3) 2 2`;
    `ns_pfpol_cd (om:real^(3,1)finite_sum->real^3) 2 2`;
    `&1`; `--inv((m:real^3)$1)`; `&1`; `&0`] THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `s:real^1`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[DOT_LSUB] THEN
      MP_TAC(ISPECL [`\z. lift(ns_div (u:real^(3,1)finite_sum->real^3) z)`; `pastecart (m:real^3) (s:real^1)`]
             NS_PF_STATE_K_GRAD_R) THEN
      MP_TAC(ISPECL [`om:real^(3,1)finite_sum->real^3`; `pastecart (m:real^3) (s:real^1)`]
             NS_PF_POLAR_K_CURL) THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
      NS_PF_POLAR_DIT_TAC `1`; NS_PF_POLAR_CDT_OM_TAC `4` `3`; NS_PF_POLAR_CDT_OM_TAC `2` `2`;
      NS_PF_POLAR_CDT_OM_TAC `2` `2`];
    DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[ARITH; LE_REFL] THEN
    MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`;
                   `\w. ns_div (u:real^(3,1)finite_sum->real^3) (ns_pfpol_pol w)`; `m:real^3`; `1`]
                  NS_PF_POLAR_RAVG_D1) THEN
    ASM_REWRITE_TAC[ARITH] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

let NS_PF_STATE_MEAN_LAPL_R = prove
 (`!S V (u:real^(3,1)finite_sum->real^3) m.
     ns_pfpol_tube S V /\ smooth_map_on S u /\ m IN V
     ==> ns_pfpol_ravg (\w. ns_laplacian u (ns_pfpol_pol w) dot ns_pfpol_er(drop(sndcart w))) m =
           ns_d1 1 (ns_d1 1 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1))) m +
           ns_d1 1 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1)) m / m$1 +
           ns_d1 2 (ns_d1 2 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1))) m -
           ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1) m / m$1 pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                 `m:real^3`] NS_PF_STATE_MEAN_LAPL_PRE_R) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `open (S:real^(3,1)finite_sum->bool) /\ open (V:real^3->bool) /\ &0 < (m:real^3)$1 /\
                (!y:real^3. y IN V ==> &0 < y$1)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[ns_pfpol_tube]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (lift o ns_pfpol_ravg (\w. ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$1)) /\
                smooth_map_on V (lift o ns_pfpol_ravg (\w. ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$2)) /\
                smooth_map_on V (lift o ns_pfpol_ravg (\w. ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$3))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_PF_POLAR_RAVG_SMOOTH THEN
    EXISTS_TAC `S:real^(3,1)finite_sum->bool` THEN ASM_SIMP_TAC[NS_PF_POLAR_CYL_SMOOTH; ARITH];
    ALL_TAC] THEN
  ABBREV_TAC `M1 = ns_pfpol_ravg (\w. ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$1)` THEN
  ABBREV_TAC `M2 = ns_pfpol_ravg (\w. ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$2)` THEN
  ABBREV_TAC `M3 = ns_pfpol_ravg (\w. ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$3)` THEN
  SUBGOAL_THEN `!(F1:real^3->real) i. smooth_map_on V (lift o F1) ==> smooth_map_on V (lift o ns_d1 i F1)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[NS_PF_POLAR_D1_SMOOTH]; ALL_TAC] THEN
  SUBGOAL_THEN `!F1:real^3->real. smooth_map_on V (lift o F1) ==> (lift o F1) differentiable (at m)`
  ASSUME_TAC THENL [ASM_MESON_TAC[NS_PF_POLAR_D1_DIFF]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN V
        ==> ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_curl u) w$2) y = ns_d1 2 M1 y - ns_d1 1 M3 y /\
            ns_pfpol_ravg (\w. ns_div u (ns_pfpol_pol w)) y = ns_d1 1 M1 y + M1 y / y$1 + ns_d1 2 M3 y`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                   `y:real^3`] NS_PF_POLAR_MEAN_CURL) THEN
    MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                   `y:real^3`] NS_PF_POLAR_MEAN_DIV) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[NS_PF_POLAR_CYL_COMPONENTS] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_d1 2 (ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_curl u) w$2)) m =
      ns_d1 2 (ns_d1 2 M1) m - ns_d1 2 (ns_d1 1 M3) m /\
    ns_d1 1 (ns_pfpol_ravg (\w. ns_div (u:real^(3,1)finite_sum->real^3) (ns_pfpol_pol w))) m =
      ns_d1 1 (ns_d1 1 M1) m + (ns_d1 1 M1 m / m$1 - M1 m / m$1 pow 2) + ns_d1 1 (ns_d1 2 M3) m`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS `ns_d1 2 (\y. ns_d1 2 (M1:real^3->real) y - ns_d1 1 (M3:real^3->real) y) m` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_POLAR_D1_LOCAL THEN EXISTS_TAC `V:real^3->bool` THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC NS_PF_POLAR_D1_SUB THEN ASM_SIMP_TAC[]];
      TRANS_TAC EQ_TRANS `ns_d1 1 (\y. ns_d1 1 (M1:real^3->real) y + M1 y / y$1 + ns_d1 2 (M3:real^3->real) y) m` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_POLAR_D1_LOCAL THEN EXISTS_TAC `V:real^3->bool` THEN ASM_SIMP_TAC[];
        ALL_TAC] THEN
      W(fun (asl,w) -> MP_TAC(ISPECL [`ns_d1 1 (M1:real^3->real)`;
                                       `\y:real^3. (M1:real^3->real) y / y$1 + ns_d1 2 (M3:real^3->real) y`;
                                       `m:real^3`; `1`] NS_PF_POLAR_D1_ADD)) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        MP_TAC(ISPECL [`V:real^3->bool`; `\y:real^3. (M1:real^3->real) y / y$1`; `ns_d1 2 (M3:real^3->real)`]
                      NS_PF_POLAR_LSM_ADD) THEN
        ASM_SIMP_TAC[NS_PF_POLAR_LSM_DIVR] THEN REWRITE_TAC[ETA_AX] THEN SIMP_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      W(fun (asl,w) -> MP_TAC(ISPECL [`\y:real^3. (M1:real^3->real) y / y$1`; `ns_d1 2 (M3:real^3->real)`;
                                       `m:real^3`; `1`] NS_PF_POLAR_D1_ADD)) THEN
      REWRITE_TAC[ETA_AX] THEN ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC NS_PF_POLAR_LSM_DIVR THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`M1:real^3->real`; `m:real^3`; `1`] NS_PF_POLAR_D1_DIVR) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`V:real^3->bool`; `M3:real^3->real`; `m:real^3`; `1`; `2`] NS_PF_POLAR_D1_SYM) THEN
  ASM_REWRITE_TAC[ARITH] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let NS_PF_STATE_TUBE_DOT_R_INTEGRABLE = prove
 (`!S V (G:real^(3,1)finite_sum->real^3) m.
     ns_pfpol_tube S V /\ smooth_map_on S G /\ m IN V
     ==> (\s. lift(G(ns_pfpol_pol(pastecart m s)) dot ns_pfpol_er(drop(sndcart(pastecart m s)))))
           integrable_on interval[lift(&0),lift(&2 * pi)]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open {w | ns_pfpol_pol w IN (S:real^(3,1)finite_sum->bool)}` ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_pfpol_tube; NS_PF_POLAR_OPEN_TUBE]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {w | ns_pfpol_pol w IN S} (\w. (G:real^(3,1)finite_sum->real^3)(ns_pfpol_pol w))`
  ASSUME_TAC THENL [ASM_MESON_TAC[NS_PF_POLAR_TUBE_SMOOTH]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`;
                 `\w. lift((G:real^(3,1)finite_sum->real^3)(ns_pfpol_pol w) dot ns_pfpol_er(drop(sndcart w)))`;
                 `m:real^3`] NS_PF_POLAR_TUBE_INTEGRABLE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_DOT_OPEN THEN ASM_SIMP_TAC[NS_PF_POLAR_ER_SMOOTH]);;

let NS_PF_STATE_MEAN_RESIDUAL_R = prove
 (`!S V (u:real^(3,1)finite_sum->real^3) (P:real^(3,1)finite_sum->real^1) m.
     ns_pfpol_tube S V /\ smooth_map_on S u /\ smooth_map_on S P /\ m IN V /\
     (!z. z IN S ==> ns_div u z = &0)
     ==> ns_pfpol_ravg (\w. ns_residual (&1) u P (ns_pfpol_pol w) dot ns_pfpol_er(drop(sndcart w))) m =
           ns_d1 3 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1)) m +
           ns_d1 1 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1 * ns_pfpol_cyl u w$1)) m +
           ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1 * ns_pfpol_cyl u w$1) m / m$1 -
           ns_pfpol_ravg (\w. ns_pfpol_cyl u w$2 * ns_pfpol_cyl u w$2) m / m$1 +
           ns_d1 2 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$3 * ns_pfpol_cyl u w$1)) m -
           (ns_d1 1 (ns_d1 1 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1))) m +
            ns_d1 1 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1)) m / m$1 +
            ns_d1 2 (ns_d1 2 (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1))) m -
            ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1) m / m$1 pow 2) +
           ns_d1 1 (ns_pfpol_ravg (\w. drop(P(ns_pfpol_pol w)))) m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open (S:real^(3,1)finite_sum->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_pfpol_tube]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `u:real^(3,1)finite_sum->real^3`;
                 `P:real^(3,1)finite_sum->real^1`] NS_PF_POLAR_RESIDUAL_FIELDS_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                 `m:real^3`] NS_PF_STATE_MEAN_T_R) THEN
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                 `m:real^3`] NS_PF_STATE_MEAN_TRANS_R) THEN
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                 `m:real^3`] NS_PF_STATE_MEAN_LAPL_R) THEN
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `P:real^(3,1)finite_sum->real^1`;
                 `m:real^3`] NS_PF_STATE_MEAN_GRAD_R) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT DISCH_TAC THEN
  let dit g = MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; g; `m:real^3`]
                            NS_PF_STATE_TUBE_DOT_R_INTEGRABLE) THEN ASM_SIMP_TAC[] in
  NS_PF_POLAR_LIN4_TAC
   [`\w. ns_residual (&1) (u:real^(3,1)finite_sum->real^3) (P:real^(3,1)finite_sum->real^1) (ns_pfpol_pol w) dot
         ns_pfpol_er(drop(sndcart w))`;
    `\w. partial_derivative 4 (u:real^(3,1)finite_sum->real^3) (ns_pfpol_pol w) dot ns_pfpol_er(drop(sndcart w))`;
    `\w. vsum(1..3) (\j. (u:real^(3,1)finite_sum->real^3) (ns_pfpol_pol w)$j % partial_derivative j u (ns_pfpol_pol w))
         dot ns_pfpol_er(drop(sndcart w))`;
    `\w. ns_laplacian (u:real^(3,1)finite_sum->real^3) (ns_pfpol_pol w) dot ns_pfpol_er(drop(sndcart w))`;
    `\w. ns_grad (P:real^(3,1)finite_sum->real^1) (ns_pfpol_pol w) dot ns_pfpol_er(drop(sndcart w))`;
    `&1`; `&1`; `--(&1)`; `&1`] THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ns_residual; DOT_LADD; DOT_LSUB; DOT_LMUL] THEN REAL_ARITH_TAC;
      dit `partial_derivative 4 (u:real^(3,1)finite_sum->real^3)`;
      dit `\z. vsum(1..3) (\j. (u:real^(3,1)finite_sum->real^3) z$j % partial_derivative j u z)`;
      dit `ns_laplacian (u:real^(3,1)finite_sum->real^3)`;
      dit `ns_grad (P:real^(3,1)finite_sum->real^1)`];
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f3: local forms of the chart-term conversion (generic). The      *)
(* global NS_PF_POLAR_CHART_TERM needs smoothness on the whole chart region; *)
(* the mean fields are smooth only on ns_creg, so the conversion is restated *)
(* on arbitrary open sets S5 (chart), U3 (meridional) and X3 (chart base     *)
(* points along the graph).                                                  *)
(* ========================================================================= *)

let NS_PF_STATE_GRAPH_DERIV1_LOC = prove
 (`!h n (a:real^2) (F1:real^(3,2)finite_sum->real^1) (phi:real^3->real) c
    (X3:real^3->bool) (U3:real^3->bool) x i.
     open X3 /\ open U3 /\ smooth_map_on U3 (lift o phi) /\
     (!x. x IN X3 ==> ns_unchart h n x IN U3 /\
                      F1(ns_pfpol_gr h n a x) = lift(c * phi(ns_unchart h n x))) /\
     x IN X3
     ==> partial_derivative i (\x. F1(ns_pfpol_gr h n a x)) x =
         c % partial_derivative i (\x. lift(phi(ns_unchart h n x))) x`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `partial_derivative i (\x. c % lift((phi:real^3->real)(ns_unchart h n x))) x` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `X3:real^3->bool` THEN
    ASM_SIMP_TAC[LIFT_CMUL];
    MATCH_MP_TAC PARTIAL_DERIVATIVE_CMUL THEN
    SUBGOAL_THEN `(\x. lift((phi:real^3->real)(ns_unchart h n x))) = (lift o phi) o ns_unchart h n`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN REWRITE_TAC[NS_PF_POLAR_UNCHART_PD] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `U3:real^3->bool` THEN ASM_SIMP_TAC[]]);;

let NS_PF_STATE_CHART_TERM_LOC = prove
 (`!h n (a:real^2) (F1:real^(3,2)finite_sum->real^1) (phi:real^3->real) c
    (S5:real^(3,2)finite_sum->bool) (U3:real^3->bool) (X3:real^3->bool) (x0:real^3).
     open S5 /\ (!p. p IN S5 ==> &0 < (fstcart p)$1) /\ smooth_map_on S5 F1 /\
     open U3 /\ smooth_map_on U3 (lift o phi) /\ open X3 /\
     (!x. x IN X3 ==> &0 < x$1 /\ ns_pfpol_gr h n a x IN S5 /\ ns_unchart h n x IN U3 /\
                      F1(ns_pfpol_gr h n a x) = lift(c * phi(ns_unchart h n x))) /\
     x0 IN X3
     ==> drop(ns_cop_r h n F1 (ns_pfpol_gr h n a x0)) = c * sqrt(ns_bQ n) * ns_d1 1 phi (ns_unchart h n x0) /\
         drop(ns_cop_z h n F1 (ns_pfpol_gr h n a x0)) =
           c * (ns_beps h n * ns_bQ n rpow ns_dexp h) * ns_d1 2 phi (ns_unchart h n x0) /\
         drop(ns_cop_t h n F1 (ns_pfpol_gr h n a x0)) =
           c * (ns_beps h n * ns_bQ n) * ns_d1 3 phi (ns_unchart h n x0) /\
         drop(ns_cop_r h n (ns_cop_r h n F1) (ns_pfpol_gr h n a x0)) =
           c * ns_bQ n * ns_d1 1 (ns_d1 1 phi) (ns_unchart h n x0) /\
         drop(ns_cop_z h n (ns_cop_z h n F1) (ns_pfpol_gr h n a x0)) =
           c * (ns_beps h n * ns_bQ n rpow ns_dexp h) pow 2 * ns_d1 2 (ns_d1 2 phi) (ns_unchart h n x0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!(G:real^(3,2)finite_sum->real^1) x. smooth_map_on S5 G /\ x IN X3
                ==> G differentiable (at (ns_pfpol_gr h n a x))` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `S5:real^(3,2)finite_sum->bool` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!(psi:real^3->real) x. smooth_map_on U3 (lift o psi) /\ x IN X3
                ==> (lift o psi) differentiable (at (ns_unchart h n x))` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `U3:real^3->bool` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S5:real^(3,2)finite_sum->bool`; `h:real`; `n:num`; `F1:real^(3,2)finite_sum->real^1`]
                NS_PF_POLAR_COP_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on U3 (lift o ns_d1 1 (phi:real^3->real)) /\
                smooth_map_on U3 (lift o ns_d1 2 (phi:real^3->real))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_PF_POLAR_D1_SMOOTH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:real^3. x IN X3
       ==> ns_cop_r h n F1 (ns_pfpol_gr h n a x) = lift((c * sqrt(ns_bQ n)) * ns_d1 1 phi (ns_unchart h n x)) /\
           ns_cop_z h n F1 (ns_pfpol_gr h n a x) =
             lift((c * (ns_beps h n * ns_bQ n rpow ns_dexp h)) * ns_d1 2 phi (ns_unchart h n x)) /\
           ns_cop_t h n F1 (ns_pfpol_gr h n a x) = lift(c * (ns_beps h n * ns_bQ n) * ns_d1 3 phi (ns_unchart h n x))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real`; `n:num`; `a:real^2`; `F1:real^(3,2)finite_sum->real^1`; `x:real^3`]
                  NS_PF_POLAR_GR_CHAIN) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (SUBST1_TAC o SYM) (CONJUNCTS_THEN (SUBST1_TAC o SYM))) THEN
    MP_TAC(GEN `i:num` (ISPECL [`h:real`; `n:num`; `a:real^2`; `F1:real^(3,2)finite_sum->real^1`; `phi:real^3->real`;
                   `c:real`; `X3:real^3->bool`; `U3:real^3->bool`; `x:real^3`; `i:num`]
                   NS_PF_STATE_GRAPH_DERIV1_LOC)) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPECL [`h:real`; `n:num`; `phi:real^3->real`; `x:real^3`] NS_PF_POLAR_UNCHART_D1) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL; LIFT_DROP] THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `drop(ns_cop_r h n (ns_cop_r h n F1) (ns_pfpol_gr h n a x0)) =
                c * ns_bQ n * ns_d1 1 (ns_d1 1 phi) (ns_unchart h n x0) /\
                drop(ns_cop_z h n (ns_cop_z h n F1) (ns_pfpol_gr h n a x0)) =
                c * (ns_beps h n * ns_bQ n rpow ns_dexp h) pow 2 * ns_d1 2 (ns_d1 2 phi) (ns_unchart h n x0)`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
   [MP_TAC(ISPECL [`h:real`; `n:num`; `a:real^2`; `ns_cop_r h n (F1:real^(3,2)finite_sum->real^1)`;
                   `x0:real^3`] NS_PF_POLAR_GR_CHAIN) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN
    MP_TAC(ISPECL [`h:real`; `n:num`; `a:real^2`; `ns_cop_r h n (F1:real^(3,2)finite_sum->real^1)`;
                   `ns_d1 1 (phi:real^3->real)`; `c * sqrt(ns_bQ n)`; `X3:real^3->bool`; `U3:real^3->bool`;
                   `x0:real^3`; `1`] NS_PF_STATE_GRAPH_DERIV1_LOC) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`h:real`; `n:num`; `ns_d1 1 (phi:real^3->real)`; `x0:real^3`] NS_PF_POLAR_UNCHART_D1) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[DROP_CMUL] THEN
    SUBGOAL_THEN `sqrt(ns_bQ n) * sqrt(ns_bQ n) = ns_bQ n` MP_TAC THENL
     [REWRITE_TAC[GSYM REAL_POW_2] THEN MATCH_MP_TAC SQRT_POW_2 THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
      REWRITE_TAC[NS_PF_POLAR_BQ_POS];
      CONV_TAC REAL_RING];
    MP_TAC(ISPECL [`h:real`; `n:num`; `a:real^2`; `ns_cop_z h n (F1:real^(3,2)finite_sum->real^1)`;
                   `x0:real^3`] NS_PF_POLAR_GR_CHAIN) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1 o CONJUNCT2) THEN
    MP_TAC(ISPECL [`h:real`; `n:num`; `a:real^2`; `ns_cop_z h n (F1:real^(3,2)finite_sum->real^1)`;
                   `ns_d1 2 (phi:real^3->real)`; `c * (ns_beps h n * ns_bQ n rpow ns_dexp h)`;
                   `X3:real^3->bool`; `U3:real^3->bool`; `x0:real^3`; `2`] NS_PF_STATE_GRAPH_DERIV1_LOC) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`h:real`; `n:num`; `ns_d1 2 (phi:real^3->real)`; `x0:real^3`] NS_PF_POLAR_UNCHART_D1) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[DROP_CMUL] THEN CONV_TAC REAL_RING];
    ASM_SIMP_TAC[LIFT_DROP] THEN REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f4: local smoothness of chart readings (generic).  For lifted    *)
(* fields smooth on {w | fstcart w IN D} (D open) and an open set X3 of      *)
(* chart base points whose polar circles lie in D, the readings ns_ccyl,     *)
(* angular means ns_cmean and covariances are smooth over X3 (local forms of *)
(* NS_PF_POLAR_CCYL6/THMEAN5/CMEAN5/COV5_SMOOTH).                            *)
(* ========================================================================= *)

let NS_PF_STATE_OPEN_FST5 = prove
 (`!X3:real^3->bool. open X3 ==> open {q:real^(3,2)finite_sum | fstcart q IN X3}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  ASM_SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART]);;

let NS_PF_STATE_OPEN_FST6 = prove
 (`!X3:real^3->bool. open X3 ==> open {w:real^((3,2)finite_sum,1)finite_sum | fstcart(fstcart w) IN X3}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{w:real^((3,2)finite_sum,1)finite_sum | fstcart(fstcart w) IN X3} =
                {w | fstcart w IN {q:real^(3,2)finite_sum | fstcart q IN X3}}` SUBST1_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  ASM_SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART; NS_PF_STATE_OPEN_FST5]);;

let NS_PF_STATE_OPEN_FSTD = prove
 (`!D:real^(3,1)finite_sum->bool. open D ==> open {w:real^((3,1)finite_sum,2)finite_sum | fstcart w IN D}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  ASM_SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART]);;

let NS_PF_STATE_CCYL6_LOC = prove
 (`!h n b (V:real^(3,1)finite_sum->real^2->real^3) D X3.
     open D /\ open X3 /\
     (!x. x IN X3 ==> &0 < x$1 /\ &0 < x$3 /\
                      !s. ns_pfpol_pol(pastecart (ns_unchart h n x) s) IN D) /\
     smooth_map_on {w | fstcart w IN D} (\w. V (fstcart w) (sndcart w))
     ==> smooth_map_on {w:real^((3,2)finite_sum,1)finite_sum | fstcart(fstcart w) IN X3}
                       (\w. ns_ccyl h n b V (fstcart w) (drop(sndcart w)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `N6 = {w:real^((3,2)finite_sum,1)finite_sum | fstcart(fstcart w) IN X3}` THEN
  ABBREV_TAC `Ga = \w:real^((3,2)finite_sum,1)finite_sum.
                     pastecart (ns_pfpol_pol(pastecart (ns_unchart h n (fstcart(fstcart w))) (sndcart w)))
                               (ns_Jipow (ns_clev h n) (sndcart(fstcart w)))` THEN
  SUBGOAL_THEN `open (N6:real^((3,2)finite_sum,1)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "N6" THEN ASM_SIMP_TAC[NS_PF_STATE_OPEN_FST6]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC `\w:real^((3,2)finite_sum,1)finite_sum.
                ns_bQ n rpow b %
                vector[(\w. (V:real^(3,1)finite_sum->real^2->real^3) (fstcart w) (sndcart w)) (Ga w) dot
                         ns_pfpol_er(drop(sndcart w));
                       (\w. V (fstcart w) (sndcart w)) (Ga w) dot ns_pfpol_eth(drop(sndcart w));
                       (\w. V (fstcart w) (sndcart w)) (Ga w)$3]:real^3` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXPAND_TAC "N6" THEN EXPAND_TAC "Ga" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[ns_ccyl; LET_DEF; LET_END_DEF; NS_PF_POLAR_CPOINT_POL; FSTCART_PASTECART; SNDCART_PASTECART] THEN
    MP_TAC(ISPECL [`ns_unchart h n (fstcart(fstcart(x:real^((3,2)finite_sum,1)finite_sum)))`;
                   `drop(sndcart(x:real^((3,2)finite_sum,1)finite_sum))`] NS_PF_POLAR_ER_POL) THEN
    ANTS_TAC THENL
     [MP_TAC(SPECL [`h:real`; `n:num`; `fstcart(fstcart(x:real^((3,2)finite_sum,1)finite_sum))`]
             NS_PF_POLAR_UNCHART_N3) THEN ASM_SIMP_TAC[];
      SIMP_TAC[LIFT_DROP]];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `smooth_map_on (N6:real^((3,2)finite_sum,1)finite_sum->bool)
                  ((\w. (V:real^(3,1)finite_sum->real^2->real^3) (fstcart w) (sndcart w)) o
                   (Ga:real^((3,2)finite_sum,1)finite_sum->real^((3,1)finite_sum,2)finite_sum))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
    EXISTS_TAC `{w:real^((3,1)finite_sum,2)finite_sum | fstcart w IN D}` THEN
    ASM_SIMP_TAC[NS_PF_STATE_OPEN_FSTD] THEN CONJ_TAC THENL
     [EXPAND_TAC "N6" THEN EXPAND_TAC "Ga" THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; FSTCART_PASTECART] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^((3,2)finite_sum,1)finite_sum)` THEN
      EXPAND_TAC "Ga" THEN REWRITE_TAC[SUBSET_UNIV; NS_PF_POLAR_GAMMA_SMOOTH]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `N6:real^((3,2)finite_sum,1)finite_sum->bool` NS_PF_POLAR_FRAME_SMOOTH_GEN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_POLAR_SMOOTH_VECTOR3 THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[o_DEF]) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_DOT_OPEN] THEN
  MP_TAC(ISPECL [`N6:real^((3,2)finite_sum,1)finite_sum->bool`;
                 `\x. (V:real^(3,1)finite_sum->real^2->real^3) (fstcart ((Ga:real^((3,2)finite_sum,1)finite_sum->real^((3,1)finite_sum,2)finite_sum) x)) (sndcart (Ga x))`;
                 `3`] SMOOTH_MAP_ON_LIFT_COMPONENT) THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_STATE_THMEAN5_LOC = prove
 (`!(G:real^(3,2)finite_sum->real->real^N) X3.
     open X3 /\
     smooth_map_on {w:real^((3,2)finite_sum,1)finite_sum | fstcart(fstcart w) IN X3}
                   (\w. G (fstcart w) (drop(sndcart w)))
     ==> smooth_map_on {q:real^(3,2)finite_sum | fstcart q IN X3} (ns_thmean G)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_thmean (G:real^(3,2)finite_sum->real->real^N) =
                (\q. inv(&2 * pi) %
                     integral (interval[lift(&0),lift(&2 * pi)])
                       (\s. (\w. G (fstcart w) (drop(sndcart w))) (pastecart q s)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_thmean; FSTCART_PASTECART; SNDCART_PASTECART]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_SIMP_TAC[NS_PF_STATE_OPEN_FST5] THEN
  MP_TAC(ISPECL [`{q:real^(3,2)finite_sum | fstcart q IN X3}`;
                 `{w:real^((3,2)finite_sum,1)finite_sum | fstcart(fstcart w) IN X3}`;
                 `lift(&0)`; `lift(&2 * pi)`;
                 `\w:real^((3,2)finite_sum,1)finite_sum. (G:real^(3,2)finite_sum->real->real^N) (fstcart w) (drop(sndcart w))`]
                NS_PARAM_INTEGRAL_SMOOTH) THEN
  ASM_SIMP_TAC[NS_PF_STATE_OPEN_FST5; NS_PF_STATE_OPEN_FST6] THEN
  ANTS_TAC THENL [SIMP_TAC[IN_ELIM_THM; FSTCART_PASTECART]; SIMP_TAC[]]);;

let NS_PF_STATE_CMEAN5_LOC = prove
 (`!h n b (V:real^(3,1)finite_sum->real^2->real^3) D X3.
     open D /\ open X3 /\
     (!x. x IN X3 ==> &0 < x$1 /\ &0 < x$3 /\
                      !s. ns_pfpol_pol(pastecart (ns_unchart h n x) s) IN D) /\
     smooth_map_on {w | fstcart w IN D} (\w. V (fstcart w) (sndcart w))
     ==> smooth_map_on {q:real^(3,2)finite_sum | fstcart q IN X3} (ns_cmean h n b V)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_cmean h n b (V:real^(3,1)finite_sum->real^2->real^3) = ns_thmean (ns_ccyl h n b V)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_cmean]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_STATE_THMEAN5_LOC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_STATE_CCYL6_LOC THEN EXISTS_TAC `D:real^(3,1)finite_sum->bool` THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_STATE_COV5_LOC = prove
 (`!h n b (V:real^(3,1)finite_sum->real^2->real^3) D X3 i j.
     open D /\ open X3 /\
     (!x. x IN X3 ==> &0 < x$1 /\ &0 < x$3 /\
                      !s. ns_pfpol_pol(pastecart (ns_unchart h n x) s) IN D) /\
     smooth_map_on {w | fstcart w IN D} (\w. V (fstcart w) (sndcart w))
     ==> smooth_map_on {q:real^(3,2)finite_sum | fstcart q IN X3}
           (ns_thmean (\q th. lift((ns_ccyl h n b V q th - ns_cmean h n b V q)$i *
                                   (ns_ccyl h n b V q th - ns_cmean h n b V q)$j)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_STATE_THMEAN5_LOC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `smooth_map_on {w:real^((3,2)finite_sum,1)finite_sum | fstcart(fstcart w) IN X3}
      (\w. ns_ccyl h n b (V:real^(3,1)finite_sum->real^2->real^3) (fstcart w) (drop(sndcart w)) -
           ns_cmean h n b V (fstcart w))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_SIMP_TAC[NS_PF_STATE_OPEN_FST6] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_STATE_CCYL6_LOC THEN EXISTS_TAC `D:real^(3,1)finite_sum->bool` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `(\w:real^((3,2)finite_sum,1)finite_sum. ns_cmean h n b (V:real^(3,1)finite_sum->real^2->real^3) (fstcart w)) =
                  ns_cmean h n b V o fstcart` SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
    EXISTS_TAC `{q:real^(3,2)finite_sum | fstcart q IN X3}` THEN
    ASM_SIMP_TAC[NS_PF_STATE_OPEN_FST5; NS_PF_STATE_OPEN_FST6] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN SIMP_TAC[];
      MATCH_MP_TAC NS_PF_POLAR_SMOOTH_LINEAR THEN ASM_SIMP_TAC[NS_PF_STATE_OPEN_FST6; LINEAR_FSTCART];
      MATCH_MP_TAC NS_PF_STATE_CMEAN5_LOC THEN EXISTS_TAC `D:real^(3,1)finite_sum->bool` THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_POLAR_SMOOTH_MUL THEN ASM_SIMP_TAC[NS_PF_STATE_OPEN_FST6] THEN
  CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_SIMP_TAC[NS_PF_STATE_OPEN_FST6]);;

(* ========================================================================= *)
(* Fragment f5: theta-independence for the base.  The curl of a field with  *)
(* theta-independent cylindrical components has theta-independent           *)
(* cylindrical components; the base velocity uB = curl AB + BB reads as     *)
(* ns_bcyl on every polar circle; the radial derivative of a rotation-      *)
(* invariant scalar is the meridional d/dr; the angular mean of the base    *)
(* stress divergence (no radial part).                                       *)
(* ========================================================================= *)

let NS_PF_STATE_CYL_ADD = prove
 (`!(u:real^(3,1)finite_sum->real^3) v w.
     ns_pfpol_cyl (\z. u z + v z) w = ns_pfpol_cyl u w + ns_pfpol_cyl v w`,
  REWRITE_TAC[ns_pfpol_cyl; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT; DOT_LADD]);;

let NS_PF_STATE_CURL_TI = prove
 (`!(u:real^(3,1)finite_sum->real^3) (m:real^3) s.
     smooth_map_on {z | drop(sndcart z) < &1} u /\
     (!m s. &0 < m$1 /\ m$3 < &1
            ==> ns_pfpol_cyl u (pastecart m s) = ns_pfpol_cyl u (pastecart m (lift(&0)))) /\
     &0 < m$1 /\ m$3 < &1
     ==> ns_pfpol_cyl (ns_curl u) (pastecart m s) = ns_pfpol_cyl (ns_curl u) (pastecart m (lift(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!w:real^(3,1)finite_sum. fstcart w = m
                  ==> (u:real^(3,1)finite_sum->real^3) differentiable (at (ns_pfpol_pol w))`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
    ASM_REWRITE_TAC[NS_PF_SB_OPEN_T1; IN_ELIM_THM; NS_PF_POLAR_POL_COMPONENTS];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:real^(3,1)finite_sum->real^3) differentiable (at (ns_pfpol_pol (pastecart m s))) /\
                u differentiable (at (ns_pfpol_pol (pastecart m (lift(&0))))) /\ ~((m:real^3)$1 = &0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[FSTCART_PASTECART];
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[FSTCART_PASTECART];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) (pastecart m s) =
                ns_pfpol_cyl u (pastecart m (lift(&0)))` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`m:real^3`; `s:real^1`] o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w i k. (w = pastecart m s \/ w = pastecart m (lift(&0))) /\ 1 <= k /\ k <= 3
            ==> ns_pfpol_cd (u:real^(3,1)finite_sum->real^3) 4 k w = &0 /\
                (1 <= i /\ i <= 3 ==> ns_pfpol_cd u i k w = ns_pfpol_cd u i k (pastecart m (lift(&0))))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`u:real^(3,1)finite_sum->real^3`; `w:real^(3,1)finite_sum`; `i:num`; `k:num`]
                  NS_PF_STATE_TI_CD) THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_pfpol_cd (u:real^(3,1)finite_sum->real^3) 4 3 (pastecart m s) = &0 /\
    ns_pfpol_cd u 4 3 (pastecart m (lift(&0))) = &0 /\
    ns_pfpol_cd u 4 1 (pastecart m s) = &0 /\
    ns_pfpol_cd u 4 1 (pastecart m (lift(&0))) = &0 /\
    ns_pfpol_cd u 2 2 (pastecart m s) = ns_pfpol_cd u 2 2 (pastecart m (lift(&0))) /\
    ns_pfpol_cd u 2 1 (pastecart m s) = ns_pfpol_cd u 2 1 (pastecart m (lift(&0))) /\
    ns_pfpol_cd u 1 3 (pastecart m s) = ns_pfpol_cd u 1 3 (pastecart m (lift(&0))) /\
    ns_pfpol_cd u 1 2 (pastecart m s) = ns_pfpol_cd u 1 2 (pastecart m (lift(&0)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM(fun th ->
      MP_TAC(SPECL [`pastecart (m:real^3) (s:real^1)`; `1`; `3`] th) THEN
      MP_TAC(SPECL [`pastecart (m:real^3) (lift(&0))`; `1`; `3`] th) THEN
      MP_TAC(SPECL [`pastecart (m:real^3) (s:real^1)`; `1`; `1`] th) THEN
      MP_TAC(SPECL [`pastecart (m:real^3) (lift(&0))`; `1`; `1`] th) THEN
      MP_TAC(SPECL [`pastecart (m:real^3) (s:real^1)`; `2`; `2`] th) THEN
      MP_TAC(SPECL [`pastecart (m:real^3) (s:real^1)`; `2`; `1`] th) THEN
      MP_TAC(SPECL [`pastecart (m:real^3) (s:real^1)`; `1`; `3`] th) THEN
      MP_TAC(SPECL [`pastecart (m:real^3) (s:real^1)`; `1`; `2`] th)) THEN
    REWRITE_TAC[ARITH] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`u:real^(3,1)finite_sum->real^3`; `pastecart (m:real^3) (s:real^1)`] NS_PF_POLAR_K_CURL) THEN
  MP_TAC(ISPECL [`u:real^(3,1)finite_sum->real^3`; `pastecart (m:real^3) (lift(&0))`] NS_PF_POLAR_K_CURL) THEN
  ASM_REWRITE_TAC[FSTCART_PASTECART] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; NS_PF_POLAR_CYL_COMPONENTS] THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_STATE_CYL_AT0 = prove
 (`!(u:real^(3,1)finite_sum->real^3) (m:real^3).
     ns_pfpol_cyl u (pastecart m (lift(&0))) =
     u(pastecart (vector[m$1; &0; m$2]:real^3) (lift(m$3)))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_pfpol_cyl; ns_pfpol_pol; ns_pfpol_er; ns_pfpol_eth; FSTCART_PASTECART; SNDCART_PASTECART;
              LIFT_DROP; COS_0; SIN_0; REAL_MUL_RID; REAL_MUL_RZERO] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; DOT_3] THEN REAL_ARITH_TAC);;

let NS_PF_STATE_POL_AT0 = prove
 (`!m:real^3. ns_pfpol_pol(pastecart m (lift(&0))) = pastecart (vector[m$1; &0; m$2]:real^3) (lift(m$3))`,
  REWRITE_TAC[ns_pfpol_pol; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP; COS_0; SIN_0;
              REAL_MUL_RID; REAL_MUL_RZERO]);;

let NS_PF_STATE_BASE_CYL = prove
 (`!(c:ns69ctx) (m:real^3) s.
     ns69_fixed c /\ &0 < m$1 /\ m$3 < &1
     ==> ns_pfpol_cyl (ns69_uB c) (pastecart m s) = ns_bcyl c m`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_STATE_BASE_FACTS) THEN
  SUBGOAL_THEN `ns_pfpol_cyl (ns69_uB c) (pastecart m (lift(&0))) = ns_bcyl c m` ASSUME_TAC THENL
   [REWRITE_TAC[NS_PF_STATE_CYL_AT0; ns_bcyl]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `ns69_uB c = (\z. ns_curl (ns69_AB c) z + ns69_BB c z)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns69_uB]; ALL_TAC] THEN
  REWRITE_TAC[NS_PF_STATE_CYL_ADD; ETA_AX] THEN BINOP_TAC THENL
   [MATCH_MP_TAC NS_PF_STATE_CURL_TI THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC NS_PF_STATE_CYL_ROT_INV THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_STATE_CYL_ROT_INV THEN ASM_SIMP_TAC[]]);;

let NS_PF_STATE_RADIAL_D_TI = prove
 (`!(G:real^(3,1)finite_sum->real^1) (m:real^3) s.
     smooth_map_on {z | drop(sndcart z) < &1} G /\
     (!cc ss z. cc pow 2 + ss pow 2 = &1 /\ drop(sndcart z) < &1 ==> G(ns_rot cc ss z) = G z) /\
     &0 < m$1 /\ m$3 < &1
     ==> ns_radial_d G (ns_pfpol_pol(pastecart m s)) =
         ns_d1 1 (\m. drop(G(ns_pfpol_pol(pastecart m (lift(&0)))))) m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `g = \m:real^3. (G:real^(3,1)finite_sum->real^1)(ns_pfpol_pol(pastecart m (lift(&0))))` THEN
  SUBGOAL_THEN `smooth_map_on {m:real^3 | &0 < m$1 /\ m$3 < &1} (g:real^3->real^1)` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN
    SUBGOAL_THEN `(\m:real^3. (G:real^(3,1)finite_sum->real^1)(ns_pfpol_pol(pastecart m (lift(&0))))) =
                  (\w. G(ns_pfpol_pol w)) o (\m. pastecart m (lift(&0)))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
    EXISTS_TAC `{w | ns_pfpol_pol w IN {z:real^(3,1)finite_sum | drop(sndcart z) < &1}}` THEN
    ASM_SIMP_TAC[NS_PF_POLAR_OPEN_N3; NS_PF_POLAR_OPEN_TUBE; NS_PF_SB_OPEN_T1; NS_PF_POLAR_POL_COMPOSE_SMOOTH] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; NS_PF_POLAR_POL_COMPONENTS; FSTCART_PASTECART] THEN
      SIMP_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN
      REWRITE_TAC[NS_PF_POLAR_OPEN_N3; SMOOTH_MAP_ON_CONST] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^3)` THEN
      REWRITE_TAC[SUBSET_UNIV; SMOOTH_MAP_ON_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:real^3->real^1) differentiable (at m)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `{m:real^3 | &0 < m$1 /\ m$3 < &1}` THEN
    ASM_REWRITE_TAC[NS_PF_POLAR_OPEN_N3; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(G:real^(3,1)finite_sum->real^1) differentiable (at (ns_pfpol_pol(pastecart (m:real^3) (s:real^1))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
    ASM_REWRITE_TAC[NS_PF_SB_OPEN_T1; IN_ELIM_THM; NS_PF_POLAR_POL_COMPONENTS; FSTCART_PASTECART];
    ALL_TAC] THEN
  SUBGOAL_THEN `partial_derivative 1 (\w. (G:real^(3,1)finite_sum->real^1)(ns_pfpol_pol w)) (pastecart (m:real^3) (s:real^1)) =
                partial_derivative 1 ((g:real^3->real^1) o fstcart) (pastecart (m:real^3) (s:real^1))` ASSUME_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `{w:real^(3,1)finite_sum | &0 < (fstcart w)$1 /\ (fstcart w)$3 < &1}` THEN
    ASM_REWRITE_TAC[NS_PF_STATE_OPEN_WP; IN_ELIM_THM; o_THM; FSTCART_PASTECART] THEN
    EXPAND_TAC "g" THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`G:real^(3,1)finite_sum->real^1`; `fstcart(y:real^(3,1)finite_sum)`;
                   `sndcart(y:real^(3,1)finite_sum)`] NS_PF_STATE_SCALAR_ROT_INV) THEN
    ASM_REWRITE_TAC[PASTECART_FST_SND];
    ALL_TAC] THEN
  SUBGOAL_THEN `partial_derivative 1 ((g:real^3->real^1) o fstcart) (pastecart (m:real^3) (s:real^1)) =
                partial_derivative 1 g m` ASSUME_TAC THENL
   [ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CHAIN; DIFFERENTIABLE_LINEAR; LINEAR_FSTCART; FSTCART_PASTECART;
                 PARTIAL_DERIVATIVE_LINEAR] THEN
    SIMP_TAC[NS_SIM_BASIS_SPACE; ARITH; partial_derivative];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:real^(3,1)finite_sum->real^1`; `pastecart (m:real^3) (s:real^1)`] NS_PF_POLAR_POL_INV) THEN
  ASM_REWRITE_TAC[FSTCART_PASTECART] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  REWRITE_TAC[ns_radial_d; ns_d1] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `lift o (\m:real^3. drop((G:real^(3,1)finite_sum->real^1)(ns_pfpol_pol(pastecart m (lift(&0)))))) =
                (g:real^3->real^1)` SUBST1_TAC THENL
   [EXPAND_TAC "g" THEN REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  REWRITE_TAC[NS_PF_POLAR_POL_COMPONENTS; FSTCART_PASTECART; SNDCART_PASTECART; DROP_SUB; DROP_ADD;
              DROP_CMUL] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `th = drop(s:real^1)` THEN
  SUBGOAL_THEN `sqrt(((m:real^3)$1 * cos th) pow 2 + (m$1 * sin th) pow 2) = m$1` SUBST1_TAC THENL
   [SUBGOAL_THEN `((m:real^3)$1 * cos th) pow 2 + (m$1 * sin th) pow 2 = m$1 pow 2` SUBST1_TAC THENL
     [MP_TAC(SPEC `th:real` SIN_CIRCLE) THEN CONV_TAC REAL_RING;
      MATCH_MP_TAC POW_2_SQRT THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPEC `th:real` SIN_CIRCLE) THEN
  UNDISCH_TAC `&0 < (m:real^3)$1` THEN CONV_TAC REAL_FIELD);;

let NS_PF_STATE_RAVG_CONST = prove
 (`!k (m:real^3). ns_pfpol_ravg (\w:real^(3,1)finite_sum. k) m = k`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`\w:real^(3,1)finite_sum. &1`; `k:real`; `m:real^3`] NS_PF_POLAR_RAVG_CMUL) THEN
  REWRITE_TAC[NS_PF_POLAR_RAVG_ONE; REAL_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[INTEGRABLE_CONST]);;

let NS_PF_STATE_STRESS_POINT = prove
 (`!(c:ns69ctx) (m:real^3) s.
     ns69_fixed c /\ &0 < m$1 /\ m$3 < &1
     ==> ns_stress_div (ns69_Tth c) (ns69_Tz c) (ns_pfpol_pol(pastecart m s)) dot ns_pfpol_er(drop s) = &0 /\
         ns_stress_div (ns69_Tth c) (ns69_Tz c) (ns_pfpol_pol(pastecart m s)) dot ns_pfpol_eth(drop s) =
           --(ns_d1 1 (\m. drop(ns69_Tth c (ns_pfpol_pol(pastecart m (lift(&0)))))) m +
              &2 * drop(ns69_Tth c (ns_pfpol_pol(pastecart m (lift(&0))))) / m$1) /\
         ns_stress_div (ns69_Tth c) (ns69_Tz c) (ns_pfpol_pol(pastecart m s))$3 =
           --(ns_d1 1 (\m. drop(ns69_Tz c (ns_pfpol_pol(pastecart m (lift(&0)))))) m +
              drop(ns69_Tz c (ns_pfpol_pol(pastecart m (lift(&0))))) / m$1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_STATE_BASE_FACTS) THEN
  MP_TAC(ISPECL [`ns69_Tth c`; `m:real^3`; `s:real^1`] NS_PF_STATE_RADIAL_D_TI) THEN
  MP_TAC(ISPECL [`ns69_Tz c`; `m:real^3`; `s:real^1`] NS_PF_STATE_RADIAL_D_TI) THEN
  MP_TAC(ISPECL [`ns69_Tth c`; `m:real^3`; `s:real^1`] NS_PF_STATE_SCALAR_ROT_INV) THEN
  MP_TAC(ISPECL [`ns69_Tz c`; `m:real^3`; `s:real^1`] NS_PF_STATE_SCALAR_ROT_INV) THEN
  ASM_SIMP_TAC[] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[ns_stress_div] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[NS_PF_POLAR_POL_COMPONENTS; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  ABBREV_TAC `th = drop(s:real^1)` THEN
  SUBGOAL_THEN `sqrt(((m:real^3)$1 * cos th) pow 2 + (m$1 * sin th) pow 2) = m$1` SUBST1_TAC THENL
   [SUBGOAL_THEN `((m:real^3)$1 * cos th) pow 2 + (m$1 * sin th) pow 2 = m$1 pow 2` SUBST1_TAC THENL
     [MP_TAC(SPEC `th:real` SIN_CIRCLE) THEN CONV_TAC REAL_RING;
      MATCH_MP_TAC POW_2_SQRT THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pfpol_er; ns_pfpol_eth; DOT_3; VECTOR_3; VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT;
              VECTOR_NEG_COMPONENT; DOT_LSUB; DOT_LMUL; DOT_LNEG] THEN
  MP_TAC(SPEC `th:real` SIN_CIRCLE) THEN
  UNDISCH_TAC `&0 < (m:real^3)$1` THEN CONV_TAC REAL_FIELD);;

(* ========================================================================= *)
(* Fragment f6: angular selection for wave fields. Integer modes average to  *)
(* zero; rotating a point about the axis fixes the label set and the lifted  *)
(* chart point and multiplies e^(i k m Phi) by e^(i N t), N = m              *)
(* rnz(...) a nonzero integer; hence the angular mean of the wave pressure   *)
(* vanishes. The lemmas ANGULAR_HAS .. LABS_AT_FINITE are copied, renamed,   *)
(* from fragment f5 of ns_pf_cycle_core.ml; KMPHASE_ROT is restated with     *)
(* NS_PF_SB_KMPHASE_SPLIT.                                                   *)
(* ========================================================================= *)

let NS_PF_STATE_ANGULAR_HAS = prove
 (`!N. integer N /\ ~(N = &0)
       ==> ((\s:real^1. cexp(ii * Cx(N * drop s))) has_integral Cx(&0))
           (interval[lift(&0),lift(&2 * pi)])`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(ii * Cx N = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_ENTIRE; II_NZ; CX_INJ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&0) = (\s:real^1. cexp(ii * Cx(N * drop s)) / (ii * Cx N)) (lift(&2 * pi)) -
             (\s:real^1. cexp(ii * Cx(N * drop s)) / (ii * Cx N)) (lift(&0))`
  SUBST1_TAC THENL
   [REWRITE_TAC[LIFT_DROP; REAL_MUL_RZERO; COMPLEX_MUL_RZERO; CEXP_0] THEN
    SUBGOAL_THEN `ii * Cx(N * &2 * pi) = Cx(&2 * N * pi) * ii` SUBST1_TAC THENL
     [REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    ASM_SIMP_TAC[CEXP_INTEGER_2PI] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC FUNDAMENTAL_THEOREM_OF_CALCULUS THEN
  REWRITE_TAC[LIFT_DROP] THEN CONJ_TAC THENL [MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
  MP_TAC(INST [`\w. cexp(ii * Cx N * w) / (ii * Cx N)`,`f:complex->complex`;
               `cexp(ii * Cx N * Cx(drop x))`,`f':complex`; `x:real^1`,`a:real^1`]
         HAS_VECTOR_DERIVATIVE_REAL_COMPLEX) THEN
  REWRITE_TAC[CX_MUL; COMPLEX_MUL_ASSOC] THEN ANTS_TAC THENL
   [COMPLEX_DIFF_TAC THEN UNDISCH_TAC `~(ii * Cx N = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[]]);;

let NS_PF_STATE_RE_ANGULAR_HAS = prove
 (`!B N. integer N /\ ~(N = &0)
         ==> ((\s:real^1. lift(Re(B * cexp(ii * Cx(N * drop s))))) has_integral vec 0)
             (interval[lift(&0),lift(&2 * pi)])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `N:real` NS_PF_STATE_ANGULAR_HAS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `B:complex` o MATCH_MP HAS_INTEGRAL_COMPLEX_LMUL) THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  DISCH_THEN(MP_TAC o C CONJ (prove(`linear (\x:complex. lift(x$1))`, REWRITE_TAC[LINEAR_LIFT_COMPONENT]))) THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_INTEGRAL_LINEAR) THEN
  REWRITE_TAC[o_DEF; GSYM RE_DEF; RE_CX; LIFT_NUM]);;

let NS_PF_STATE_RR2_ROT = prove
 (`!c s (z:real^(3,1)finite_sum). c pow 2 + s pow 2 = &1 ==> ns_rr2 (ns_rot c s z) = ns_rr2 z`,
  REWRITE_TAC[ns_rr2; ns_rot; FSTCART_PASTECART; VECTOR_3] THEN CONV_TAC REAL_RING);;

let NS_PF_STATE_MER_ROT = prove
 (`!c s (z:real^(3,1)finite_sum). c pow 2 + s pow 2 = &1 ==> ns_mer (ns_rot c s z) = ns_mer z`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ns_mer; NS_PF_STATE_RR2_ROT] THEN
  REWRITE_TAC[ns_rot; FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_3]);;

let NS_PF_STATE_LPT2_ROT = prove
 (`!h n c s (z:real^(3,1)finite_sum) y.
     c pow 2 + s pow 2 = &1 ==> ns_lpt2 h n (ns_rot c s z) y = ns_lpt2 h n z y`,
  SIMP_TAC[ns_lpt2; NS_PF_STATE_MER_ROT]);;

let NS_PF_STATE_LABS_AT_ROT = prove
 (`!(c:ns69ctx) (g:ns69geo) cc ss (z:real^(3,1)finite_sum) y.
     cc pow 2 + ss pow 2 = &1 ==> ns_labs_at c g (ns_rot cc ss z) y = ns_labs_at c g z y`,
  SIMP_TAC[ns_labs_at; NS_PF_STATE_LPT2_ROT]);;

let NS_PF_STATE_ROT_COMPLEX = prove
 (`!(z:real^(3,1)finite_sum) t.
     complex(fstcart (ns_rot (cos t) (sin t) z)$1, fstcart (ns_rot (cos t) (sin t) z)$2) =
     cexp(ii * Cx t) * complex(fstcart z$1, fstcart z$2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_rot; FSTCART_PASTECART; VECTOR_3] THEN
  REWRITE_TAC[COMPLEX_TRAD; CEXP_EULER; GSYM CX_COS; GSYM CX_SIN; CX_SUB; CX_ADD; CX_MUL] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING);;

let NS_PF_STATE_ANGLE_ROT = prove
 (`!(z:real^(3,1)finite_sum) t N.
     &0 < ns_rr2 z /\ integer N
     ==> cexp(ii * Cx(N * ns_angle (ns_rot (cos t) (sin t) z))) =
         cexp(ii * Cx(N * (ns_angle z + t)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_angle; NS_PF_STATE_ROT_COMPLEX] THEN
  ABBREV_TAC `w = complex(fstcart (z:real^(3,1)finite_sum)$1, fstcart z$2)` THEN
  SUBGOAL_THEN `~(w = Cx(&0))` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[COMPLEX_EQ; RE; IM; RE_CX; IM_CX] THEN
    DISCH_TAC THEN UNDISCH_TAC `&0 < ns_rr2 (z:real^(3,1)finite_sum)` THEN
    ASM_REWRITE_TAC[ns_rr2] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `u = cexp(ii * Cx t) * w` THEN
  SUBGOAL_THEN `norm(u:complex) = norm(w:complex)` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[COMPLEX_NORM_MUL; NORM_CEXP_II; REAL_MUL_LID]; ALL_TAC] THEN
  SUBGOAL_THEN `cexp(ii * Cx(Arg u)) = cexp(ii * Cx(Arg w + t))` ASSUME_TAC THENL
   [MP_TAC(SPEC `u:complex` ARG) THEN MP_TAC(SPEC `w:complex` ARG) THEN
    DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
                         MP_TAC(last(CONJUNCTS th))) THEN
    SUBGOAL_THEN `~(Cx(norm(w:complex)) = Cx(&0))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; NORM_EQ_0; COMPLEX_VEC_0]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CX_ADD; COMPLEX_ADD_LDISTRIB; CEXP_ADD] THEN
    UNDISCH_TAC `cexp(ii * Cx t) * w = (u:complex)` THEN
    UNDISCH_TAC `~(Cx(norm(w:complex)) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `?n. integer n /\ Arg u = (Arg w + t) + &2 * n * pi` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `ii * Cx(Arg u - (Arg w + t))` CEXP_EQ_1) THEN
    SUBGOAL_THEN `cexp(ii * Cx(Arg u - (Arg w + t))) = Cx(&1)` SUBST1_TAC THENL
     [REWRITE_TAC[CX_SUB; COMPLEX_SUB_LDISTRIB; CEXP_SUB] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC COMPLEX_DIV_REFL THEN REWRITE_TAC[CEXP_NZ];
      ALL_TAC] THEN
    REWRITE_TAC[RE_MUL_II; IM_MUL_II; RE_CX; IM_CX] THEN STRIP_TAC THEN
    EXISTS_TAC `n:real` THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_ARITH `N * ((a + t) + &2 * n * pi) = N * (a + t) + &2 * (N * n) * pi`] THEN
  REWRITE_TAC[CX_ADD; COMPLEX_ADD_LDISTRIB; CEXP_ADD] THEN
  SUBGOAL_THEN `ii * Cx(&2 * (N * n) * pi) = Cx(&2 * (N * n) * pi) * ii` SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_MUL_SYM]; ALL_TAC] THEN
  ASM_SIMP_TAC[CEXP_INTEGER_2PI; INTEGER_CLOSED; COMPLEX_MUL_RID]);;

let NS_PF_STATE_LABS_AT_FINITE = prove
 (`!(c:ns69ctx) (g:ns69geo) (z:real^(3,1)finite_sum) (y:real^2).
     ns69_fixed c /\ 1 <= ns69g_n0 g ==> FINITE (ns_labs_at c g z y)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  ASM_CASES_TAC `drop(sndcart (z:real^(3,1)finite_sum)) < &1` THENL
   [ASM_CASES_TAC `&0 < ns_qq (ns69_h c) z` THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{lab | lab IN ns_labels c g /\ ns_qq (ns69_h c) z / &8 < ns_bQ (ns_lband lab)}` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_SB_LABELS_NEAR_FINITE THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC NS_PF_SB_LABS_AT_NEAR THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{}:num#(int#int#int)#bool->bool` THEN
    REWRITE_TAC[FINITE_EMPTY; SUBSET; NOT_IN_EMPTY; ns_labs_at; IN_ELIM_THM; ns_Edom] THEN
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN ASM_SIMP_TAC[NS_PF_SB_LPT2_LDOM] THEN
    MP_TAC(SPEC `ns_lband lab` NS_PF_LABELS_BQ_POS) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{}:num#(int#int#int)#bool->bool` THEN
  REWRITE_TAC[FINITE_EMPTY; SUBSET; NOT_IN_EMPTY; ns_labs_at; IN_ELIM_THM; ns_Edom] THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
  REWRITE_TAC[ns_ldom; IN_ELIM_THM; ns_cdom; ns_lpt2; FSTCART_PASTECART; ns_chart; ns_mer; VECTOR_3] THEN
  STRIP_TAC THEN
  UNDISCH_TAC `&0 < (&1 - drop(sndcart (z:real^(3,1)finite_sum))) / ns_bQ (ns_lband lab)` THEN
  SIMP_TAC[REAL_LT_RDIV_EQ; NS_PF_LABELS_BQ_POS] THEN ASM_REAL_ARITH_TAC);;

(* The integer mode of a harmonic: nonzero for m <> 0.                      *)
let NS_PF_STATE_RNZ_NZ = prove
 (`!y. ~(ns_rnz y = &0)`,
  GEN_TAC THEN REWRITE_TAC[ns_rnz] THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  REAL_ARITH_TAC);;

let NS_PF_STATE_AINT_NZ = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int). ~(m = &0) ==> ~(ns_pf_sb_aint c g us lab m = &0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_pf_sb_aint; REAL_ENTIRE; NS_PF_STATE_RNZ_NZ] THEN
  UNDISCH_TAC `~(m:int = &0)` THEN REWRITE_TAC[int_eq; int_of_num_th]);;

let NS_PF_STATE_KMPHASE_ROT = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int) (z:real^(3,1)finite_sum) (y:real^2) t.
     &0 < ns_rr2 z
     ==> cexp(ii * Cx(ns_kmphase c g us lab m (ns_rot (cos t) (sin t) z) y)) =
         cexp(ii * Cx(ns_kmphase c g us lab m z y)) *
         cexp(ii * Cx(ns_pf_sb_aint c g us lab m * t))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `cos t pow 2 + sin t pow 2 = &1` ASSUME_TAC THENL
   [MESON_TAC[SIN_CIRCLE; REAL_ADD_SYM]; ALL_TAC] THEN
  REWRITE_TAC[NS_PF_SB_KMPHASE_SPLIT] THEN ASM_SIMP_TAC[NS_PF_STATE_LPT2_ROT] THEN
  REWRITE_TAC[CX_ADD; COMPLEX_ADD_LDISTRIB; CEXP_ADD] THEN
  MP_TAC(SPECL [`z:real^(3,1)finite_sum`; `t:real`; `ns_pf_sb_aint c g us lab m`] NS_PF_STATE_ANGLE_ROT) THEN
  ASM_REWRITE_TAC[NS_PF_SB_AINT_INTEGER] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[REAL_ADD_LDISTRIB; CX_ADD; COMPLEX_ADD_LDISTRIB; CEXP_ADD] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

(* ========================================================================= *)
(* Fragment f7: the angular mean of the wave pressure along a polar circle  *)
(* vanishes (nonzero harmonics; finitely many labels at a point).           *)
(* ========================================================================= *)

let NS_PF_STATE_HAS_INTEGRAL_VSUM_0 = prove
 (`!(f:A->real^1->real^N) (s:real^1->bool) (t:A->bool).
     FINITE t /\ (!a. a IN t ==> (f a has_integral vec 0) s)
     ==> ((\x. vsum t (\a. f a x)) has_integral vec 0) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(INST [`\a:A. vec 0:real^N`,`i:A->real^N`]
          (ISPECL [`f:A->real^1->real^N`; `s:real^1->bool`; `t:A->bool`] HAS_INTEGRAL_VSUM)) THEN
  ASM_REWRITE_TAC[VSUM_0]);;

let NS_PF_STATE_HAS_INTEGRAL_CMUL_0 = prove
 (`!(f:real^1->real^N) (s:real^1->bool) r.
     (f has_integral vec 0) s ==> ((\x. r % f x) has_integral vec 0) s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `r:real` o MATCH_MP HAS_INTEGRAL_CMUL) THEN
  REWRITE_TAC[VECTOR_MUL_RZERO]);;

let NS_PF_STATE_POL_ROT_S = prove
 (`!(m:real^3) (s:real^1).
     ns_pfpol_pol(pastecart m s) =
     ns_rot (cos(drop s)) (sin(drop s)) (ns_pfpol_pol(pastecart m (lift(&0))))`,
  REPEAT GEN_TAC THEN MP_TAC(SPECL [`m:real^3`; `drop(s:real^1)`] NS_PF_STATE_POL_ROT) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_PF_STATE_ROT_CIRCLE = prove
 (`!s:real^1. cos(drop s) pow 2 + sin(drop s) pow 2 = &1`,
  MESON_TAC[SIN_CIRCLE; REAL_ADD_SYM]);;

let NS_PF_STATE_RR2_POL0 = prove
 (`!m:real^3. &0 < m$1 ==> &0 < ns_rr2 (ns_pfpol_pol(pastecart m (lift(&0))))`,
  SIMP_TAC[NS_PF_POLAR_POL_RR2; FSTCART_PASTECART; REAL_POW_LT]);;

let NS_PF_STATE_WAVE_PR_MEAN0 = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) (m:real^3) (y:real^2).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ FINITE Hs /\ ~(&0 IN Hs) /\ &0 < m$1
     ==> ns_pfpol_ravg (\w. drop(ns_wave_pr c g us Hs wpr (ns_pfpol_pol w) y)) m = &0`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `z0 = ns_pfpol_pol(pastecart (m:real^3) (lift(&0)))` THEN
  SUBGOAL_THEN `&0 < ns_rr2 (z0:real^(3,1)finite_sum)` ASSUME_TAC THENL
   [EXPAND_TAC "z0" THEN ASM_SIMP_TAC[NS_PF_STATE_RR2_POL0]; ALL_TAC] THEN
  REWRITE_TAC[ns_pfpol_ravg; ns_pfpol_avg] THEN
  SUBGOAL_THEN
   `((\s. lift(drop(ns_wave_pr c g us Hs wpr (ns_pfpol_pol (pastecart (m:real^3) s)) y)))
     has_integral vec 0) (interval[lift(&0),lift(&2 * pi)])`
  (fun th -> REWRITE_TAC[MATCH_MP INTEGRAL_UNIQUE th; VECTOR_MUL_RZERO; DROP_VEC]) THEN
  MATCH_MP_TAC HAS_INTEGRAL_EQ THEN
  EXISTS_TAC
   `\s:real^1. vsum (ns_labs_at c g z0 y)
       (\lab. ns_bQ (ns_lband lab) rpow (--(&2 * ns_aexp (ns69_h c))) %
              vsum Hs (\m'. lift(Re((wpr lab m' (ns_lpt2 (ns69_h c) (ns_lband lab) z0 y) *
                                     cexp(ii * Cx(ns_kmphase c g us lab m' z0 y))) *
                                    cexp(ii * Cx(ns_pf_sb_aint c g us lab m' * drop s))))))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN
    REWRITE_TAC[LIFT_DROP] THEN
    SUBGOAL_THEN `ns_pfpol_pol(pastecart (m:real^3) s) = ns_rot (cos(drop s)) (sin(drop s)) z0`
    SUBST1_TAC THENL [EXPAND_TAC "z0" THEN MATCH_ACCEPT_TAC NS_PF_STATE_POL_ROT_S; ALL_TAC] THEN
    REWRITE_TAC[ns_wave_pr] THEN
    SIMP_TAC[NS_PF_STATE_LABS_AT_ROT; NS_PF_STATE_LPT2_ROT; NS_PF_STATE_ROT_CIRCLE] THEN
    ASM_SIMP_TAC[NS_PF_STATE_KMPHASE_ROT] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `z0:real^(3,1)finite_sum`; `y:real^2`] NS_PF_STATE_LABS_AT_FINITE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[LIFT_SUM; o_DEF; LIFT_CMUL; COMPLEX_MUL_ASSOC];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_STATE_HAS_INTEGRAL_VSUM_0 THEN
  ASM_SIMP_TAC[NS_PF_STATE_LABS_AT_FINITE] THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_PF_STATE_HAS_INTEGRAL_CMUL_0 THEN
  MATCH_MP_TAC NS_PF_STATE_HAS_INTEGRAL_VSUM_0 THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `mm:int` THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_PF_STATE_RE_ANGULAR_HAS THEN
  REWRITE_TAC[NS_PF_SB_AINT_INTEGER] THEN MATCH_MP_TAC NS_PF_STATE_AINT_NZ THEN
  ASM_MESON_TAC[]);;

(* ========================================================================= *)
(* Fragment f8: the regularity domain of a state.  The mean fields are       *)
(* smooth on ns_creg = {p | fstcart p IN R3}; physically this is             *)
(* D = local domain q < 4 Q_n0 off the axis; in band-n chart variables       *)
(* X3.  Every chart point of ldom for n >= n0 lies in X3, and the polar      *)
(* circles over R3 lie in D.                                                 *)
(* ========================================================================= *)

let ns_pfst_qb = new_definition `ns_pfst_qb (g:ns69geo) = &4 * ns_bQ (ns69g_n0 g)`;;

let ns_pfst_R3 = new_definition
 `ns_pfst_R3 (c:ns69ctx) (g:ns69geo) =
    {m:real^3 | &0 < m$1 /\ m$3 < &1 /\ ns_q (ns69_h c) (m$2) (&1 - m$3) < ns_pfst_qb g}`;;

let ns_pfst_D = new_definition
 `ns_pfst_D (c:ns69ctx) (g:ns69geo) =
    {z:real^(3,1)finite_sum | z IN ns_local_domain (ns69_h c) (ns_pfst_qb g) /\ &0 < ns_rr2 z}`;;

let ns_pfst_X3 = new_definition
 `ns_pfst_X3 (c:ns69ctx) (g:ns69geo) n =
    {x:real^3 | &0 < x$1 /\ &0 < x$3 /\ ns_unchart (ns69_h c) n x IN ns_pfst_R3 c g}`;;

let NS_PF_STATE_CREG_R3 = prove
 (`!(c:ns69ctx) (g:ns69geo). ns_creg c g = {p:real^(3,2)finite_sum | fstcart p IN ns_pfst_R3 c g}`,
  REWRITE_TAC[ns_creg; ns_pfst_R3; ns_pfst_qb; EXTENSION; IN_ELIM_THM]);;

let NS_PF_STATE_D_MER = prove
 (`!(c:ns69ctx) (g:ns69geo) (z:real^(3,1)finite_sum).
     z IN ns_pfst_D c g <=> &0 < ns_rr2 z /\ ns_mer z IN ns_pfst_R3 c g`,
  REWRITE_TAC[ns_pfst_D; ns_pfst_R3; IN_ELIM_THM; ns_local_domain; ns_mer; VECTOR_3; ns_qq; SQRT_LT_0] THEN
  MESON_TAC[]);;

let NS_PF_STATE_OPEN_D = prove
 (`!(c:ns69ctx) (g:ns69geo). ns69_fixed c ==> open (ns_pfst_D c g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfst_D] THEN MATCH_MP_TAC NS_PF_SB_OPEN_DOM_OFFAXIS THEN
  ASM_MESON_TAC[NS_PF_SB_FIXED_H]);;

let NS_PF_STATE_POL_D = prove
 (`!(c:ns69ctx) (g:ns69geo) (m:real^3) s.
     m IN ns_pfst_R3 c g ==> ns_pfpol_pol(pastecart m s) IN ns_pfst_D c g`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < (m:real^3)$1` ASSUME_TAC THENL
   [UNDISCH_TAC `(m:real^3) IN ns_pfst_R3 c g` THEN SIMP_TAC[ns_pfst_R3; IN_ELIM_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_STATE_D_MER; NS_PF_POLAR_MER_POL; NS_PF_POLAR_POL_RR2; FSTCART_PASTECART; REAL_POW_LT]);;

let NS_PF_STATE_POL0_CONT = prove
 (`!m:real^3. (\m:real^3. ns_pfpol_pol(pastecart m (lift(&0)))) continuous (at m)`,
  GEN_TAC THEN MATCH_MP_TAC DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^3)` THEN
  REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN
  SUBGOAL_THEN `(\m:real^3. ns_pfpol_pol(pastecart m (lift(&0)))) = ns_pfpol_pol o (\m. pastecart m (lift(&0)))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
  REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV; NS_PF_POLAR_POL_SMOOTH] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN REWRITE_TAC[OPEN_UNIV; SMOOTH_MAP_ON_CONST; SMOOTH_MAP_ON_ID]);;

let NS_PF_STATE_OPEN_R3 = prove
 (`!(c:ns69ctx) (g:ns69geo). ns69_fixed c ==> open (ns_pfst_R3 c g)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_pfst_R3 c g =
                {m:real^3 | m$1 > &0} INTER
                {m | (\m:real^3. ns_pfpol_pol(pastecart m (lift(&0)))) m IN ns_pfst_D c g}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt] THEN X_GEN_TAC `m:real^3` THEN
    EQ_TAC THENL
     [DISCH_TAC THEN CONJ_TAC THENL
       [UNDISCH_TAC `(m:real^3) IN ns_pfst_R3 c g` THEN SIMP_TAC[ns_pfst_R3; IN_ELIM_THM];
        ASM_SIMP_TAC[NS_PF_STATE_POL_D]];
      STRIP_TAC THEN UNDISCH_TAC `ns_pfpol_pol(pastecart (m:real^3) (lift(&0))) IN ns_pfst_D c g` THEN
      ASM_SIMP_TAC[NS_PF_STATE_D_MER; NS_PF_POLAR_MER_POL]];
    ALL_TAC] THEN
  MATCH_MP_TAC OPEN_INTER THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN ASM_SIMP_TAC[NS_PF_STATE_OPEN_D] THEN
  REWRITE_TAC[NS_PF_STATE_POL0_CONT]);;

let NS_PF_STATE_CHART_UNCHART = prove
 (`!h n (x:real^3). ns_chart h n (ns_unchart h n x) = x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_chart; ns_unchart; VECTOR_3; CART_EQ; DIMINDEX_3; FORALL_3] THEN
  MP_TAC(SPEC `n:num` NS_PF_POLAR_BQ_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < sqrt(ns_bQ n) /\ &0 < ns_bQ n rpow ns_dexp h` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; RPOW_POS_LT]; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_FIELD);;

let NS_PF_STATE_UNCHART_CONT = prove
 (`!h n (x:real^3). (ns_unchart h n) continuous (at x)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
  REWRITE_TAC[NS_PF_POLAR_UNCHART_PD]);;

let NS_PF_STATE_OPEN_X3 = prove
 (`!(c:ns69ctx) (g:ns69geo) n. ns69_fixed c ==> open (ns_pfst_X3 c g n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_pfst_X3 c g n =
                ({x:real^3 | x$1 > &0} INTER {x | x$3 > &0}) INTER
                {x | ns_unchart (ns69_h c) n x IN ns_pfst_R3 c g}`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_pfst_X3; EXTENSION; IN_INTER; IN_ELIM_THM; real_gt; CONJ_ASSOC]; ALL_TAC] THEN
  MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC THENL
   [MATCH_MP_TAC OPEN_INTER THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN ASM_SIMP_TAC[NS_PF_STATE_OPEN_R3] THEN
  REWRITE_TAC[ETA_AX; NS_PF_STATE_UNCHART_CONT]);;

let NS_PF_STATE_X3_PROPS = prove
 (`!(c:ns69ctx) (g:ns69geo) n x.
     x IN ns_pfst_X3 c g n
     ==> &0 < x$1 /\ &0 < x$3 /\ ns_unchart (ns69_h c) n x IN ns_pfst_R3 c g /\
         !s. ns_pfpol_pol(pastecart (ns_unchart (ns69_h c) n x) s) IN ns_pfst_D c g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pfst_X3; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NS_PF_STATE_POL_D]);;

let NS_PF_STATE_BQ_MONO = prove
 (`!m n. m <= n ==> ns_bQ n <= ns_bQ m`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bQ] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
  CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NS_PF_STATE_CDOM_X3 = prove
 (`!(c:ns69ctx) (g:ns69geo) n x.
     ns69_fixed c /\ ns69g_n0 g <= n /\ x IN ns_cdom (ns69_h c) ==> x IN ns_pfst_X3 c g n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  UNDISCH_TAC `x IN ns_cdom (ns69_h c)` THEN REWRITE_TAC[ns_cdom; IN_ELIM_THM] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pfst_X3; ns_pfst_R3; IN_ELIM_THM; ns_pfst_qb] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`ns69_h c`; `n:num`; `x:real^3`] NS_PF_POLAR_UNCHART_N3) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ns_q (ns69_h c) (ns_unchart (ns69_h c) n x$2) (&1 - ns_unchart (ns69_h c) n x$3) =
                ns_bQ n * ns_qs (ns69_h c) x` SUBST1_TAC THENL
   [MP_TAC(SPECL [`ns69_h c`; `n:num`; `ns_pfpol_pol(pastecart (ns_unchart (ns69_h c) n x) (lift(&0)))`]
                 NS_PF_SB_QS_CHART) THEN
    ASM_SIMP_TAC[NS_PF_POLAR_MER_POL; NS_PF_STATE_CHART_UNCHART; NS_PF_POLAR_POL_COMPONENTS;
                 FSTCART_PASTECART] THEN
    REWRITE_TAC[ns_qq; NS_PF_POLAR_POL_COMPONENTS; FSTCART_PASTECART] THEN
    MP_TAC(SPEC `n:num` NS_PF_POLAR_BQ_POS) THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPEC `n:num` NS_PF_POLAR_BQ_POS) THEN
  MP_TAC(SPECL [`ns69g_n0 g`; `n:num`] NS_PF_STATE_BQ_MONO) THEN ASM_REWRITE_TAC[] THEN
  REPEAT DISCH_TAC THEN
  MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `ns_bQ n * &4` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[];
    ASM_REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f9: smoothness of the lifted state fields (potential, velocity, *)
(* pressure) on {w | fstcart w IN D}, and of their torus shifts and         *)
(* physical restrictions on D.                                               *)
(* ========================================================================= *)

let NS_PF_STATE_OPEN_OD = prove
 (`!(c:ns69ctx) (g:ns69geo). ns69_fixed c ==> open {w:real^((3,1)finite_sum,2)finite_sum | fstcart w IN ns_pfst_D c g}`,
  SIMP_TAC[NS_PF_STATE_OPEN_FSTD; NS_PF_STATE_OPEN_D]);;

let NS_PF_STATE_OD_SB = prove
 (`!(c:ns69ctx) (g:ns69geo).
     {w:real^((3,1)finite_sum,2)finite_sum | fstcart w IN ns_pfst_D c g} =
     {w | &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) (ns_pfst_qb g)}`,
  REWRITE_TAC[ns_pfst_D; EXTENSION; IN_ELIM_THM] THEN MESON_TAC[]);;

let NS_PF_STATE_D_RR2 = prove
 (`!(c:ns69ctx) (g:ns69geo) z. z IN ns_pfst_D c g ==> &0 < ns_rr2 z /\ drop(sndcart z) < &1`,
  SIMP_TAC[ns_pfst_D; IN_ELIM_THM; ns_local_domain]);;

let NS_PF_STATE_OPEN_CREG = prove
 (`!(c:ns69ctx) (g:ns69geo). ns69_fixed c ==> open (ns_creg c g)`,
  SIMP_TAC[NS_PF_STATE_CREG_R3; NS_PF_STATE_OPEN_FST5; NS_PF_STATE_OPEN_R3]);;

let NS_PF_STATE_MERLIFT_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) (G:real^(3,2)finite_sum->real^N).
     ns69_fixed c /\ smooth_map_on (ns_creg c g) G
     ==> smooth_map_on {w | fstcart w IN ns_pfst_D c g}
                       (\w:real^((3,1)finite_sum,2)finite_sum. G(pastecart (ns_mer(fstcart w)) (sndcart w)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\w:real^((3,1)finite_sum,2)finite_sum. (G:real^(3,2)finite_sum->real^N)
                   (pastecart (ns_mer(fstcart w)) (sndcart w))) =
                G o (\w. pastecart (ns_mer(fstcart w)) (sndcart w))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_creg c g` THEN
  ASM_SIMP_TAC[NS_PF_STATE_OPEN_OD; NS_PF_STATE_OPEN_CREG] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; NS_PF_STATE_CREG_R3; FSTCART_PASTECART] THEN
    SIMP_TAC[NS_PF_STATE_D_MER];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN ASM_SIMP_TAC[NS_PF_STATE_OPEN_OD] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `(\w:real^((3,1)finite_sum,2)finite_sum. ns_mer(fstcart w)) = ns_mer o fstcart` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < ns_rr2 z}` THEN
    ASM_SIMP_TAC[NS_PF_STATE_OPEN_OD; NS_FL_OPEN_RR2_POS; NS_PF_POLAR_MER_SMOOTH] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[NS_PF_STATE_D_RR2];
      MATCH_MP_TAC NS_PF_POLAR_SMOOTH_LINEAR THEN ASM_SIMP_TAC[NS_PF_STATE_OPEN_OD; LINEAR_FSTCART]];
    MATCH_MP_TAC NS_PF_POLAR_SMOOTH_LINEAR THEN ASM_SIMP_TAC[NS_PF_STATE_OPEN_OD; LINEAR_SNDCART]]);;

let NS_PF_STATE_FSTLIFT_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) (F1:real^(3,1)finite_sum->real^N) s.
     ns69_fixed c /\ open s /\ ns_pfst_D c g SUBSET s /\ smooth_map_on s F1
     ==> smooth_map_on {w | fstcart w IN ns_pfst_D c g}
                       (\w:real^((3,1)finite_sum,2)finite_sum. F1(fstcart w))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\w:real^((3,1)finite_sum,2)finite_sum. (F1:real^(3,1)finite_sum->real^N)(fstcart w)) =
                F1 o fstcart` SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
  ASM_SIMP_TAC[NS_PF_STATE_OPEN_OD] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM SET_TAC[];
    MATCH_MP_TAC NS_PF_POLAR_SMOOTH_LINEAR THEN ASM_SIMP_TAC[NS_PF_STATE_OPEN_OD; LINEAR_FSTCART]]);;

let NS_PF_STATE_D_T1 = prove
 (`!(c:ns69ctx) (g:ns69geo). ns_pfst_D c g SUBSET {z:real^(3,1)finite_sum | drop(sndcart z) < &1}`,
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[NS_PF_STATE_D_RR2]);;

let NS_PF_STATE_D_RR2SET = prove
 (`!(c:ns69ctx) (g:ns69geo). ns_pfst_D c g SUBSET {z:real^(3,1)finite_sum | &0 < ns_rr2 z}`,
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[NS_PF_STATE_D_RR2]);;

let NS_PF_STATE_ETHLIFT_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) (G:real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ smooth_map_on (ns_creg c g) G
     ==> smooth_map_on {w | fstcart w IN ns_pfst_D c g}
           (\w:real^((3,1)finite_sum,2)finite_sum.
                drop(G(pastecart (ns_mer(fstcart w)) (sndcart w))) % ns_eth(fstcart(fstcart w)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
  ASM_SIMP_TAC[NS_PF_STATE_OPEN_OD; NS_PF_STATE_MERLIFT_SMOOTH] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `\z:real^(3,1)finite_sum. ns_eth(fstcart z)`;
                 `{z:real^(3,1)finite_sum | &0 < ns_rr2 z}`] NS_PF_STATE_FSTLIFT_SMOOTH) THEN
  ASM_REWRITE_TAC[NS_FL_OPEN_RR2_POS; NS_PF_STATE_D_RR2SET; NS_PF_SB_ETH_SMOOTH]);;

let NS_PF_STATE_GCURL_SMOOTH = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^3) s.
     open s /\ (!w. w IN s ==> &0 < ns_rr2 (fstcart w)) /\ smooth_map_on s (\w. U (fstcart w) (sndcart w))
     ==> smooth_map_on s (\w. ns_gcurl h U (fstcart w) (sndcart w))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `s INTER {w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w)} = s`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. smooth_map_on s (\w. ns_gpartial h i (U:real^(3,1)finite_sum->real^2->real^3)
                                           (fstcart w) (sndcart w))` ASSUME_TAC THENL
   [GEN_TAC THEN MP_TAC(ISPECL [`h:real`; `U:real^(3,1)finite_sum->real^2->real^3`; `i:num`;
                                 `s:real^((3,1)finite_sum,2)finite_sum->bool`] NS_PF_GRAPH_GPARTIAL_SMOOTH_ON) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_gcurl] THEN MATCH_MP_TAC NS_PF_POLAR_SMOOTH_VECTOR3 THEN ASM_REWRITE_TAC[LIFT_SUB] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[]);;

let NS_PF_STATE_POT_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm
     ==> smooth_map_on {w | fstcart w IN ns_pfst_D c g}
           (\w:real^((3,1)finite_sum,2)finite_sum. ns_st_pot c g us Hs wpot Psi (fstcart w) (sndcart w))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns69_setup; ns_st_regular; IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (ns_creg c g) (Psi:real^(3,2)finite_sum->real^1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_STATE_BASE_FACTS) THEN
  REWRITE_TAC[ns_st_pot] THEN
  REPEAT(MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[NS_PF_STATE_OPEN_OD] THEN CONJ_TAC) THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns69_AB c`; `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`]
                  NS_PF_STATE_FSTLIFT_SMOOTH) THEN
    ASM_REWRITE_TAC[NS_PF_SB_OPEN_T1; NS_PF_STATE_D_T1];
    REWRITE_TAC[ns_wave_pot; NS_PF_STATE_OD_SB] THEN MATCH_MP_TAC NS_PF_SB_WAVE_FIELD_LIFT_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `&0`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_STATE_ETHLIFT_SMOOTH THEN ASM_REWRITE_TAC[]]);;

let NS_PF_STATE_VEL_PR_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm
     ==> smooth_map_on {w | fstcart w IN ns_pfst_D c g}
           (\w:real^((3,1)finite_sum,2)finite_sum. ns_st_vel c g us Hs wpot Psi vth (fstcart w) (sndcart w)) /\
         smooth_map_on {w | fstcart w IN ns_pfst_D c g}
           (\w:real^((3,1)finite_sum,2)finite_sum. ns_st_pr c g us Hs wpr pm (fstcart w) (sndcart w))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NS_PF_STATE_POT_SMOOTH) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ FINITE (Hs:int->bool) /\
                (!m. m IN Hs ==> ns_wcls_cut c g (ns_lenv c g us) (&0)
                                   (\lab. (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m)) /\
                smooth_map_on (ns_creg c g) (vth:real^(3,2)finite_sum->real^1) /\
                smooth_map_on (ns_creg c g) (pm:real^(3,2)finite_sum->real^1)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_st_regular c g us Hs wpot wpr Psi vth pm` THEN
    UNDISCH_TAC `ns69_setup c g us` THEN
    REWRITE_TAC[ns69_setup; ns_st_regular; IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_STATE_BASE_FACTS) THEN
  REWRITE_TAC[ns_st_vel; ns_st_pr] THEN
  CONJ_TAC THEN
  REPEAT(MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[NS_PF_STATE_OPEN_OD] THEN CONJ_TAC) THENL
   [MATCH_MP_TAC NS_PF_STATE_GCURL_SMOOTH THEN ASM_SIMP_TAC[NS_PF_STATE_OPEN_OD; IN_ELIM_THM] THEN
    MESON_TAC[NS_PF_STATE_D_RR2];
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns69_BB c`; `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`]
                  NS_PF_STATE_FSTLIFT_SMOOTH) THEN
    ASM_REWRITE_TAC[NS_PF_SB_OPEN_T1; NS_PF_STATE_D_T1];
    MATCH_MP_TAC NS_PF_STATE_ETHLIFT_SMOOTH THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns69_pB c`; `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`]
                  NS_PF_STATE_FSTLIFT_SMOOTH) THEN
    ASM_REWRITE_TAC[NS_PF_SB_OPEN_T1; NS_PF_STATE_D_T1];
    MATCH_MP_TAC NS_PF_STATE_MERLIFT_SMOOTH THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[NS_PF_STATE_OD_SB] THEN MATCH_MP_TAC NS_PF_SB_WAVE_PR_LIFT_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `&0`] THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Fragment f10: the torus-shifted physical fields of a state.  For a shift  *)
(* a, u_a = phys(V(. + a)) and P_a = phys(P(. + a)) are smooth on D; u_a is *)
(* divergence free on D (curl + base swirl + azimuthal field); the angular  *)
(* mean of P_a is pB plus the mean pressure correction.                      *)
(* ========================================================================= *)

let NS_PF_STATE_SHIFT_OD = prove
 (`!(c:ns69ctx) (g:ns69geo) (a:real^2).
     {w:real^((3,1)finite_sum,2)finite_sum |
        pastecart (fstcart w) (sndcart w + a) IN {w | fstcart w IN ns_pfst_D c g}} =
     {w | fstcart w IN ns_pfst_D c g}`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; FSTCART_PASTECART]);;

let NS_PF_STATE_SHIFTED_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) (V:real^(3,1)finite_sum->real^2->real^N) (a:real^2).
     ns69_fixed c /\ smooth_map_on {w | fstcart w IN ns_pfst_D c g} (\w. V (fstcart w) (sndcart w))
     ==> smooth_map_on {w | fstcart w IN ns_pfst_D c g} (\w. V (fstcart w) (sndcart w + a))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`{w:real^((3,1)finite_sum,2)finite_sum | fstcart w IN ns_pfst_D c g}`;
                 `V:real^(3,1)finite_sum->real^2->real^N`; `a:real^2`] NS_PF_POLAR_SHIFT_SMOOTH) THEN
  ASM_SIMP_TAC[NS_PF_STATE_OPEN_OD; NS_PF_STATE_SHIFT_OD]);;

let NS_PF_STATE_PHYS_D = prove
 (`!(c:ns69ctx) (g:ns69geo) h (a:real^2).
     {x:real^(3,1)finite_sum | &0 < ns_rr2 x /\
        pastecart x (ns_yph h (ns_mer x)) IN {w | fstcart w IN ns_pfst_D c g}} = ns_pfst_D c g`,
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; FSTCART_PASTECART] THEN MESON_TAC[NS_PF_STATE_D_RR2]);;

let NS_PF_STATE_PHYS_SHIFT_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) (V:real^(3,1)finite_sum->real^2->real^N) (a:real^2).
     ns69_fixed c /\ smooth_map_on {w | fstcart w IN ns_pfst_D c g} (\w. V (fstcart w) (sndcart w))
     ==> smooth_map_on (ns_pfst_D c g) (ns_phys (ns69_h c) (\z y. V z (y + a)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns69_h c`; `\z y. (V:real^(3,1)finite_sum->real^2->real^N) z (y + a)`;
                 `{w:real^((3,1)finite_sum,2)finite_sum | fstcart w IN ns_pfst_D c g}`]
                NS_PF_GRAPH_PHYS_SMOOTH_ON) THEN
  ASM_SIMP_TAC[NS_PF_STATE_OPEN_OD; NS_PF_STATE_SHIFTED_SMOOTH; NS_PF_STATE_PHYS_D]);;

let NS_PF_STATE_DIV_LOCAL = prove
 (`!s (u:real^(3,1)finite_sum->real^3) v z.
     open s /\ z IN s /\ (!y. y IN s ==> u y = v y) ==> ns_div u z = ns_div v z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_div] THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_STATE_YPH_M_SMOOTH = prove
 (`!h. smooth_map_on {m:real^3 | &0 < m$1} (\m. ns_yph h m)`,
  GEN_TAC THEN
  SUBGOAL_THEN `open {m:real^3 | &0 < m$1}` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]; ALL_TAC] THEN
  SUBGOAL_THEN `(\m:real^3. ns_yph h m) =
                (\m. drop(lift(m$1 rpow ns_dr h)) % ns_vr + drop(lift(m$3)) % ns_vt)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_yph; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THENL
   [MP_TAC(ISPECL [`{m:real^3 | &0 < m$1}`; `\m:real^3. lift(m$1)`; `ns_dr h`] SMOOTH_MAP_ON_LIFT_RPOW) THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE; LIFT_DROP; IN_ELIM_THM];
    ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE]]);;

let NS_PF_STATE_GRAPHFIELD_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) (G:real^(3,2)finite_sum->real^N) (a:real^2).
     ns69_fixed c /\ smooth_map_on (ns_creg c g) G
     ==> smooth_map_on (ns_pfst_R3 c g) (\m. G(pastecart m (ns_yph (ns69_h c) m + a)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\m:real^3. (G:real^(3,2)finite_sum->real^N)(pastecart m (ns_yph (ns69_h c) m + a))) =
                G o (\m. pastecart m (ns_yph (ns69_h c) m + a))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_creg c g` THEN
  ASM_SIMP_TAC[NS_PF_STATE_OPEN_R3; NS_PF_STATE_OPEN_CREG] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; NS_PF_STATE_CREG_R3; IN_ELIM_THM; FSTCART_PASTECART];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN ASM_SIMP_TAC[NS_PF_STATE_OPEN_R3] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^3)` THEN
    REWRITE_TAC[SUBSET_UNIV; SMOOTH_MAP_ON_ID];
    MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[NS_PF_STATE_OPEN_R3; SMOOTH_MAP_ON_CONST] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{m:real^3 | &0 < m$1}` THEN
    REWRITE_TAC[NS_PF_STATE_YPH_M_SMOOTH] THEN REWRITE_TAC[SUBSET; ns_pfst_R3; IN_ELIM_THM] THEN
    SIMP_TAC[]]);;

let NS_PF_STATE_R3_POS = prove
 (`!(c:ns69ctx) (g:ns69geo) m. m IN ns_pfst_R3 c g ==> &0 < m$1`,
  SIMP_TAC[ns_pfst_R3; IN_ELIM_THM]);;

let NS_PF_STATE_UA_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm (a:real^2) z.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\ z IN ns_pfst_D c g
     ==> ns_phys (ns69_h c) (\z y. ns_st_vel c g us Hs wpot Psi vth z (y + a)) z =
         ns_curl (ns_phys (ns69_h c) (\z y. ns_st_pot c g us Hs wpot Psi z (y + a))) z + ns69_BB c z +
         drop(vth(pastecart (ns_mer z) (ns_yph (ns69_h c) (ns_mer z) + a))) % ns_eth (fstcart z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL NS_PF_STATE_POT_SMOOTH) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < ns_rr2 (z:real^(3,1)finite_sum)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_PF_STATE_D_RR2]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ns69_h c`; `{w:real^((3,1)finite_sum,2)finite_sum | fstcart w IN ns_pfst_D c g}`;
                 `ns_st_pot c g us Hs wpot Psi`; `a:real^2`; `z:real^(3,1)finite_sum`] NS_PF_POLAR_SHIFT_CURL) THEN
  ASM_SIMP_TAC[NS_PF_STATE_OPEN_OD; IN_ELIM_THM; FSTCART_PASTECART] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ns_phys; ns_st_vel]);;

let NS_PF_STATE_UA_DIV = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm (a:real^2) z.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\ z IN ns_pfst_D c g
     ==> ns_div (ns_phys (ns69_h c) (\z y. ns_st_vel c g us Hs wpot Psi vth z (y + a))) z = &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_creg c g) (vth:real^(3,2)finite_sum->real^1)` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_st_regular c g us Hs wpot wpr Psi vth pm` THEN
    REWRITE_TAC[ns_st_regular; IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `A = ns_phys (ns69_h c) (\z y. ns_st_pot c g us Hs wpot Psi z (y + a))` THEN
  ABBREV_TAC `Phi = \m:real^3. (vth:real^(3,2)finite_sum->real^1)(pastecart m (ns_yph (ns69_h c) m + a))` THEN
  SUBGOAL_THEN `smooth_map_on (ns_pfst_D c g) (A:real^(3,1)finite_sum->real^3)` ASSUME_TAC THENL
   [EXPAND_TAC "A" THEN MATCH_MP_TAC NS_PF_STATE_PHYS_SHIFT_SMOOTH THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC_ALL NS_PF_STATE_POT_SMOOTH) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_pfst_R3 c g) (Phi:real^3->real^1)` ASSUME_TAC THENL
   [EXPAND_TAC "Phi" THEN MATCH_MP_TAC NS_PF_STATE_GRAPHFIELD_SMOOTH THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_BASE_FACTS) THEN
  SUBGOAL_THEN `open (ns_pfst_D c g)` ASSUME_TAC THENL [ASM_SIMP_TAC[NS_PF_STATE_OPEN_D]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_pfst_D c g)
                  (\z:real^(3,1)finite_sum. drop((Phi:real^3->real^1)(ns_mer z)) % ns_eth(fstcart z))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `(\z:real^(3,1)finite_sum. (Phi:real^3->real^1)(ns_mer z)) = Phi o ns_mer` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_pfst_R3 c g` THEN
      ASM_SIMP_TAC[NS_PF_STATE_OPEN_R3] THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[NS_PF_STATE_D_MER];
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < ns_rr2 z}` THEN
        REWRITE_TAC[NS_PF_POLAR_MER_SMOOTH; NS_PF_STATE_D_RR2SET]];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < ns_rr2 z}` THEN
      REWRITE_TAC[NS_PF_SB_ETH_SMOOTH; NS_PF_STATE_D_RR2SET]];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_pfst_D c g) (ns69_BB c)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
    ASM_REWRITE_TAC[NS_PF_STATE_D_T1];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_pfst_D c g) (ns_curl (A:real^(3,1)finite_sum->real^3))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_NS_CURL]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ns_div (\z. ns_curl (A:real^(3,1)finite_sum->real^3) z +
                (ns69_BB c z + drop((Phi:real^3->real^1)(ns_mer z)) % ns_eth(fstcart z))) z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_STATE_DIV_LOCAL THEN EXISTS_TAC `ns_pfst_D c g` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                   `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                   `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                   `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                   `pm:real^(3,2)finite_sum->real^1`; `a:real^2`; `y:real^(3,1)finite_sum`] NS_PF_STATE_UA_EQ) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "Phi" THEN
    REWRITE_TAC[VECTOR_ADD_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!f:real^(3,1)finite_sum->real^3. smooth_map_on (ns_pfst_D c g) f ==> f differentiable (at z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `ns_pfst_D c g` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_curl (A:real^(3,1)finite_sum->real^3)`;
                 `\z:real^(3,1)finite_sum. ns69_BB c z + drop((Phi:real^3->real^1)(ns_mer z)) % ns_eth(fstcart z)`;
                 `z:real^(3,1)finite_sum`] NS_PF_SB_DIV_ADD) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[ETA_AX];
    REWRITE_TAC[ETA_AX] THEN DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`ns69_BB c`;
                 `\z:real^(3,1)finite_sum. drop((Phi:real^3->real^1)(ns_mer z)) % ns_eth(fstcart z)`;
                 `z:real^(3,1)finite_sum`] NS_PF_SB_DIV_ADD) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ETA_AX] THEN DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`ns_pfst_D c g`; `A:real^(3,1)finite_sum->real^3`; `z:real^(3,1)finite_sum`] NS_DIV_CURL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `ns_div (ns69_BB c) z = &0` SUBST1_TAC THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `z:real^(3,1)finite_sum`] NS_PF_STATE_D_RR2) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Phi:real^3->real^1`; `ns_pfst_R3 c g`; `z:real^(3,1)finite_sum`] NS_PF_POLAR_AZI_FIELD_DIV) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_PF_STATE_OPEN_R3] THEN REPEAT CONJ_TAC THEN
    ASM_MESON_TAC[NS_PF_STATE_R3_POS; NS_PF_STATE_D_MER];
    DISCH_THEN SUBST1_TAC] THEN
  REAL_ARITH_TAC);;

let NS_PF_STATE_PA_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpr pm (a:real^2) z.
     ns_phys (ns69_h c) (\z y. ns_st_pr c g us Hs wpr pm z (y + a)) z =
     ns69_pB c z + pm(pastecart (ns_mer z) (ns_yph (ns69_h c) (ns_mer z) + a)) +
     ns_wave_pr c g us Hs wpr z (ns_yph (ns69_h c) (ns_mer z) + a)`,
  REWRITE_TAC[ns_phys; ns_st_pr]);;

let NS_PF_STATE_TUBE_DR3 = prove
 (`!(c:ns69ctx) (g:ns69geo). ns69_fixed c ==> ns_pfpol_tube (ns_pfst_D c g) (ns_pfst_R3 c g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfpol_tube] THEN
  ASM_SIMP_TAC[NS_PF_STATE_OPEN_D; NS_PF_STATE_OPEN_R3; NS_PF_STATE_POL_D] THEN
  MESON_TAC[NS_PF_STATE_R3_POS]);;

let NS_PF_STATE_PRESSURE_MEAN = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm (a:real^2) m.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\ m IN ns_pfst_R3 c g
     ==> ns_pfpol_ravg (\w. drop(ns_phys (ns69_h c) (\z y. ns_st_pr c g us Hs wpr pm z (y + a))
                                  (ns_pfpol_pol w))) m =
         drop(ns69_pB c (ns_pfpol_pol(pastecart m (lift(&0))))) +
         drop(pm(pastecart m (ns_yph (ns69_h c) m + a)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ ns_geo_base c g /\ FINITE (Hs:int->bool) /\ ~(&0 IN Hs)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_st_regular c g us Hs wpot wpr Psi vth pm` THEN
    UNDISCH_TAC `ns69_setup c g us` THEN SIMP_TAC[ns69_setup; ns_st_regular];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= ns69g_n0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (m:real^3)$1 /\ m$3 < &1` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(m:real^3) IN ns_pfst_R3 c g` THEN SIMP_TAC[ns_pfst_R3; IN_ELIM_THM]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_STATE_BASE_FACTS) THEN
  ABBREV_TAC `y0 = ns_yph (ns69_h c) m + (a:real^2)` THEN
  TRANS_TAC EQ_TRANS
   `ns_pfpol_ravg (\w. (drop(ns69_pB c (ns_pfpol_pol(pastecart m (lift(&0))))) +
                        drop((pm:real^(3,2)finite_sum->real^1)(pastecart m y0))) +
                       drop(ns_wave_pr c g us Hs wpr (ns_pfpol_pol w) y0)) m` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_POLAR_RAVG_EQ THEN X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN
    REWRITE_TAC[NS_PF_STATE_PA_EQ; DROP_ADD] THEN
    ASM_SIMP_TAC[NS_PF_POLAR_MER_POL] THEN
    MP_TAC(ISPECL [`ns69_pB c`; `m:real^3`; `s:real^1`] NS_PF_STATE_SCALAR_ROT_INV) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\w:real^(3,1)finite_sum. drop(ns69_pB c (ns_pfpol_pol(pastecart m (lift(&0))))) +
                                          drop((pm:real^(3,2)finite_sum->real^1)(pastecart m y0))`;
                 `\w. drop(ns_wave_pr c g us Hs wpr (ns_pfpol_pol w) y0)`; `m:real^3`] NS_PF_POLAR_RAVG_ADD) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[INTEGRABLE_CONST];
      ALL_TAC] THEN
    MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN BETA_TAC THEN
    SUBGOAL_THEN `(\s. lift(drop(ns_wave_pr c g us Hs wpr (ns_pfpol_pol(pastecart (m:real^3) s)) y0))) =
                  (\w. ns_wave_pr c g us Hs wpr (fstcart w) (sndcart w)) o
                  (\s. pastecart (ns_pfpol_pol(pastecart m s)) y0)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP; FSTCART_PASTECART; SNDCART_PASTECART]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
      SUBGOAL_THEN `(\s. ns_pfpol_pol(pastecart (m:real^3) s)) = ns_pfpol_pol o (\s. pastecart m s)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
      REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV; NS_PF_POLAR_POL_SMOOTH] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN REWRITE_TAC[OPEN_UNIV; SMOOTH_MAP_ON_CONST; SMOOTH_MAP_ON_ID];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `{w:real^((3,1)finite_sum,2)finite_sum | fstcart w IN ns_pfst_D c g}` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN REWRITE_TAC[NS_PF_STATE_OD_SB] THEN
      MATCH_MP_TAC NS_PF_SB_WAVE_PR_LIFT_SMOOTH THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `&0`] THEN
      UNDISCH_TAC `ns_st_regular c g us Hs wpot wpr Psi vth pm` THEN
      UNDISCH_TAC `ns69_setup c g us` THEN SIMP_TAC[ns69_setup; ns_st_regular];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; FSTCART_PASTECART] THEN
      ASM_SIMP_TAC[NS_PF_STATE_POL_D]];
    DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `m:real^3`; `y0:real^2`]
                NS_PF_STATE_WAVE_PR_MEAN0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NS_PF_STATE_RAVG_CONST] THEN EXPAND_TAC "y0" THEN REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f11: difference form of the mean identities (generic).  For two  *)
(* divergence-free fields u, v (pressures P, Q) on a polar tube, with v and  *)
(* Q theta-independent (cylindrical components B(m), pressure PB(m)), the    *)
(* angular means of res(u,P) - res(v,Q) in the e_theta, z and e_r rows are   *)
(* expressed through the differences of means M - B, MM - B B, MP - PB.      *)
(* ========================================================================= *)

let NS_PF_STATE_D1_EQ_ON = prove
 (`!V (F1:real^3->real) G m.
     open V /\ m IN V /\ (!y. y IN V ==> F1 y = G y)
     ==> !i j. ns_d1 i F1 m = ns_d1 i G m /\ ns_d1 i (ns_d1 j F1) m = ns_d1 i (ns_d1 j G) m`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC NS_PF_POLAR_D1_LOCAL THEN EXISTS_TAC `V:real^3->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_POLAR_D1_LOCAL THEN EXISTS_TAC `V:real^3->bool` THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_POLAR_D1_LOCAL THEN EXISTS_TAC `V:real^3->bool` THEN
    ASM_REWRITE_TAC[]]);;

let NS_PF_STATE_D1_SUB2 = prove
 (`!V (F1:real^3->real) G m.
     open V /\ m IN V /\ smooth_map_on V (lift o F1) /\ smooth_map_on V (lift o G)
     ==> !i j. ns_d1 i (\y. F1 y - G y) m = ns_d1 i F1 m - ns_d1 i G m /\
         ns_d1 i (ns_d1 j (\y. F1 y - G y)) m = ns_d1 i (ns_d1 j F1) m - ns_d1 i (ns_d1 j G) m`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC NS_PF_POLAR_D1_SUB THEN ASM_MESON_TAC[NS_PF_POLAR_D1_DIFF];
    TRANS_TAC EQ_TRANS `ns_d1 i (\y. ns_d1 j (F1:real^3->real) y - ns_d1 j G y) m` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_POLAR_D1_LOCAL THEN EXISTS_TAC `V:real^3->bool` THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_POLAR_D1_SUB THEN ASM_MESON_TAC[NS_PF_POLAR_D1_DIFF];
      MATCH_MP_TAC NS_PF_POLAR_D1_SUB THEN ASM_MESON_TAC[NS_PF_POLAR_D1_DIFF; NS_PF_POLAR_D1_SMOOTH]]]);;

let NS_PF_STATE_RESIDUAL_SMOOTH = prove
 (`!s (u:real^(3,1)finite_sum->real^3) (P:real^(3,1)finite_sum->real^1).
     open s /\ smooth_map_on s u /\ smooth_map_on s P ==> smooth_map_on s (ns_residual (&1) u P)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`; `u:real^(3,1)finite_sum->real^3`;
                 `P:real^(3,1)finite_sum->real^1`] NS_PF_POLAR_RESIDUAL_FIELDS_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_residual (&1) (u:real^(3,1)finite_sum->real^3) P =
                (\z. (partial_derivative 4 u z + vsum(1..3) (\j. u z$j % partial_derivative j u z)) -
                     &1 % ns_laplacian u z + ns_grad P z)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_residual] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC; ASM_REWRITE_TAC[ETA_AX]] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[ETA_AX];
    MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[ETA_AX]]);;

(* Means of a theta-independent field and of its products.                  *)
let NS_PF_STATE_TI_MEANS = prove
 (`!V (v:real^(3,1)finite_sum->real^3) (Q:real^(3,1)finite_sum->real^1) (B:real^3->real^3) PB y j k.
     (!y s. y IN V ==> ns_pfpol_cyl v (pastecart y s) = B y) /\
     (!y s. y IN V ==> drop(Q(ns_pfpol_pol(pastecart y s))) = PB y) /\ y IN V
     ==> ns_pfpol_ravg (\w. ns_pfpol_cyl v w$k) y = B y$k /\
         ns_pfpol_ravg (\w. ns_pfpol_cyl v w$j * ns_pfpol_cyl v w$k) y = B y$j * B y$k /\
         ns_pfpol_ravg (\w. drop(Q(ns_pfpol_pol w))) y = PB y`,
  REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN `ns_pfpol_ravg (\w. ns_pfpol_cyl (v:real^(3,1)finite_sum->real^3) w$k) y =
                  ns_pfpol_ravg (\w:real^(3,1)finite_sum. (B:real^3->real^3) y$k) y` SUBST1_TAC THENL
     [MATCH_MP_TAC NS_PF_POLAR_RAVG_EQ THEN ASM_SIMP_TAC[]; REWRITE_TAC[NS_PF_STATE_RAVG_CONST]];
    SUBGOAL_THEN `ns_pfpol_ravg (\w. ns_pfpol_cyl (v:real^(3,1)finite_sum->real^3) w$j * ns_pfpol_cyl v w$k) y =
                  ns_pfpol_ravg (\w:real^(3,1)finite_sum. (B:real^3->real^3) y$j * B y$k) y` SUBST1_TAC THENL
     [MATCH_MP_TAC NS_PF_POLAR_RAVG_EQ THEN ASM_SIMP_TAC[]; REWRITE_TAC[NS_PF_STATE_RAVG_CONST]];
    SUBGOAL_THEN `ns_pfpol_ravg (\w. drop((Q:real^(3,1)finite_sum->real^1)(ns_pfpol_pol w))) y =
                  ns_pfpol_ravg (\w:real^(3,1)finite_sum. (PB:real^3->real) y) y` SUBST1_TAC THENL
     [MATCH_MP_TAC NS_PF_POLAR_RAVG_EQ THEN ASM_SIMP_TAC[]; REWRITE_TAC[NS_PF_STATE_RAVG_CONST]]]);;

(* Smoothness of the means used in the difference identities.               *)
let NS_PF_STATE_MEANS_SMOOTH = prove
 (`!S V (u:real^(3,1)finite_sum->real^3) (P:real^(3,1)finite_sum->real^1) (B:real^3->real^3) j k.
     ns_pfpol_tube S V /\ smooth_map_on S u /\ smooth_map_on S P /\ smooth_map_on V B /\
     1 <= j /\ j <= 3 /\ 1 <= k /\ k <= 3
     ==> smooth_map_on V (lift o ns_pfpol_ravg (\w. ns_pfpol_cyl u w$k)) /\
         smooth_map_on V (lift o ns_pfpol_ravg (\w. ns_pfpol_cyl u w$j * ns_pfpol_cyl u w$k)) /\
         smooth_map_on V (lift o ns_pfpol_ravg (\w. drop(P(ns_pfpol_pol w)))) /\
         smooth_map_on V (lift o (\y. B y$k)) /\
         smooth_map_on V (lift o (\y. B y$j * B y$k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open (V:real^3->bool)` ASSUME_TAC THENL [ASM_MESON_TAC[ns_pfpol_tube]; ALL_TAC] THEN
  SUBGOAL_THEN `open (S:real^(3,1)finite_sum->bool)` ASSUME_TAC THENL [ASM_MESON_TAC[ns_pfpol_tube]; ALL_TAC] THEN
  SUBGOAL_THEN `open {w | ns_pfpol_pol w IN (S:real^(3,1)finite_sum->bool)}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_POLAR_OPEN_TUBE]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {w | ns_pfpol_pol w IN S} (\w. lift(ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$k)) /\
                smooth_map_on {w | ns_pfpol_pol w IN S} (\w. lift(ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$j))`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[NS_PF_POLAR_CYL_SMOOTH]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {w | ns_pfpol_pol w IN S}
                  (\w. lift(ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$j * ns_pfpol_cyl u w$k))`
  ASSUME_TAC THENL [MATCH_MP_TAC NS_PF_POLAR_SMOOTH_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_POLAR_RAVG_SMOOTH THEN EXISTS_TAC `S:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_POLAR_RAVG_SMOOTH THEN EXISTS_TAC `S:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_POLAR_RAVG_SMOOTH THEN EXISTS_TAC `S:real^(3,1)finite_sum->bool` THEN
    ASM_REWRITE_TAC[LIFT_DROP; ETA_AX] THEN ASM_MESON_TAC[NS_PF_POLAR_TUBE_SMOOTH];
    REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC NS_PF_POLAR_SMOOTH_MUL THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[]]);;

let NS_PF_STATE_RES_SPLIT = prove
 (`!S V (u:real^(3,1)finite_sum->real^3) (P:real^(3,1)finite_sum->real^1) (v:real^(3,1)finite_sum->real^3)
    (Q:real^(3,1)finite_sum->real^1) m.
     ns_pfpol_tube S V /\ smooth_map_on S u /\ smooth_map_on S P /\ smooth_map_on S v /\ smooth_map_on S Q /\
     m IN V
     ==> ns_pfpol_ravg (\w. (ns_residual (&1) u P (ns_pfpol_pol w) - ns_residual (&1) v Q (ns_pfpol_pol w))
                            dot ns_pfpol_eth(drop(sndcart w))) m =
         ns_pfpol_ravg (\w. ns_residual (&1) u P (ns_pfpol_pol w) dot ns_pfpol_eth(drop(sndcart w))) m -
         ns_pfpol_ravg (\w. ns_residual (&1) v Q (ns_pfpol_pol w) dot ns_pfpol_eth(drop(sndcart w))) m /\
         ns_pfpol_ravg (\w. (ns_residual (&1) u P (ns_pfpol_pol w) - ns_residual (&1) v Q (ns_pfpol_pol w))$3) m =
         ns_pfpol_ravg (\w. ns_residual (&1) u P (ns_pfpol_pol w)$3) m -
         ns_pfpol_ravg (\w. ns_residual (&1) v Q (ns_pfpol_pol w)$3) m /\
         ns_pfpol_ravg (\w. (ns_residual (&1) u P (ns_pfpol_pol w) - ns_residual (&1) v Q (ns_pfpol_pol w))
                            dot ns_pfpol_er(drop(sndcart w))) m =
         ns_pfpol_ravg (\w. ns_residual (&1) u P (ns_pfpol_pol w) dot ns_pfpol_er(drop(sndcart w))) m -
         ns_pfpol_ravg (\w. ns_residual (&1) v Q (ns_pfpol_pol w) dot ns_pfpol_er(drop(sndcart w))) m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open (S:real^(3,1)finite_sum->bool)` ASSUME_TAC THENL [ASM_MESON_TAC[ns_pfpol_tube]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on S (ns_residual (&1) (u:real^(3,1)finite_sum->real^3) P) /\
                smooth_map_on S (ns_residual (&1) (v:real^(3,1)finite_sum->real^3) Q)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_STATE_RESIDUAL_SMOOTH]; ALL_TAC] THEN
  REWRITE_TAC[DOT_LSUB; VECTOR_SUB_COMPONENT] THEN
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`;
                 `ns_residual (&1) (u:real^(3,1)finite_sum->real^3) P`; `m:real^3`] NS_PF_POLAR_TUBE_DOT_INTEGRABLE) THEN
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`;
                 `ns_residual (&1) (v:real^(3,1)finite_sum->real^3) Q`; `m:real^3`] NS_PF_POLAR_TUBE_DOT_INTEGRABLE) THEN
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`;
                 `ns_residual (&1) (u:real^(3,1)finite_sum->real^3) P`; `m:real^3`] NS_PF_STATE_TUBE_DOT_R_INTEGRABLE) THEN
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`;
                 `ns_residual (&1) (v:real^(3,1)finite_sum->real^3) Q`; `m:real^3`] NS_PF_STATE_TUBE_DOT_R_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_POLAR_RAVG_SUB THEN BETA_TAC THEN ASM_REWRITE_TAC[]);;

(* Rewrite a derivative of a mean of v into the derivative of its B-form.  *)
let NS_PF_STATE_VB_TAC fv fb =
  MP_TAC(ISPECL [`V:real^3->bool`; fv; fb; `m:real^3`] NS_PF_STATE_D1_EQ_ON) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])];;

(* Split a derivative of a difference (mean of u minus B-form).             *)
let NS_PF_STATE_UB_TAC fu fb j k =
  MP_TAC(ISPECL [`V:real^3->bool`; fu; fb; `m:real^3`] NS_PF_STATE_D1_SUB2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`;
       `u:real^(3,1)finite_sum->real^3`; `P:real^(3,1)finite_sum->real^1`; `B:real^3->real^3`; j; k]
       NS_PF_STATE_MEANS_SMOOTH) THEN
    ASM_REWRITE_TAC[ARITH] THEN REWRITE_TAC[o_DEF] THEN SIMP_TAC[];
    REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])];;

let NS_PF_STATE_MEAN_DIFF_TH = prove
 (`!S V (u:real^(3,1)finite_sum->real^3) (P:real^(3,1)finite_sum->real^1) (v:real^(3,1)finite_sum->real^3)
    (Q:real^(3,1)finite_sum->real^1) (B:real^3->real^3) (PB:real^3->real) m.
     ns_pfpol_tube S V /\ smooth_map_on S u /\ smooth_map_on S P /\ smooth_map_on S v /\ smooth_map_on S Q /\
     (!z. z IN S ==> ns_div u z = &0) /\ (!z. z IN S ==> ns_div v z = &0) /\ smooth_map_on V B /\
     (!y s. y IN V ==> ns_pfpol_cyl v (pastecart y s) = B y) /\
     (!y s. y IN V ==> drop(Q(ns_pfpol_pol(pastecart y s))) = PB y) /\ m IN V
     ==> ns_pfpol_ravg (\w. (ns_residual (&1) u P (ns_pfpol_pol w) - ns_residual (&1) v Q (ns_pfpol_pol w))
                            dot ns_pfpol_eth(drop(sndcart w))) m =
         ns_d1 3 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl u w$2) y - B y$2) m +
         ns_d1 1 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1 * ns_pfpol_cyl u w$2) y - B y$1 * B y$2) m +
         &2 * (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1 * ns_pfpol_cyl u w$2) m - B m$1 * B m$2) / m$1 +
         ns_d1 2 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl u w$3 * ns_pfpol_cyl u w$2) y - B y$3 * B y$2) m -
         (ns_d1 1 (ns_d1 1 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl u w$2) y - B y$2)) m +
          ns_d1 1 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl u w$2) y - B y$2) m / m$1 +
          ns_d1 2 (ns_d1 2 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl u w$2) y - B y$2)) m -
          (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$2) m - B m$2) / m$1 pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open (V:real^3->bool)` ASSUME_TAC THENL [ASM_MESON_TAC[ns_pfpol_tube]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL NS_PF_STATE_RES_SPLIT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                 `P:real^(3,1)finite_sum->real^1`; `m:real^3`] NS_PF_POLAR_MEAN_RESIDUAL) THEN
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `v:real^(3,1)finite_sum->real^3`;
                 `Q:real^(3,1)finite_sum->real^1`; `m:real^3`] NS_PF_POLAR_MEAN_RESIDUAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `!y j k. y IN V
                  ==> ns_pfpol_ravg (\w. ns_pfpol_cyl (v:real^(3,1)finite_sum->real^3) w$k) y = B y$k /\
                      ns_pfpol_ravg (\w. ns_pfpol_cyl v w$j * ns_pfpol_cyl v w$k) y = (B:real^3->real^3) y$j * B y$k`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`V:real^3->bool`; `v:real^(3,1)finite_sum->real^3`; `Q:real^(3,1)finite_sum->real^1`;
                   `B:real^3->real^3`; `PB:real^3->real`; `y:real^3`; `j:num`; `k:num`] NS_PF_STATE_TI_MEANS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  NS_PF_STATE_VB_TAC `ns_pfpol_ravg (\w. ns_pfpol_cyl (v:real^(3,1)finite_sum->real^3) w$2)`
                     `\y:real^3. (B:real^3->real^3) y$2` THEN
  NS_PF_STATE_VB_TAC `ns_pfpol_ravg (\w. ns_pfpol_cyl (v:real^(3,1)finite_sum->real^3) w$1 * ns_pfpol_cyl v w$2)`
                     `\y:real^3. (B:real^3->real^3) y$1 * B y$2` THEN
  NS_PF_STATE_VB_TAC `ns_pfpol_ravg (\w. ns_pfpol_cyl (v:real^(3,1)finite_sum->real^3) w$3 * ns_pfpol_cyl v w$2)`
                     `\y:real^3. (B:real^3->real^3) y$3 * B y$2` THEN
  ASM_SIMP_TAC[] THEN
  NS_PF_STATE_UB_TAC `ns_pfpol_ravg (\w. ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$2)`
                     `\y:real^3. (B:real^3->real^3) y$2` `2` `2` THEN
  NS_PF_STATE_UB_TAC `ns_pfpol_ravg (\w. ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$1 * ns_pfpol_cyl u w$2)`
                     `\y:real^3. (B:real^3->real^3) y$1 * B y$2` `1` `2` THEN
  NS_PF_STATE_UB_TAC `ns_pfpol_ravg (\w. ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$3 * ns_pfpol_cyl u w$2)`
                     `\y:real^3. (B:real^3->real^3) y$3 * B y$2` `3` `2` THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let NS_PF_STATE_MEAN_DIFF_Z = prove
 (`!S V (u:real^(3,1)finite_sum->real^3) (P:real^(3,1)finite_sum->real^1) (v:real^(3,1)finite_sum->real^3)
    (Q:real^(3,1)finite_sum->real^1) (B:real^3->real^3) (PB:real^3->real) m.
     ns_pfpol_tube S V /\ smooth_map_on S u /\ smooth_map_on S P /\ smooth_map_on S v /\ smooth_map_on S Q /\
     (!z. z IN S ==> ns_div u z = &0) /\ (!z. z IN S ==> ns_div v z = &0) /\ smooth_map_on V B /\
     smooth_map_on V (lift o PB) /\
     (!y s. y IN V ==> ns_pfpol_cyl v (pastecart y s) = B y) /\
     (!y s. y IN V ==> drop(Q(ns_pfpol_pol(pastecart y s))) = PB y) /\ m IN V
     ==> ns_pfpol_ravg (\w. (ns_residual (&1) u P (ns_pfpol_pol w) - ns_residual (&1) v Q (ns_pfpol_pol w))$3) m =
         ns_d1 3 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl u w$3) y - B y$3) m +
         ns_d1 1 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1 * ns_pfpol_cyl u w$3) y - B y$1 * B y$3) m +
         (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1 * ns_pfpol_cyl u w$3) m - B m$1 * B m$3) / m$1 +
         ns_d1 2 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl u w$3 * ns_pfpol_cyl u w$3) y - B y$3 * B y$3) m -
         (ns_d1 1 (ns_d1 1 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl u w$3) y - B y$3)) m +
          ns_d1 1 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl u w$3) y - B y$3) m / m$1 +
          ns_d1 2 (ns_d1 2 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl u w$3) y - B y$3)) m) +
         ns_d1 2 (\y. ns_pfpol_ravg (\w. drop(P(ns_pfpol_pol w))) y - PB y) m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open (V:real^3->bool)` ASSUME_TAC THENL [ASM_MESON_TAC[ns_pfpol_tube]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL NS_PF_STATE_RES_SPLIT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                 `P:real^(3,1)finite_sum->real^1`; `m:real^3`] NS_PF_POLAR_MEAN_RESIDUAL) THEN
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `v:real^(3,1)finite_sum->real^3`;
                 `Q:real^(3,1)finite_sum->real^1`; `m:real^3`] NS_PF_POLAR_MEAN_RESIDUAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  SUBGOAL_THEN `!y j k. y IN V
                  ==> ns_pfpol_ravg (\w. ns_pfpol_cyl (v:real^(3,1)finite_sum->real^3) w$k) y = B y$k /\
                      ns_pfpol_ravg (\w. ns_pfpol_cyl v w$j * ns_pfpol_cyl v w$k) y = (B:real^3->real^3) y$j * B y$k /\
                      ns_pfpol_ravg (\w. drop((Q:real^(3,1)finite_sum->real^1)(ns_pfpol_pol w))) y = PB y`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`V:real^3->bool`; `v:real^(3,1)finite_sum->real^3`; `Q:real^(3,1)finite_sum->real^1`;
                   `B:real^3->real^3`; `PB:real^3->real`; `y:real^3`; `j:num`; `k:num`] NS_PF_STATE_TI_MEANS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  NS_PF_STATE_VB_TAC `ns_pfpol_ravg (\w. ns_pfpol_cyl (v:real^(3,1)finite_sum->real^3) w$3)`
                     `\y:real^3. (B:real^3->real^3) y$3` THEN
  NS_PF_STATE_VB_TAC `ns_pfpol_ravg (\w. ns_pfpol_cyl (v:real^(3,1)finite_sum->real^3) w$1 * ns_pfpol_cyl v w$3)`
                     `\y:real^3. (B:real^3->real^3) y$1 * B y$3` THEN
  NS_PF_STATE_VB_TAC `ns_pfpol_ravg (\w. ns_pfpol_cyl (v:real^(3,1)finite_sum->real^3) w$3 * ns_pfpol_cyl v w$3)`
                     `\y:real^3. (B:real^3->real^3) y$3 * B y$3` THEN
  NS_PF_STATE_VB_TAC `ns_pfpol_ravg (\w. drop((Q:real^(3,1)finite_sum->real^1)(ns_pfpol_pol w)))`
                     `PB:real^3->real` THEN
  ASM_SIMP_TAC[] THEN
  NS_PF_STATE_UB_TAC `ns_pfpol_ravg (\w. ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$3)`
                     `\y:real^3. (B:real^3->real^3) y$3` `3` `3` THEN
  NS_PF_STATE_UB_TAC `ns_pfpol_ravg (\w. ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$1 * ns_pfpol_cyl u w$3)`
                     `\y:real^3. (B:real^3->real^3) y$1 * B y$3` `1` `3` THEN
  NS_PF_STATE_UB_TAC `ns_pfpol_ravg (\w. ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$3 * ns_pfpol_cyl u w$3)`
                     `\y:real^3. (B:real^3->real^3) y$3 * B y$3` `3` `3` THEN
  MP_TAC(ISPECL [`V:real^3->bool`; `ns_pfpol_ravg (\w. drop((P:real^(3,1)finite_sum->real^1)(ns_pfpol_pol w)))`;
                 `PB:real^3->real`; `m:real^3`] NS_PF_STATE_D1_SUB2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`;
       `u:real^(3,1)finite_sum->real^3`; `P:real^(3,1)finite_sum->real^1`; `B:real^3->real^3`; `1`; `1`]
       NS_PF_STATE_MEANS_SMOOTH) THEN
    ASM_REWRITE_TAC[ARITH] THEN SIMP_TAC[];
    REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let NS_PF_STATE_MEAN_DIFF_R = prove
 (`!S V (u:real^(3,1)finite_sum->real^3) (P:real^(3,1)finite_sum->real^1) (v:real^(3,1)finite_sum->real^3)
    (Q:real^(3,1)finite_sum->real^1) (B:real^3->real^3) (PB:real^3->real) m.
     ns_pfpol_tube S V /\ smooth_map_on S u /\ smooth_map_on S P /\ smooth_map_on S v /\ smooth_map_on S Q /\
     (!z. z IN S ==> ns_div u z = &0) /\ (!z. z IN S ==> ns_div v z = &0) /\ smooth_map_on V B /\
     smooth_map_on V (lift o PB) /\
     (!y s. y IN V ==> ns_pfpol_cyl v (pastecart y s) = B y) /\
     (!y s. y IN V ==> drop(Q(ns_pfpol_pol(pastecart y s))) = PB y) /\ m IN V
     ==> ns_pfpol_ravg (\w. (ns_residual (&1) u P (ns_pfpol_pol w) - ns_residual (&1) v Q (ns_pfpol_pol w))
                            dot ns_pfpol_er(drop(sndcart w))) m =
         ns_d1 3 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1) y - B y$1) m +
         ns_d1 1 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1 * ns_pfpol_cyl u w$1) y - B y$1 * B y$1) m +
         (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1 * ns_pfpol_cyl u w$1) m - B m$1 * B m$1) / m$1 -
         (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$2 * ns_pfpol_cyl u w$2) m - B m$2 * B m$2) / m$1 +
         ns_d1 2 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl u w$3 * ns_pfpol_cyl u w$1) y - B y$3 * B y$1) m -
         (ns_d1 1 (ns_d1 1 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1) y - B y$1)) m +
          ns_d1 1 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1) y - B y$1) m / m$1 +
          ns_d1 2 (ns_d1 2 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1) y - B y$1)) m -
          (ns_pfpol_ravg (\w. ns_pfpol_cyl u w$1) m - B m$1) / m$1 pow 2) +
         ns_d1 1 (\y. ns_pfpol_ravg (\w. drop(P(ns_pfpol_pol w))) y - PB y) m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open (V:real^3->bool)` ASSUME_TAC THENL [ASM_MESON_TAC[ns_pfpol_tube]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL NS_PF_STATE_RES_SPLIT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `u:real^(3,1)finite_sum->real^3`;
                 `P:real^(3,1)finite_sum->real^1`; `m:real^3`] NS_PF_STATE_MEAN_RESIDUAL_R) THEN
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`; `v:real^(3,1)finite_sum->real^3`;
                 `Q:real^(3,1)finite_sum->real^1`; `m:real^3`] NS_PF_STATE_MEAN_RESIDUAL_R) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `!y j k. y IN V
                  ==> ns_pfpol_ravg (\w. ns_pfpol_cyl (v:real^(3,1)finite_sum->real^3) w$k) y = B y$k /\
                      ns_pfpol_ravg (\w. ns_pfpol_cyl v w$j * ns_pfpol_cyl v w$k) y = (B:real^3->real^3) y$j * B y$k /\
                      ns_pfpol_ravg (\w. drop((Q:real^(3,1)finite_sum->real^1)(ns_pfpol_pol w))) y = PB y`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`V:real^3->bool`; `v:real^(3,1)finite_sum->real^3`; `Q:real^(3,1)finite_sum->real^1`;
                   `B:real^3->real^3`; `PB:real^3->real`; `y:real^3`; `j:num`; `k:num`] NS_PF_STATE_TI_MEANS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  NS_PF_STATE_VB_TAC `ns_pfpol_ravg (\w. ns_pfpol_cyl (v:real^(3,1)finite_sum->real^3) w$1)`
                     `\y:real^3. (B:real^3->real^3) y$1` THEN
  NS_PF_STATE_VB_TAC `ns_pfpol_ravg (\w. ns_pfpol_cyl (v:real^(3,1)finite_sum->real^3) w$1 * ns_pfpol_cyl v w$1)`
                     `\y:real^3. (B:real^3->real^3) y$1 * B y$1` THEN
  NS_PF_STATE_VB_TAC `ns_pfpol_ravg (\w. ns_pfpol_cyl (v:real^(3,1)finite_sum->real^3) w$3 * ns_pfpol_cyl v w$1)`
                     `\y:real^3. (B:real^3->real^3) y$3 * B y$1` THEN
  NS_PF_STATE_VB_TAC `ns_pfpol_ravg (\w. drop((Q:real^(3,1)finite_sum->real^1)(ns_pfpol_pol w)))`
                     `PB:real^3->real` THEN
  ASM_SIMP_TAC[] THEN
  NS_PF_STATE_UB_TAC `ns_pfpol_ravg (\w. ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$1)`
                     `\y:real^3. (B:real^3->real^3) y$1` `1` `1` THEN
  NS_PF_STATE_UB_TAC `ns_pfpol_ravg (\w. ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$1 * ns_pfpol_cyl u w$1)`
                     `\y:real^3. (B:real^3->real^3) y$1 * B y$1` `1` `1` THEN
  NS_PF_STATE_UB_TAC `ns_pfpol_ravg (\w. ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$3 * ns_pfpol_cyl u w$1)`
                     `\y:real^3. (B:real^3->real^3) y$3 * B y$1` `3` `1` THEN
  MP_TAC(ISPECL [`V:real^3->bool`; `ns_pfpol_ravg (\w. drop((P:real^(3,1)finite_sum->real^1)(ns_pfpol_pol w)))`;
                 `PB:real^3->real`; `m:real^3`] NS_PF_STATE_D1_SUB2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`;
       `u:real^(3,1)finite_sum->real^3`; `P:real^(3,1)finite_sum->real^1`; `B:real^3->real^3`; `1`; `1`]
       NS_PF_STATE_MEANS_SMOOTH) THEN
    ASM_REWRITE_TAC[ARITH] THEN SIMP_TAC[];
    REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f12: the physical mean rows of a state.  For a torus shift a and *)
(* a meridional point m of R3, the angular means (theta, z, r rows) of the   *)
(* shifted physical state residual phys(st_res(. + a)) are the difference   *)
(* expressions of NS_PF_STATE_MEAN_DIFF_* for u_a against the base uB, plus *)
(* the base stress terms and the mean pressure correction.                   *)
(* ========================================================================= *)

let NS_PF_STATE_BCYL_POL = prove
 (`!(c:ns69ctx) (m:real^3). ns_bcyl c m = ns69_uB c (ns_pfpol_pol(pastecart m (lift(&0))))`,
  REWRITE_TAC[ns_bcyl; NS_PF_STATE_POL_AT0]);;

let NS_PF_STATE_POL0_SMOOTH = prove
 (`smooth_map_on (:real^3) (\m:real^3. ns_pfpol_pol(pastecart m (lift(&0))))`,
  SUBGOAL_THEN `(\m:real^3. ns_pfpol_pol(pastecart m (lift(&0)))) = ns_pfpol_pol o (\m. pastecart m (lift(&0)))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
  REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV; NS_PF_POLAR_POL_SMOOTH] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN REWRITE_TAC[OPEN_UNIV; SMOOTH_MAP_ON_CONST; SMOOTH_MAP_ON_ID]);;

let NS_PF_STATE_AT0_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) (G:real^(3,1)finite_sum->real^N).
     ns69_fixed c /\ smooth_map_on {z | drop(sndcart z) < &1} G
     ==> smooth_map_on (ns_pfst_R3 c g) (\m. G(ns_pfpol_pol(pastecart m (lift(&0)))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\m:real^3. (G:real^(3,1)finite_sum->real^N)(ns_pfpol_pol(pastecart m (lift(&0))))) =
                G o (\m. ns_pfpol_pol(pastecart m (lift(&0))))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
  ASM_SIMP_TAC[NS_PF_STATE_OPEN_R3; NS_PF_SB_OPEN_T1] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; NS_PF_POLAR_POL_COMPONENTS; FSTCART_PASTECART] THEN
    SIMP_TAC[ns_pfst_R3; IN_ELIM_THM];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^3)` THEN
    REWRITE_TAC[SUBSET_UNIV; NS_PF_STATE_POL0_SMOOTH]]);;

let NS_PF_STATE_E_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm (a:real^2) z.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\ z IN ns_pfst_D c g
     ==> ns_phys (ns69_h c) (\z y. ns_st_res c g us Hs wpot wpr Psi vth pm z (y + a)) z =
         (ns_residual (&1) (ns_phys (ns69_h c) (\z y. ns_st_vel c g us Hs wpot Psi vth z (y + a)))
                           (ns_phys (ns69_h c) (\z y. ns_st_pr c g us Hs wpr pm z (y + a))) z -
          ns_residual (&1) (ns69_uB c) (ns69_pB c) z) +
         ns_stress_div (ns69_Tth c) (ns69_Tz c) z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_rr2 (z:real^(3,1)finite_sum) /\ drop(sndcart z) < &1` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_PF_STATE_D_RR2]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL NS_PF_STATE_VEL_PR_SMOOTH) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ns69_h c`; `{w:real^((3,1)finite_sum,2)finite_sum | fstcart w IN ns_pfst_D c g}`;
                 `ns_st_vel c g us Hs wpot Psi vth`; `ns_st_pr c g us Hs wpr pm`; `a:real^2`;
                 `z:real^(3,1)finite_sum`] NS_PF_POLAR_SHIFT_BRIDGE) THEN
  ASM_SIMP_TAC[NS_PF_STATE_OPEN_OD; IN_ELIM_THM; FSTCART_PASTECART] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ns_phys; ns_st_res] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_STATE_BASE_FACTS) THEN
  SUBGOAL_THEN `ns69_EB c z = ns_residual (&1) (ns69_uB c) (ns69_pB c) z - ns_stress_div (ns69_Tth c) (ns69_Tz c) z`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `z:real^(3,1)finite_sum` o check (fun th ->
       can (find_term (fun t -> t = `ns_stress_div`)) (concl th) && is_forall (concl th))) THEN
    ASM_REWRITE_TAC[GSYM ns_rr2] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  VECTOR_ARITH_TAC);;

let NS_PF_STATE_RAVG_ADDK = prove
 (`!(f:real^(3,1)finite_sum->real) k m.
     (\s. lift(f(pastecart m s))) integrable_on interval[lift(&0),lift(&2 * pi)]
     ==> ns_pfpol_ravg (\w. f w + k) m = ns_pfpol_ravg f m + k`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^(3,1)finite_sum->real`; `\w:real^(3,1)finite_sum. (k:real)`; `m:real^3`]
                NS_PF_POLAR_RAVG_ADD) THEN
  ASM_REWRITE_TAC[INTEGRABLE_CONST; NS_PF_STATE_RAVG_CONST] THEN REWRITE_TAC[ETA_AX]);;

let NS_PF_STATE_DIFF_INTEGRABLE = prove
 (`!S V (u:real^(3,1)finite_sum->real^3) (P:real^(3,1)finite_sum->real^1) (v:real^(3,1)finite_sum->real^3)
    (Q:real^(3,1)finite_sum->real^1) m.
     ns_pfpol_tube S V /\ smooth_map_on S u /\ smooth_map_on S P /\ smooth_map_on S v /\ smooth_map_on S Q /\
     m IN V
     ==> (\s. lift((ns_residual (&1) u P (ns_pfpol_pol(pastecart m s)) - ns_residual (&1) v Q (ns_pfpol_pol(pastecart m s)))
                   dot ns_pfpol_eth(drop(sndcart(pastecart m s))))) integrable_on interval[lift(&0),lift(&2 * pi)] /\
         (\s. lift((ns_residual (&1) u P (ns_pfpol_pol(pastecart m s)) - ns_residual (&1) v Q (ns_pfpol_pol(pastecart m s)))$3))
           integrable_on interval[lift(&0),lift(&2 * pi)] /\
         (\s. lift((ns_residual (&1) u P (ns_pfpol_pol(pastecart m s)) - ns_residual (&1) v Q (ns_pfpol_pol(pastecart m s)))
                   dot ns_pfpol_er(drop(sndcart(pastecart m s))))) integrable_on interval[lift(&0),lift(&2 * pi)]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open (S:real^(3,1)finite_sum->bool)` ASSUME_TAC THENL [ASM_MESON_TAC[ns_pfpol_tube]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on S (\z. ns_residual (&1) (u:real^(3,1)finite_sum->real^3) P z -
                                     ns_residual (&1) (v:real^(3,1)finite_sum->real^3) Q z)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_SIMP_TAC[NS_PF_STATE_RESIDUAL_SMOOTH; ETA_AX]; ALL_TAC] THEN
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`;
                 `\z. ns_residual (&1) (u:real^(3,1)finite_sum->real^3) P z - ns_residual (&1) (v:real^(3,1)finite_sum->real^3) Q z`;
                 `m:real^3`] NS_PF_POLAR_TUBE_DOT_INTEGRABLE) THEN
  MP_TAC(ISPECL [`S:real^(3,1)finite_sum->bool`; `V:real^3->bool`;
                 `\z. ns_residual (&1) (u:real^(3,1)finite_sum->real^3) P z - ns_residual (&1) (v:real^(3,1)finite_sum->real^3) Q z`;
                 `m:real^3`] NS_PF_STATE_TUBE_DOT_R_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* ========================================================================= *)
(* Fragment f13: the physical mean rows of a state (definitions of the     *)
(* shifted physical fields u_a, P_a, E_a and NS_PF_STATE_ROWS).            *)
(* ========================================================================= *)

let ns_pfst_ua = new_definition
 `ns_pfst_ua (c:ns69ctx) (g:ns69geo) us Hs wpot Psi vth (a:real^2) =
    ns_phys (ns69_h c) (\z y. ns_st_vel c g us Hs wpot Psi vth z (y + a))`;;

let ns_pfst_pa = new_definition
 `ns_pfst_pa (c:ns69ctx) (g:ns69geo) us Hs wpr pm (a:real^2) =
    ns_phys (ns69_h c) (\z y. ns_st_pr c g us Hs wpr pm z (y + a))`;;

let ns_pfst_ea = new_definition
 `ns_pfst_ea (c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm (a:real^2) =
    ns_phys (ns69_h c) (\z y. ns_st_res c g us Hs wpot wpr Psi vth pm z (y + a))`;;

let NS_PF_STATE_ROWS = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm (a:real^2) m.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\ m IN ns_pfst_R3 c g
     ==> ns_pfpol_ravg (\w. ns_pfst_ea c g us Hs wpot wpr Psi vth pm a (ns_pfpol_pol w) dot ns_pfpol_eth(drop(sndcart w))) m =
           ns_d1 3 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$2) y - ns_bcyl c y$2) m + ns_d1 1 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$1 * ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$2) y - ns_bcyl c y$1 * ns_bcyl c y$2) m + &2 * (ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$1 * ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$2) m - ns_bcyl c m$1 * ns_bcyl c m$2) / m$1 + ns_d1 2 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$3 * ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$2) y - ns_bcyl c y$3 * ns_bcyl c y$2) m -
           (ns_d1 1 (ns_d1 1 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$2) y - ns_bcyl c y$2)) m + ns_d1 1 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$2) y - ns_bcyl c y$2) m / m$1 + ns_d1 2 (ns_d1 2 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$2) y - ns_bcyl c y$2)) m - (ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$2) m - ns_bcyl c m$2) / m$1 pow 2) -
           (ns_d1 1 (\m. drop(ns69_Tth c (ns_pfpol_pol(pastecart m (lift(&0)))))) m + &2 * (\m. drop(ns69_Tth c (ns_pfpol_pol(pastecart m (lift(&0)))))) m / m$1) /\
         ns_pfpol_ravg (\w. ns_pfst_ea c g us Hs wpot wpr Psi vth pm a (ns_pfpol_pol w)$3) m =
           ns_d1 3 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$3) y - ns_bcyl c y$3) m + ns_d1 1 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$1 * ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$3) y - ns_bcyl c y$1 * ns_bcyl c y$3) m + (ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$1 * ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$3) m - ns_bcyl c m$1 * ns_bcyl c m$3) / m$1 + ns_d1 2 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$3 * ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$3) y - ns_bcyl c y$3 * ns_bcyl c y$3) m -
           (ns_d1 1 (ns_d1 1 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$3) y - ns_bcyl c y$3)) m + ns_d1 1 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$3) y - ns_bcyl c y$3) m / m$1 + ns_d1 2 (ns_d1 2 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$3) y - ns_bcyl c y$3)) m) +
           ns_d1 2 (\m. drop(pm(pastecart m (ns_yph (ns69_h c) m + a)))) m - (ns_d1 1 (\m. drop(ns69_Tz c (ns_pfpol_pol(pastecart m (lift(&0)))))) m + (\m. drop(ns69_Tz c (ns_pfpol_pol(pastecart m (lift(&0)))))) m / m$1) /\
         ns_pfpol_ravg (\w. ns_pfst_ea c g us Hs wpot wpr Psi vth pm a (ns_pfpol_pol w) dot ns_pfpol_er(drop(sndcart w))) m =
           ns_d1 3 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$1) y - ns_bcyl c y$1) m + ns_d1 1 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$1 * ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$1) y - ns_bcyl c y$1 * ns_bcyl c y$1) m + (ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$1 * ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$1) m - ns_bcyl c m$1 * ns_bcyl c m$1) / m$1 - (ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$2 * ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$2) m - ns_bcyl c m$2 * ns_bcyl c m$2) / m$1 + ns_d1 2 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$3 * ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$1) y - ns_bcyl c y$3 * ns_bcyl c y$1) m -
           (ns_d1 1 (ns_d1 1 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$1) y - ns_bcyl c y$1)) m + ns_d1 1 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$1) y - ns_bcyl c y$1) m / m$1 + ns_d1 2 (ns_d1 2 (\y. ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$1) y - ns_bcyl c y$1)) m - (ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$1) m - ns_bcyl c m$1) / m$1 pow 2) +
           ns_d1 1 (\m. drop(pm(pastecart m (ns_yph (ns69_h c) m + a)))) m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_STATE_BASE_FACTS) THEN
  SUBGOAL_THEN `&0 < (m:real^3)$1 /\ m$3 < &1` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(m:real^3) IN ns_pfst_R3 c g` THEN SIMP_TAC[ns_pfst_R3; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. ns_pfst_ea c g us Hs wpot wpr Psi vth pm a (ns_pfpol_pol(pastecart m s)) =
        (ns_residual (&1) (ns_pfst_ua c g us Hs wpot Psi vth a) (ns_pfst_pa c g us Hs wpr pm a)
                          (ns_pfpol_pol(pastecart m s)) -
         ns_residual (&1) (ns69_uB c) (ns69_pB c) (ns_pfpol_pol(pastecart m s))) +
        ns_stress_div (ns69_Tth c) (ns69_Tz c) (ns_pfpol_pol(pastecart m s))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ns_pfst_ea; ns_pfst_ua; ns_pfst_pa] THEN
    MATCH_MP_TAC NS_PF_STATE_E_EQ THEN ASM_SIMP_TAC[NS_PF_STATE_POL_D];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `m:real^3`] NS_PF_STATE_STRESS_POINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `u = ns_pfst_ua c g us Hs wpot Psi vth a` THEN
  ABBREV_TAC `P = ns_pfst_pa c g us Hs wpr pm a` THEN
  ABBREV_TAC `PB = \m:real^3. drop(ns69_pB c (ns_pfpol_pol(pastecart m (lift(&0)))))` THEN
  SUBGOAL_THEN `ns_pfpol_tube (ns_pfst_D c g) (ns_pfst_R3 c g)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_STATE_TUBE_DR3]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_pfst_D c g) (u:real^(3,1)finite_sum->real^3) /\
                smooth_map_on (ns_pfst_D c g) (P:real^(3,1)finite_sum->real^1)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["u"; "P"] THEN REWRITE_TAC[ns_pfst_ua; ns_pfst_pa] THEN
    MP_TAC(SPEC_ALL NS_PF_STATE_VEL_PR_SMOOTH) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    CONJ_TAC THEN MATCH_MP_TAC NS_PF_STATE_PHYS_SHIFT_SMOOTH THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_pfst_D c g) (ns69_uB c) /\ smooth_map_on (ns_pfst_D c g) (ns69_pB c)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN ASM_REWRITE_TAC[NS_PF_STATE_D_T1];
    ALL_TAC] THEN
  SUBGOAL_THEN `(!z. z IN ns_pfst_D c g ==> ns_div (u:real^(3,1)finite_sum->real^3) z = &0) /\
                (!z. z IN ns_pfst_D c g ==> ns_div (ns69_uB c) z = &0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THENL
     [EXPAND_TAC "u" THEN REWRITE_TAC[ns_pfst_ua] THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                     `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                     `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                     `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                     `pm:real^(3,2)finite_sum->real^1`; `a:real^2`; `z:real^(3,1)finite_sum`] NS_PF_STATE_UA_DIV) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `z:real^(3,1)finite_sum`] NS_PF_STATE_D_RR2) THEN
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_pfst_R3 c g) (ns_bcyl c) /\
                smooth_map_on (ns_pfst_R3 c g) (lift o (PB:real^3->real))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `ns_bcyl c = (\m. ns69_uB c (ns_pfpol_pol(pastecart m (lift(&0)))))` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; NS_PF_STATE_BCYL_POL]; ALL_TAC] THEN
      MATCH_MP_TAC NS_PF_STATE_AT0_SMOOTH THEN ASM_REWRITE_TAC[ETA_AX];
      EXPAND_TAC "PB" THEN REWRITE_TAC[o_DEF; LIFT_DROP] THEN
      MATCH_MP_TAC NS_PF_STATE_AT0_SMOOTH THEN ASM_REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(!y s. y IN ns_pfst_R3 c g ==> ns_pfpol_cyl (ns69_uB c) (pastecart y s) = ns_bcyl c y) /\
                (!y s. y IN ns_pfst_R3 c g ==> drop(ns69_pB c (ns_pfpol_pol(pastecart y s))) = PB y)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    (SUBGOAL_THEN `&0 < (y:real^3)$1 /\ y$3 < &1` STRIP_ASSUME_TAC THENL
      [UNDISCH_TAC `(y:real^3) IN ns_pfst_R3 c g` THEN SIMP_TAC[ns_pfst_R3; IN_ELIM_THM]; ALL_TAC]) THENL
     [MATCH_MP_TAC NS_PF_STATE_BASE_CYL THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "PB" THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
      MATCH_MP_TAC NS_PF_STATE_SCALAR_ROT_INV THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ns_pfpol_ravg (\w. (ns_residual (&1) u P (ns_pfpol_pol w) - ns_residual (&1) (ns69_uB c) (ns69_pB c) (ns_pfpol_pol w)) dot ns_pfpol_eth(drop(sndcart w)) + --(ns_d1 1 (\m. drop(ns69_Tth c (ns_pfpol_pol(pastecart m (lift(&0)))))) m + &2 * drop(ns69_Tth c (ns_pfpol_pol(pastecart m (lift(&0))))) / m$1)) m` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_POLAR_RAVG_EQ THEN X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[DOT_LADD; SNDCART_PASTECART];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ns_pfst_D c g`; `ns_pfst_R3 c g`; `u:real^(3,1)finite_sum->real^3`;
                   `P:real^(3,1)finite_sum->real^1`; `ns69_uB c`; `ns69_pB c`; `m:real^3`]
                  NS_PF_STATE_DIFF_INTEGRABLE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) NS_PF_STATE_RAVG_ADDK (lhand w))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`ns_pfst_D c g`; `ns_pfst_R3 c g`; `u:real^(3,1)finite_sum->real^3`;
                   `P:real^(3,1)finite_sum->real^1`; `ns69_uB c`; `ns69_pB c`; `ns_bcyl c`;
                   `PB:real^3->real`; `m:real^3`] NS_PF_STATE_MEAN_DIFF_TH) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC;
    TRANS_TAC EQ_TRANS
     `ns_pfpol_ravg (\w. (ns_residual (&1) u P (ns_pfpol_pol w) - ns_residual (&1) (ns69_uB c) (ns69_pB c) (ns_pfpol_pol w))$3 + --(ns_d1 1 (\m. drop(ns69_Tz c (ns_pfpol_pol(pastecart m (lift(&0)))))) m + drop(ns69_Tz c (ns_pfpol_pol(pastecart m (lift(&0))))) / m$1)) m` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_POLAR_RAVG_EQ THEN X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[VECTOR_ADD_COMPONENT; SNDCART_PASTECART];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ns_pfst_D c g`; `ns_pfst_R3 c g`; `u:real^(3,1)finite_sum->real^3`;
                   `P:real^(3,1)finite_sum->real^1`; `ns69_uB c`; `ns69_pB c`; `m:real^3`]
                  NS_PF_STATE_DIFF_INTEGRABLE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) NS_PF_STATE_RAVG_ADDK (lhand w))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`ns_pfst_D c g`; `ns_pfst_R3 c g`; `u:real^(3,1)finite_sum->real^3`;
                   `P:real^(3,1)finite_sum->real^1`; `ns69_uB c`; `ns69_pB c`; `ns_bcyl c`;
                   `PB:real^3->real`; `m:real^3`] NS_PF_STATE_MEAN_DIFF_Z) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`ns_pfst_R3 c g`;
                   `\y:real^3. ns_pfpol_ravg (\w. drop((P:real^(3,1)finite_sum->real^1)(ns_pfpol_pol w))) y - PB y`;
                   `\m:real^3. drop((pm:real^(3,2)finite_sum->real^1)(pastecart m (ns_yph (ns69_h c) m + a)))`;
                   `m:real^3`] NS_PF_STATE_D1_EQ_ON) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[NS_PF_STATE_OPEN_R3] THEN X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN
      EXPAND_TAC "P" THEN EXPAND_TAC "PB" THEN REWRITE_TAC[ns_pfst_pa] THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                     `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                     `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                     `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                     `pm:real^(3,2)finite_sum->real^1`; `a:real^2`; `y:real^3`] NS_PF_STATE_PRESSURE_MEAN) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC;
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    REAL_ARITH_TAC;
    TRANS_TAC EQ_TRANS
     `ns_pfpol_ravg (\w. (ns_residual (&1) u P (ns_pfpol_pol w) - ns_residual (&1) (ns69_uB c) (ns69_pB c) (ns_pfpol_pol w)) dot ns_pfpol_er(drop(sndcart w)) + &0) m` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_POLAR_RAVG_EQ THEN X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN
      ASM_REWRITE_TAC[DOT_LADD; SNDCART_PASTECART];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ns_pfst_D c g`; `ns_pfst_R3 c g`; `u:real^(3,1)finite_sum->real^3`;
                   `P:real^(3,1)finite_sum->real^1`; `ns69_uB c`; `ns69_pB c`; `m:real^3`]
                  NS_PF_STATE_DIFF_INTEGRABLE) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    W(fun (asl,w) -> MP_TAC(PART_MATCH (lhand o rand) NS_PF_STATE_RAVG_ADDK (lhand w))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`ns_pfst_D c g`; `ns_pfst_R3 c g`; `u:real^(3,1)finite_sum->real^3`;
                   `P:real^(3,1)finite_sum->real^1`; `ns69_uB c`; `ns69_pB c`; `ns_bcyl c`;
                   `PB:real^3->real`; `m:real^3`] NS_PF_STATE_MEAN_DIFF_R) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`ns_pfst_R3 c g`;
                   `\y:real^3. ns_pfpol_ravg (\w. drop((P:real^(3,1)finite_sum->real^1)(ns_pfpol_pol w))) y - PB y`;
                   `\m:real^3. drop((pm:real^(3,2)finite_sum->real^1)(pastecart m (ns_yph (ns69_h c) m + a)))`;
                   `m:real^3`] NS_PF_STATE_D1_EQ_ON) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[NS_PF_STATE_OPEN_R3] THEN X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN
      EXPAND_TAC "P" THEN EXPAND_TAC "PB" THEN REWRITE_TAC[ns_pfst_pa] THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                     `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                     `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                     `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                     `pm:real^(3,2)finite_sum->real^1`; `a:real^2`; `y:real^3`] NS_PF_STATE_PRESSURE_MEAN) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC;
      DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
    REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f14: band-n chart bookkeeping for the mean balances.  Q-power   *)
(* identities (Q^A = sqrt Q eps, Q^2A = Q eps^2, Q^(2A+1/2) = Q eps^2 sqrt Q,*)
(* eps Q^D = sqrt Q); the graph relations of the chart readings of a state  *)
(* (means, mean correction, covariance, views, base stress, mean residual)  *)
(* with the physical angular means of the shifted fields u_a, E_a.          *)
(* ========================================================================= *)

let NS_PF_STATE_QPOW = prove
 (`!h n. ns_bQ n rpow ns_aexp h = sqrt(ns_bQ n) * ns_beps h n /\
         ns_bQ n rpow (&2 * ns_aexp h) = ns_bQ n * ns_beps h n pow 2 /\
         ns_bQ n rpow (&2 * ns_aexp h + &1 / &2) = ns_bQ n * ns_beps h n pow 2 * sqrt(ns_bQ n) /\
         ns_bQ n rpow (ns_aexp h - &1 / &2) = ns_beps h n /\
         ns_beps h n * ns_bQ n rpow ns_dexp h = sqrt(ns_bQ n) /\
         sqrt(ns_bQ n) pow 2 = ns_bQ n /\ &0 < sqrt(ns_bQ n) /\ &0 < ns_beps h n /\ &0 < ns_bQ n`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPEC `n:num` NS_PF_POLAR_BQ_POS) THEN DISCH_TAC THEN
  REWRITE_TAC[ns_aexp; ns_dexp; ns_beps] THEN
  ABBREV_TAC `Q = ns_bQ n` THEN
  SUBGOAL_THEN `sqrt Q = Q rpow (&1 / &2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_SQRT; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y. Q rpow (x + y) = Q rpow x * Q rpow y` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_ADD]; ALL_TAC] THEN
  SUBGOAL_THEN `Q rpow &1 = Q` ASSUME_TAC THENL [REWRITE_TAC[RPOW_POW; REAL_POW_1]; ALL_TAC] THEN
  SUBGOAL_THEN `Q rpow (&1 / &2 + h) = sqrt Q * Q rpow h` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `Q rpow (&2 * (&1 / &2 + h)) = Q * Q rpow h pow 2` ASSUME_TAC THENL
   [SUBGOAL_THEN `&2 * (&1 / &2 + h) = &1 + (h + h)` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `Q rpow (&2 * (&1 / &2 + h) + &1 / &2) = Q * Q rpow h pow 2 * sqrt Q` ASSUME_TAC THENL
   [SUBGOAL_THEN `&2 * (&1 / &2 + h) + &1 / &2 = (&1 + (h + h)) + &1 / &2` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_POW_2; REAL_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN `Q rpow ((&1 / &2 + h) - &1 / &2) = Q rpow h` ASSUME_TAC THENL
   [AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `Q rpow h * Q rpow (&1 / &2 - h) = sqrt Q` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM(ASSUME `!x y. Q rpow (x + y) = Q rpow x * Q rpow y`);
                ASSUME `sqrt Q = Q rpow (&1 / &2)`] THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt Q pow 2 = Q /\ &0 < sqrt Q` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE; SQRT_POS_LT]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[RPOW_POS_LT]);;

(* Smoothness of the lifted graph residual of smooth lifted fields.         *)
let NS_PF_STATE_GRESIDUAL_SMOOTH = prove
 (`!h (V:real^(3,1)finite_sum->real^2->real^3) (P:real^(3,1)finite_sum->real^2->real^1) s.
     open s /\ (!w. w IN s ==> &0 < ns_rr2 (fstcart w)) /\
     smooth_map_on s (\w. V (fstcart w) (sndcart w)) /\ smooth_map_on s (\w. P (fstcart w) (sndcart w))
     ==> smooth_map_on s (\w. ns_gresidual h V P (fstcart w) (sndcart w))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `s INTER {w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w)} = s`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. smooth_map_on s (\w. ns_gpartial h i (V:real^(3,1)finite_sum->real^2->real^3)
                                           (fstcart w) (sndcart w)) /\
                    smooth_map_on s (\w. ns_gpartial h i (P:real^(3,1)finite_sum->real^2->real^1)
                                           (fstcart w) (sndcart w))` ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`h:real`; `V:real^(3,1)finite_sum->real^2->real^3`; `i:num`;
                     `s:real^((3,1)finite_sum,2)finite_sum->bool`] NS_PF_GRAPH_GPARTIAL_SMOOTH_ON);
      MP_TAC(ISPECL [`h:real`; `P:real^(3,1)finite_sum->real^2->real^1`; `i:num`;
                     `s:real^((3,1)finite_sum,2)finite_sum->bool`] NS_PF_GRAPH_GPARTIAL_SMOOTH_ON)] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. smooth_map_on s (\w. ns_gpartial h j (ns_gpartial h j (V:real^(3,1)finite_sum->real^2->real^3))
                                           (fstcart w) (sndcart w))` ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`h:real`; `ns_gpartial h j (V:real^(3,1)finite_sum->real^2->real^3)`; `j:num`;
                   `s:real^((3,1)finite_sum,2)finite_sum->bool`] NS_PF_GRAPH_GPARTIAL_SMOOTH_ON) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_gresidual] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
      X_GEN_TAC `j:num` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`s:real^((3,1)finite_sum,2)finite_sum->bool`;
                     `\w. lift((V:real^(3,1)finite_sum->real^2->real^3) (fstcart w) (sndcart w)$j)`;
                     `\w. ns_gpartial h j (V:real^(3,1)finite_sum->real^2->real^3) (fstcart w) (sndcart w)`]
                    SMOOTH_MAP_ON_MUL_DROP_OPEN) THEN
      ASM_REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[FINITE_NUMSEG]];
    SUBGOAL_THEN `(\w:real^((3,1)finite_sum,2)finite_sum.
                    (lambda i. drop(ns_gpartial h i (P:real^(3,1)finite_sum->real^2->real^1)
                                      (fstcart w) (sndcart w))):real^3) =
                  (\w. (lambda i. drop((\i w. ns_gpartial h i P (fstcart w) (sndcart w)) i w)):real^3)`
    SUBST1_TAC THENL [REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LAMBDA THEN ASM_REWRITE_TAC[]]);;

let NS_PF_STATE_RES_LIFT_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm
     ==> smooth_map_on {w | fstcart w IN ns_pfst_D c g}
           (\w:real^((3,1)finite_sum,2)finite_sum.
                ns_st_res c g us Hs wpot wpr Psi vth pm (fstcart w) (sndcart w))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL NS_PF_STATE_VEL_PR_SMOOTH) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_STATE_BASE_FACTS) THEN
  REWRITE_TAC[ns_st_res] THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN
  ASM_SIMP_TAC[NS_PF_STATE_OPEN_OD] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_STATE_GRESIDUAL_SMOOTH THEN ASM_SIMP_TAC[NS_PF_STATE_OPEN_OD; IN_ELIM_THM] THEN
    MESON_TAC[NS_PF_STATE_D_RR2];
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns69_EB c`; `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`]
                  NS_PF_STATE_FSTLIFT_SMOOTH) THEN
    ASM_REWRITE_TAC[NS_PF_SB_OPEN_T1; NS_PF_STATE_D_T1]]);;

let NS_PF_STATE_CIRCLE_INTEGRABLE = prove
 (`!(c:ns69ctx) (g:ns69geo) (u:real^(3,1)finite_sum->real^3) m.
     ns69_fixed c /\ smooth_map_on (ns_pfst_D c g) u /\ m IN ns_pfst_R3 c g
     ==> (\s. ns_pfpol_cyl u (pastecart m s)) integrable_on interval[lift(&0),lift(&2 * pi)]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_POLAR_TUBE_INTEGRABLE THEN
  MAP_EVERY EXISTS_TAC [`ns_pfst_D c g`; `ns_pfst_R3 c g`] THEN
  ASM_SIMP_TAC[NS_PF_STATE_TUBE_DR3] THEN MATCH_MP_TAC NS_PF_POLAR_CYL_VEC_SMOOTH THEN
  ASM_SIMP_TAC[NS_PF_STATE_OPEN_D]);;

let NS_PF_STATE_CMEAN_GRAPH = prove
 (`!(c:ns69ctx) (g:ns69geo) n b (V:real^(3,1)finite_sum->real^2->real^3) (a:real^2) x k.
     ns69_fixed c /\ smooth_map_on (ns_pfst_D c g) (ns_phys (ns69_h c) (\z y. V z (y + a))) /\
     ns_unchart (ns69_h c) n x IN ns_pfst_R3 c g
     ==> ns_cmean (ns69_h c) n b V (ns_pfpol_gr (ns69_h c) n a x)$k =
         ns_bQ n rpow b *
         ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_phys (ns69_h c) (\z y. V z (y + a))) w$k) (ns_unchart (ns69_h c) n x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (ns_unchart (ns69_h c) n x)$1` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_PF_STATE_R3_POS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_phys (ns69_h c) (\z y. (V:real^(3,1)finite_sum->real^2->real^3) z (y + a))`;
                 `ns_unchart (ns69_h c) n x`] NS_PF_STATE_CIRCLE_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ns69_h c`; `n:num`; `b:real`; `V:real^(3,1)finite_sum->real^2->real^3`; `a:real^2`; `x:real^3`]
                NS_PF_POLAR_CMEAN_GR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[VECTOR_MUL_COMPONENT] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC NS_PF_POLAR_AVG_COMPONENT THEN ASM_REWRITE_TAC[]);;

let NS_PF_STATE_COV_GRAPH = prove
 (`!(c:ns69ctx) (g:ns69geo) n b (V:real^(3,1)finite_sum->real^2->real^3) (a:real^2) x i j.
     ns69_fixed c /\ smooth_map_on (ns_pfst_D c g) (ns_phys (ns69_h c) (\z y. V z (y + a))) /\
     ns_unchart (ns69_h c) n x IN ns_pfst_R3 c g /\ 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
     ==> ns_thmean (\q th. lift((ns_ccyl (ns69_h c) n b V q th - ns_cmean (ns69_h c) n b V q)$i *
                                (ns_ccyl (ns69_h c) n b V q th - ns_cmean (ns69_h c) n b V q)$j))
                   (ns_pfpol_gr (ns69_h c) n a x) =
         lift((ns_bQ n rpow b) pow 2 *
              (ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_phys (ns69_h c) (\z y. V z (y + a))) w$i *
                                 ns_pfpol_cyl (ns_phys (ns69_h c) (\z y. V z (y + a))) w$j) (ns_unchart (ns69_h c) n x) -
               ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_phys (ns69_h c) (\z y. V z (y + a))) w$i) (ns_unchart (ns69_h c) n x) *
               ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_phys (ns69_h c) (\z y. V z (y + a))) w$j) (ns_unchart (ns69_h c) n x)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (ns_unchart (ns69_h c) n x)$1` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_PF_STATE_R3_POS]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_POLAR_COVAR_GR THEN
  EXISTS_TAC `ns_pfst_D c g` THEN ASM_SIMP_TAC[NS_PF_STATE_OPEN_D; NS_PF_STATE_POL_D]);;

let NS_PF_STATE_VIEW_GRAPH = prove
 (`!h n b (G:real^(3,2)finite_sum->real^N) (a:real^2) x.
     ns_view h n b G (ns_pfpol_gr h n a x) =
     ns_bQ n rpow b % G(pastecart (ns_unchart h n x) (ns_yph h (ns_unchart h n x) + a))`,
  REWRITE_TAC[ns_view; NS_PF_POLAR_GR]);;

let NS_PF_STATE_BSTRESS_EQ = prove
 (`!(c:ns69ctx) n x.
     ns_bstress c n x =
     ns_bQ n rpow (&2 * ns_aexp (ns69_h c)) %
     vector[drop(ns69_Tth c (ns_pfpol_pol(pastecart (ns_unchart (ns69_h c) n x) (lift(&0)))));
            drop(ns69_Tz c (ns_pfpol_pol(pastecart (ns_unchart (ns69_h c) n x) (lift(&0)))))]:real^2`,
  REWRITE_TAC[ns_bstress; LET_DEF; LET_END_DEF; NS_PF_STATE_POL_AT0]);;

let NS_PF_STATE_BCHART_EQ = prove
 (`!(c:ns69ctx) n x. ns_bchart c n x = ns_bQ n rpow ns_aexp (ns69_h c) % ns_bcyl c (ns_unchart (ns69_h c) n x)`,
  REWRITE_TAC[ns_bchart]);;

(* ========================================================================= *)
(* Fragment f15: smoothness of the band-n chart functions of a state on      *)
(* S5 = {q | fstcart q IN X3}, smoothness of the physical mean functions on  *)
(* R3, and the chart-term wrapper NS_PF_STATE_CTERM (NS_PF_STATE_CHART_TERM_ *)
(* LOC with S5, R3, X3).                                                     *)
(* ========================================================================= *)

let NS_PF_STATE_S5_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) n.
     ns69_fixed c
     ==> open {q:real^(3,2)finite_sum | fstcart q IN ns_pfst_X3 c g n} /\
         (!q. q IN {q:real^(3,2)finite_sum | fstcart q IN ns_pfst_X3 c g n} ==> &0 < (fstcart q)$1) /\
         (!a x. x IN ns_pfst_X3 c g n
                ==> &0 < x$1 /\ ns_pfpol_gr (ns69_h c) n a x IN {q | fstcart q IN ns_pfst_X3 c g n} /\
                    ns_unchart (ns69_h c) n x IN ns_pfst_R3 c g)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[NS_PF_STATE_OPEN_FST5; NS_PF_STATE_OPEN_X3];
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[NS_PF_STATE_X3_PROPS];
    REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_STATE_X3_PROPS) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; NS_PF_POLAR_GR]]);;

let NS_PF_STATE_CTERM = prove
 (`!(c:ns69ctx) (g:ns69geo) n (a:real^2) (F1:real^(3,2)finite_sum->real^1) (phi:real^3->real) cc x0.
     ns69_fixed c /\ smooth_map_on {q | fstcart q IN ns_pfst_X3 c g n} F1 /\
     smooth_map_on (ns_pfst_R3 c g) (lift o phi) /\
     (!x. x IN ns_pfst_X3 c g n ==> F1(ns_pfpol_gr (ns69_h c) n a x) = lift(cc * phi(ns_unchart (ns69_h c) n x))) /\
     x0 IN ns_pfst_X3 c g n
     ==> let h = ns69_h c in
         drop(ns_cop_r h n F1 (ns_pfpol_gr h n a x0)) = cc * sqrt(ns_bQ n) * ns_d1 1 phi (ns_unchart h n x0) /\
         drop(ns_cop_z h n F1 (ns_pfpol_gr h n a x0)) =
           cc * (ns_beps h n * ns_bQ n rpow ns_dexp h) * ns_d1 2 phi (ns_unchart h n x0) /\
         drop(ns_cop_t h n F1 (ns_pfpol_gr h n a x0)) =
           cc * (ns_beps h n * ns_bQ n) * ns_d1 3 phi (ns_unchart h n x0) /\
         drop(ns_cop_r h n (ns_cop_r h n F1) (ns_pfpol_gr h n a x0)) =
           cc * ns_bQ n * ns_d1 1 (ns_d1 1 phi) (ns_unchart h n x0) /\
         drop(ns_cop_z h n (ns_cop_z h n F1) (ns_pfpol_gr h n a x0)) =
           cc * (ns_beps h n * ns_bQ n rpow ns_dexp h) pow 2 * ns_d1 2 (ns_d1 2 phi) (ns_unchart h n x0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`] NS_PF_STATE_S5_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_STATE_CHART_TERM_LOC THEN
  MAP_EVERY EXISTS_TAC [`{q:real^(3,2)finite_sum | fstcart q IN ns_pfst_X3 c g n}`; `ns_pfst_R3 c g`;
                        `ns_pfst_X3 c g n`] THEN
  ASM_SIMP_TAC[NS_PF_STATE_OPEN_R3; NS_PF_STATE_OPEN_X3]);;

let NS_PF_STATE_X3_LOC = prove
 (`!(c:ns69ctx) (g:ns69geo) n x.
     x IN ns_pfst_X3 c g n
     ==> &0 < x$1 /\ &0 < x$3 /\ !s. ns_pfpol_pol(pastecart (ns_unchart (ns69_h c) n x) s) IN ns_pfst_D c g`,
  MESON_TAC[NS_PF_STATE_X3_PROPS]);;

let NS_PF_STATE_CMEANV_S5 = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm n b.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm
     ==> smooth_map_on {q:real^(3,2)finite_sum | fstcart q IN ns_pfst_X3 c g n}
                       (ns_cmean (ns69_h c) n b (ns_st_vel c g us Hs wpot Psi vth))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_STATE_CMEAN5_LOC THEN EXISTS_TAC `ns_pfst_D c g` THEN
  ASM_SIMP_TAC[NS_PF_STATE_OPEN_D; NS_PF_STATE_OPEN_X3] THEN CONJ_TAC THENL
   [MESON_TAC[NS_PF_STATE_X3_LOC];
    MP_TAC(SPEC_ALL NS_PF_STATE_VEL_PR_SMOOTH) THEN ASM_SIMP_TAC[]]);;

let NS_PF_STATE_COVV_S5 = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm n i j.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm
     ==> smooth_map_on {q:real^(3,2)finite_sum | fstcart q IN ns_pfst_X3 c g n}
                       (ns_st_cov c g us Hs wpot Psi vth n i j)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_st_cov c g us Hs wpot Psi vth n i j =
                ns_thmean (\q th. lift((ns_ccyl (ns69_h c) n (ns_aexp (ns69_h c)) (ns_st_vel c g us Hs wpot Psi vth) q th -
                                        ns_cmean (ns69_h c) n (ns_aexp (ns69_h c)) (ns_st_vel c g us Hs wpot Psi vth) q)$i *
                                       (ns_ccyl (ns69_h c) n (ns_aexp (ns69_h c)) (ns_st_vel c g us Hs wpot Psi vth) q th -
                                        ns_cmean (ns69_h c) n (ns_aexp (ns69_h c)) (ns_st_vel c g us Hs wpot Psi vth) q)$j))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_st_cov]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_STATE_COV5_LOC THEN EXISTS_TAC `ns_pfst_D c g` THEN
  ASM_SIMP_TAC[NS_PF_STATE_OPEN_D; NS_PF_STATE_OPEN_X3] THEN CONJ_TAC THENL
   [MESON_TAC[NS_PF_STATE_X3_LOC];
    MP_TAC(SPEC_ALL NS_PF_STATE_VEL_PR_SMOOTH) THEN ASM_SIMP_TAC[]]);;

let NS_PF_STATE_UNCHART_SMOOTH = prove
 (`!h n s. open s ==> smooth_map_on s (\q:real^(3,2)finite_sum. ns_unchart h n (fstcart q))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\q:real^(3,2)finite_sum. ns_unchart h n (fstcart q)) = ns_unchart h n o fstcart`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^3)` THEN
  ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_POLAR_SMOOTH_LINEAR THEN ASM_REWRITE_TAC[LINEAR_FSTCART];
    SUBGOAL_THEN `ns_unchart h n =
                  (\x:real^3. vector[&0; &0; &1] +
                       (\x:real^3. vector[sqrt(ns_bQ n) * x$1; ns_bQ n rpow ns_dexp h * x$2;
                                          --(ns_bQ n) * x$3]:real^3) x)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_unchart; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN REWRITE_TAC[OPEN_UNIV; SMOOTH_MAP_ON_CONST] THEN
    MATCH_MP_TAC NS_PF_POLAR_SMOOTH_LINEAR THEN REWRITE_TAC[OPEN_UNIV] THEN
    REWRITE_TAC[linear; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT] THEN REAL_ARITH_TAC]);;

let NS_PF_STATE_R3FUN_S5 = prove
 (`!(c:ns69ctx) (g:ns69geo) n (G:real^3->real^N).
     ns69_fixed c /\ smooth_map_on (ns_pfst_R3 c g) G
     ==> smooth_map_on {q:real^(3,2)finite_sum | fstcart q IN ns_pfst_X3 c g n}
                       (\q. G(ns_unchart (ns69_h c) n (fstcart q)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\q:real^(3,2)finite_sum. (G:real^3->real^N)(ns_unchart (ns69_h c) n (fstcart q))) =
                G o (\q. ns_unchart (ns69_h c) n (fstcart q))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_pfst_R3 c g` THEN
  ASM_SIMP_TAC[NS_PF_STATE_OPEN_FST5; NS_PF_STATE_OPEN_X3; NS_PF_STATE_OPEN_R3; NS_PF_STATE_UNCHART_SMOOTH] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[NS_PF_STATE_X3_PROPS]);;

let NS_PF_STATE_BCYL_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo). ns69_fixed c ==> smooth_map_on (ns_pfst_R3 c g) (ns_bcyl c)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_bcyl c = (\m. ns69_uB c (ns_pfpol_pol(pastecart m (lift(&0)))))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; NS_PF_STATE_BCYL_POL]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_STATE_AT0_SMOOTH THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_STATE_BASE_FACTS) THEN ASM_REWRITE_TAC[ETA_AX]);;

let NS_PF_STATE_BCH_S5 = prove
 (`!(c:ns69ctx) (g:ns69geo) n.
     ns69_fixed c
     ==> smooth_map_on {q:real^(3,2)finite_sum | fstcart q IN ns_pfst_X3 c g n}
                       (\q. ns_bchart c n (fstcart q))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_STATE_BCHART_EQ] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN
  ASM_SIMP_TAC[NS_PF_STATE_OPEN_FST5; NS_PF_STATE_OPEN_X3] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `ns_bcyl c`] NS_PF_STATE_R3FUN_S5) THEN
  ASM_SIMP_TAC[NS_PF_STATE_BCYL_SMOOTH]);;

let NS_PF_STATE_MC_S5 = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm n.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm
     ==> smooth_map_on {q:real^(3,2)finite_sum | fstcart q IN ns_pfst_X3 c g n}
                       (ns_st_meanc c g us Hs wpot Psi vth n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_st_meanc c g us Hs wpot Psi vth n =
                (\q. ns_cmean (ns69_h c) n (ns_aexp (ns69_h c)) (ns_st_vel c g us Hs wpot Psi vth) q -
                     ns_bchart c n (fstcart q))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_st_meanc]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN
  ASM_SIMP_TAC[NS_PF_STATE_OPEN_FST5; NS_PF_STATE_OPEN_X3; NS_PF_STATE_BCH_S5] THEN
  REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC NS_PF_STATE_CMEANV_S5 THEN
  MAP_EVERY EXISTS_TAC [`wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                        `pm:real^(3,2)finite_sum->real^1`] THEN ASM_REWRITE_TAC[]);;

let NS_PF_STATE_VIEW_S5 = prove
 (`!(c:ns69ctx) (g:ns69geo) n b (G:real^(3,2)finite_sum->real^N).
     ns69_fixed c /\ smooth_map_on (ns_creg c g) G
     ==> smooth_map_on {q:real^(3,2)finite_sum | fstcart q IN ns_pfst_X3 c g n} (ns_view (ns69_h c) n b G)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_view (ns69_h c) n b (G:real^(3,2)finite_sum->real^N) =
                (\q. ns_bQ n rpow b %
                     (G o (\q. pastecart (ns_unchart (ns69_h c) n (fstcart q))
                                         (ns_Jipow (ns_clev (ns69_h c) n) (sndcart q)))) q)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_view; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN
  ASM_SIMP_TAC[NS_PF_STATE_OPEN_FST5; NS_PF_STATE_OPEN_X3] THEN REWRITE_TAC[ETA_AX] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_creg c g` THEN
  ASM_SIMP_TAC[NS_PF_STATE_OPEN_FST5; NS_PF_STATE_OPEN_X3; NS_PF_STATE_OPEN_CREG] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; NS_PF_STATE_CREG_R3; FSTCART_PASTECART] THEN
    MESON_TAC[NS_PF_STATE_X3_PROPS];
    MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN
    ASM_SIMP_TAC[NS_PF_STATE_OPEN_FST5; NS_PF_STATE_OPEN_X3; NS_PF_STATE_UNCHART_SMOOTH] THEN
    MATCH_MP_TAC NS_PF_POLAR_SMOOTH_LINEAR THEN
    ASM_SIMP_TAC[NS_PF_STATE_OPEN_FST5; NS_PF_STATE_OPEN_X3] THEN
    SUBGOAL_THEN `(\q:real^(3,2)finite_sum. ns_Jipow (ns_clev (ns69_h c) n) (sndcart q)) =
                  ns_Jipow (ns_clev (ns69_h c) n) o sndcart` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC LINEAR_COMPOSE THEN REWRITE_TAC[LINEAR_SNDCART; NS_PF_POLAR_JIPOW_LINEAR]]);;

let NS_PF_STATE_BST_S5 = prove
 (`!(c:ns69ctx) (g:ns69geo) n.
     ns69_fixed c
     ==> smooth_map_on {q:real^(3,2)finite_sum | fstcart q IN ns_pfst_X3 c g n}
                       (\q. ns_bstress c n (fstcart q))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_STATE_BSTRESS_EQ] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN
  ASM_SIMP_TAC[NS_PF_STATE_OPEN_FST5; NS_PF_STATE_OPEN_X3] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`;
                 `\m:real^3. vector[drop(ns69_Tth c (ns_pfpol_pol(pastecart m (lift(&0)))));
                                    drop(ns69_Tz c (ns_pfpol_pol(pastecart m (lift(&0)))))]:real^2`]
                NS_PF_STATE_R3FUN_S5) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_STATE_BASE_FACTS) THEN
  MATCH_MP_TAC NS_PF_SB_SMOOTH_VECTOR2 THEN ASM_SIMP_TAC[NS_PF_STATE_OPEN_R3; LIFT_DROP] THEN
  CONJ_TAC THEN MATCH_MP_TAC NS_PF_STATE_AT0_SMOOTH THEN ASM_REWRITE_TAC[ETA_AX]);;

(* The physical mean functions are smooth on R3.                            *)
let NS_PF_STATE_PHI_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm (a:real^2) j k.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     1 <= j /\ j <= 3 /\ 1 <= k /\ k <= 3
     ==> smooth_map_on (ns_pfst_R3 c g)
           (lift o (\m. ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$k) m -
                        ns_bcyl c m$k)) /\
         smooth_map_on (ns_pfst_R3 c g)
           (lift o (\m. ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$j *
                                          ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$k) m -
                        ns_bcyl c m$j * ns_bcyl c m$k)) /\
         smooth_map_on (ns_pfst_R3 c g) (lift o (\m. drop(ns69_Tth c (ns_pfpol_pol(pastecart m (lift(&0))))))) /\
         smooth_map_on (ns_pfst_R3 c g) (lift o (\m. drop(ns69_Tz c (ns_pfpol_pol(pastecart m (lift(&0))))))) /\
         smooth_map_on (ns_pfst_R3 c g) (lift o (\m. drop(pm(pastecart m (ns_yph (ns69_h c) m + a)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_STATE_BASE_FACTS) THEN
  SUBGOAL_THEN `smooth_map_on (ns_creg c g) (pm:real^(3,2)finite_sum->real^1)` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_st_regular c g us Hs wpot wpr Psi vth pm` THEN
    REWRITE_TAC[ns_st_regular; IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC_ALL NS_PF_STATE_VEL_PR_SMOOTH) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (ns_pfst_D c g) (ns_pfst_ua c g us Hs wpot Psi vth a) /\
                smooth_map_on (ns_pfst_D c g) (ns_pfst_pa c g us Hs wpr pm a)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_pfst_ua; ns_pfst_pa] THEN CONJ_TAC THEN
    MATCH_MP_TAC NS_PF_STATE_PHYS_SHIFT_SMOOTH THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_pfst_D c g`; `ns_pfst_R3 c g`; `ns_pfst_ua c g us Hs wpot Psi vth a`;
                 `ns_pfst_pa c g us Hs wpr pm a`; `ns_bcyl c`; `j:num`; `k:num`] NS_PF_STATE_MEANS_SMOOTH) THEN
  ASM_SIMP_TAC[NS_PF_STATE_TUBE_DR3; NS_PF_STATE_BCYL_SMOOTH] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open (ns_pfst_R3 c g)` ASSUME_TAC THENL [ASM_SIMP_TAC[NS_PF_STATE_OPEN_R3]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`ns_pfst_R3 c g`;
                   `ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$k)`;
                   `\y:real^3. ns_bcyl c y$k`] NS_PF_POLAR_LSM_ADD) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    MP_TAC(ISPECL [`ns_pfst_R3 c g`;
                   `ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$j *
                                      ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$k)`;
                   `\y:real^3. ns_bcyl c y$j * ns_bcyl c y$k`] NS_PF_POLAR_LSM_ADD) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    REWRITE_TAC[o_DEF; LIFT_DROP] THEN MATCH_MP_TAC NS_PF_STATE_AT0_SMOOTH THEN ASM_REWRITE_TAC[ETA_AX];
    REWRITE_TAC[o_DEF; LIFT_DROP] THEN MATCH_MP_TAC NS_PF_STATE_AT0_SMOOTH THEN ASM_REWRITE_TAC[ETA_AX];
    REWRITE_TAC[o_DEF; LIFT_DROP] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `pm:real^(3,2)finite_sum->real^1`; `a:real^2`]
                  NS_PF_STATE_GRAPHFIELD_SMOOTH) THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Fragment f16: the graph relations of the band-n chart readings of a      *)
(* state along the shifted graph x |-> ns_pfpol_gr h n a x, x IN X3.         *)
(* ========================================================================= *)

let NS_PF_STATE_GRAPH_RELS = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm n (a:real^2) x.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\ x IN ns_pfst_X3 c g n
     ==> (!k. ns_st_meanc c g us Hs wpot Psi vth n (ns_pfpol_gr (ns69_h c) n a x)$k =
              ns_bQ n rpow ns_aexp (ns69_h c) *
              (ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$k)
                             (ns_unchart (ns69_h c) n x) -
               ns_bcyl c (ns_unchart (ns69_h c) n x)$k)) /\
         (!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
                ==> ns_st_cov c g us Hs wpot Psi vth n i j (ns_pfpol_gr (ns69_h c) n a x) =
                    lift((ns_bQ n rpow ns_aexp (ns69_h c)) pow 2 *
                         (ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$i *
                                            ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$j)
                                        (ns_unchart (ns69_h c) n x) -
                          ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$i)
                                        (ns_unchart (ns69_h c) n x) *
                          ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$j)
                                        (ns_unchart (ns69_h c) n x)))) /\
         (!k. ns_bchart c n (fstcart(ns_pfpol_gr (ns69_h c) n a x))$k =
              ns_bQ n rpow ns_aexp (ns69_h c) * ns_bcyl c (ns_unchart (ns69_h c) n x)$k) /\
         (!k. ns_st_mres c g us Hs wpot wpr Psi vth pm n (ns_pfpol_gr (ns69_h c) n a x)$k =
              ns_bQ n rpow (&2 * ns_aexp (ns69_h c) + &1 / &2) *
              ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ea c g us Hs wpot wpr Psi vth pm a) w$k)
                            (ns_unchart (ns69_h c) n x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_unchart (ns69_h c) n x IN ns_pfst_R3 c g` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_PF_STATE_X3_PROPS]; ALL_TAC] THEN
  MP_TAC(SPEC_ALL NS_PF_STATE_VEL_PR_SMOOTH) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (ns_pfst_D c g) (ns_pfst_ua c g us Hs wpot Psi vth a) /\
                smooth_map_on (ns_pfst_D c g) (ns_pfst_ea c g us Hs wpot wpr Psi vth pm a)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_pfst_ua; ns_pfst_ea] THEN CONJ_TAC THEN
    MATCH_MP_TAC NS_PF_STATE_PHYS_SHIFT_SMOOTH THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC_ALL NS_PF_STATE_RES_LIFT_SMOOTH) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ns_st_meanc; VECTOR_SUB_COMPONENT; NS_PF_POLAR_GR; NS_PF_STATE_BCHART_EQ;
                             VECTOR_MUL_COMPONENT; REAL_SUB_LDISTRIB] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `ns_aexp (ns69_h c)`;
                   `ns_st_vel c g us Hs wpot Psi vth`; `a:real^2`; `x:real^3`; `k:num`] NS_PF_STATE_CMEAN_GRAPH) THEN
    ASM_REWRITE_TAC[GSYM ns_pfst_ua];
    REPEAT STRIP_TAC THEN REWRITE_TAC[ns_st_cov; GSYM ns_pfst_ua] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `ns_aexp (ns69_h c)`;
                   `ns_st_vel c g us Hs wpot Psi vth`; `a:real^2`; `x:real^3`; `i:num`; `j:num`] NS_PF_STATE_COV_GRAPH) THEN
    ASM_REWRITE_TAC[GSYM ns_pfst_ua];
    REWRITE_TAC[NS_PF_POLAR_GR; NS_PF_STATE_BCHART_EQ; VECTOR_MUL_COMPONENT];
    GEN_TAC THEN REWRITE_TAC[ns_st_mres] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `&2 * ns_aexp (ns69_h c) + &1 / &2`;
                   `ns_st_res c g us Hs wpot wpr Psi vth pm`; `a:real^2`; `x:real^3`; `k:num`] NS_PF_STATE_CMEAN_GRAPH) THEN
    ASM_REWRITE_TAC[GSYM ns_pfst_ea]]);;

(* ========================================================================= *)
(* Fragment f17: assembly of the exact mean balances of Proposition 8.1 on   *)
(* the whole chart domain ldom (bands n >= n0): the theta, z and radial      *)
(* rows of the band-n mean residual as chart expressions in the mean         *)
(* correction mc, the wave covariance W, the base B0, the base stress Sg and *)
(* the mean pressure view.                                                   *)
(* ========================================================================= *)

let NS_PF_STATE_PT_SETUP = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm n p.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
     ==> ns69_fixed c /\ fstcart p IN ns_pfst_X3 c g n /\
         ns_unchart (ns69_h c) n (fstcart p) IN ns_pfst_R3 c g /\
         p = ns_pfpol_gr (ns69_h c) n
               (ns_Jipow (ns_clev (ns69_h c) n) (sndcart p) - ns_yph (ns69_h c) (ns_unchart (ns69_h c) n (fstcart p)))
               (fstcart p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  SUBGOAL_THEN `fstcart (p:real^(3,2)finite_sum) IN ns_pfst_X3 c g n` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_STATE_CDOM_X3 THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `p IN ns_ldom (ns69_h c)` THEN REWRITE_TAC[ns_ldom; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[NS_PF_POLAR_GR_POINT] THEN ASM_MESON_TAC[NS_PF_STATE_X3_PROPS]);;

(* Smoothness of the chart bracket functions on S5.                         *)
let NS_PF_STATE_BRACKET_S5 = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm n.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm
     ==> (!k. smooth_map_on {q:real^(3,2)finite_sum | fstcart q IN ns_pfst_X3 c g n}
                (\q. lift(ns_st_meanc c g us Hs wpot Psi vth n q$k))) /\
         (!k. smooth_map_on {q:real^(3,2)finite_sum | fstcart q IN ns_pfst_X3 c g n}
                (\q. lift(ns_bchart c n (fstcart q)$k))) /\
         (!i j. smooth_map_on {q:real^(3,2)finite_sum | fstcart q IN ns_pfst_X3 c g n}
                (ns_st_cov c g us Hs wpot Psi vth n i j)) /\
         (!k. smooth_map_on {q:real^(3,2)finite_sum | fstcart q IN ns_pfst_X3 c g n}
                (\q. lift(ns_bstress c n (fstcart q)$k))) /\
         smooth_map_on {q:real^(3,2)finite_sum | fstcart q IN ns_pfst_X3 c g n}
                (ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) pm) /\
         open {q:real^(3,2)finite_sum | fstcart q IN ns_pfst_X3 c g n}`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  SUBGOAL_THEN `open {q:real^(3,2)finite_sum | fstcart q IN ns_pfst_X3 c g n}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_STATE_OPEN_FST5; NS_PF_STATE_OPEN_X3]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY GEN_TAC THEN TRY GEN_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC NS_PF_STATE_MC_S5 THEN
    MAP_EVERY EXISTS_TAC [`wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                          `pm:real^(3,2)finite_sum->real^1`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_SIMP_TAC[NS_PF_STATE_BCH_S5];
    MATCH_MP_TAC NS_PF_STATE_COVV_S5 THEN
    MAP_EVERY EXISTS_TAC [`wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                          `pm:real^(3,2)finite_sum->real^1`] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_SIMP_TAC[NS_PF_STATE_BST_S5];
    MATCH_MP_TAC NS_PF_STATE_VIEW_S5 THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ns_st_regular c g us Hs wpot wpr Psi vth pm` THEN
    REWRITE_TAC[ns_st_regular; IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC[]]);;

(* Final algebra of a chart row: Q-powers, unchart scaling, field identity.  *)
let NS_PF_STATE_FINAL_ALG_TAC =
  SUBGOAL_THEN `ns_unchart (ns69_h c) n x0$1 = sqrt(ns_bQ n) * x0$1` SUBST1_TAC THENL
   [REWRITE_TAC[ns_unchart; VECTOR_3]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (x0:real^3)$1` ASSUME_TAC THENL [ASM_MESON_TAC[NS_PF_STATE_X3_PROPS]; ALL_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `n:num`] NS_PF_STATE_QPOW) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY UNDISCH_TAC [`&0 < (x0:real^3)$1`; `&0 < sqrt(ns_bQ n)`; `sqrt(ns_bQ n) pow 2 = ns_bQ n`] THEN
  CONV_TAC REAL_FIELD;;

(* Smoothness of a sum of products of smooth lifted real functions.         *)
let NS_PF_STATE_SM4_TAC =
  REWRITE_TAC[LIFT_ADD; LIFT_DROP; ETA_AX] THEN
  REPEAT(MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC) THEN
  TRY(MATCH_MP_TAC NS_PF_POLAR_SMOOTH_MUL THEN ASM_REWRITE_TAC[]) THEN ASM_REWRITE_TAC[ETA_AX];;

let NS_PF_STATE_P81_TH = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm n p.
ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
    ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
    ==> let h = ns69_h c and mc = ns_st_meanc c g us Hs wpot Psi vth n
        and W = ns_st_cov c g us Hs wpot Psi vth n and B0 = \q:real^(3,2)finite_sum. ns_bchart c n (fstcart q)
        and Sg = \q:real^(3,2)finite_sum. ns_bstress c n (fstcart q) and R = (fstcart p)$1 in
        ns_st_mres c g us Hs wpot wpr Psi vth pm n p$2 =
          drop(ns_cop_t h n (\q. lift(mc q$2)) p) +
          drop(ns_cop_r h n (\q. lift(B0 q$1 * mc q$2 + mc q$1 * B0 q$2 + mc q$1 * mc q$2 + drop(W 1 2 q))) p) +
          &2 / R * (B0 p$1 * mc p$2 + mc p$1 * B0 p$2 + mc p$1 * mc p$2 + drop(W 1 2 p)) +
          drop(ns_cop_z h n (\q. lift(B0 q$3 * mc q$2 + B0 q$2 * mc q$3 + mc q$3 * mc q$2 + drop(W 3 2 q))) p) -
          ns_beps h n *
          (drop(ns_cop_r h n (ns_cop_r h n (\q. lift(mc q$2))) p) +
           inv R * drop(ns_cop_r h n (\q. lift(mc q$2)) p) +
           drop(ns_cop_z h n (ns_cop_z h n (\q. lift(mc q$2))) p) - mc p$2 / R pow 2) -
          (drop(ns_cop_r h n (\q. lift(Sg q$1)) p) + &2 / R * Sg p$1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  MP_TAC(SPEC_ALL NS_PF_STATE_PT_SETUP) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `x0 = fstcart (p:real^(3,2)finite_sum)` THEN
  ABBREV_TAC `a = ns_Jipow (ns_clev (ns69_h c) n) (sndcart (p:real^(3,2)finite_sum)) - ns_yph (ns69_h c) (ns_unchart (ns69_h c) n x0)` THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `p:real^(3,2)finite_sum`
                          then SUBST1_TAC th else failwith "not p") THEN
  REWRITE_TAC[NS_PF_POLAR_GR] THEN
  MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`n:num`]) NS_PF_STATE_BRACKET_S5) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`n:num`; `a:real^2`; `x0:real^3`]) NS_PF_STATE_GRAPH_RELS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `ns_unchart (ns69_h c) n x0`]) NS_PF_STATE_ROWS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV)
          (ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `a:real^2`; `\q:real^(3,2)finite_sum. lift(ns_st_meanc c g us Hs wpot Psi vth n q$2)`; `(\y. ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$2) y - ns_bcyl c y$2)`; `ns_bQ n rpow ns_aexp (ns69_h c)`; `x0:real^3`]
                  NS_PF_STATE_CTERM)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST
     [ASM_REWRITE_TAC[] THEN NO_TAC;
      ASM_REWRITE_TAC[] THEN NO_TAC;
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `1`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `3`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `2`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `1`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `3`]) NS_PF_STATE_PHI_SMOOTH) THEN
      ASM_REWRITE_TAC[ARITH] THEN SIMP_TAC[] THEN NO_TAC;
      
      X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`n:num`; `a:real^2`; `x:real^3`]) NS_PF_STATE_GRAPH_RELS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[ARITH; NS_PF_POLAR_GR; NS_PF_STATE_BSTRESS_EQ; VECTOR_MUL_COMPONENT; VECTOR_2; LIFT_DROP] THEN
      AP_TERM_TAC THEN CONV_TAC REAL_RING];
    STRIP_TAC] THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV)
          (ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `a:real^2`; `\q:real^(3,2)finite_sum. lift(ns_bchart c n (fstcart q)$1 * ns_st_meanc c g us Hs wpot Psi vth n q$2 + ns_st_meanc c g us Hs wpot Psi vth n q$1 * ns_bchart c n (fstcart q)$2 + ns_st_meanc c g us Hs wpot Psi vth n q$1 * ns_st_meanc c g us Hs wpot Psi vth n q$2 + drop(ns_st_cov c g us Hs wpot Psi vth n 1 2 q))`; `(\y. ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$1 * ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$2) y - ns_bcyl c y$1 * ns_bcyl c y$2)`; `(ns_bQ n rpow ns_aexp (ns69_h c)) pow 2`; `x0:real^3`]
                  NS_PF_STATE_CTERM)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST
     [ASM_REWRITE_TAC[] THEN NO_TAC;
      NS_PF_STATE_SM4_TAC THEN NO_TAC;
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `1`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `3`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `2`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `1`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `3`]) NS_PF_STATE_PHI_SMOOTH) THEN
      ASM_REWRITE_TAC[ARITH] THEN SIMP_TAC[] THEN NO_TAC;
      
      X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`n:num`; `a:real^2`; `x:real^3`]) NS_PF_STATE_GRAPH_RELS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[ARITH; NS_PF_POLAR_GR; NS_PF_STATE_BSTRESS_EQ; VECTOR_MUL_COMPONENT; VECTOR_2; LIFT_DROP] THEN
      AP_TERM_TAC THEN CONV_TAC REAL_RING];
    STRIP_TAC] THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV)
          (ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `a:real^2`; `\q:real^(3,2)finite_sum. lift(ns_bchart c n (fstcart q)$3 * ns_st_meanc c g us Hs wpot Psi vth n q$2 + ns_bchart c n (fstcart q)$2 * ns_st_meanc c g us Hs wpot Psi vth n q$3 + ns_st_meanc c g us Hs wpot Psi vth n q$3 * ns_st_meanc c g us Hs wpot Psi vth n q$2 + drop(ns_st_cov c g us Hs wpot Psi vth n 3 2 q))`; `(\y. ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$3 * ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$2) y - ns_bcyl c y$3 * ns_bcyl c y$2)`; `(ns_bQ n rpow ns_aexp (ns69_h c)) pow 2`; `x0:real^3`]
                  NS_PF_STATE_CTERM)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST
     [ASM_REWRITE_TAC[] THEN NO_TAC;
      NS_PF_STATE_SM4_TAC THEN NO_TAC;
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `1`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `3`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `2`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `1`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `3`]) NS_PF_STATE_PHI_SMOOTH) THEN
      ASM_REWRITE_TAC[ARITH] THEN SIMP_TAC[] THEN NO_TAC;
      
      X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`n:num`; `a:real^2`; `x:real^3`]) NS_PF_STATE_GRAPH_RELS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[ARITH; NS_PF_POLAR_GR; NS_PF_STATE_BSTRESS_EQ; VECTOR_MUL_COMPONENT; VECTOR_2; LIFT_DROP] THEN
      AP_TERM_TAC THEN CONV_TAC REAL_RING];
    STRIP_TAC] THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV)
          (ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `a:real^2`; `\q:real^(3,2)finite_sum. lift(ns_bstress c n (fstcart q)$1)`; `(\m. drop(ns69_Tth c (ns_pfpol_pol(pastecart m (lift(&0))))))`; `ns_bQ n rpow (&2 * ns_aexp (ns69_h c))`; `x0:real^3`]
                  NS_PF_STATE_CTERM)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST
     [ASM_REWRITE_TAC[] THEN NO_TAC;
      ASM_REWRITE_TAC[] THEN NO_TAC;
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `1`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `3`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `2`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `1`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `3`]) NS_PF_STATE_PHI_SMOOTH) THEN
      ASM_REWRITE_TAC[ARITH] THEN SIMP_TAC[] THEN NO_TAC;
      
      X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`n:num`; `a:real^2`; `x:real^3`]) NS_PF_STATE_GRAPH_RELS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[ARITH; NS_PF_POLAR_GR; NS_PF_STATE_BSTRESS_EQ; VECTOR_MUL_COMPONENT; VECTOR_2; LIFT_DROP] THEN
      AP_TERM_TAC THEN CONV_TAC REAL_RING];
    STRIP_TAC] THEN
  ASM_SIMP_TAC[ARITH; ISPEC `ns_pfst_ea c g us Hs wpot wpr Psi vth pm a` NS_PF_POLAR_CYL_COMPONENTS;
               LIFT_DROP; NS_PF_STATE_BSTRESS_EQ; NS_PF_STATE_BCHART_EQ;
               VECTOR_MUL_COMPONENT; VECTOR_2] THEN
  NS_PF_STATE_FINAL_ALG_TAC);;

let NS_PF_STATE_P81_Z = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm n p.
ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
    ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
    ==> let h = ns69_h c and mc = ns_st_meanc c g us Hs wpot Psi vth n
        and W = ns_st_cov c g us Hs wpot Psi vth n and B0 = \q:real^(3,2)finite_sum. ns_bchart c n (fstcart q)
        and Sg = \q:real^(3,2)finite_sum. ns_bstress c n (fstcart q) and R = (fstcart p)$1 in
        ns_st_mres c g us Hs wpot wpr Psi vth pm n p$3 =
          drop(ns_cop_t h n (\q. lift(mc q$3)) p) +
          drop(ns_cop_r h n (\q. lift(B0 q$1 * mc q$3 + mc q$1 * B0 q$3 + mc q$1 * mc q$3 + drop(W 1 3 q))) p) +
          inv R * (B0 p$1 * mc p$3 + mc p$1 * B0 p$3 + mc p$1 * mc p$3 + drop(W 1 3 p)) +
          drop(ns_cop_z h n (\q. lift(&2 * B0 q$3 * mc q$3 + mc q$3 pow 2 + drop(W 3 3 q) +
                                      drop(ns_view h n (&2 * ns_aexp h) pm q))) p) -
          ns_beps h n *
          (drop(ns_cop_r h n (ns_cop_r h n (\q. lift(mc q$3))) p) +
           inv R * drop(ns_cop_r h n (\q. lift(mc q$3)) p) +
           drop(ns_cop_z h n (ns_cop_z h n (\q. lift(mc q$3))) p)) -
          (drop(ns_cop_r h n (\q. lift(Sg q$2)) p) + inv R * Sg p$2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  MP_TAC(SPEC_ALL NS_PF_STATE_PT_SETUP) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `x0 = fstcart (p:real^(3,2)finite_sum)` THEN
  ABBREV_TAC `a = ns_Jipow (ns_clev (ns69_h c) n) (sndcart (p:real^(3,2)finite_sum)) - ns_yph (ns69_h c) (ns_unchart (ns69_h c) n x0)` THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `p:real^(3,2)finite_sum`
                          then SUBST1_TAC th else failwith "not p") THEN
  REWRITE_TAC[NS_PF_POLAR_GR] THEN
  MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`n:num`]) NS_PF_STATE_BRACKET_S5) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`n:num`; `a:real^2`; `x0:real^3`]) NS_PF_STATE_GRAPH_RELS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `ns_unchart (ns69_h c) n x0`]) NS_PF_STATE_ROWS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV)
          (ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `a:real^2`; `\q:real^(3,2)finite_sum. lift(ns_st_meanc c g us Hs wpot Psi vth n q$3)`; `(\y. ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$3) y - ns_bcyl c y$3)`; `ns_bQ n rpow ns_aexp (ns69_h c)`; `x0:real^3`]
                  NS_PF_STATE_CTERM)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST
     [ASM_REWRITE_TAC[] THEN NO_TAC;
      ASM_REWRITE_TAC[] THEN NO_TAC;
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `1`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `3`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `2`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `1`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `3`]) NS_PF_STATE_PHI_SMOOTH) THEN
      ASM_REWRITE_TAC[ARITH] THEN SIMP_TAC[] THEN NO_TAC;
      
      X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`n:num`; `a:real^2`; `x:real^3`]) NS_PF_STATE_GRAPH_RELS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[ARITH; NS_PF_POLAR_GR; NS_PF_STATE_BSTRESS_EQ; VECTOR_MUL_COMPONENT; VECTOR_2; LIFT_DROP] THEN
      AP_TERM_TAC THEN CONV_TAC REAL_RING];
    STRIP_TAC] THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV)
          (ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `a:real^2`; `\q:real^(3,2)finite_sum. lift(ns_bchart c n (fstcart q)$1 * ns_st_meanc c g us Hs wpot Psi vth n q$3 + ns_st_meanc c g us Hs wpot Psi vth n q$1 * ns_bchart c n (fstcart q)$3 + ns_st_meanc c g us Hs wpot Psi vth n q$1 * ns_st_meanc c g us Hs wpot Psi vth n q$3 + drop(ns_st_cov c g us Hs wpot Psi vth n 1 3 q))`; `(\y. ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$1 * ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$3) y - ns_bcyl c y$1 * ns_bcyl c y$3)`; `(ns_bQ n rpow ns_aexp (ns69_h c)) pow 2`; `x0:real^3`]
                  NS_PF_STATE_CTERM)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST
     [ASM_REWRITE_TAC[] THEN NO_TAC;
      NS_PF_STATE_SM4_TAC THEN NO_TAC;
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `1`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `3`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `2`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `1`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `3`]) NS_PF_STATE_PHI_SMOOTH) THEN
      ASM_REWRITE_TAC[ARITH] THEN SIMP_TAC[] THEN NO_TAC;
      
      X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`n:num`; `a:real^2`; `x:real^3`]) NS_PF_STATE_GRAPH_RELS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[ARITH; NS_PF_POLAR_GR; NS_PF_STATE_BSTRESS_EQ; VECTOR_MUL_COMPONENT; VECTOR_2; LIFT_DROP] THEN
      AP_TERM_TAC THEN CONV_TAC REAL_RING];
    STRIP_TAC] THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV)
          (ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `a:real^2`; `\q:real^(3,2)finite_sum. lift(&2 * ns_bchart c n (fstcart q)$3 * ns_st_meanc c g us Hs wpot Psi vth n q$3 + ns_st_meanc c g us Hs wpot Psi vth n q$3 pow 2 + drop(ns_st_cov c g us Hs wpot Psi vth n 3 3 q) + drop(ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) pm q))`; `(\y. (ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$3 * ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$3) y - ns_bcyl c y$3 * ns_bcyl c y$3) + (\m. drop(pm(pastecart m (ns_yph (ns69_h c) m + a)))) y)`; `ns_bQ n rpow (&2 * ns_aexp (ns69_h c))`; `x0:real^3`]
                  NS_PF_STATE_CTERM)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST
     [ASM_REWRITE_TAC[] THEN NO_TAC;
      (REWRITE_TAC[LIFT_ADD; LIFT_DROP; ETA_AX; REAL_POW_2] THEN
       REPEAT((MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN ORELSE MATCH_MP_TAC NS_PF_POLAR_SMOOTH_MUL) THEN
              ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST; ETA_AX] THEN TRY CONJ_TAC) THEN
       ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST; ETA_AX]) THEN NO_TAC;
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `1`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `3`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `2`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `1`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `3`]) NS_PF_STATE_PHI_SMOOTH) THEN
      ASM_REWRITE_TAC[ARITH] THEN SIMP_TAC[] THEN NO_TAC;
      (MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `3`]) NS_PF_STATE_PHI_SMOOTH) THEN
       ASM_REWRITE_TAC[ARITH] THEN STRIP_TAC THEN
       MP_TAC(ISPECL [`ns_pfst_R3 c g`; `(\y. ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$3 * ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$3) y - ns_bcyl c y$3 * ns_bcyl c y$3)`;
                      `\m:real^3. drop((pm:real^(3,2)finite_sum->real^1)(pastecart m (ns_yph (ns69_h c) m + a)))`]
                     NS_PF_POLAR_LSM_ADD) THEN
       ASM_SIMP_TAC[NS_PF_STATE_OPEN_R3] THEN SIMP_TAC[]) THEN NO_TAC;
      X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`n:num`; `a:real^2`; `x:real^3`]) NS_PF_STATE_GRAPH_RELS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`ns69_h c`; `n:num`] NS_PF_STATE_QPOW) THEN STRIP_TAC THEN
      ASM_SIMP_TAC[ARITH; NS_PF_POLAR_GR; NS_PF_STATE_VIEW_GRAPH; DROP_CMUL; LIFT_DROP] THEN
      AP_TERM_TAC THEN UNDISCH_TAC `sqrt(ns_bQ n) pow 2 = ns_bQ n` THEN CONV_TAC REAL_RING];
    STRIP_TAC] THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV)
          (ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `a:real^2`; `\q:real^(3,2)finite_sum. lift(ns_bstress c n (fstcart q)$2)`; `(\m. drop(ns69_Tz c (ns_pfpol_pol(pastecart m (lift(&0))))))`; `ns_bQ n rpow (&2 * ns_aexp (ns69_h c))`; `x0:real^3`]
                  NS_PF_STATE_CTERM)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST
     [ASM_REWRITE_TAC[] THEN NO_TAC;
      ASM_REWRITE_TAC[] THEN NO_TAC;
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `1`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `3`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `2`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `1`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `3`]) NS_PF_STATE_PHI_SMOOTH) THEN
      ASM_REWRITE_TAC[ARITH] THEN SIMP_TAC[] THEN NO_TAC;
      
      X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`n:num`; `a:real^2`; `x:real^3`]) NS_PF_STATE_GRAPH_RELS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[ARITH; NS_PF_POLAR_GR; NS_PF_STATE_BSTRESS_EQ; VECTOR_MUL_COMPONENT; VECTOR_2; LIFT_DROP] THEN
      AP_TERM_TAC THEN CONV_TAC REAL_RING];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`(\y. ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$3 * ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$3) y - ns_bcyl c y$3 * ns_bcyl c y$3)`;
                 `\m:real^3. drop((pm:real^(3,2)finite_sum->real^1)(pastecart m (ns_yph (ns69_h c) m + a)))`;
                 `ns_unchart (ns69_h c) n x0`; `2`] NS_PF_POLAR_D1_ADD) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_PF_POLAR_D1_DIFF THEN EXISTS_TAC `ns_pfst_R3 c g` THEN
    ASM_SIMP_TAC[NS_PF_STATE_OPEN_R3] THEN
    MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `3`]) NS_PF_STATE_PHI_SMOOTH) THEN
    ASM_REWRITE_TAC[ARITH] THEN SIMP_TAC[];
    REWRITE_TAC[] THEN DISCH_TAC] THEN
  ASM_SIMP_TAC[ARITH; ISPEC `ns_pfst_ea c g us Hs wpot wpr Psi vth pm a` NS_PF_POLAR_CYL_COMPONENTS;
               LIFT_DROP; NS_PF_STATE_BSTRESS_EQ; NS_PF_STATE_BCHART_EQ;
               VECTOR_MUL_COMPONENT; VECTOR_2] THEN
  NS_PF_STATE_FINAL_ALG_TAC);;

let NS_PF_STATE_P81_R = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm n p.
ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
    ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
    ==> let h = ns69_h c and mc = ns_st_meanc c g us Hs wpot Psi vth n
        and W = ns_st_cov c g us Hs wpot Psi vth n and B0 = \q:real^(3,2)finite_sum. ns_bchart c n (fstcart q)
        and R = (fstcart p)$1 in
        ns_st_mres c g us Hs wpot wpr Psi vth pm n p$1 =
          (drop(ns_cop_t h n (\q. lift(mc q$1)) p) +
             drop(ns_cop_r h n (\q. lift(B0 q$1 * mc q$1 + mc q$1 * B0 q$1 + mc q$1 * mc q$1 + drop(W 1 1 q))) p) +
             inv R * ((B0 p$1 * mc p$1 + mc p$1 * B0 p$1 + mc p$1 * mc p$1 + drop(W 1 1 p)) -
                      (B0 p$2 * mc p$2 + mc p$2 * B0 p$2 + mc p$2 * mc p$2 + drop(W 2 2 p))) +
             drop(ns_cop_z h n (\q. lift(B0 q$3 * mc q$1 + B0 q$1 * mc q$3 + mc q$3 * mc q$1 + drop(W 3 1 q))) p) -
             ns_beps h n *
             (drop(ns_cop_r h n (ns_cop_r h n (\q. lift(mc q$1))) p) +
              inv R * drop(ns_cop_r h n (\q. lift(mc q$1)) p) +
              drop(ns_cop_z h n (ns_cop_z h n (\q. lift(mc q$1))) p) - mc p$1 / R pow 2)) +
          drop(ns_cop_r h n (ns_view h n (&2 * ns_aexp h) pm) p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN BETA_TAC THEN
  MP_TAC(SPEC_ALL NS_PF_STATE_PT_SETUP) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `x0 = fstcart (p:real^(3,2)finite_sum)` THEN
  ABBREV_TAC `a = ns_Jipow (ns_clev (ns69_h c) n) (sndcart (p:real^(3,2)finite_sum)) - ns_yph (ns69_h c) (ns_unchart (ns69_h c) n x0)` THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `p:real^(3,2)finite_sum`
                          then SUBST1_TAC th else failwith "not p") THEN
  REWRITE_TAC[NS_PF_POLAR_GR] THEN
  MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`n:num`]) NS_PF_STATE_BRACKET_S5) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`n:num`; `a:real^2`; `x0:real^3`]) NS_PF_STATE_GRAPH_RELS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `ns_unchart (ns69_h c) n x0`]) NS_PF_STATE_ROWS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV)
          (ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `a:real^2`; `\q:real^(3,2)finite_sum. lift(ns_st_meanc c g us Hs wpot Psi vth n q$1)`; `(\y. ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$1) y - ns_bcyl c y$1)`; `ns_bQ n rpow ns_aexp (ns69_h c)`; `x0:real^3`]
                  NS_PF_STATE_CTERM)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST
     [ASM_REWRITE_TAC[] THEN NO_TAC;
      ASM_REWRITE_TAC[] THEN NO_TAC;
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `1`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `3`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `2`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `1`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `3`]) NS_PF_STATE_PHI_SMOOTH) THEN
      ASM_REWRITE_TAC[ARITH] THEN SIMP_TAC[] THEN NO_TAC;
      
      X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`n:num`; `a:real^2`; `x:real^3`]) NS_PF_STATE_GRAPH_RELS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[ARITH; NS_PF_POLAR_GR; NS_PF_STATE_BSTRESS_EQ; VECTOR_MUL_COMPONENT; VECTOR_2; LIFT_DROP] THEN
      AP_TERM_TAC THEN CONV_TAC REAL_RING];
    STRIP_TAC] THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV)
          (ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `a:real^2`; `\q:real^(3,2)finite_sum. lift(ns_bchart c n (fstcart q)$1 * ns_st_meanc c g us Hs wpot Psi vth n q$1 + ns_st_meanc c g us Hs wpot Psi vth n q$1 * ns_bchart c n (fstcart q)$1 + ns_st_meanc c g us Hs wpot Psi vth n q$1 * ns_st_meanc c g us Hs wpot Psi vth n q$1 + drop(ns_st_cov c g us Hs wpot Psi vth n 1 1 q))`; `(\y. ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$1 * ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$1) y - ns_bcyl c y$1 * ns_bcyl c y$1)`; `(ns_bQ n rpow ns_aexp (ns69_h c)) pow 2`; `x0:real^3`]
                  NS_PF_STATE_CTERM)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST
     [ASM_REWRITE_TAC[] THEN NO_TAC;
      NS_PF_STATE_SM4_TAC THEN NO_TAC;
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `1`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `3`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `2`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `1`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `3`]) NS_PF_STATE_PHI_SMOOTH) THEN
      ASM_REWRITE_TAC[ARITH] THEN SIMP_TAC[] THEN NO_TAC;
      
      X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`n:num`; `a:real^2`; `x:real^3`]) NS_PF_STATE_GRAPH_RELS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[ARITH; NS_PF_POLAR_GR; NS_PF_STATE_BSTRESS_EQ; VECTOR_MUL_COMPONENT; VECTOR_2; LIFT_DROP] THEN
      AP_TERM_TAC THEN CONV_TAC REAL_RING];
    STRIP_TAC] THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV)
          (ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `a:real^2`; `\q:real^(3,2)finite_sum. lift(ns_bchart c n (fstcart q)$3 * ns_st_meanc c g us Hs wpot Psi vth n q$1 + ns_bchart c n (fstcart q)$1 * ns_st_meanc c g us Hs wpot Psi vth n q$3 + ns_st_meanc c g us Hs wpot Psi vth n q$3 * ns_st_meanc c g us Hs wpot Psi vth n q$1 + drop(ns_st_cov c g us Hs wpot Psi vth n 3 1 q))`; `(\y. ns_pfpol_ravg (\w. ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$3 * ns_pfpol_cyl (ns_pfst_ua c g us Hs wpot Psi vth a) w$1) y - ns_bcyl c y$3 * ns_bcyl c y$1)`; `(ns_bQ n rpow ns_aexp (ns69_h c)) pow 2`; `x0:real^3`]
                  NS_PF_STATE_CTERM)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST
     [ASM_REWRITE_TAC[] THEN NO_TAC;
      NS_PF_STATE_SM4_TAC THEN NO_TAC;
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `1`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `3`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `2`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `1`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `3`]) NS_PF_STATE_PHI_SMOOTH) THEN
      ASM_REWRITE_TAC[ARITH] THEN SIMP_TAC[] THEN NO_TAC;
      
      X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`n:num`; `a:real^2`; `x:real^3`]) NS_PF_STATE_GRAPH_RELS) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[ARITH; NS_PF_POLAR_GR; NS_PF_STATE_BSTRESS_EQ; VECTOR_MUL_COMPONENT; VECTOR_2; LIFT_DROP] THEN
      AP_TERM_TAC THEN CONV_TAC REAL_RING];
    STRIP_TAC] THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV)
          (ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `a:real^2`; `ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) (pm:real^(3,2)finite_sum->real^1)`; `(\m. drop(pm(pastecart m (ns_yph (ns69_h c) m + a))))`; `ns_bQ n rpow (&2 * ns_aexp (ns69_h c))`; `x0:real^3`]
                  NS_PF_STATE_CTERM)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST
     [ASM_REWRITE_TAC[] THEN NO_TAC;
      ASM_REWRITE_TAC[] THEN NO_TAC;
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `1`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `1`; `3`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `2`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `1`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `2`]) NS_PF_STATE_PHI_SMOOTH) THEN
      MP_TAC(ISPECL ([`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`; `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `pm:real^(3,2)finite_sum->real^1`] @ [`a:real^2`; `3`; `3`]) NS_PF_STATE_PHI_SMOOTH) THEN
      ASM_REWRITE_TAC[ARITH] THEN SIMP_TAC[] THEN NO_TAC;
      
      X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
      REWRITE_TAC[NS_PF_STATE_VIEW_GRAPH; LIFT_CMUL; LIFT_DROP]];
    STRIP_TAC] THEN
  ASM_SIMP_TAC[ARITH; ISPEC `ns_pfst_ea c g us Hs wpot wpr Psi vth pm a` NS_PF_POLAR_CYL_COMPONENTS;
               LIFT_DROP; NS_PF_STATE_BSTRESS_EQ; NS_PF_STATE_BCHART_EQ;
               VECTOR_MUL_COMPONENT; VECTOR_2] THEN
  NS_PF_STATE_FINAL_ALG_TAC);;


(* ========================================================================= *)
(* Fragment f18: the statements NS_PF_STATE_PROP_8_1_LDOM,                   *)
(* NS_PROP_8_1 (shell form) and NS_PF_STATE_PROP_8_1_RADIAL.                *)
(* ========================================================================= *)

let NS_PF_STATE_PROP_8_1_LDOM = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm n p.
    ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
    ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
    ==> let h = ns69_h c and mc = ns_st_meanc c g us Hs wpot Psi vth n
        and W = ns_st_cov c g us Hs wpot Psi vth n and B0 = \q:real^(3,2)finite_sum. ns_bchart c n (fstcart q)
        and Sg = \q:real^(3,2)finite_sum. ns_bstress c n (fstcart q) and R = (fstcart p)$1 in
        ns_st_mres c g us Hs wpot wpr Psi vth pm n p$2 =
          drop(ns_cop_t h n (\q. lift(mc q$2)) p) +
          drop(ns_cop_r h n (\q. lift(B0 q$1 * mc q$2 + mc q$1 * B0 q$2 + mc q$1 * mc q$2 + drop(W 1 2 q))) p) +
          &2 / R * (B0 p$1 * mc p$2 + mc p$1 * B0 p$2 + mc p$1 * mc p$2 + drop(W 1 2 p)) +
          drop(ns_cop_z h n (\q. lift(B0 q$3 * mc q$2 + B0 q$2 * mc q$3 + mc q$3 * mc q$2 + drop(W 3 2 q))) p) -
          ns_beps h n *
          (drop(ns_cop_r h n (ns_cop_r h n (\q. lift(mc q$2))) p) +
           inv R * drop(ns_cop_r h n (\q. lift(mc q$2)) p) +
           drop(ns_cop_z h n (ns_cop_z h n (\q. lift(mc q$2))) p) - mc p$2 / R pow 2) -
          (drop(ns_cop_r h n (\q. lift(Sg q$1)) p) + &2 / R * Sg p$1) /\
        ns_st_mres c g us Hs wpot wpr Psi vth pm n p$3 =
          drop(ns_cop_t h n (\q. lift(mc q$3)) p) +
          drop(ns_cop_r h n (\q. lift(B0 q$1 * mc q$3 + mc q$1 * B0 q$3 + mc q$1 * mc q$3 + drop(W 1 3 q))) p) +
          inv R * (B0 p$1 * mc p$3 + mc p$1 * B0 p$3 + mc p$1 * mc p$3 + drop(W 1 3 p)) +
          drop(ns_cop_z h n (\q. lift(&2 * B0 q$3 * mc q$3 + mc q$3 pow 2 + drop(W 3 3 q) +
                                      drop(ns_view h n (&2 * ns_aexp h) pm q))) p) -
          ns_beps h n *
          (drop(ns_cop_r h n (ns_cop_r h n (\q. lift(mc q$3))) p) +
           inv R * drop(ns_cop_r h n (\q. lift(mc q$3)) p) +
           drop(ns_cop_z h n (ns_cop_z h n (\q. lift(mc q$3))) p)) -
          (drop(ns_cop_r h n (\q. lift(Sg q$2)) p) + inv R * Sg p$2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC_ALL NS_PF_STATE_P81_TH) THEN MP_TAC(SPEC_ALL NS_PF_STATE_P81_Z) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN SIMP_TAC[]);;

let NS_PROP_8_1 = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm n p.
    ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
    ns69g_n0 g <= n /\ p IN ns_cshell c
    ==> let h = ns69_h c and mc = ns_st_meanc c g us Hs wpot Psi vth n
        and W = ns_st_cov c g us Hs wpot Psi vth n and B0 = \q:real^(3,2)finite_sum. ns_bchart c n (fstcart q)
        and Sg = \q:real^(3,2)finite_sum. ns_bstress c n (fstcart q) and R = (fstcart p)$1 in
        ns_st_mres c g us Hs wpot wpr Psi vth pm n p$2 =
          drop(ns_cop_t h n (\q. lift(mc q$2)) p) +
          drop(ns_cop_r h n (\q. lift(B0 q$1 * mc q$2 + mc q$1 * B0 q$2 + mc q$1 * mc q$2 + drop(W 1 2 q))) p) +
          &2 / R * (B0 p$1 * mc p$2 + mc p$1 * B0 p$2 + mc p$1 * mc p$2 + drop(W 1 2 p)) +
          drop(ns_cop_z h n (\q. lift(B0 q$3 * mc q$2 + B0 q$2 * mc q$3 + mc q$3 * mc q$2 + drop(W 3 2 q))) p) -
          ns_beps h n *
          (drop(ns_cop_r h n (ns_cop_r h n (\q. lift(mc q$2))) p) +
           inv R * drop(ns_cop_r h n (\q. lift(mc q$2)) p) +
           drop(ns_cop_z h n (ns_cop_z h n (\q. lift(mc q$2))) p) - mc p$2 / R pow 2) -
          (drop(ns_cop_r h n (\q. lift(Sg q$1)) p) + &2 / R * Sg p$1) /\
        ns_st_mres c g us Hs wpot wpr Psi vth pm n p$3 =
          drop(ns_cop_t h n (\q. lift(mc q$3)) p) +
          drop(ns_cop_r h n (\q. lift(B0 q$1 * mc q$3 + mc q$1 * B0 q$3 + mc q$1 * mc q$3 + drop(W 1 3 q))) p) +
          inv R * (B0 p$1 * mc p$3 + mc p$1 * B0 p$3 + mc p$1 * mc p$3 + drop(W 1 3 p)) +
          drop(ns_cop_z h n (\q. lift(&2 * B0 q$3 * mc q$3 + mc q$3 pow 2 + drop(W 3 3 q) +
                                      drop(ns_view h n (&2 * ns_aexp h) pm q))) p) -
          ns_beps h n *
          (drop(ns_cop_r h n (ns_cop_r h n (\q. lift(mc q$3))) p) +
           inv R * drop(ns_cop_r h n (\q. lift(mc q$3)) p) +
           drop(ns_cop_z h n (ns_cop_z h n (\q. lift(mc q$3))) p)) -
          (drop(ns_cop_r h n (\q. lift(Sg q$2)) p) + inv R * Sg p$2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_PF_STATE_PROP_8_1_LDOM THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `p IN ns_cshell c` THEN SIMP_TAC[ns_cshell; ns_shell; ns_ldom; IN_ELIM_THM]);;

let NS_PF_STATE_REGULAR_PM0 = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm.
     ns_st_regular c g us Hs wpot wpr Psi vth pm
     ==> ns_st_regular c g us Hs wpot wpr Psi vth (\q:real^(3,2)finite_sum. vec 0:real^1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_st_regular; IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `G:real^(3,2)finite_sum->real^1` THEN
  DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (DISJ_CASES_THEN2 SUBST1_TAC SUBST1_TAC)) THENL
   [ASM_MESON_TAC[]; ASM_MESON_TAC[]; REWRITE_TAC[SMOOTH_MAP_ON_CONST; ns_zper]]);;

let NS_PF_STATE_VIEW0_COPR = prove
 (`!h n b (p:real^(3,2)finite_sum).
     drop(ns_cop_r h n (ns_view h n b (\q:real^(3,2)finite_sum. vec 0:real^1)) p) = &0`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `ns_view h n b (\q:real^(3,2)finite_sum. vec 0:real^1) = (\q. vec 0)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_view; VECTOR_MUL_RZERO]; ALL_TAC] THEN
  REWRITE_TAC[ns_cop_r; ns_tdir; PARTIAL_DERIVATIVE_CONST; VECTOR_MUL_RZERO; VECTOR_ADD_LID; DROP_VEC]);;

let NS_PF_STATE_PROP_8_1_RADIAL = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm n p.
    ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
    ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
    ==> let h = ns69_h c and mc = ns_st_meanc c g us Hs wpot Psi vth n
        and W = ns_st_cov c g us Hs wpot Psi vth n and B0 = \q:real^(3,2)finite_sum. ns_bchart c n (fstcart q)
        and R = (fstcart p)$1 in
        drop(ns_st_gr c g us Hs wpot wpr Psi vth n p) =
          --(drop(ns_cop_t h n (\q. lift(mc q$1)) p) +
             drop(ns_cop_r h n (\q. lift(B0 q$1 * mc q$1 + mc q$1 * B0 q$1 + mc q$1 * mc q$1 + drop(W 1 1 q))) p) +
             inv R * ((B0 p$1 * mc p$1 + mc p$1 * B0 p$1 + mc p$1 * mc p$1 + drop(W 1 1 p)) -
                      (B0 p$2 * mc p$2 + mc p$2 * B0 p$2 + mc p$2 * mc p$2 + drop(W 2 2 p))) +
             drop(ns_cop_z h n (\q. lift(B0 q$3 * mc q$1 + B0 q$1 * mc q$3 + mc q$3 * mc q$1 + drop(W 3 1 q))) p) -
             ns_beps h n *
             (drop(ns_cop_r h n (ns_cop_r h n (\q. lift(mc q$1))) p) +
              inv R * drop(ns_cop_r h n (\q. lift(mc q$1)) p) +
              drop(ns_cop_z h n (ns_cop_z h n (\q. lift(mc q$1))) p) - mc p$1 / R pow 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `\q:real^(3,2)finite_sum. vec 0:real^1`; `n:num`; `p:real^(3,2)finite_sum`] NS_PF_STATE_P81_R) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_STATE_REGULAR_PM0 THEN
    EXISTS_TAC `pm:real^(3,2)finite_sum->real^1` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[ns_st_gr; LIFT_DROP; NS_PF_STATE_VIEW0_COPR; REAL_ADD_RID] THEN
  DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f19: mean updates. Additivity of graph partials and curls        *)
(* (NS_PF_STATE_GP_ADD, a renamed copy of NS_PF_CORE_GP_ADD of               *)
(* ns_pf_cycle_core.ml); the curl of an azimuthal field Phi(mer z) e_theta   *)
(* in cylindrical components; NS_PF_STATE_CCYL_CHANGE, MEANC_CHANGE and      *)
(* COV_INVARIANT.                                                            *)
(* ========================================================================= *)

let NS_PF_STATE_GP_ADD = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^N) V i z y.
     (\w. U (fstcart w) (sndcart w)) differentiable (at (pastecart z y)) /\
     (\w. V (fstcart w) (sndcart w)) differentiable (at (pastecart z y))
     ==> ns_gpartial h i (\z y. U z y + V z y) z y = ns_gpartial h i U z y + ns_gpartial h i V z y`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `Uj = \w. (U:real^(3,1)finite_sum->real^2->real^N) (fstcart w) (sndcart w)` THEN
  ABBREV_TAC `Vj = \w. (V:real^(3,1)finite_sum->real^2->real^N) (fstcart w) (sndcart w)` THEN
  SUBGOAL_THEN `(\w. (\z y. (U:real^(3,1)finite_sum->real^2->real^N) z y + V z y) (fstcart w) (sndcart w)) =
                (\w. Uj w + Vj w)` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Uj"; "Vj"] THEN REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(\w. (Uj:real^((3,1)finite_sum,2)finite_sum->real^N) w + Vj w) differentiable
                (at (pastecart z y))` ASSUME_TAC THENL
   [MATCH_MP_TAC DIFFERENTIABLE_ADD THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `\z y. (U:real^(3,1)finite_sum->real^2->real^N) z y + V z y`; `i:num`;
                 `pastecart (z:real^(3,1)finite_sum) (y:real^2)`] NS_PF_GRAPH_GPARTIAL_EQ) THEN
  MP_TAC(ISPECL [`h:real`; `U:real^(3,1)finite_sum->real^2->real^N`; `i:num`;
                 `pastecart (z:real^(3,1)finite_sum) (y:real^2)`] NS_PF_GRAPH_GPARTIAL_EQ) THEN
  MP_TAC(ISPECL [`h:real`; `V:real^(3,1)finite_sum->real^2->real^N`; `i:num`;
                 `pastecart (z:real^(3,1)finite_sum) (y:real^2)`] NS_PF_GRAPH_GPARTIAL_EQ) THEN
  ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL [`Uj:real^((3,1)finite_sum,2)finite_sum->real^N`;
                 `frechet_derivative (Uj:real^((3,1)finite_sum,2)finite_sum->real^N) (at (pastecart z y))`;
                 `Vj:real^((3,1)finite_sum,2)finite_sum->real^N`;
                 `frechet_derivative (Vj:real^((3,1)finite_sum,2)finite_sum->real^N) (at (pastecart z y))`;
                 `at (pastecart (z:real^(3,1)finite_sum) (y:real^2))`] HAS_DERIVATIVE_ADD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP HAS_FRECHET_DERIVATIVE_UNIQUE_AT th]));;

let NS_PF_STATE_GCURL_ADD = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^3) V z y.
     (\w. U (fstcart w) (sndcart w)) differentiable (at (pastecart z y)) /\
     (\w. V (fstcart w) (sndcart w)) differentiable (at (pastecart z y))
     ==> ns_gcurl h (\z y. U z y + V z y) z y = ns_gcurl h U z y + ns_gcurl h V z y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_gcurl] THEN
  ASM_SIMP_TAC[NS_PF_STATE_GP_ADD] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT] THEN REAL_ARITH_TAC);;

let NS_PF_STATE_POT_SPLIT = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot Psi (dPsi:real^(3,2)finite_sum->real^1).
     ns_st_pot c g us Hs wpot (\q. Psi q + dPsi q) =
     (\z y. ns_st_pot c g us Hs wpot Psi z y + drop(dPsi(pastecart (ns_mer z) y)) % ns_eth (fstcart z))`,
  REWRITE_TAC[FUN_EQ_THM; ns_st_pot; DROP_ADD; VECTOR_ADD_RDISTRIB] THEN VECTOR_ARITH_TAC);;

let NS_PF_STATE_DPSI_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm (dPsi:real^(3,2)finite_sum->real^1) dv.
     ns69_fixed c /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     ns_st_regular c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) pm
     ==> smooth_map_on (ns_creg c g) dPsi /\ smooth_map_on (ns_creg c g) dv`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (ns_creg c g) (Psi:real^(3,2)finite_sum->real^1) /\
                smooth_map_on (ns_creg c g) (vth:real^(3,2)finite_sum->real^1) /\
                smooth_map_on (ns_creg c g) (\q. (Psi:real^(3,2)finite_sum->real^1) q + dPsi q) /\
                smooth_map_on (ns_creg c g) (\q. (vth:real^(3,2)finite_sum->real^1) q + dv q)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_st_regular c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) pm` THEN
    UNDISCH_TAC `ns_st_regular c g us Hs wpot wpr Psi vth pm` THEN
    REWRITE_TAC[ns_st_regular; IN_INSERT; NOT_IN_EMPTY] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `dPsi = (\q. ((Psi:real^(3,2)finite_sum->real^1) q + dPsi q) - Psi q) /\
                dv = (\q. ((vth:real^(3,2)finite_sum->real^1) q + dv q) - vth q)`
  (fun th -> ONCE_REWRITE_TAC[th]) THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN
  ASM_SIMP_TAC[NS_PF_STATE_OPEN_CREG; ETA_AX]);;

let NS_PF_STATE_PD_FST = prove
 (`!(G:real^3->real^N) (w:real^(3,1)finite_sum) i.
     G differentiable (at (fstcart w))
     ==> (1 <= i /\ i <= 3 ==> partial_derivative i (G o fstcart) w = partial_derivative i G (fstcart w)) /\
         partial_derivative 4 (G o fstcart) w = vec 0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!j. partial_derivative j ((G:real^3->real^N) o fstcart) w =
                    frechet_derivative G (at (fstcart (w:real^(3,1)finite_sum))) (fstcart(basis j:real^(3,1)finite_sum))`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CHAIN; DIFFERENTIABLE_LINEAR; LINEAR_FSTCART;
                              PARTIAL_DERIVATIVE_LINEAR];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [STRIP_TAC THEN ASM_SIMP_TAC[NS_SIM_BASIS_SPACE; partial_derivative];
    REWRITE_TAC[NS_SIM_BASIS_TIME] THEN
    MP_TAC(ISPECL [`G:real^3->real^N`; `fstcart(w:real^(3,1)finite_sum)`] NS_PF_POLAR_FD_LINEAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o MATCH_MP LINEAR_0)]);;

let NS_PF_STATE_AZI_CYL_EQ = prove
 (`!(Phi:real^3->real^1) (w:real^(3,1)finite_sum).
     &0 < (fstcart w)$1
     ==> ns_pfpol_cyl (\z. drop(Phi(ns_mer z)) % ns_eth(fstcart z)) w =
         vector[&0; drop(Phi(fstcart w)); &0]`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `w = pastecart (fstcart w) (lift(drop(sndcart(w:real^(3,1)finite_sum))))` SUBST1_TAC THENL
   [REWRITE_TAC[LIFT_DROP; PASTECART_FST_SND]; ALL_TAC] THEN
  REWRITE_TAC[ns_pfpol_cyl] THEN
  ASM_SIMP_TAC[NS_PF_POLAR_MER_POL; NS_PF_POLAR_ER_POL] THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP] THEN
  REWRITE_TAC[ns_pfpol_er; ns_pfpol_eth; DOT_LMUL; VECTOR_MUL_COMPONENT; DOT_3; VECTOR_3; CART_EQ;
              DIMINDEX_3; FORALL_3] THEN
  MP_TAC(SPEC `drop(sndcart(w:real^(3,1)finite_sum))` SIN_CIRCLE) THEN CONV_TAC REAL_RING);;

let NS_PF_STATE_AZI_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) (Phi:real^3->real^1).
     ns69_fixed c /\ smooth_map_on (ns_pfst_R3 c g) Phi
     ==> smooth_map_on (ns_pfst_D c g) (\z. drop(Phi(ns_mer z)) % ns_eth(fstcart z))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `open (ns_pfst_D c g)` ASSUME_TAC THENL [ASM_SIMP_TAC[NS_PF_STATE_OPEN_D]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `(\z:real^(3,1)finite_sum. (Phi:real^3->real^1)(ns_mer z)) = Phi o ns_mer` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_pfst_R3 c g` THEN
    ASM_SIMP_TAC[NS_PF_STATE_OPEN_R3] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN MESON_TAC[NS_PF_STATE_D_MER];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < ns_rr2 z}` THEN
      REWRITE_TAC[NS_PF_POLAR_MER_SMOOTH; NS_PF_STATE_D_RR2SET]];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < ns_rr2 z}` THEN
    REWRITE_TAC[NS_PF_SB_ETH_SMOOTH; NS_PF_STATE_D_RR2SET]]);;

let NS_PF_STATE_OPEN_FSTR3 = prove
 (`!(c:ns69ctx) (g:ns69geo). ns69_fixed c ==> open {w:real^(3,1)finite_sum | fstcart w IN ns_pfst_R3 c g}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  ASM_SIMP_TAC[NS_PF_STATE_OPEN_R3; LINEAR_CONTINUOUS_AT; LINEAR_FSTCART]);;

let NS_PF_STATE_CURL_AZI_CYL = prove
 (`!(c:ns69ctx) (g:ns69geo) (Phi:real^3->real^1) (m:real^3) s.
     ns69_fixed c /\ smooth_map_on (ns_pfst_R3 c g) Phi /\ m IN ns_pfst_R3 c g
     ==> ns_pfpol_cyl (ns_curl (\z. drop(Phi(ns_mer z)) % ns_eth(fstcart z))) (pastecart m s) =
         vector[--(ns_d1 2 (drop o Phi) m); &0; ns_d1 1 (drop o Phi) m + drop(Phi m) / m$1]`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `Phi:real^3->real^1`] NS_PF_STATE_AZI_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `u = \z:real^(3,1)finite_sum. drop((Phi:real^3->real^1)(ns_mer z)) % ns_eth(fstcart z)` THEN
  SUBGOAL_THEN `&0 < (m:real^3)$1` ASSUME_TAC THENL [ASM_MESON_TAC[NS_PF_STATE_R3_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `(u:real^(3,1)finite_sum->real^3) differentiable (at (ns_pfpol_pol(pastecart m s)))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_pfst_D c g` THEN
    ASM_SIMP_TAC[NS_PF_STATE_OPEN_D; NS_PF_STATE_POL_D];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Phi:real^3->real^1) differentiable (at m)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_pfst_R3 c g` THEN
    ASM_SIMP_TAC[NS_PF_STATE_OPEN_R3];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. partial_derivative k (\w. lift(ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$1)) (pastecart m s) = vec 0 /\
                    partial_derivative k (\w. lift(ns_pfpol_cyl u w$3)) (pastecart m s) = vec 0 /\
                    partial_derivative k (\w. lift(ns_pfpol_cyl u w$2)) (pastecart m s) =
                    partial_derivative k ((Phi:real^3->real^1) o fstcart) (pastecart m s)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `!w. w IN {w:real^(3,1)finite_sum | fstcart w IN ns_pfst_R3 c g}
                      ==> ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w = vector[&0; drop(Phi(fstcart w)); &0]`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN EXPAND_TAC "u" THEN
      MATCH_MP_TAC NS_PF_STATE_AZI_CYL_EQ THEN ASM_MESON_TAC[NS_PF_STATE_R3_POS];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS `partial_derivative k (\w:real^(3,1)finite_sum. vec 0:real^1) (pastecart m s)`;
      TRANS_TAC EQ_TRANS `partial_derivative k (\w:real^(3,1)finite_sum. vec 0:real^1) (pastecart m s)`;
      ALL_TAC] THEN
    TRY(CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[PARTIAL_DERIVATIVE_CONST]]) THEN
    MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `{w:real^(3,1)finite_sum | fstcart w IN ns_pfst_R3 c g}` THEN
    ASM_SIMP_TAC[NS_PF_STATE_OPEN_FSTR3; IN_ELIM_THM; FSTCART_PASTECART; VECTOR_3; LIFT_NUM; o_THM; LIFT_DROP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Phi:real^3->real^1`; `pastecart (m:real^3) (s:real^1)`] NS_PF_STATE_PD_FST) THEN
  ASM_REWRITE_TAC[FSTCART_PASTECART] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`u:real^(3,1)finite_sum->real^3`; `pastecart (m:real^3) (s:real^1)`] NS_PF_POLAR_K_CURL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[FSTCART_PASTECART] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; NS_PF_POLAR_CYL_COMPONENTS; VECTOR_3] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_pfpol_cd; ns_d1] THEN ASM_SIMP_TAC[ARITH; DROP_VEC] THEN
  SUBGOAL_THEN `lift o drop o (Phi:real^3->real^1) = Phi` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) (pastecart m s)$2 = drop(Phi m)` SUBST1_TAC THENL
   [EXPAND_TAC "u" THEN MP_TAC(ISPECL [`Phi:real^3->real^1`; `pastecart (m:real^3) (s:real^1)`] NS_PF_STATE_AZI_CYL_EQ) THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[VECTOR_3];
    ALL_TAC] THEN
  REWRITE_TAC[FSTCART_PASTECART] THEN REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f19b: NS_PF_STATE_CCYL_CHANGE.                                   *)
(* ========================================================================= *)

let NS_PF_STATE_CCYL_AS_CYL = prove
 (`!h n b (V:real^(3,1)finite_sum->real^2->real^3) (p:real^(3,2)finite_sum) th.
     &0 < (ns_unchart h n (fstcart p))$1
     ==> ns_ccyl h n b V p th =
         ns_bQ n rpow b %
         ns_pfpol_cyl (\z. V z (ns_Jipow (ns_clev h n) (sndcart p))) (pastecart (ns_unchart h n (fstcart p)) (lift th))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_ccyl; LET_DEF; LET_END_DEF; NS_PF_POLAR_CPOINT_POL] THEN
  AP_TERM_TAC THEN REWRITE_TAC[ns_pfpol_cyl; SNDCART_PASTECART; LIFT_DROP] THEN
  ASM_SIMP_TAC[NS_PF_POLAR_ER_POL]);;

let NS_PF_STATE_FRAME_DOTS = prove
 (`!th. ns_pfpol_eth th dot ns_pfpol_er th = &0 /\ ns_pfpol_eth th dot ns_pfpol_eth th = &1 /\
        ns_pfpol_eth th$3 = &0`,
  GEN_TAC THEN REWRITE_TAC[ns_pfpol_er; ns_pfpol_eth; DOT_3; VECTOR_3] THEN
  MP_TAC(SPEC `th:real` SIN_CIRCLE) THEN CONV_TAC REAL_RING);;

let NS_PF_STATE_CCYL_CHANGE = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm dPsi dv n p th.
    ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
    ns_st_regular c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) pm /\
    ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
    ==> let h = ns69_h c and A = ns_aexp (ns69_h c) in
        ns_ccyl h n A (ns_st_vel c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q)) p th =
        ns_ccyl h n A (ns_st_vel c g us Hs wpot Psi vth) p th +
        vector[--drop(ns_cop_z h n (ns_view h n (A - &1 / &2) dPsi) p);
               drop(ns_view h n A dv p);
               drop(ns_cop_r h n (ns_view h n (A - &1 / &2) dPsi) p) +
               drop(ns_view h n (A - &1 / &2) dPsi p) / (fstcart p)$1]:real^3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(SPEC_ALL NS_PF_STATE_PT_SETUP) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `x0 = fstcart (p:real^(3,2)finite_sum)` THEN
  ABBREV_TAC `a = ns_Jipow (ns_clev (ns69_h c) n) (sndcart (p:real^(3,2)finite_sum)) - ns_yph (ns69_h c) (ns_unchart (ns69_h c) n x0)` THEN
  STRIP_TAC THEN
  ABBREV_TAC `m0 = ns_unchart (ns69_h c) n x0` THEN
  SUBGOAL_THEN `&0 < (m0:real^3)$1` ASSUME_TAC THENL [ASM_MESON_TAC[NS_PF_STATE_R3_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_Jipow (ns_clev (ns69_h c) n) (sndcart (p:real^(3,2)finite_sum)) = ns_yph (ns69_h c) m0 + a`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "m0"] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                `pm:real^(3,2)finite_sum->real^1`; `dPsi:real^(3,2)finite_sum->real^1`;
                `dv:real^(3,2)finite_sum->real^1`] NS_PF_STATE_DPSI_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `Phi = (\m:real^3. (dPsi:real^(3,2)finite_sum->real^1)(pastecart m (ns_yph (ns69_h c) m + a)))` THEN
  SUBGOAL_THEN `smooth_map_on (ns_pfst_R3 c g) (Phi:real^3->real^1)` ASSUME_TAC THENL
   [EXPAND_TAC "Phi" THEN MATCH_MP_TAC NS_PF_STATE_GRAPHFIELD_SMOOTH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `z0 = ns_pfpol_pol(pastecart m0 (lift th))` THEN
  SUBGOAL_THEN `(z0:real^(3,1)finite_sum) IN ns_pfst_D c g /\ ns_mer z0 = m0` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "z0" THEN ASM_SIMP_TAC[NS_PF_STATE_POL_D; NS_PF_POLAR_MER_POL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_st_vel c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) z0 (ns_yph (ns69_h c) m0 + a) =
    ns_st_vel c g us Hs wpot Psi vth z0 (ns_yph (ns69_h c) m0 + a) +
    ns_curl (\z. drop((Phi:real^3->real^1)(ns_mer z)) % ns_eth(fstcart z)) z0 +
    drop(dv(pastecart m0 (ns_yph (ns69_h c) m0 + a))) % ns_eth(fstcart z0)` ASSUME_TAC THENL
   [MP_TAC(SPEC_ALL NS_PF_STATE_POT_SMOOTH) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `dPsi:real^(3,2)finite_sum->real^1`] NS_PF_STATE_ETHLIFT_SMOOTH) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[ns_st_vel; NS_PF_STATE_POT_SPLIT] THEN
    MP_TAC(ISPECL [`ns69_h c`; `ns_st_pot c g us Hs wpot Psi`;
                   `\z y. drop((dPsi:real^(3,2)finite_sum->real^1)(pastecart (ns_mer z) y)) % ns_eth(fstcart z)`;
                   `z0:real^(3,1)finite_sum`; `ns_yph (ns69_h c) m0 + a`] NS_PF_STATE_GCURL_ADD) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `{w:real^((3,1)finite_sum,2)finite_sum | fstcart w IN ns_pfst_D c g}` THEN
      ASM_SIMP_TAC[NS_PF_STATE_OPEN_OD; IN_ELIM_THM; FSTCART_PASTECART];
      DISCH_THEN(SUBST1_TAC o BETA_RULE)] THEN
    MP_TAC(ISPECL [`ns69_h c`; `{w:real^((3,1)finite_sum,2)finite_sum | fstcart w IN ns_pfst_D c g}`;
                   `\z y. drop((dPsi:real^(3,2)finite_sum->real^1)(pastecart (ns_mer z) y)) % ns_eth(fstcart z)`;
                   `a:real^2`; `z0:real^(3,1)finite_sum`] NS_PF_POLAR_SHIFT_CURL) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[NS_PF_STATE_OPEN_OD; IN_ELIM_THM; FSTCART_PASTECART] THEN ASM_MESON_TAC[NS_PF_STATE_D_RR2];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `ns_phys (ns69_h c) (\z y. drop((dPsi:real^(3,2)finite_sum->real^1)(pastecart (ns_mer z) (y + a))) %
                                          ns_eth(fstcart z)) =
                  (\z. drop((Phi:real^3->real^1)(ns_mer z)) % ns_eth(fstcart z))` SUBST1_TAC THENL
     [EXPAND_TAC "Phi" THEN REWRITE_TAC[FUN_EQ_THM; ns_phys]; ALL_TAC] THEN
    ASM_REWRITE_TAC[DROP_ADD; VECTOR_ADD_RDISTRIB] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) && lhs(concl th) = `p:real^(3,2)finite_sum`
                          then SUBST1_TAC th else failwith "not p") THEN
  MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns_aexp (ns69_h c)`;
                 `ns_st_vel c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q)`;
                 `ns_pfpol_gr (ns69_h c) n a x0`; `th:real`] NS_PF_STATE_CCYL_AS_CYL) THEN
  MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns_aexp (ns69_h c)`;
                 `ns_st_vel c g us Hs wpot Psi vth`;
                 `ns_pfpol_gr (ns69_h c) n a x0`; `th:real`] NS_PF_STATE_CCYL_AS_CYL) THEN
  ASM_REWRITE_TAC[NS_PF_POLAR_GR] THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `Phi:real^3->real^1`; `m0:real^3`; `lift th`] NS_PF_STATE_CURL_AZI_CYL) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_pfpol_cyl; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; SNDCART_PASTECART; LIFT_DROP] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m0:real^3`; `th:real`] NS_PF_POLAR_ER_POL) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[DOT_LADD; VECTOR_ADD_COMPONENT; DOT_LMUL; VECTOR_MUL_COMPONENT; NS_PF_STATE_FRAME_DOTS] THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV)
          (ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `a:real^2`;
                   `ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (dPsi:real^(3,2)finite_sum->real^1)`;
                   `drop o (Phi:real^3->real^1)`; `ns_bQ n rpow (ns_aexp (ns69_h c) - &1 / &2)`; `x0:real^3`]
                  NS_PF_STATE_CTERM)) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST
     [ASM_REWRITE_TAC[] THEN NO_TAC;
      MATCH_MP_TAC NS_PF_STATE_VIEW_S5 THEN ASM_REWRITE_TAC[] THEN NO_TAC;
      SUBGOAL_THEN `lift o drop o (Phi:real^3->real^1) = Phi` (fun th -> ASM_REWRITE_TAC[th]) THEN
      REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP] THEN NO_TAC;
      X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN EXPAND_TAC "Phi" THEN
      REWRITE_TAC[NS_PF_STATE_VIEW_GRAPH; o_THM; LIFT_CMUL; LIFT_DROP]];
    ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
  ASM_REWRITE_TAC[NS_PF_STATE_VIEW_GRAPH] THEN
  SUBGOAL_THEN `(dPsi:real^(3,2)finite_sum->real^1)(pastecart m0 (ns_yph (ns69_h c) m0 + a)) = Phi m0` SUBST1_TAC THENL
   [EXPAND_TAC "Phi" THEN REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[VECTOR_MUL_COMPONENT; VECTOR_ADD_COMPONENT; VECTOR_3; DROP_CMUL; o_THM] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(m0:real^3)$1 = sqrt(ns_bQ n) * (x0:real^3)$1` SUBST1_TAC THENL
   [UNDISCH_TAC `ns_unchart (ns69_h c) n x0 = m0` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ns_unchart; VECTOR_3]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (x0:real^3)$1` ASSUME_TAC THENL [ASM_MESON_TAC[NS_PF_STATE_X3_PROPS]; ALL_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `n:num`] NS_PF_STATE_QPOW) THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `th:real` SIN_CIRCLE) THEN
  MAP_EVERY UNDISCH_TAC [`&0 < (x0:real^3)$1`; `&0 < sqrt(ns_bQ n)`; `sqrt(ns_bQ n) pow 2 = ns_bQ n`] THEN
  CONV_TAC REAL_FIELD);;

let NS_PF_STATE_THMEAN_AT = prove
 (`!(f:real^(3,2)finite_sum->real->real^N) g p.
     (!th. f p th = g p th) ==> ns_thmean f p = ns_thmean g p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_thmean] THEN ASM_REWRITE_TAC[]);;

let NS_PF_STATE_THMEAN_ADDK = prove
 (`!(f:real^(3,2)finite_sum->real->real^N) (K:real^N) p.
     (\s. f p (drop s)) integrable_on interval[lift(&0),lift(&2 * pi)]
     ==> ns_thmean (\q th. f q th + K) p = ns_thmean f p + K`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_thmean] THEN
  ASM_SIMP_TAC[INTEGRAL_ADD; INTEGRABLE_CONST; INTEGRAL_CONST; CONTENT_1; LIFT_DROP] THEN
  SUBGOAL_THEN `drop(lift(&0)) <= drop(lift(&2 * pi))` ASSUME_TAC THENL
   [REWRITE_TAC[LIFT_DROP] THEN MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[CONTENT_1; LIFT_DROP; VECTOR_ADD_LDISTRIB; VECTOR_MUL_ASSOC] THEN
  SUBGOAL_THEN `inv(&2 * pi) * (&2 * pi - &0) = &1` SUBST1_TAC THENL
   [MP_TAC PI_POS THEN CONV_TAC REAL_FIELD; REWRITE_TAC[VECTOR_MUL_LID]]);;

let NS_PF_STATE_CCYL_INTEGRABLE = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm n b p.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\ fstcart p IN ns_pfst_X3 c g n
     ==> (\s. ns_ccyl (ns69_h c) n b (ns_st_vel c g us Hs wpot Psi vth) p (drop s))
           integrable_on interval[lift(&0),lift(&2 * pi)]`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
  SUBGOAL_THEN `(\s. ns_ccyl (ns69_h c) n b (ns_st_vel c g us Hs wpot Psi vth) p (drop s)) =
                (\w. ns_ccyl (ns69_h c) n b (ns_st_vel c g us Hs wpot Psi vth) (fstcart w) (drop(sndcart w))) o
                (\s. pastecart p s)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
  EXISTS_TAC `{w:real^((3,2)finite_sum,1)finite_sum | fstcart(fstcart w) IN ns_pfst_X3 c g n}` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN MATCH_MP_TAC NS_PF_STATE_CCYL6_LOC THEN
    EXISTS_TAC `ns_pfst_D c g` THEN ASM_SIMP_TAC[NS_PF_STATE_OPEN_D; NS_PF_STATE_OPEN_X3] THEN CONJ_TAC THENL
     [MESON_TAC[NS_PF_STATE_X3_LOC]; MP_TAC(SPEC_ALL NS_PF_STATE_VEL_PR_SMOOTH) THEN ASM_SIMP_TAC[]];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; FSTCART_PASTECART] THEN ASM_REWRITE_TAC[]]);;

let NS_PF_STATE_MEANC_CHANGE = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm dPsi dv n p.
    ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
    ns_st_regular c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) pm /\
    ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
    ==> let h = ns69_h c and A = ns_aexp (ns69_h c) in
        ns_st_meanc c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n p =
        ns_st_meanc c g us Hs wpot Psi vth n p +
        vector[--drop(ns_cop_z h n (ns_view h n (A - &1 / &2) dPsi) p);
               drop(ns_view h n A dv p);
               drop(ns_cop_r h n (ns_view h n (A - &1 / &2) dPsi) p) +
               drop(ns_view h n (A - &1 / &2) dPsi p) / (fstcart p)$1]:real^3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(SPEC_ALL NS_PF_STATE_PT_SETUP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_st_meanc; ns_cmean] THEN
  ABBREV_TAC `Kv = vector[--drop(ns_cop_z (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p);
               drop(ns_view (ns69_h c) n (ns_aexp (ns69_h c)) dv p);
               drop(ns_cop_r (ns69_h c) n (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p) +
               drop(ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi p) / (fstcart p)$1]:real^3` THEN
  SUBGOAL_THEN `!th. ns_ccyl (ns69_h c) n (ns_aexp (ns69_h c))
                       (ns_st_vel c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q)) p th =
                     ns_ccyl (ns69_h c) n (ns_aexp (ns69_h c)) (ns_st_vel c g us Hs wpot Psi vth) p th + Kv`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "Kv" THEN
    MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV) (SPEC_ALL NS_PF_STATE_CCYL_CHANGE)) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_thmean (ns_ccyl (ns69_h c) n (ns_aexp (ns69_h c))
                  (ns_st_vel c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q))) p =
                ns_thmean (\q th. ns_ccyl (ns69_h c) n (ns_aexp (ns69_h c)) (ns_st_vel c g us Hs wpot Psi vth) q th + Kv) p`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_STATE_THMEAN_AT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_ccyl (ns69_h c) n (ns_aexp (ns69_h c)) (ns_st_vel c g us Hs wpot Psi vth)`;
                 `Kv:real^3`; `p:real^(3,2)finite_sum`] NS_PF_STATE_THMEAN_ADDK) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC NS_PF_STATE_CCYL_INTEGRABLE THEN
    MAP_EVERY EXISTS_TAC [`wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                          `pm:real^(3,2)finite_sum->real^1`] THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  VECTOR_ARITH_TAC);;

let NS_PF_STATE_COV_INVARIANT = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm dPsi dv n p i j.
    ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
    ns_st_regular c g us Hs wpot wpr (\q. Psi q + dPsi q) (\q. vth q + dv q) pm /\
    ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c)
    ==> ns_st_cov c g us Hs wpot (\q. Psi q + dPsi q) (\q. vth q + dv q) n i j p =
        ns_st_cov c g us Hs wpot Psi vth n i j p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(CONV_RULE(TOP_DEPTH_CONV let_CONV) (SPEC_ALL NS_PF_STATE_MEANC_CHANGE)) THEN
  ASM_REWRITE_TAC[ns_st_meanc] THEN
  REWRITE_TAC[VECTOR_ARITH `(a:real^3) - b = (c - b) + k <=> a = c + k`] THEN DISCH_TAC THEN
  MP_TAC(GEN `th:real` (CONV_RULE(TOP_DEPTH_CONV let_CONV) (SPEC_ALL NS_PF_STATE_CCYL_CHANGE))) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[ns_st_cov] THEN MATCH_MP_TAC NS_PF_STATE_THMEAN_AT THEN
  ASM_REWRITE_TAC[VECTOR_ARITH `((a:real^3) + k) - (b + k) = a - b`]);;

