(* ========================================================================= *)
(* Unit ns_pf_graph: the bridge (6.4). The physical Navier-Stokes residual   *)
(* and curl of a curried lifted Cartesian field U z Y restricted to the      *)
(* graph Y = Y(r,t) of the phase map (6.3) are the restrictions of the graph *)
(* (lifted) residual and curl: NS_BRIDGE_RESIDUAL and NS_BRIDGE_CURL.        *)
(*                                                                           *)
(* Fragment f0: the generic chain rule for a jointly differentiable curried  *)
(* field U x y composed with a graph map x |-> (x, Y x), and the smoothness  *)
(* of the field of derivatives w |-> D U(w)(G w). No Section 6-9 data.       *)
(* ========================================================================= *)

needs "src/ns_sec69_base.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Partial derivatives of the two slices of a jointly differentiable field.  *)
(* ------------------------------------------------------------------------- *)

let NS_PF_GRAPH_SLICE_PD = prove
 (`!(U:real^M->real^P->real^N) z y i.
     (\w. U (fstcart w) (sndcart w)) differentiable (at (pastecart z y))
     ==> partial_derivative i (\x. U x y) z =
         frechet_derivative (\w. U (fstcart w) (sndcart w)) (at (pastecart z y))
                            (pastecart (basis i) (vec 0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x. (U:real^M->real^P->real^N) x y) =
    (\w. U (fstcart w) (sndcart w)) o (\x. pastecart x y)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\x:real^M. pastecart x (y:real^P)) has_derivative
     (\h. pastecart h (vec 0))) (at z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_PASTECART THEN
    REWRITE_TAC[HAS_DERIVATIVE_ID; HAS_DERIVATIVE_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`i:num`; `\x:real^M. pastecart x (y:real^P)`;
                 `\w:real^(M,P)finite_sum. (U:real^M->real^P->real^N) (fstcart w) (sndcart w)`;
                 `z:real^M`] PARTIAL_DERIVATIVE_CHAIN) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[differentiable]; DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `i:num` o
    MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE) THEN
  REWRITE_TAC[]);;

let NS_PF_GRAPH_SLICE_FD = prove
 (`!(U:real^M->real^P->real^N) z y k.
     (\w. U (fstcart w) (sndcart w)) differentiable (at (pastecart z y))
     ==> frechet_derivative (U z) (at y) k =
         frechet_derivative (\w. U (fstcart w) (sndcart w)) (at (pastecart z y))
                            (pastecart (vec 0) k)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `((U:real^M->real^P->real^N) z has_derivative
     (frechet_derivative (\w. U (fstcart w) (sndcart w)) (at (pastecart z y)) o
      (\k. pastecart (vec 0) k))) (at y)`
  MP_TAC THENL
   [SUBGOAL_THEN
     `(U:real^M->real^P->real^N) z =
      (\w. U (fstcart w) (sndcart w)) o (\y. pastecart z y)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART];
      ALL_TAC] THEN
    MATCH_MP_TAC DIFF_CHAIN_AT THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_DERIVATIVE_PASTECART THEN
      REWRITE_TAC[HAS_DERIVATIVE_ID; HAS_DERIVATIVE_CONST];
      ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS]];
    DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP HAS_FRECHET_DERIVATIVE_UNIQUE_AT th]) THEN
    REWRITE_TAC[o_THM]]);;

(* ------------------------------------------------------------------------- *)
(* The chain rule along a graph map x |-> (x, Y x).                           *)
(* ------------------------------------------------------------------------- *)

let NS_PF_GRAPH_CHAIN = prove
 (`!(U:real^M->real^P->real^N) (Y:real^M->real^P) z i.
     (\w. U (fstcart w) (sndcart w)) differentiable (at (pastecart z (Y z))) /\
     Y differentiable (at z)
     ==> partial_derivative i (\x. U x (Y x)) z =
         partial_derivative i (\x. U x (Y z)) z +
         frechet_derivative (U z) (at (Y z)) (partial_derivative i Y z)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[NS_PF_GRAPH_SLICE_PD; NS_PF_GRAPH_SLICE_FD] THEN
  SUBGOAL_THEN
   `(\x. (U:real^M->real^P->real^N) x (Y x)) =
    (\w. U (fstcart w) (sndcart w)) o (\x. pastecart x (Y x))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\x:real^M. pastecart x ((Y:real^M->real^P) x)) has_derivative
     (\h. pastecart h (frechet_derivative Y (at z) h))) (at z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_PASTECART THEN
    ASM_REWRITE_TAC[HAS_DERIVATIVE_ID; GSYM FRECHET_DERIVATIVE_WORKS; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`i:num`; `\x:real^M. pastecart x ((Y:real^M->real^P) x)`;
                 `\w:real^(M,P)finite_sum. (U:real^M->real^P->real^N) (fstcart w) (sndcart w)`;
                 `z:real^M`] PARTIAL_DERIVATIVE_CHAIN) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_MESON_TAC[differentiable]; DISCH_THEN SUBST1_TAC] THEN
  FIRST_ASSUM(MP_TAC o SPEC `i:num` o
    MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE) THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM partial_derivative] THEN
  SUBGOAL_THEN
   `linear (frechet_derivative (\w. (U:real^M->real^P->real^N) (fstcart w) (sndcart w))
                               (at (pastecart z ((Y:real^M->real^P) z))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP LINEAR_ADD th)]) THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[PASTECART_ADD; VECTOR_ADD_LID; VECTOR_ADD_RID]);;

(* ------------------------------------------------------------------------- *)
(* Smoothness of the field of derivatives w |-> D f(w)(G w).                 *)
(* ------------------------------------------------------------------------- *)

let NS_PF_GRAPH_FD_EXPAND = prove
 (`!(f:real^M->real^N) w v.
     f differentiable (at w)
     ==> frechet_derivative f (at w) v =
         vsum(1..dimindex(:M)) (\k. v$k % frechet_derivative f (at w) (basis k))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP LINEAR_FRECHET_DERIVATIVE) THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM BASIS_EXPANSION] THEN
  ASM_SIMP_TAC[LINEAR_VSUM; FINITE_NUMSEG; o_DEF; LINEAR_CMUL]);;

let NS_PF_GRAPH_SMOOTH_FD = prove
 (`!s (f:real^M->real^N) (G:real^M->real^M).
     open s /\ smooth_map_on s f /\ smooth_map_on s G
     ==> smooth_map_on s (\w. frechet_derivative f (at w) (G w))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC
   `\w. vsum(1..dimindex(:M))
          (\k. drop(lift((G:real^M->real^M) w$k)) %
               frechet_derivative (f:real^M->real^N) (at w) (basis k))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `w:real^M` THEN DISCH_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_PF_GRAPH_FD_EXPAND THEN
    ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s:real^M->bool`;
    `\k w. drop(lift((G:real^M->real^M) w$k)) %
           frechet_derivative (f:real^M->real^N) (at w) (basis k)`;
    `1..dimindex(:M)`] SMOOTH_MAP_ON_VSUM_OPEN) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\w. lift((G:real^M->real^M) w$k)`;
                 `\w. frechet_derivative (f:real^M->real^N) (at w) (basis k)`]
         SMOOTH_MAP_ON_MUL_DROP_OPEN) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COMPONENT; SMOOTH_MAP_ON_FRECHET_DERIVATIVE]);;

(* ------------------------------------------------------------------------- *)
(* Fragment f1: the phase map Y(z) = r^(d_r) v_r + t v_t of (6.3) on         *)
(* physical points z = (x, t) with r = |(x1, x2)| > 0: smoothness, its       *)
(* partial derivatives (they are ns_ygrad), smoothness of ns_ygrad.          *)
(* ------------------------------------------------------------------------- *)

let NS_PF_GRAPH_YPH_MER = prove
 (`!h (z:real^(3,1)finite_sum).
     ns_yph h (ns_mer z) =
     (sqrt(ns_rr2 z) rpow ns_dr h) % ns_vr + drop(sndcart z) % ns_vt`,
  REWRITE_TAC[ns_yph; ns_mer; VECTOR_3]);;

let NS_PF_GRAPH_SQRT_SMOOTH = prove
 (`smooth_map_on {z:real^(3,1)finite_sum | &0 < ns_rr2 z} (\z. lift(sqrt(ns_rr2 z)))`,
  MP_TAC(ISPECL [`{z:real^(3,1)finite_sum | &0 < ns_rr2 z}`;
                 `\z:real^(3,1)finite_sum. lift(ns_rr2 z)`]
         SMOOTH_MAP_ON_LIFT_SQRT) THEN
  REWRITE_TAC[NS_FL_OPEN_RR2_POS; LIFT_DROP; IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN SIMP_TAC[] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
  REWRITE_TAC[SUBSET_UNIV; NS_FL_RR2_SMOOTH]);;

let NS_PF_GRAPH_SQRT_RPOW_SMOOTH = prove
 (`!e. smooth_map_on {z:real^(3,1)finite_sum | &0 < ns_rr2 z}
                     (\z. lift(sqrt(ns_rr2 z) rpow e))`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`{z:real^(3,1)finite_sum | &0 < ns_rr2 z}`;
                 `\z:real^(3,1)finite_sum. lift(sqrt(ns_rr2 z))`; `e:real`]
         SMOOTH_MAP_ON_LIFT_RPOW) THEN
  REWRITE_TAC[NS_FL_OPEN_RR2_POS; LIFT_DROP; IN_ELIM_THM; NS_PF_GRAPH_SQRT_SMOOTH] THEN
  DISCH_THEN MATCH_MP_TAC THEN SIMP_TAC[SQRT_POS_LT]);;

let NS_PF_GRAPH_YPH_SMOOTH = prove
 (`!h. smooth_map_on {z:real^(3,1)finite_sum | &0 < ns_rr2 z} (\z. ns_yph h (ns_mer z))`,
  GEN_TAC THEN REWRITE_TAC[NS_PF_GRAPH_YPH_MER] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN REWRITE_TAC[NS_FL_OPEN_RR2_POS] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`{z:real^(3,1)finite_sum | &0 < ns_rr2 z}`;
                   `\z:real^(3,1)finite_sum. lift(sqrt(ns_rr2 z) rpow ns_dr h)`;
                   `\z:real^(3,1)finite_sum. ns_vr`] SMOOTH_MAP_ON_MUL_DROP_OPEN) THEN
    REWRITE_TAC[NS_FL_OPEN_RR2_POS; LIFT_DROP; NS_PF_GRAPH_SQRT_RPOW_SMOOTH;
                SMOOTH_MAP_ON_CONST];
    MP_TAC(ISPECL [`{z:real^(3,1)finite_sum | &0 < ns_rr2 z}`;
                   `sndcart:real^(3,1)finite_sum->real^1`;
                   `\z:real^(3,1)finite_sum. ns_vt`] SMOOTH_MAP_ON_MUL_DROP_OPEN) THEN
    REWRITE_TAC[NS_FL_OPEN_RR2_POS; SMOOTH_MAP_ON_CONST] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`{z:real^(3,1)finite_sum | &0 < ns_rr2 z}`;
                   `\z:real^(3,1)finite_sum. z`] SMOOTH_MAP_ON_SNDCART_OPEN) THEN
    REWRITE_TAC[NS_FL_OPEN_RR2_POS; SMOOTH_MAP_ON_ID; o_DEF; ETA_AX]]);;

let NS_PF_GRAPH_YPH_DIFF = prove
 (`!h (z:real^(3,1)finite_sum).
     &0 < ns_rr2 z ==> (\x. ns_yph h (ns_mer x)) differentiable (at z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
  EXISTS_TAC `{x:real^(3,1)finite_sum | &0 < ns_rr2 x}` THEN
  ASM_REWRITE_TAC[NS_FL_OPEN_RR2_POS; NS_PF_GRAPH_YPH_SMOOTH; IN_ELIM_THM]);;

(* A one-variable derivative: s |-> sqrt((a + s)^2 + b) rpow d at s = 0.     *)
let NS_PF_GRAPH_LINE_RPOW = prove
 (`!a b d. &0 < a pow 2 + b
     ==> ((\s. sqrt((a + s) pow 2 + b) rpow d) has_real_derivative
          (a / sqrt(a pow 2 + b)) * d * sqrt(a pow 2 + b) rpow (d - &1))
         (atreal (&0))`,
  REPEAT STRIP_TAC THEN REAL_DIFF_TAC THEN
  REWRITE_TAC[REAL_ADD_RID; REAL_ADD_LID] THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[REAL_POW_1; REAL_MUL_RID] THEN
  SUBGOAL_THEN `&0 < sqrt(a pow 2 + b)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT]; ASM_REWRITE_TAC[]] THEN
  UNDISCH_TAC `&0 < sqrt(a pow 2 + b)` THEN
  ABBREV_TAC `sq = sqrt(a pow 2 + b)` THEN
  ABBREV_TAC `rp = sq rpow (d - &1)` THEN CONV_TAC REAL_FIELD);;

(* Partial derivatives of x |-> sqrt(r2 x) rpow d_r.                         *)
let NS_PF_GRAPH_RR2_LINE0 = prove
 (`!(z:real^(3,1)finite_sum) i s.
     ~(i = 1 \/ i = 2) ==> ns_rr2 (z + s % basis i) = ns_rr2 z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DE_MORGAN_THM] THEN STRIP_TAC THEN
  ASM_CASES_TAC `i = 3` THEN ASM_REWRITE_TAC[NS_SIM_LINE_FORMS] THEN
  ASM_CASES_TAC `i = 4` THEN ASM_REWRITE_TAC[NS_SIM_LINE_FORMS] THEN
  SUBGOAL_THEN `basis i:real^(3,1)finite_sum = vec 0` SUBST1_TAC THENL
   [REWRITE_TAC[BASIS_EQ_0; DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_1; IN_NUMSEG] THEN
    ASM_ARITH_TAC;
    REWRITE_TAC[VECTOR_MUL_RZERO; VECTOR_ADD_RID]]);;

let NS_PF_GRAPH_RPOW_PD12 = prove
 (`!h (z:real^(3,1)finite_sum) i.
     &0 < ns_rr2 z /\ (i = 1 \/ i = 2)
     ==> partial_derivative i (\x. lift(sqrt(ns_rr2 x) rpow ns_dr h)) z =
         lift((fstcart z$i / sqrt(ns_rr2 z)) * ns_dr h *
              sqrt(ns_rr2 z) rpow (ns_dr h - &1))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_TAC THEN MATCH_MP_TAC NS_SIM_PD_LINE THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `{x:real^(3,1)finite_sum | &0 < ns_rr2 x}` THEN
    ASM_REWRITE_TAC[NS_FL_OPEN_RR2_POS; NS_PF_GRAPH_SQRT_RPOW_SMOOTH; IN_ELIM_THM];
    ALL_TAC] THEN
  REWRITE_TAC[LIFT_DROP] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC) THENL
   [SUBGOAL_THEN
     `(!s. ns_rr2 ((z:real^(3,1)finite_sum) + s % basis 1) =
           (fstcart z$1 + s) pow 2 + fstcart z$2 pow 2) /\
      ns_rr2 z = fstcart z$1 pow 2 + fstcart z$2 pow 2`
    (fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th) THENL
     [REWRITE_TAC[NS_SIM_LINE_FORMS] THEN REWRITE_TAC[ns_rr2]; ALL_TAC];
    SUBGOAL_THEN
     `(!s. ns_rr2 ((z:real^(3,1)finite_sum) + s % basis 2) =
           (fstcart z$2 + s) pow 2 + fstcart z$1 pow 2) /\
      ns_rr2 z = fstcart z$2 pow 2 + fstcart z$1 pow 2`
    (fun th -> REWRITE_TAC[th] THEN ASSUME_TAC th) THENL
     [REWRITE_TAC[NS_SIM_LINE_FORMS] THEN REWRITE_TAC[ns_rr2] THEN
      REPEAT STRIP_TAC THEN REAL_ARITH_TAC; ALL_TAC]] THEN
  MATCH_MP_TAC NS_PF_GRAPH_LINE_RPOW THEN ASM_MESON_TAC[]);;

let NS_PF_GRAPH_RPOW_PD0 = prove
 (`!h (z:real^(3,1)finite_sum) i.
     &0 < ns_rr2 z /\ ~(i = 1 \/ i = 2)
     ==> partial_derivative i (\x. lift(sqrt(ns_rr2 x) rpow ns_dr h)) z = vec 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM LIFT_NUM] THEN
  MATCH_MP_TAC NS_SIM_PD_LINE THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `{x:real^(3,1)finite_sum | &0 < ns_rr2 x}` THEN
    ASM_REWRITE_TAC[NS_FL_OPEN_RR2_POS; NS_PF_GRAPH_SQRT_RPOW_SMOOTH; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LIFT_DROP; NS_PF_GRAPH_RR2_LINE0; HAS_REAL_DERIVATIVE_CONST]);;

let NS_PF_GRAPH_SNDCART_PD = prove
 (`!(z:real^(3,1)finite_sum) i.
     partial_derivative i (sndcart:real^(3,1)finite_sum->real^1) z =
     if i = 4 then lift(&1) else vec 0`,
  REPEAT GEN_TAC THEN SIMP_TAC[PARTIAL_DERIVATIVE_LINEAR; LINEAR_SNDCART] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[NS_SIM_BASIS_TIME] THEN
  ASM_CASES_TAC `1 <= i /\ i <= 3` THEN ASM_SIMP_TAC[NS_SIM_BASIS_SPACE] THEN
  SUBGOAL_THEN `basis i:real^(3,1)finite_sum = vec 0` SUBST1_TAC THENL
   [REWRITE_TAC[BASIS_EQ_0; DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_1; IN_NUMSEG] THEN
    ASM_ARITH_TAC;
    REWRITE_TAC[SNDCART_VEC]]);;

(* A partial derivative of x |-> a(x) u + b(x) v (u, v constant vectors).    *)
let NS_PF_GRAPH_PD_AFFINE2 = prove
 (`!(a:real^M->real^1) (b:real^M->real^1) (u:real^N) (v:real^N) z i.
     a differentiable (at z) /\ b differentiable (at z)
     ==> partial_derivative i (\x. drop(a x) % u + drop(b x) % v) z =
         drop(partial_derivative i a z) % u + drop(partial_derivative i b z) % v`,
  REWRITE_TAC[FRECHET_DERIVATIVE_WORKS] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `((\x. drop((a:real^M->real^1) x) % (u:real^N) + drop((b:real^M->real^1) x) % (v:real^N))
     has_derivative
     (\h. drop(frechet_derivative a (at z) h) % u +
          drop(frechet_derivative b (at z) h) % v)) (at z)`
  MP_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC HAS_DERIVATIVE_VMUL_DROP THEN ASM_REWRITE_TAC[ETA_AX];
    DISCH_THEN(MP_TAC o SPEC `i:num` o
      MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE) THEN
    REWRITE_TAC[partial_derivative]]);;

(* The partial derivatives of the phase map are the ns_ygrad vectors.         *)
let NS_PF_GRAPH_YPH_PD = prove
 (`!h (z:real^(3,1)finite_sum) i.
     &0 < ns_rr2 z
     ==> partial_derivative i (\x. ns_yph h (ns_mer x)) z = ns_ygrad h i z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:real^(3,1)finite_sum. ns_yph h (ns_mer x)) =
    (\x. drop(lift(sqrt(ns_rr2 x) rpow ns_dr h)) % ns_vr + drop(sndcart x) % ns_vt)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; LIFT_DROP; NS_PF_GRAPH_YPH_MER]; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`\x:real^(3,1)finite_sum. lift(sqrt(ns_rr2 x) rpow ns_dr h)`;
    `sndcart:real^(3,1)finite_sum->real^1`; `ns_vr`; `ns_vt`;
    `z:real^(3,1)finite_sum`; `i:num`] NS_PF_GRAPH_PD_AFFINE2)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `{x:real^(3,1)finite_sum | &0 < ns_rr2 x}` THEN
      ASM_REWRITE_TAC[NS_FL_OPEN_RR2_POS; NS_PF_GRAPH_SQRT_RPOW_SMOOTH; IN_ELIM_THM];
      SIMP_TAC[DIFFERENTIABLE_LINEAR; LINEAR_SNDCART]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[NS_PF_GRAPH_SNDCART_PD; ns_ygrad] THEN
  ASM_CASES_TAC `i = 1 \/ i = 2` THENL
   [ASM_SIMP_TAC[NS_PF_GRAPH_RPOW_PD12; LIFT_DROP] THEN
    SUBGOAL_THEN `~(i = 4)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[DROP_VEC; VECTOR_MUL_LZERO; VECTOR_ADD_RID];
    ASM_SIMP_TAC[NS_PF_GRAPH_RPOW_PD0; DROP_VEC; VECTOR_MUL_LZERO; VECTOR_ADD_LID] THEN
    COND_CASES_TAC THEN
    REWRITE_TAC[LIFT_DROP; VECTOR_MUL_LID; DROP_VEC; VECTOR_MUL_LZERO]]);;

(* Smoothness of the graph directions ns_ygrad h i on r > 0.                 *)
let NS_PF_GRAPH_YGRAD_SMOOTH = prove
 (`!h i. smooth_map_on {z:real^(3,1)finite_sum | &0 < ns_rr2 z} (\z. ns_ygrad h i z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_ygrad] THEN
  ASM_CASES_TAC `i = 1 \/ i = 2` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC; COND_CASES_TAC THEN REWRITE_TAC[SMOOTH_MAP_ON_CONST]] THEN
  MP_TAC(ISPECL [`{z:real^(3,1)finite_sum | &0 < ns_rr2 z}`;
                 `\z:real^(3,1)finite_sum. lift((fstcart z$i / sqrt(ns_rr2 z)) * ns_dr h *
                                               sqrt(ns_rr2 z) rpow (ns_dr h - &1))`;
                 `\z:real^(3,1)finite_sum. ns_vr`] SMOOTH_MAP_ON_MUL_DROP_OPEN) THEN
  REWRITE_TAC[NS_FL_OPEN_RR2_POS; LIFT_DROP; SMOOTH_MAP_ON_CONST] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`{z:real^(3,1)finite_sum | &0 < ns_rr2 z}`;
                 `\z:real^(3,1)finite_sum. lift(fstcart z$i / sqrt(ns_rr2 z))`;
                 `\z:real^(3,1)finite_sum. lift(ns_dr h * sqrt(ns_rr2 z) rpow (ns_dr h - &1))`]
         SMOOTH_MAP_ON_LIFT_MUL) THEN
  REWRITE_TAC[NS_FL_OPEN_RR2_POS; LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`{z:real^(3,1)finite_sum | &0 < ns_rr2 z}`;
                   `\z:real^(3,1)finite_sum. lift(fstcart z$i)`;
                   `\z:real^(3,1)finite_sum. lift(sqrt(ns_rr2 z))`] SMOOTH_MAP_ON_LIFT_DIV) THEN
    REWRITE_TAC[NS_FL_OPEN_RR2_POS; LIFT_DROP; IN_ELIM_THM; NS_PF_GRAPH_SQRT_SMOOTH] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    SIMP_TAC[NS_SIM_SPACE_COORD_SMOOTH; NS_FL_OPEN_RR2_POS] THEN
    MESON_TAC[SQRT_POS_LT; REAL_LT_IMP_NZ];
    MP_TAC(ISPECL [`{z:real^(3,1)finite_sum | &0 < ns_rr2 z}`; `ns_dr h`;
                   `\z:real^(3,1)finite_sum. lift(sqrt(ns_rr2 z) rpow (ns_dr h - &1))`]
           SMOOTH_MAP_ON_LIFT_CMUL) THEN
    REWRITE_TAC[NS_FL_OPEN_RR2_POS; LIFT_DROP; NS_PF_GRAPH_SQRT_RPOW_SMOOTH]]);;

(* ------------------------------------------------------------------------- *)
(* Fragment f2: the graph partials.  First order: d_i of the restriction     *)
(* ns_phys h V is the restriction of ns_gpartial h i V.  Smoothness of the   *)
(* lifted graph partials on r > 0, hence second order, and the bridge        *)
(* theorems NS_BRIDGE_RESIDUAL (6.4) and NS_BRIDGE_CURL.                     *)
(* ------------------------------------------------------------------------- *)

let NS_PF_GRAPH_PHYS_PD = prove
 (`!h (V:real^(3,1)finite_sum->real^2->real^N) z i.
     &0 < ns_rr2 z /\
     (\w. V (fstcart w) (sndcart w)) differentiable
       (at (pastecart z (ns_yph h (ns_mer z))))
     ==> partial_derivative i (ns_phys h V) z = ns_phys h (ns_gpartial h i V) z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_phys h (V:real^(3,1)finite_sum->real^2->real^N) =
    (\x. V x (ns_yph h (ns_mer x)))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_phys]; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`V:real^(3,1)finite_sum->real^2->real^N`;
    `\x:real^(3,1)finite_sum. ns_yph h (ns_mer x)`;
    `z:real^(3,1)finite_sum`; `i:num`] NS_PF_GRAPH_CHAIN)) THEN
  ASM_SIMP_TAC[NS_PF_GRAPH_YPH_DIFF] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[NS_PF_GRAPH_YPH_PD; ns_phys; ns_gpartial]);;

(* The lifted graph partial is a derivative of the lifted field.             *)
let NS_PF_GRAPH_GPARTIAL_EQ = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^N) i w.
     (\w. U (fstcart w) (sndcart w)) differentiable (at w)
     ==> ns_gpartial h i U (fstcart w) (sndcart w) =
         frechet_derivative (\w. U (fstcart w) (sndcart w)) (at w)
                            (pastecart (basis i) (ns_ygrad h i (fstcart w)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_gpartial] THEN
  MP_TAC(ISPECL [`U:real^(3,1)finite_sum->real^2->real^N`;
                 `fstcart(w:real^((3,1)finite_sum,2)finite_sum)`;
                 `sndcart(w:real^((3,1)finite_sum,2)finite_sum)`; `i:num`]
         NS_PF_GRAPH_SLICE_PD) THEN
  MP_TAC(ISPECL [`U:real^(3,1)finite_sum->real^2->real^N`;
                 `fstcart(w:real^((3,1)finite_sum,2)finite_sum)`;
                 `sndcart(w:real^((3,1)finite_sum,2)finite_sum)`;
                 `ns_ygrad h i (fstcart(w:real^((3,1)finite_sum,2)finite_sum))`]
         NS_PF_GRAPH_SLICE_FD) THEN
  ASM_REWRITE_TAC[PASTECART_FST_SND] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  SUBGOAL_THEN
   `linear (frechet_derivative (\w. (U:real^(3,1)finite_sum->real^2->real^N)
                                     (fstcart w) (sndcart w)) (at w))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP LINEAR_ADD th)]) THEN
  AP_TERM_TAC THEN
  REWRITE_TAC[PASTECART_ADD; VECTOR_ADD_LID; VECTOR_ADD_RID]);;

let NS_PF_GRAPH_OPEN_FST = prove
 (`open {w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w)}`,
  MP_TAC(ISPECL [`fstcart:real^((3,1)finite_sum,2)finite_sum->real^(3,1)finite_sum`;
                 `{z:real^(3,1)finite_sum | &0 < ns_rr2 z}`]
         CONTINUOUS_OPEN_PREIMAGE_UNIV) THEN
  REWRITE_TAC[NS_FL_OPEN_RR2_POS; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
  SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART]);;

(* Lifted graph partials of a smooth lifted field are smooth on r > 0.        *)
let NS_PF_GRAPH_GPARTIAL_SMOOTH = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^N) i.
     smooth_map_on (:real^((3,1)finite_sum,2)finite_sum) (\w. U (fstcart w) (sndcart w))
     ==> smooth_map_on {w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w)}
                       (\w. ns_gpartial h i U (fstcart w) (sndcart w))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC
   `\w. frechet_derivative (\w. (U:real^(3,1)finite_sum->real^2->real^N)
                                 (fstcart w) (sndcart w)) (at w)
          (pastecart (basis i) (ns_ygrad h i (fstcart w)))` THEN
  REWRITE_TAC[NS_PF_GRAPH_OPEN_FST] THEN CONJ_TAC THENL
   [X_GEN_TAC `w:real^((3,1)finite_sum,2)finite_sum` THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_PF_GRAPH_GPARTIAL_EQ THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `(:real^((3,1)finite_sum,2)finite_sum)` THEN
    ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_GRAPH_SMOOTH_FD THEN REWRITE_TAC[NS_PF_GRAPH_OPEN_FST] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `(:real^((3,1)finite_sum,2)finite_sum)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN
  REWRITE_TAC[NS_PF_GRAPH_OPEN_FST; SMOOTH_MAP_ON_CONST] THEN
  SUBGOAL_THEN
   `(\w:real^((3,1)finite_sum,2)finite_sum. ns_ygrad h i (fstcart w)) =
    (\z. ns_ygrad h i z) o fstcart`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
  EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < ns_rr2 z}` THEN
  REWRITE_TAC[NS_PF_GRAPH_OPEN_FST; NS_FL_OPEN_RR2_POS; NS_PF_GRAPH_YGRAD_SMOOTH] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM];
    MP_TAC(ISPECL [`{w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w)}`;
                   `\w:real^((3,1)finite_sum,2)finite_sum. w`] SMOOTH_MAP_ON_FSTCART_OPEN) THEN
    REWRITE_TAC[NS_PF_GRAPH_OPEN_FST; SMOOTH_MAP_ON_ID; o_DEF; ETA_AX]]);;

(* First order for smooth lifted fields, at every physical point with r > 0. *)
let NS_PF_GRAPH_PHYS_PD_SMOOTH = prove
 (`!h (V:real^(3,1)finite_sum->real^2->real^N) z i.
     &0 < ns_rr2 z /\
     smooth_map_on (:real^((3,1)finite_sum,2)finite_sum) (\w. V (fstcart w) (sndcart w))
     ==> partial_derivative i (ns_phys h V) z = ns_phys h (ns_gpartial h i V) z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_GRAPH_PHYS_PD THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
  EXISTS_TAC `(:real^((3,1)finite_sum,2)finite_sum)` THEN
  ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV]);;

(* Second order: d_j d_i of the restriction is the restriction of the        *)
(* iterated graph partial.                                                   *)
let NS_PF_GRAPH_PHYS_PD2 = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^N) z i j.
     &0 < ns_rr2 z /\
     smooth_map_on (:real^((3,1)finite_sum,2)finite_sum) (\w. U (fstcart w) (sndcart w))
     ==> partial_derivative j (partial_derivative i (ns_phys h U)) z =
         ns_phys h (ns_gpartial h j (ns_gpartial h i U)) z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `partial_derivative j
      (partial_derivative i (ns_phys h (U:real^(3,1)finite_sum->real^2->real^N))) z =
    partial_derivative j (ns_phys h (ns_gpartial h i U)) z`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `{x:real^(3,1)finite_sum | &0 < ns_rr2 x}` THEN
    ASM_REWRITE_TAC[NS_FL_OPEN_RR2_POS; IN_ELIM_THM] THEN
    X_GEN_TAC `y:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    MATCH_MP_TAC NS_PF_GRAPH_PHYS_PD_SMOOTH THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_GRAPH_PHYS_PD THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
  EXISTS_TAC `{w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w)}` THEN
  ASM_SIMP_TAC[NS_PF_GRAPH_GPARTIAL_SMOOTH; NS_PF_GRAPH_OPEN_FST; IN_ELIM_THM;
               FSTCART_PASTECART]);;

(* Restrictions of smooth lifted fields are smooth off the axis.            *)
let NS_PF_GRAPH_PHYS_SMOOTH = prove
 (`!h (V:real^(3,1)finite_sum->real^2->real^N).
     smooth_map_on (:real^((3,1)finite_sum,2)finite_sum) (\w. V (fstcart w) (sndcart w))
     ==> smooth_map_on {z:real^(3,1)finite_sum | &0 < ns_rr2 z} (ns_phys h V)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_phys h (V:real^(3,1)finite_sum->real^2->real^N) =
    (\w. V (fstcart w) (sndcart w)) o (\z. pastecart z (ns_yph h (ns_mer z)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_phys; FSTCART_PASTECART; SNDCART_PASTECART];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
  EXISTS_TAC `(:real^((3,1)finite_sum,2)finite_sum)` THEN
  ASM_REWRITE_TAC[NS_FL_OPEN_RR2_POS; OPEN_UNIV; SUBSET_UNIV] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN
  REWRITE_TAC[NS_FL_OPEN_RR2_POS; SMOOTH_MAP_ON_ID; NS_PF_GRAPH_YPH_SMOOTH]);;

(* ------------------------------------------------------------------------- *)
(* The bridge theorems.                                                      *)
(* ------------------------------------------------------------------------- *)

(* The bridge (Lean PhysicalResidualBridge.physical_residual): the physical *)
(* residual of restricted lifted fields is the restricted graph residual.    *)
let NS_BRIDGE_RESIDUAL = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^3) (P:real^(3,1)finite_sum->real^2->real^1) z.
    &0 < h /\ &0 < ns_rr2 z /\
    smooth_map_on (:real^((3,1)finite_sum,2)finite_sum) (\w. U (fstcart w) (sndcart w)) /\
    smooth_map_on (:real^((3,1)finite_sum,2)finite_sum) (\w. P (fstcart w) (sndcart w))
    ==> ns_residual (&1) (ns_phys h U) (ns_phys h P) z = ns_phys h (ns_gresidual h U P) z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. partial_derivative i (ns_phys h (U:real^(3,1)finite_sum->real^2->real^3)) z =
        ns_phys h (ns_gpartial h i U) z`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_GRAPH_PHYS_PD_SMOOTH THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. partial_derivative i (ns_phys h (P:real^(3,1)finite_sum->real^2->real^1)) z =
        ns_phys h (ns_gpartial h i P) z`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_GRAPH_PHYS_PD_SMOOTH THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. partial_derivative j
          (partial_derivative j (ns_phys h (U:real^(3,1)finite_sum->real^2->real^3))) z =
        ns_phys h (ns_gpartial h j (ns_gpartial h j U)) z`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_GRAPH_PHYS_PD2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_residual; ns_laplacian; ns_grad; VECTOR_MUL_LID] THEN
  REWRITE_TAC[ns_phys; ns_gresidual]);;

(* Graph calculus: the physical curl of a restricted lifted Cartesian field  *)
(* is the restriction of its graph curl (chain rule along Y = Y(r, t)).      *)
let NS_BRIDGE_CURL = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^3) z.
    &0 < h /\ &0 < ns_rr2 z /\
    smooth_map_on (:real^((3,1)finite_sum,2)finite_sum) (\w. U (fstcart w) (sndcart w))
    ==> ns_curl (ns_phys h U) z = ns_phys h (ns_gcurl h U) z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. partial_derivative i (ns_phys h (U:real^(3,1)finite_sum->real^2->real^3)) z =
        ns_phys h (ns_gpartial h i U) z`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_GRAPH_PHYS_PD_SMOOTH THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_curl] THEN REWRITE_TAC[ns_phys; ns_gcurl]);;

(* ------------------------------------------------------------------------- *)
(* Fragment f3: local variants of the bridge. NS_BRIDGE_RESIDUAL and         *)
(* NS_BRIDGE_CURL assume that the lifted fields are smooth on the whole      *)
(* lifted space. Lifted fields built from ns_gpartial, ns_ygrad or the       *)
(* cylindrical frame are singular on the axis r = 0, so in general they are  *)
(* smooth only on open sets. The variants below assume smoothness on an open *)
(* set s that contains the graph point (z, Y z) only.                        *)
(* ------------------------------------------------------------------------- *)

let NS_PF_GRAPH_GRAPHMAP_SMOOTH = prove
 (`!h. smooth_map_on {x:real^(3,1)finite_sum | &0 < ns_rr2 x}
                     (\x. pastecart x (ns_yph h (ns_mer x)))`,
  GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN
  REWRITE_TAC[NS_FL_OPEN_RR2_POS; SMOOTH_MAP_ON_ID; NS_PF_GRAPH_YPH_SMOOTH]);;

(* The physical points with r > 0 whose graph point lies in an open s.       *)
let NS_PF_GRAPH_OPEN_GRAPH_PRE = prove
 (`!h s. open s
         ==> open {x:real^(3,1)finite_sum | &0 < ns_rr2 x /\
                                            pastecart x (ns_yph h (ns_mer x)) IN s}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:real^(3,1)finite_sum. pastecart x (ns_yph h (ns_mer x))`;
                 `{x:real^(3,1)finite_sum | &0 < ns_rr2 x}`;
                 `s:real^((3,1)finite_sum,2)finite_sum->bool`]
         CONTINUOUS_OPEN_PREIMAGE) THEN
  ASM_SIMP_TAC[NS_FL_OPEN_RR2_POS; SMOOTH_MAP_ON_CONTINUOUS;
               NS_PF_GRAPH_GRAPHMAP_SMOOTH; IN_ELIM_THM]);;

let NS_PF_GRAPH_YGRAD_LIFT_SMOOTH = prove
 (`!h i. smooth_map_on {w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w)}
                       (\w. pastecart (basis i:real^(3,1)finite_sum) (ns_ygrad h i (fstcart w)))`,
  REPEAT GEN_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN
  REWRITE_TAC[NS_PF_GRAPH_OPEN_FST; SMOOTH_MAP_ON_CONST] THEN
  SUBGOAL_THEN
   `(\w:real^((3,1)finite_sum,2)finite_sum. ns_ygrad h i (fstcart w)) =
    (\z. ns_ygrad h i z) o fstcart`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
  EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < ns_rr2 z}` THEN
  REWRITE_TAC[NS_PF_GRAPH_OPEN_FST; NS_FL_OPEN_RR2_POS; NS_PF_GRAPH_YGRAD_SMOOTH] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM];
    MP_TAC(ISPECL [`{w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w)}`;
                   `\w:real^((3,1)finite_sum,2)finite_sum. w`] SMOOTH_MAP_ON_FSTCART_OPEN) THEN
    REWRITE_TAC[NS_PF_GRAPH_OPEN_FST; SMOOTH_MAP_ON_ID; o_DEF; ETA_AX]]);;

(* Lifted graph partials of a lifted field smooth on an open s are smooth on *)
(* the part of s off the axis.                                               *)
let NS_PF_GRAPH_GPARTIAL_SMOOTH_ON = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^N) i s.
     open s /\ smooth_map_on s (\w. U (fstcart w) (sndcart w))
     ==> smooth_map_on (s INTER {w | &0 < ns_rr2 (fstcart w)})
                       (\w. ns_gpartial h i U (fstcart w) (sndcart w))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `open (s INTER {w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w)})`
  ASSUME_TAC THENL [ASM_SIMP_TAC[OPEN_INTER; NS_PF_GRAPH_OPEN_FST]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC
   `\w. frechet_derivative (\w. (U:real^(3,1)finite_sum->real^2->real^N)
                                 (fstcart w) (sndcart w)) (at w)
          (pastecart (basis i) (ns_ygrad h i (fstcart w)))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `w:real^((3,1)finite_sum,2)finite_sum` THEN
    REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_PF_GRAPH_GPARTIAL_EQ THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `s:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_GRAPH_SMOOTH_FD THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THENL
   [EXISTS_TAC `s:real^((3,1)finite_sum,2)finite_sum->bool` THEN
    ASM_REWRITE_TAC[INTER_SUBSET];
    EXISTS_TAC `{w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w)}` THEN
    REWRITE_TAC[INTER_SUBSET; NS_PF_GRAPH_YGRAD_LIFT_SMOOTH]]);;

let NS_PF_GRAPH_PHYS_PD_ON = prove
 (`!h (V:real^(3,1)finite_sum->real^2->real^N) s z i.
     open s /\ &0 < ns_rr2 z /\ pastecart z (ns_yph h (ns_mer z)) IN s /\
     smooth_map_on s (\w. V (fstcart w) (sndcart w))
     ==> partial_derivative i (ns_phys h V) z = ns_phys h (ns_gpartial h i V) z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_GRAPH_PHYS_PD THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
  EXISTS_TAC `s:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_REWRITE_TAC[]);;

let NS_PF_GRAPH_PHYS_PD2_ON = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^N) s z i j.
     open s /\ &0 < ns_rr2 z /\ pastecart z (ns_yph h (ns_mer z)) IN s /\
     smooth_map_on s (\w. U (fstcart w) (sndcart w))
     ==> partial_derivative j (partial_derivative i (ns_phys h U)) z =
         ns_phys h (ns_gpartial h j (ns_gpartial h i U)) z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `partial_derivative j
      (partial_derivative i (ns_phys h (U:real^(3,1)finite_sum->real^2->real^N))) z =
    partial_derivative j (ns_phys h (ns_gpartial h i U)) z`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `{x:real^(3,1)finite_sum | &0 < ns_rr2 x /\
                                          pastecart x (ns_yph h (ns_mer x)) IN s}` THEN
    ASM_SIMP_TAC[NS_PF_GRAPH_OPEN_GRAPH_PRE; IN_ELIM_THM] THEN
    X_GEN_TAC `y:real^(3,1)finite_sum` THEN STRIP_TAC THEN
    MATCH_MP_TAC NS_PF_GRAPH_PHYS_PD_ON THEN
    EXISTS_TAC `s:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_GRAPH_PHYS_PD THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
  EXISTS_TAC `s INTER {w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w)}` THEN
  ASM_SIMP_TAC[NS_PF_GRAPH_GPARTIAL_SMOOTH_ON; OPEN_INTER; NS_PF_GRAPH_OPEN_FST;
               IN_INTER; IN_ELIM_THM; FSTCART_PASTECART]);;

(* The bridge (6.4) for lifted fields smooth on an open set s containing the *)
(* graph point.                                                               *)
let NS_PF_GRAPH_BRIDGE_RESIDUAL_ON = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^3) (P:real^(3,1)finite_sum->real^2->real^1) s z.
     open s /\ &0 < ns_rr2 z /\ pastecart z (ns_yph h (ns_mer z)) IN s /\
     smooth_map_on s (\w. U (fstcart w) (sndcart w)) /\
     smooth_map_on s (\w. P (fstcart w) (sndcart w))
     ==> ns_residual (&1) (ns_phys h U) (ns_phys h P) z = ns_phys h (ns_gresidual h U P) z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. partial_derivative i (ns_phys h (U:real^(3,1)finite_sum->real^2->real^3)) z =
        ns_phys h (ns_gpartial h i U) z`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_GRAPH_PHYS_PD_ON THEN
    EXISTS_TAC `s:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. partial_derivative i (ns_phys h (P:real^(3,1)finite_sum->real^2->real^1)) z =
        ns_phys h (ns_gpartial h i P) z`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_GRAPH_PHYS_PD_ON THEN
    EXISTS_TAC `s:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. partial_derivative j
          (partial_derivative j (ns_phys h (U:real^(3,1)finite_sum->real^2->real^3))) z =
        ns_phys h (ns_gpartial h j (ns_gpartial h j U)) z`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_GRAPH_PHYS_PD2_ON THEN
    EXISTS_TAC `s:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_residual; ns_laplacian; ns_grad; VECTOR_MUL_LID] THEN
  REWRITE_TAC[ns_phys; ns_gresidual]);;

(* The graph curl needs only differentiability at the graph point.          *)
let NS_PF_GRAPH_BRIDGE_CURL_AT = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^3) z.
     &0 < ns_rr2 z /\
     (\w. U (fstcart w) (sndcart w)) differentiable
       (at (pastecart z (ns_yph h (ns_mer z))))
     ==> ns_curl (ns_phys h U) z = ns_phys h (ns_gcurl h U) z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. partial_derivative i (ns_phys h (U:real^(3,1)finite_sum->real^2->real^3)) z =
        ns_phys h (ns_gpartial h i U) z`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_GRAPH_PHYS_PD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_curl] THEN REWRITE_TAC[ns_phys; ns_gcurl]);;

(* Restrictions of lifted fields smooth on an open s are smooth on the set  *)
(* of physical points with r > 0 whose graph point lies in s.               *)
let NS_PF_GRAPH_PHYS_SMOOTH_ON = prove
 (`!h (V:real^(3,1)finite_sum->real^2->real^N) s.
     open s /\ smooth_map_on s (\w. V (fstcart w) (sndcart w))
     ==> smooth_map_on {x:real^(3,1)finite_sum | &0 < ns_rr2 x /\
                                                 pastecart x (ns_yph h (ns_mer x)) IN s}
                       (ns_phys h V)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_phys h (V:real^(3,1)finite_sum->real^2->real^N) =
    (\w. V (fstcart w) (sndcart w)) o (\x. pastecart x (ns_yph h (ns_mer x)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_phys; FSTCART_PASTECART; SNDCART_PASTECART];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
  EXISTS_TAC `s:real^((3,1)finite_sum,2)finite_sum->bool` THEN
  ASM_SIMP_TAC[NS_PF_GRAPH_OPEN_GRAPH_PRE] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{x:real^(3,1)finite_sum | &0 < ns_rr2 x}` THEN
    REWRITE_TAC[NS_PF_GRAPH_GRAPHMAP_SMOOTH; SUBSET; IN_ELIM_THM] THEN MESON_TAC[]]);;

