(* ========================================================================= *)
(* Proposition 4.2 of the paper (Section 4.1): the tangential residuals of  *)
(* the leading field (4.3) are minus the cylindrical divergences of the     *)
(* stress q^(-A-1/2) T0, T0 = Fp (ps - s) of (4.11).                        *)
(* Part 0: the coefficient maps of the leading field in the coordinates     *)
(* w = (rho, z, t) of ns_axisym: smoothness and partial derivatives of      *)
(* w |-> q(w)^b f(X(w), eta(w)).  The rho-derivative is computed directly;  *)
(* the z- and t-derivatives are transferred from Lemma 4.1 (ns_similarity)  *)
(* through ns_cyl_map.                                                       *)
(* ========================================================================= *)

needs "src/ns_leading_field.ml";;
needs "src/ns_param_avg.ml";;

prioritize_real();;

type_invention_error := true;;

let NS_P42_CYL_COORDS = prove
 (`!h (z:real^(3,1)finite_sum).
     ns_w_q h (ns_cyl_map z) = ns_qq h z /\
     ns_w_X h (ns_cyl_map z) = ns_XX h z /\
     ns_w_eta h (ns_cyl_map z) = ns_eta h z /\
     vector[ns_w_X h (ns_cyl_map z); ns_w_eta h (ns_cyl_map z)] = ns_sim_map h z`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `ns_w_q h (ns_cyl_map z) = ns_qq h z` ASSUME_TAC THENL
   [REWRITE_TAC[ns_w_q; ns_qq; NS_CYL_MAP_COMPONENTS]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_w_X; ns_w_eta; ns_sim_map; ns_XX; ns_eta; ns_rr2;
                  NS_CYL_MAP_COMPONENTS]);;

let NS_P42_BASIS1_LINE = prove
 (`!(w:real^3) s. (w + s % basis 1)$1 = w$1 + s /\ (w + s % basis 1)$2 = w$2 /\
                  (w + s % basis 1)$3 = w$3`,
  SIMP_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; BASIS_COMPONENT;
           DIMINDEX_3; ARITH] THEN
  REAL_ARITH_TAC);;

let NS_P42_WQ_POS = prove
 (`!h (w:real^3). &0 < h /\ h < &1 / &2 /\ w$3 < &1 ==> &0 < ns_w_q h w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_w_q] THEN
  MP_TAC(SPECL [`h:real`; `(w:real^3)$2`; `&1 - (w:real^3)$3`] NS_Q_ROOT) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]);;

let NS_P42_OPEN_T = prove
 (`open {w:real^3 | w$3 < &1}`,
  REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT]);;

(* Real-valued forms of the smooth algebra not in ns_similarity.            *)
let NS_P42_SMOOTH_NEG = prove
 (`!s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(--(f x)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`]
         SMOOTH_MAP_ON_LIFT_NEG) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_P42_SMOOTH_RPOW = prove
 (`!s (f:real^M->real) a.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> &0 < f x)
     ==> smooth_map_on s (\x. lift(f x rpow a))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`; `a:real`]
         SMOOTH_MAP_ON_LIFT_RPOW) THEN
  REWRITE_TAC[LIFT_DROP]);;

(* A small proof procedure for smoothness of lifted real expressions:        *)
(* constants, coordinates, assumptions, drop and partials of smooth maps,    *)
(* sums, differences, products, quotients, powers and neg; division leaves   *)
(* its nonvanishing side condition as a goal.                                *)
let NS_P42_SM_TAC =
  REPEAT(FIRST
   [MATCH_ACCEPT_TAC SMOOTH_MAP_ON_CONST;
    FIRST_ASSUM MATCH_ACCEPT_TAC;
    MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COORDINATE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_SIM_SMOOTH_PD THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_SIM_SMOOTH_DROP THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_SIM_SMOOTH_ADD THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC;
    MATCH_MP_TAC NS_SIM_SMOOTH_SUB THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC;
    MATCH_MP_TAC NS_SIM_SMOOTH_MUL THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC;
    MATCH_MP_TAC NS_SIM_SMOOTH_POW THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_P42_SMOOTH_NEG THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_SIM_SMOOTH_DIV THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC]);;

let NS_P42_WQ_SMOOTH = prove
 (`!h. &0 < h /\ h < &1 / &2
       ==> smooth_map_on {w:real^3 | w$3 < &1} (\w. lift(ns_w_q h w))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\w:real^3. lift(ns_w_q h w)) =
    (\v:real^2. lift(ns_q h (v$1) (v$2))) o
    (\w:real^3. vector[w$2; &1 - w$3]:real^2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_w_q; VECTOR_2]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
  EXISTS_TAC `{v:real^2 | &0 < v$2}` THEN
  ASM_SIMP_TAC[NS_Q_SMOOTH_2D; NS_QSCALE_OPEN_S; NS_P42_OPEN_T] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; VECTOR_2] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`{w:real^3 | w$3 < &1}`;
                 `\w:real^3. vector[w$2; &1 - w$3]:real^2`]
         SMOOTH_MAP_ON_COMPONENTWISE) THEN
  REWRITE_TAC[NS_P42_OPEN_T] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIMINDEX_2; FORALL_2; VECTOR_2] THEN
  ASSUME_TAC NS_P42_OPEN_T THEN REPEAT CONJ_TAC THEN NS_P42_SM_TAC);;

let NS_P42_WMAP_SMOOTH = prove
 (`!h. &0 < h /\ h < &1 / &2
       ==> smooth_map_on {w:real^3 | w$3 < &1}
                         (\w. vector[ns_w_X h w; ns_w_eta h w]:real^2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`{w:real^3 | w$3 < &1}`;
                 `\w:real^3. vector[ns_w_X h w; ns_w_eta h w]:real^2`]
         SMOOTH_MAP_ON_COMPONENTWISE) THEN
  REWRITE_TAC[NS_P42_OPEN_T] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIMINDEX_2; FORALL_2; VECTOR_2; ns_w_X; ns_w_eta] THEN
  ASSUME_TAC NS_P42_OPEN_T THEN
  MP_TAC(SPEC `h:real` NS_P42_WQ_SMOOTH) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `smooth_map_on {w:real^3 | w$3 < &1}
                  (\w. lift(ns_w_q h w rpow (--(&1 / &2 - h))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P42_SMOOTH_RPOW THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P42_WQ_POS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN NS_P42_SM_TAC THEN
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(&2 * x = &0)`) THEN
  MATCH_MP_TAC NS_P42_WQ_POS THEN ASM_REWRITE_TAC[]);;

let NS_P42_WDOM_OPEN = prove
 (`!h (V:real^2->bool). &0 < h /\ h < &1 / &2 /\ open V
         ==> open {w:real^3 | w$3 < &1 /\ vector[ns_w_X h w; ns_w_eta h w] IN V}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\w:real^3. vector[ns_w_X h w; ns_w_eta h w]:real^2`;
                 `{w:real^3 | w$3 < &1}`; `V:real^2->bool`]
         CONTINUOUS_OPEN_PREIMAGE) THEN
  ASM_SIMP_TAC[NS_P42_OPEN_T; NS_P42_WMAP_SMOOTH; SMOOTH_MAP_ON_CONTINUOUS_ON] THEN
  REWRITE_TAC[IN_ELIM_THM]);;

let NS_P42_WPROF_SMOOTH = prove
 (`!h b V (f:real^2->real^1).
     &0 < h /\ h < &1 / &2 /\ open V /\ smooth_map_on V f
     ==> smooth_map_on {w:real^3 | w$3 < &1 /\ vector[ns_w_X h w; ns_w_eta h w] IN V}
                       (\w. lift(ns_w_q h w rpow b * drop(ns_w_prof h f w)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `W = {w:real^3 | w$3 < &1 /\
                              vector[ns_w_X h w; ns_w_eta h w] IN (V:real^2->bool)}` THEN
  SUBGOAL_THEN `open (W:real^3->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN MATCH_MP_TAC NS_P42_WDOM_OPEN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `W SUBSET {w:real^3 | w$3 < &1}` ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_SIM_SMOOTH_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_P42_SMOOTH_RPOW THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{w:real^3 | w$3 < &1}` THEN
      ASM_SIMP_TAC[NS_P42_WQ_SMOOTH];
      EXPAND_TAC "W" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC NS_P42_WQ_POS THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_SIM_SMOOTH_DROP THEN REWRITE_TAC[ns_w_prof] THEN
  SUBGOAL_THEN
   `(\w:real^3. (f:real^2->real^1)(vector[ns_w_X h w; ns_w_eta h w])) =
    f o (\w:real^3. vector[ns_w_X h w; ns_w_eta h w]:real^2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `V:real^2->bool` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [EXPAND_TAC "W" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
    MESON_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{w:real^3 | w$3 < &1}` THEN
    ASM_SIMP_TAC[NS_P42_WMAP_SMOOTH]]);;

(* The rho-derivative: q and eta do not depend on rho, X = rho / (2q).      *)
let NS_P42_WPROF_PD1 = prove
 (`!h b V (f:real^2->real^1) (w:real^3).
     &0 < h /\ h < &1 / &2 /\ open V /\ smooth_map_on V f /\
     w$3 < &1 /\ vector[ns_w_X h w; ns_w_eta h w] IN V
     ==> partial_derivative 1 (\w. lift(ns_w_q h w rpow b * drop(ns_w_prof h f w))) w =
         lift(ns_w_q h w rpow (b - &1) *
              drop(partial_derivative 1 f (vector[ns_w_X h w; ns_w_eta h w])) / &2)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_SIM_PD_LINE THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `{w:real^3 | w$3 < &1 /\
                            vector[ns_w_X h w; ns_w_eta h w] IN (V:real^2->bool)}` THEN
    ASM_SIMP_TAC[NS_P42_WDOM_OPEN; NS_P42_WPROF_SMOOTH; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_w_q h w` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P42_WQ_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. ns_w_q h (w + s % basis 1) = ns_w_q h w /\
        ns_w_eta h (w + s % basis 1) = ns_w_eta h w /\
        ns_w_X h (w + s % basis 1) = ((w:real^3)$1 + s) / (&2 * ns_w_q h w)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `ns_w_q h ((w:real^3) + s % basis 1) = ns_w_q h w` ASSUME_TAC THENL
     [REWRITE_TAC[ns_w_q; NS_P42_BASIS1_LINE]; ALL_TAC] THEN
    ASM_REWRITE_TAC[ns_w_eta; ns_w_X; NS_P42_BASIS1_LINE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[LIFT_DROP; ns_w_prof] THEN
  MP_TAC(ISPECL [`f:real^2->real^1`; `\s. ((w:real^3)$1 + s) / (&2 * ns_w_q h w)`;
                 `\s:real. ns_w_eta h (w:real^3)`; `inv(&2 * ns_w_q h (w:real^3))`;
                 `&0`; `&0`] NS_SIM_PATH_CHAIN_2D) THEN
  REWRITE_TAC[REAL_ADD_RID; GSYM ns_w_X] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_REWRITE_TAC[];
      REAL_DIFF_TAC THEN UNDISCH_TAC `&0 < ns_w_q h w` THEN CONV_TAC REAL_FIELD;
      REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o BETA_RULE o SPEC `ns_w_q h (w:real^3) rpow b` o
             MATCH_MP HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`ns_w_q h (w:real^3)`; `b:real`] NS_SIM_RPOW_SUC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `&0 < ns_w_q h w` THEN CONV_TAC REAL_FIELD);;

(* Composition of a w-space profile map with ns_cyl_map.                     *)
let NS_P42_CYL_PROFILE = prove
 (`!h b (f:real^2->real^1).
     (\y:real^(3,1)finite_sum.
        lift(ns_w_q h (ns_cyl_map y) rpow b * drop(ns_w_prof h f (ns_cyl_map y)))) =
     (\y. lift(ns_qq h y rpow b * drop(f(ns_sim_map h y))))`,
  REWRITE_TAC[FUN_EQ_THM; ns_w_prof; NS_P42_CYL_COORDS]);;

let NS_P42_CYL_IN_WDOM = prove
 (`!h (V:real^2->bool) (z:real^(3,1)finite_sum).
     ns_cyl_map z IN {w:real^3 | w$3 < &1 /\ vector[ns_w_X h w; ns_w_eta h w] IN V} <=>
     drop(sndcart z) < &1 /\ ns_sim_map h z IN V`,
  REWRITE_TAC[IN_ELIM_THM; NS_P42_CYL_COORDS; NS_CYL_MAP_COMPONENTS]);;

(* The z- and t-derivatives at w = ns_cyl_map z, from Lemma 4.1.           *)
let NS_P42_WPROF_PD23 = prove
 (`!h b V (f:real^2->real^1) (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ open V /\ smooth_map_on V f /\
     drop(sndcart z) < &1 /\ ns_sim_map h z IN V
     ==> partial_derivative 2 (\w. lift(ns_w_q h w rpow b * drop(ns_w_prof h f w)))
                            (ns_cyl_map z) =
         lift(ns_qq h z rpow (b - (&1 / &2 - h)) * ns_Zb h b f (ns_sim_map h z)) /\
         partial_derivative 3 (\w. lift(ns_w_q h w rpow b * drop(ns_w_prof h f w)))
                            (ns_cyl_map z) =
         lift(ns_qq h z rpow (b - &1) * ns_Tb h b f (ns_sim_map h z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
    [`\w:real^3. lift(ns_w_q h w rpow b * drop(ns_w_prof h (f:real^2->real^1) w))`;
     `z:real^(3,1)finite_sum`] NS_CYL_PD_COMPOSE)) THEN
  REWRITE_TAC[NS_P42_CYL_PROFILE] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `{w:real^3 | w$3 < &1 /\
                            vector[ns_w_X h w; ns_w_eta h w] IN (V:real^2->bool)}` THEN
    ASM_SIMP_TAC[NS_P42_WDOM_OPEN; NS_P42_WPROF_SMOOTH; NS_P42_CYL_IN_WDOM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `b:real`; `V:real^2->bool`; `f:real^2->real^1`;
                 `z:real^(3,1)finite_sum`] NS_SIM_PROFILE_DZ) THEN
  MP_TAC(ISPECL [`h:real`; `b:real`; `V:real^2->bool`; `f:real^2->real^1`;
                 `z:real^(3,1)finite_sum`] NS_SIM_PROFILE_DT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN ASM_MESON_TAC[]);;

(* The second rho-derivative.                                               *)
let NS_P42_WPROF_PD11 = prove
 (`!h b V (f:real^2->real^1) (w:real^3).
     &0 < h /\ h < &1 / &2 /\ open V /\ smooth_map_on V f /\
     w$3 < &1 /\ vector[ns_w_X h w; ns_w_eta h w] IN V
     ==> partial_derivative 1
           (partial_derivative 1 (\w. lift(ns_w_q h w rpow b * drop(ns_w_prof h f w)))) w =
         lift(ns_w_q h w rpow (b - &2) *
              drop(partial_derivative 1 (partial_derivative 1 f)
                     (vector[ns_w_X h w; ns_w_eta h w])) / &4)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `f1 = \v:real^2. inv(&2) % partial_derivative 1 (f:real^2->real^1) v` THEN
  SUBGOAL_THEN `smooth_map_on V (f1:real^2->real^1)` ASSUME_TAC THENL
   [EXPAND_TAC "f1" THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `partial_derivative 1
      (partial_derivative 1 (\w. lift(ns_w_q h w rpow b * drop(ns_w_prof h f w)))) w =
    partial_derivative 1
      (\w. lift(ns_w_q h w rpow (b - &1) * drop(ns_w_prof h f1 w))) (w:real^3)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `{w:real^3 | w$3 < &1 /\
                            vector[ns_w_X h w; ns_w_eta h w] IN (V:real^2->bool)}` THEN
    ASM_SIMP_TAC[NS_P42_WDOM_OPEN; IN_ELIM_THM] THEN
    X_GEN_TAC `y:real^3` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real`; `b:real`; `V:real^2->bool`; `f:real^2->real^1`;
                   `y:real^3`] NS_P42_WPROF_PD1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "f1" THEN REWRITE_TAC[ns_w_prof; DROP_CMUL] THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `b - &1`; `V:real^2->bool`; `f1:real^2->real^1`;
                 `w:real^3`] NS_P42_WPROF_PD1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `partial_derivative 1 (f1:real^2->real^1) (vector[ns_w_X h w; ns_w_eta h w]) =
    inv(&2) % partial_derivative 1 (partial_derivative 1 (f:real^2->real^1))
                (vector[ns_w_X h w; ns_w_eta h w])`
  SUBST1_TAC THENL
   [EXPAND_TAC "f1" THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_CMUL THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE];
    ALL_TAC] THEN
  REWRITE_TAC[DROP_CMUL; REAL_ARITH `b - &1 - &1 = b - &2`] THEN AP_TERM_TAC THEN
  REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Part 1: the tangential components of R(u, p) + d_zz u for an             *)
(* axisymmetric field (ns_axisym), at viscosity 1.  The theta-component is  *)
(* (-x2 R1 + x1 R2) / r = r (be_t + 2 al be + 2 rho al be_rho + ga be_z     *)
(* - 8 be_rho - 4 rho be_rhorho): the axial viscosity cancels.              *)
(* ========================================================================= *)

let NS_P42_THETA_ALG = prove
 (`!x1 x2 r. &0 < r /\ r pow 2 = x1 pow 2 + x2 pow 2
     ==> !a b A B. (--x2 * ((x1 * a - x2 * b) + (x1 * A - x2 * B)) +
                    x1 * ((x2 * a + x1 * b) + (x2 * A + x1 * B))) / r =
                   r * (b + B)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `--x2 * ((x1 * a - x2 * b) + (x1 * A - x2 * B)) +
    x1 * ((x2 * a + x1 * b) + (x2 * A + x1 * B)) = r pow 2 * (b + B)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `&0 < r` THEN CONV_TAC REAL_FIELD);;

let NS_P42_SQRT_RHO = prove
 (`!(z:real^(3,1)finite_sum).
     &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2
     ==> &0 < sqrt(fstcart z$1 pow 2 + fstcart z$2 pow 2) /\
         sqrt(fstcart z$1 pow 2 + fstcart z$2 pow 2) pow 2 =
         fstcart z$1 pow 2 + fstcart z$2 pow 2`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC]);;

let NS_P42_TANGENTIAL_RESIDUAL = prove
 (`!W (al:real^3->real^1) be ga (pr:real^3->real^1) (z:real^(3,1)finite_sum).
     open W /\ smooth_map_on W al /\ smooth_map_on W be /\ smooth_map_on W ga /\
     smooth_map_on W pr /\ ns_cyl_map z IN W /\
     &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2
     ==> let R0 = ns_residual (&1) (ns_axisym_field al be ga) (\z. pr(ns_cyl_map z)) z +
                  partial_derivative 3 (partial_derivative 3 (ns_axisym_field al be ga)) z
         and w = ns_cyl_map z in
         (--(fstcart z$2) * R0$1 + fstcart z$1 * R0$2) /
           sqrt(fstcart z$1 pow 2 + fstcart z$2 pow 2) =
         sqrt(fstcart z$1 pow 2 + fstcart z$2 pow 2) *
         (ns_pd 3 be w + &2 * drop(al w) * drop(be w) +
          &2 * w$1 * drop(al w) * ns_pd 1 be w + drop(ga w) * ns_pd 2 be w -
          (&8 * ns_pd 1 be w + &4 * w$1 * ns_pd 1 (partial_derivative 1 be) w)) /\
         R0$3 =
         ns_pd 3 ga w + &2 * w$1 * drop(al w) * ns_pd 1 ga w + drop(ga w) * ns_pd 2 ga w -
         (&4 * ns_pd 1 ga w + &4 * w$1 * ns_pd 1 (partial_derivative 1 ga) w) +
         ns_pd 2 pr w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`W:real^3->bool`; `al:real^3->real^1`; `be:real^3->real^1`;
                 `ga:real^3->real^1`; `pr:real^3->real^1`; `&1`;
                 `z:real^(3,1)finite_sum`] NS_AXISYM_RESIDUAL) THEN
  MP_TAC(ISPECL [`W:real^3->bool`; `al:real^3->real^1`; `be:real^3->real^1`;
                 `ga:real^3->real^1`; `z:real^(3,1)finite_sum`] NS_AXISYM_FIELD_PD33) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_3; ns_axisym_field] THEN
  MP_TAC(SPEC `z:real^(3,1)finite_sum` NS_P42_SQRT_RHO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`fstcart(z:real^(3,1)finite_sum)$1`; `fstcart(z:real^(3,1)finite_sum)$2`;
                `sqrt(fstcart(z:real^(3,1)finite_sum)$1 pow 2 + fstcart z$2 pow 2)`]
         NS_P42_THETA_ALG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL [AP_TERM_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_pd] THEN REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Part 2: one-variable analysis helpers.  Sections x |-> k(x, eta) of maps  *)
(* of the profile plane, the fundamental theorem of calculus at interior    *)
(* points, and the stretch int_0^1 g(sX) ds = (1/X) int_0^X g.              *)
(* ========================================================================= *)

let NS_P42_SECTION_CONTINUOUS = prove
 (`!(k:real^2->real^1) s a b e.
     k continuous_on s /\ (!x. a <= x /\ x <= b ==> vector[x; e] IN s)
     ==> (\x. drop(k(vector[x; e]))) real_continuous_on real_interval[a,b]`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_CONTINUOUS_ON] THEN
  SUBGOAL_THEN
   `lift o (\x. drop((k:real^2->real^1)(vector[x; e]))) o drop =
    k o (\t:real^1. vector[drop t; e]:real^2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[CONTINUOUS_ON_COMPONENTWISE_LIFT] THEN
    REWRITE_TAC[DIMINDEX_2; FORALL_2; VECTOR_2; LIFT_DROP] THEN
    REWRITE_TAC[CONTINUOUS_ON_ID; CONTINUOUS_ON_CONST; ETA_AX];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `s:real^2->bool` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_REAL_INTERVAL; LIFT_DROP] THEN
    ASM_SIMP_TAC[]]);;

let NS_P42_SECTION_DERIV = prove
 (`!(k:real^2->real^1) x e.
     k differentiable (at (vector[x; e]))
     ==> ((\y. drop(k(vector[y; e]))) has_real_derivative
          drop(partial_derivative 1 k (vector[x; e]))) (atreal x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:real^2->real^1`; `\y:real. y`; `\y:real. (e:real)`;
                 `&1`; `&0`; `x:real`] NS_SIM_PATH_CHAIN_2D) THEN
  ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_ID; HAS_REAL_DERIVATIVE_CONST] THEN
  REWRITE_TAC[REAL_MUL_LID; REAL_MUL_LZERO; REAL_ADD_RID]);;

let NS_P42_FTC = prove
 (`!g a b x.
     g real_continuous_on real_interval[a,b] /\ a < x /\ x < b
     ==> ((\u. real_integral (real_interval[a,u]) g) has_real_derivative g x)
         (atreal x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real->real`; `a:real`; `b:real`] REAL_INTEGRAL_HAS_REAL_DERIVATIVE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:real`) THEN
  ANTS_TAC THENL [REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `real_interval(a,b)` o
    MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_REAL_DERIVATIVE_WITHIN_SUBSET)) THEN
  REWRITE_TAC[REAL_INTERVAL_OPEN_SUBSET_CLOSED] THEN
  MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_WITHIN_REAL_OPEN THEN
  REWRITE_TAC[REAL_OPEN_REAL_INTERVAL; IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC);;

let NS_P42_STRETCH = prove
 (`!g X. &0 < X /\ g real_integrable_on real_interval[&0,X]
         ==> ((\s. g(s * X)) has_real_integral
              (real_integral (real_interval[&0,X]) g / X)) (real_interval[&0,&1])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real->real`; `real_integral (real_interval[&0,X]) g`;
                 `&0`; `X:real`; `X:real`] HAS_REAL_INTEGRAL_STRETCH) THEN
  ASM_SIMP_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL; REAL_LT_IMP_NZ] THEN
  REWRITE_TAC[IMAGE_STRETCH_REAL_INTERVAL; REAL_INTERVAL_EQ_EMPTY] THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE; REAL_MUL_RZERO; REAL_MUL_LINV;
               REAL_LT_IMP_NZ; REAL_ARITH `&0 < x ==> ~(x < &0)`] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

let NS_P42_STRETCH_CONT = prove
 (`!g X. &0 < X /\ g real_continuous_on real_interval[&0,X]
         ==> real_integral (real_interval[&0,&1]) (\s. g(s * X)) =
             real_integral (real_interval[&0,X]) g / X`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
  MATCH_MP_TAC NS_P42_STRETCH THEN ASM_SIMP_TAC[REAL_INTEGRABLE_CONTINUOUS]);;

(* ========================================================================= *)
(* Part 3: closed forms of the stress coefficients for X > 0 and their      *)
(* X-derivatives.  With g = x Fp Sq and N = int_0^X Sn:                      *)
(*   T0th = (int_0^X g) / (X L) + 2 X F_X,   T0z = (N / L + 2 X U_X) / sqrt(2X), *)
(* so (FTC) T0th_X + T0th / X = Fp Sq / L + 4 F_X + 2 X F_XX and           *)
(* 2 X T0z_X + T0z = sqrt(2X) (Sn / L + 2 U_X + 2 X U_XX).                  *)
(* ========================================================================= *)

let NS_P42_T0TH_FORM = prove
 (`!h (Fp:real^2->real^1) (U:real^2->real^1) X eta.
     &0 < X /\ ~(ns_pv Fp X eta = &0) /\ ~(ns_Lh h eta = &0) /\
     (\x. x * ns_pv Fp x eta * ns_profSq h Fp U x eta)
       real_continuous_on real_interval[&0,X]
     ==> ns_profT0th h Fp U X eta =
         real_integral (real_interval[&0,X])
           (\x. x * ns_pv Fp x eta * ns_profSq h Fp U x eta) / (X * ns_Lh h eta) +
         &2 * X * ns_pX Fp X eta`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `I0 = real_integral (real_interval[&0,X])
                     (\x. x * ns_pv (Fp:real^2->real^1) x eta * ns_profSq h Fp U x eta)` THEN
  SUBGOAL_THEN
   `real_integral (real_interval[&0,&1])
      (\s. s * ns_pv (Fp:real^2->real^1) (s * X) eta * ns_profSq h Fp U (s * X) eta) =
    inv X * (I0 / X)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN
    EXISTS_TAC `\s. inv X * (\x. x * ns_pv (Fp:real^2->real^1) x eta *
                                 ns_profSq h Fp U x eta) (s * X)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[] THEN X_GEN_TAC `s:real` THEN DISCH_TAC THEN
      UNDISCH_TAC `&0 < X` THEN CONV_TAC REAL_FIELD;
      MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN
      EXPAND_TAC "I0" THEN MATCH_MP_TAC NS_P42_STRETCH THEN
      ASM_SIMP_TAC[REAL_INTEGRABLE_CONTINUOUS]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_profT0th; ns_profps1; ns_profQs; ns_profa] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(ns_pv (Fp:real^2->real^1) X eta = &0)` THEN
  UNDISCH_TAC `~(ns_Lh h eta = &0)` THEN UNDISCH_TAC `&0 < X` THEN
  CONV_TAC REAL_FIELD);;

let NS_P42_T0Z_FORM = prove
 (`!h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) X eta.
     &0 < X /\ ~(ns_pv Fp X eta = &0) /\ ~(ns_Lh h eta = &0) /\
     (\x. ns_profSn h U Pi x eta) real_continuous_on real_interval[&0,X]
     ==> ns_profT0z h Fp U Pi X eta =
         (real_integral (real_interval[&0,X]) (\x. ns_profSn h U Pi x eta) /
          ns_Lh h eta + &2 * X * ns_pX U X eta) / sqrt(&2 * X)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_profT0z; ns_profps2; ns_profNs; ns_profbs; ns_profE] THEN
  MP_TAC(BETA_RULE(ISPECL
    [`\x. ns_profSn h (U:real^2->real^1) (Pi:real^2->real^1) x eta`; `X:real`]
    NS_P42_STRETCH_CONT)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `&0 < sqrt(&2 * X)` MP_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `~(ns_pv (Fp:real^2->real^1) X eta = &0)` THEN
  UNDISCH_TAC `~(ns_Lh h eta = &0)` THEN UNDISCH_TAC `&0 < X` THEN
  CONV_TAC REAL_FIELD);;

let NS_P42_T0TH_DERIV = prove
 (`!h (Fp:real^2->real^1) (U:real^2->real^1) X0 X1 eta F11.
     &0 < X0 /\ X0 < X1 /\ ~(ns_Lh h eta = &0) /\
     (!x. &0 < x /\ x < X1 ==> ~(ns_pv Fp x eta = &0)) /\
     (\x. x * ns_pv Fp x eta * ns_profSq h Fp U x eta)
       real_continuous_on real_interval[&0,X1] /\
     ((\x. ns_pX Fp x eta) has_real_derivative F11) (atreal X0)
     ==> ((\x. ns_profT0th h Fp U x eta) has_real_derivative
          (ns_pv Fp X0 eta * ns_profSq h Fp U X0 eta / ns_Lh h eta +
           &4 * ns_pX Fp X0 eta + &2 * X0 * F11 - ns_profT0th h Fp U X0 eta / X0))
         (atreal X0)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `g = \x. x * ns_pv (Fp:real^2->real^1) x eta * ns_profSq h Fp U x eta` THEN
  ABBREV_TAC `L = ns_Lh h eta` THEN
  SUBGOAL_THEN
   `!x. &0 < x /\ x < X1
        ==> ns_profT0th h Fp U x eta =
            real_integral (real_interval[&0,x]) g / (x * L) +
            (&2 * x) * ns_pX (Fp:real^2->real^1) x eta`
  (LABEL_TAC "loc") THENL
   [X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `x:real`;
                   `eta:real`] NS_P42_T0TH_FORM) THEN
    ASM_SIMP_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `real_interval[&0,X1]` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
      DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\u. real_integral (real_interval[&0,u]) g) has_real_derivative g X0)
    (atreal X0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P42_FTC THEN EXISTS_TAC `X1:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
    [`\u. real_integral (real_interval[&0,u]) (g:real->real)`; `(g:real->real) X0`;
     `\x:real. x * L`; `L:real`; `X0:real`] HAS_REAL_DERIVATIVE_DIV_ATREAL)) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REAL_DIFF_TAC THEN REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ENTIRE; DE_MORGAN_THM] THEN ASM_REAL_ARITH_TAC];
    DISCH_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
    [`\x:real. &2 * x`; `&2`; `\x. ns_pX (Fp:real^2->real^1) x eta`; `F11:real`;
     `X0:real`] HAS_REAL_DERIVATIVE_MUL_ATREAL)) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REAL_DIFF_TAC THEN REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
    [`\x. real_integral (real_interval[&0,x]) g / (x * L)`;
     `((g:real->real) X0 * (X0 * L) - real_integral (real_interval[&0,X0]) g * L) /
      (X0 * L) pow 2`;
     `\x. (&2 * x) * ns_pX (Fp:real^2->real^1) x eta`;
     `(&2 * X0) * F11 + &2 * ns_pX (Fp:real^2->real^1) X0 eta`;
     `atreal X0`] HAS_REAL_DERIVATIVE_ADD)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ns_pv (Fp:real^2->real^1) X0 eta * ns_profSq h Fp U X0 eta / L +
    &4 * ns_pX Fp X0 eta + &2 * X0 * F11 - ns_profT0th h Fp U X0 eta / X0 =
    ((g:real->real) X0 * (X0 * L) - real_integral (real_interval[&0,X0]) g * L) /
    (X0 * L) pow 2 +
    (&2 * X0) * F11 + &2 * ns_pX Fp X0 eta`
  SUBST1_TAC THENL
   [USE_THEN "loc" (MP_TAC o SPEC `X0:real`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN EXPAND_TAC "g" THEN
    UNDISCH_TAC `~(L = &0)` THEN UNDISCH_TAC `&0 < X0` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
  MAP_EVERY EXISTS_TAC
   [`\x. real_integral (real_interval[&0,x]) g / (x * L) +
         (&2 * x) * ns_pX (Fp:real^2->real^1) x eta`;
    `min X0 (X1 - X0)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `y:real` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
  USE_THEN "loc" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC);;

let NS_P42_SQRT2X_DERIV = prove
 (`!x. &0 < x ==> ((\x. sqrt(&2 * x)) has_real_derivative inv(sqrt(&2 * x))) (atreal x)`,
  REPEAT STRIP_TAC THEN REAL_DIFF_TAC THEN
  SUBGOAL_THEN `&0 < sqrt(&2 * x)` MP_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_ARITH `&0 < &2 * x <=> &0 < x`] THEN CONV_TAC REAL_FIELD);;

let NS_P42_T0Z_DERIV = prove
 (`!h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) X0 X1 eta U11.
     &0 < X0 /\ X0 < X1 /\ ~(ns_Lh h eta = &0) /\
     (!x. &0 < x /\ x < X1 ==> ~(ns_pv Fp x eta = &0)) /\
     (\x. ns_profSn h U Pi x eta) real_continuous_on real_interval[&0,X1] /\
     ((\x. ns_pX U x eta) has_real_derivative U11) (atreal X0)
     ==> ((\x. ns_profT0z h Fp U Pi x eta) has_real_derivative
          ((sqrt(&2 * X0) * (ns_profSn h U Pi X0 eta / ns_Lh h eta +
                             &2 * ns_pX U X0 eta + &2 * X0 * U11) -
            ns_profT0z h Fp U Pi X0 eta) / (&2 * X0)))
         (atreal X0)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `g = \x. ns_profSn h (U:real^2->real^1) (Pi:real^2->real^1) x eta` THEN
  ABBREV_TAC `L = ns_Lh h eta` THEN
  SUBGOAL_THEN
   `!x. &0 < x /\ x < X1
        ==> ns_profT0z h Fp U Pi x eta =
            (real_integral (real_interval[&0,x]) g / L +
             (&2 * x) * ns_pX (U:real^2->real^1) x eta) / sqrt(&2 * x)`
  (LABEL_TAC "loc") THENL
   [X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                   `Pi:real^2->real^1`; `x:real`; `eta:real`] NS_P42_T0Z_FORM) THEN
    ASM_SIMP_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `real_interval[&0,X1]` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_MUL_ASSOC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\u. real_integral (real_interval[&0,u]) g) has_real_derivative g X0)
    (atreal X0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P42_FTC THEN EXISTS_TAC `X1:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
    [`\u. real_integral (real_interval[&0,u]) (g:real->real)`; `(g:real->real) X0`;
     `\x:real. (L:real)`; `&0`; `X0:real`] HAS_REAL_DERIVATIVE_DIV_ATREAL)) THEN
  ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN DISCH_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
    [`\x:real. &2 * x`; `&2`; `\x. ns_pX (U:real^2->real^1) x eta`; `U11:real`;
     `X0:real`] HAS_REAL_DERIVATIVE_MUL_ATREAL)) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REAL_DIFF_TAC THEN REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
    [`\x. real_integral (real_interval[&0,x]) g / L`;
     `((g:real->real) X0 * L - real_integral (real_interval[&0,X0]) g * &0) / L pow 2`;
     `\x. (&2 * x) * ns_pX (U:real^2->real^1) x eta`;
     `(&2 * X0) * U11 + &2 * ns_pX (U:real^2->real^1) X0 eta`;
     `atreal X0`] HAS_REAL_DERIVATIVE_ADD)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `X0:real` NS_P42_SQRT2X_DERIV) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(BETA_RULE(ISPECL
    [`\x. real_integral (real_interval[&0,x]) g / L +
          (&2 * x) * ns_pX (U:real^2->real^1) x eta`;
     `((g:real->real) X0 * L - real_integral (real_interval[&0,X0]) g * &0) / L pow 2 +
      (&2 * X0) * U11 + &2 * ns_pX (U:real^2->real^1) X0 eta`;
     `\x. sqrt(&2 * x)`; `inv(sqrt(&2 * X0))`; `X0:real`]
    HAS_REAL_DERIVATIVE_DIV_ATREAL)) THEN
  SUBGOAL_THEN `&0 < sqrt(&2 * X0)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_NZ]; DISCH_TAC] THEN
  SUBGOAL_THEN
   `(sqrt(&2 * X0) * (ns_profSn h U Pi X0 eta / L + &2 * ns_pX U X0 eta + &2 * X0 * U11) -
     ns_profT0z h Fp U Pi X0 eta) / (&2 * X0) =
    ((((g:real->real) X0 * L - real_integral (real_interval[&0,X0]) g * &0) / L pow 2 +
      (&2 * X0) * U11 + &2 * ns_pX (U:real^2->real^1) X0 eta) * sqrt(&2 * X0) -
     (real_integral (real_interval[&0,X0]) g / L + (&2 * X0) * ns_pX U X0 eta) *
     inv(sqrt(&2 * X0))) / sqrt(&2 * X0) pow 2`
  SUBST1_TAC THENL
   [USE_THEN "loc" (MP_TAC o SPEC `X0:real`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    EXPAND_TAC "g" THEN
    SUBGOAL_THEN `sqrt(&2 * X0) pow 2 = &2 * X0` MP_TAC THENL
     [MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `&0 < sqrt(&2 * X0)` THEN
    UNDISCH_TAC `~(L = &0)` THEN UNDISCH_TAC `&0 < X0` THEN
    SPEC_TAC(`sqrt(&2 * X0)`, `sq:real`) THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
  MAP_EVERY EXISTS_TAC
   [`\x. (real_integral (real_interval[&0,x]) g / L +
          (&2 * x) * ns_pX (U:real^2->real^1) x eta) / sqrt(&2 * x)`;
    `min X0 (X1 - X0)`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `y:real` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
  USE_THEN "loc" MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Part 4: the derived profiles V0/X, Sq, Sn are smooth on an open set of   *)
(* the profile plane where Fp > 0 and |eta| < 1, given smoothness of the    *)
(* radial averages A_X(U), d_eta A_X(U) there; continuity of the radial     *)
(* integrands along sections; the values at w = ns_cyl_map z of the          *)
(* coefficient maps and their partials; the radial coefficient al.          *)
(* ========================================================================= *)

let NS_P42_OPEN_ETA = prove
 (`open {w:real^2 | abs(w$2) < &1}`,
  SUBGOAL_THEN `{w:real^2 | abs(w$2) < &1} = {w | w$2 < &1} INTER {w | w$2 > --(&1)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC OPEN_INTER THEN
    REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; OPEN_HALFSPACE_COMPONENT_GT]]);;

let NS_P42_PROF_SMOOTH = prove
 (`!h (Om:real^2->bool) (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     &0 < h /\ h < &1 / &2 /\ open Om /\
     smooth_map_on Om Fp /\ smooth_map_on Om U /\ smooth_map_on Om Pi /\
     smooth_map_on Om (\w. lift(ns_avg U (w$1) (w$2))) /\
     smooth_map_on Om (\w. lift(ns_avg_eta U (w$1) (w$2))) /\
     (!w. w IN Om ==> abs(w$2) < &1 /\ &0 < drop(Fp w))
     ==> smooth_map_on Om (\w. lift(ns_profV0X h U (w$1) (w$2))) /\
         smooth_map_on Om (\w. lift(ns_profSq h Fp U (w$1) (w$2))) /\
         smooth_map_on Om (\w. lift(ns_profSn h U Pi (w$1) (w$2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!w:real^2. w IN Om ==> ~(&1 - &2 * h * w$2 pow 2 = &0)` ASSUME_TAC THENL
   [X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
    MATCH_MP_TAC NS_SIM_LW_POS THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w IN Om ==> ~(drop((Fp:real^2->real^1) w) = &0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_profV0X; ns_profSq; ns_profSn; ns_profW; ns_profHc; ns_profl;
              ns_pv; ns_pX; ns_peta; ns_Lh; ns_dd; GSYM VECTOR_EXPAND_2] THEN
  REPEAT CONJ_TAC THEN NS_P42_SM_TAC);;

let NS_P42_INTEGRANDS_CONT = prove
 (`!h (Om:real^2->bool) (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) a e.
     open Om /\ smooth_map_on Om Fp /\
     smooth_map_on Om (\w. lift(ns_profSq h Fp U (w$1) (w$2))) /\
     smooth_map_on Om (\w. lift(ns_profSn h U Pi (w$1) (w$2))) /\
     (!x. &0 <= x /\ x <= a ==> vector[x; e] IN Om)
     ==> (\x. x * ns_pv Fp x e * ns_profSq h Fp U x e)
           real_continuous_on real_interval[&0,a] /\
         (\x. ns_profSn h U Pi x e) real_continuous_on real_interval[&0,a]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL
     [`\w:real^2. lift(w$1 * drop((Fp:real^2->real^1) w) * ns_profSq h Fp U (w$1) (w$2))`;
      `Om:real^2->bool`; `&0`; `a:real`; `e:real`] NS_P42_SECTION_CONTINUOUS)) THEN
    REWRITE_TAC[LIFT_DROP; VECTOR_2] THEN REWRITE_TAC[GSYM ns_pv] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN NS_P42_SM_TAC;
    MP_TAC(ISPECL
     [`\w:real^2. lift(ns_profSn h (U:real^2->real^1) (Pi:real^2->real^1) (w$1) (w$2))`;
      `Om:real^2->bool`; `&0`; `a:real`; `e:real`] NS_P42_SECTION_CONTINUOUS) THEN
    REWRITE_TAC[LIFT_DROP; VECTOR_2] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON]]);;

let NS_P42_PX_DERIV = prove
 (`!(Om:real^2->bool) (f:real^2->real^1) x e.
     open Om /\ smooth_map_on Om f /\ vector[x; e] IN Om
     ==> ((\y. ns_pX f y e) has_real_derivative ns_pX (partial_derivative 1 f) x e)
         (atreal x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pX] THEN
  MATCH_MP_TAC NS_P42_SECTION_DERIV THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `Om:real^2->bool` THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]);;

(* Values at w = ns_cyl_map z of w |-> q^b f(X, eta) and of its partials.  *)
let NS_P42_WPROF_AT_CYL = prove
 (`!h b V (f:real^2->real^1) (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ open V /\ smooth_map_on V f /\
     drop(sndcart z) < &1 /\ ns_sim_map h z IN V
     ==> drop((\w. lift(ns_w_q h w rpow b * drop(ns_w_prof h f w))) (ns_cyl_map z)) =
           ns_qq h z rpow b * drop(f(ns_sim_map h z)) /\
         ns_pd 1 (\w. lift(ns_w_q h w rpow b * drop(ns_w_prof h f w))) (ns_cyl_map z) =
           ns_qq h z rpow (b - &1) * drop(partial_derivative 1 f (ns_sim_map h z)) / &2 /\
         ns_pd 2 (\w. lift(ns_w_q h w rpow b * drop(ns_w_prof h f w))) (ns_cyl_map z) =
           ns_qq h z rpow (b - (&1 / &2 - h)) * ns_Zb h b f (ns_sim_map h z) /\
         ns_pd 3 (\w. lift(ns_w_q h w rpow b * drop(ns_w_prof h f w))) (ns_cyl_map z) =
           ns_qq h z rpow (b - &1) * ns_Tb h b f (ns_sim_map h z) /\
         ns_pd 1 (partial_derivative 1
                    (\w. lift(ns_w_q h w rpow b * drop(ns_w_prof h f w)))) (ns_cyl_map z) =
           ns_qq h z rpow (b - &2) *
           drop(partial_derivative 1 (partial_derivative 1 f) (ns_sim_map h z)) / &4`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(ns_cyl_map z)$3 < &1 /\
    vector[ns_w_X h (ns_cyl_map z); ns_w_eta h (ns_cyl_map z)] IN (V:real^2->bool)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_CYL_MAP_COMPONENTS; NS_P42_CYL_COORDS] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `b:real`; `V:real^2->bool`; `f:real^2->real^1`;
                 `ns_cyl_map z`] NS_P42_WPROF_PD1) THEN
  MP_TAC(ISPECL [`h:real`; `b:real`; `V:real^2->bool`; `f:real^2->real^1`;
                 `ns_cyl_map z`] NS_P42_WPROF_PD11) THEN
  MP_TAC(ISPECL [`h:real`; `b:real`; `V:real^2->bool`; `f:real^2->real^1`;
                 `z:real^(3,1)finite_sum`] NS_P42_WPROF_PD23) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_pd; LIFT_DROP; ns_w_prof] THEN
  REWRITE_TAC[NS_P42_CYL_COORDS; ns_sim_map]);;

(* The radial coefficient al = (V0/X) / (2q) in the form q^(-1) f(X, eta).    *)
let NS_P42_LEAD_AL_EQ = prove
 (`!h (U:real^2->real^1) (w:real^3).
     &0 < h /\ h < &1 / &2 /\ w$3 < &1
     ==> ns_lead_al h U w =
         lift(ns_w_q h w rpow (--(&1)) *
              drop(ns_w_prof h (\v. lift(ns_profV0X h U (v$1) (v$2) / &2)) w))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_lead_al; ns_w_prof; LIFT_DROP; VECTOR_2] THEN
  AP_TERM_TAC THEN REWRITE_TAC[RPOW_NEG; RPOW_POW; REAL_POW_1] THEN
  SUBGOAL_THEN `&0 < ns_w_q h w` MP_TAC THENL
   [ASM_SIMP_TAC[NS_P42_WQ_POS]; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

(* ========================================================================= *)
(* Part 5: the algebra of Proposition 4.2.  With rho = r^2 = 2 q X, the     *)
(* theta-residual r (be_t + 2 al be + 2 rho al be_rho + ga be_z - 8 be_rho  *)
(* - 4 rho be_rhorho) equals -q^(-1-h) (d_r + 2/r) T0th, and the z-residual *)
(* ga_t + 2 rho al ga_rho + ga ga_z - 4 ga_rho - 4 rho ga_rhorho + pr_z     *)
(* equals -q^(-1-h) (d_r + 1/r) T0z, by (4.14), (4.7) and the definitions   *)
(* (4.8), (4.9) of W, Hc, l, Sq, Sn.  Powers of q enter through atoms p     *)
(* (= q^(b-1)), qb, qb2, qA, qbD, ... with their multiplicative relations.  *)
(* ========================================================================= *)

let NS_P42_ALG_THETA = prove
 (`!h (Fp:real^2->real^1) (U:real^2->real^1) X e q rho p qb qb2 qA qbD T0 dT.
     &0 < h /\ h < &1 / &2 /\ abs e < &1 /\ &0 < q /\ &0 < X /\ rho = &2 * q * X /\
     ~(drop(Fp(vector[X; e])) = &0) /\
     qb = p * q /\ qb2 = p / q /\ &0 < qA /\ qbD = p / qA /\
     dT = (ns_pv Fp X e * ns_profSq h Fp U X e / ns_Lh h e + &4 * ns_pX Fp X e +
           &2 * X * ns_pX (partial_derivative 1 Fp) X e - T0 / X) * (sqrt rho / q)
     ==> sqrt rho *
         (p * ns_Tb h (--(&1 + h)) Fp (vector[X; e]) +
          &2 * (ns_profV0X h U X e / (&2 * q)) * (qb * drop(Fp(vector[X; e]))) +
          &2 * rho * (ns_profV0X h U X e / (&2 * q)) *
            (p * drop(partial_derivative 1 Fp (vector[X; e])) / &2) +
          (qA * drop(U(vector[X; e]))) *
            (qbD * ns_Zb h (--(&1 + h)) Fp (vector[X; e])) -
          (&8 * (p * drop(partial_derivative 1 Fp (vector[X; e])) / &2) +
           &4 * rho * (qb2 * drop(partial_derivative 1 (partial_derivative 1 Fp)
                                    (vector[X; e])) / &4))) =
         --(qb * (dT + &2 / sqrt rho * T0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &1 - &2 * h * e pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_SIM_L_POS THEN ASM_REWRITE_TAC[REAL_LE_POW_2; ABS_SQUARE_LT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < rho` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt rho /\ sqrt rho pow 2 = rho` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhand o concl))) THEN
  REWRITE_TAC[ns_Tb; ns_Zb; ns_profV0X; ns_profSq; ns_profW; ns_profHc; ns_profl;
              ns_Lh; ns_dd; ns_pv; ns_pX; ns_peta; VECTOR_2] THEN
  MAP_EVERY UNDISCH_TAC
   [`~(drop((Fp:real^2->real^1)(vector[X; e])) = &0)`;
    `&0 < &1 - &2 * h * e pow 2`; `&0 < qA`; `&0 < sqrt(&2 * q * X)`;
    `sqrt(&2 * q * X) pow 2 = &2 * q * X`; `&0 < X`; `&0 < q`] THEN
  SPEC_TAC(`sqrt(&2 * q * X)`, `r:real`) THEN CONV_TAC REAL_FIELD);;

let NS_P42_ALG_Z = prove
 (`!h (U:real^2->real^1) (Pi:real^2->real^1) X e q rho
    p qb qA qAD qA2 qPD T0 dT.
     &0 < h /\ h < &1 / &2 /\ abs e < &1 /\ &0 < q /\ &0 < X /\ rho = &2 * q * X /\
     qb = p * sqrt q /\ &0 < qA /\ qAD = p / qA /\ qA2 = p / q /\ qPD = p /\
     dT = ((sqrt(&2 * X) * (ns_profSn h U Pi X e / ns_Lh h e + &2 * ns_pX U X e +
                            &2 * X * ns_pX (partial_derivative 1 U) X e) - T0) /
           (&2 * X)) * (sqrt rho / q)
     ==> p * ns_Tb h (--(&1 / &2 + h)) U (vector[X; e]) +
         &2 * rho * (ns_profV0X h U X e / (&2 * q)) *
           (p * drop(partial_derivative 1 U (vector[X; e])) / &2) +
         (qA * drop(U(vector[X; e]))) *
           (qAD * ns_Zb h (--(&1 / &2 + h)) U (vector[X; e])) -
         (&4 * (p * drop(partial_derivative 1 U (vector[X; e])) / &2) +
          &4 * rho * (qA2 * drop(partial_derivative 1 (partial_derivative 1 U)
                                   (vector[X; e])) / &4)) +
         qPD * ns_Zb h (--(&1 + &2 * h)) Pi (vector[X; e]) =
         --(qb * (dT + &1 / sqrt rho * T0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &1 - &2 * h * e pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_SIM_L_POS THEN ASM_REWRITE_TAC[REAL_LE_POW_2; ABS_SQUARE_LT_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt rho = sqrt q * sqrt(&2 * X)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_ARITH `&2 * q * X = q * (&2 * X)`; SQRT_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt q /\ sqrt q pow 2 = q /\ &0 < sqrt(&2 * X) /\
                sqrt(&2 * X) pow 2 = &2 * X`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE;
                 REAL_ARITH `&0 < X ==> &0 < &2 * X`];
    ALL_TAC] THEN
  REPEAT(FIRST_X_ASSUM(SUBST_ALL_TAC o check (is_var o lhand o concl))) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_Tb; ns_Zb; ns_profV0X; ns_profSn; ns_profW; ns_profHc;
              ns_Lh; ns_dd; ns_pv; ns_pX; ns_peta; VECTOR_2] THEN
  MAP_EVERY UNDISCH_TAC
   [`&0 < &1 - &2 * h * e pow 2`; `&0 < qA`; `&0 < sqrt q`; `sqrt q pow 2 = q`;
    `&0 < sqrt(&2 * X)`; `sqrt(&2 * X) pow 2 = &2 * X`; `&0 < X`; `&0 < q`] THEN
  SPEC_TAC(`sqrt(&2 * X)`, `s2:real`) THEN SPEC_TAC(`sqrt q`, `sq:real`) THEN
  CONV_TAC REAL_FIELD);;

(* ========================================================================= *)
(* Part 6: the residual side in profile atoms, and the stress side (the     *)
(* r-derivatives of T0th and T0z along s |-> s^2 / (2q)).                    *)
(* ========================================================================= *)

let NS_P42_LEAD_FORMS = prove
 (`!h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_lead_be h Fp = (\w. lift(ns_w_q h w rpow (--(&1 + h)) * drop(ns_w_prof h Fp w))) /\
     ns_lead_ga h U = (\w. lift(ns_w_q h w rpow (--(&1 / &2 + h)) * drop(ns_w_prof h U w))) /\
     ns_lead_pr h Pi =
       (\w. lift(ns_w_q h w rpow (--(&1 + &2 * h)) * drop(ns_w_prof h Pi w)))`,
  REWRITE_TAC[FUN_EQ_THM; ns_lead_be; ns_lead_ga; ns_lead_pr]);;

let NS_P42_LEAD_PRESSURE_EQ = prove
 (`!h (Pi:real^2->real^1).
     ns_lead_pressure h Pi = (\z. ns_lead_pr h Pi (ns_cyl_map z))`,
  REWRITE_TAC[FUN_EQ_THM; ns_lead_pressure]);;

(* The four coefficient maps of the leading field are smooth in w-space.    *)
let NS_P42_COEFF_SMOOTH = prove
 (`!h (Om1:real^2->bool) (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     &0 < h /\ h < &1 / &2 /\ open Om1 /\
     smooth_map_on Om1 Fp /\ smooth_map_on Om1 U /\ smooth_map_on Om1 Pi /\
     smooth_map_on Om1 (\w. lift(ns_profV0X h U (w$1) (w$2)))
     ==> smooth_map_on {w:real^3 | w$3 < &1 /\ vector[ns_w_X h w; ns_w_eta h w] IN Om1}
                       (ns_lead_al h U) /\
         smooth_map_on {w:real^3 | w$3 < &1 /\ vector[ns_w_X h w; ns_w_eta h w] IN Om1}
                       (ns_lead_be h Fp) /\
         smooth_map_on {w:real^3 | w$3 < &1 /\ vector[ns_w_X h w; ns_w_eta h w] IN Om1}
                       (ns_lead_ga h U) /\
         smooth_map_on {w:real^3 | w$3 < &1 /\ vector[ns_w_X h w; ns_w_eta h w] IN Om1}
                       (ns_lead_pr h Pi)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[NS_P42_LEAD_FORMS] THEN
  REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC NS_P42_WPROF_SMOOTH THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC
   `\w. lift(ns_w_q h w rpow (--(&1)) *
             drop(ns_w_prof h (\v. lift(ns_profV0X h (U:real^2->real^1) (v$1) (v$2) / &2))
                    w))` THEN
  ASM_SIMP_TAC[NS_P42_WDOM_OPEN] THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `w:real^3` THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_P42_LEAD_AL_EQ THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_P42_WPROF_SMOOTH THEN ASM_REWRITE_TAC[] THEN
    NS_P42_SM_TAC THEN REWRITE_TAC[REAL_OF_NUM_EQ; ARITH_EQ]]);;

(* The tangential residuals in terms of profile atoms at (X, eta).          *)
let NS_P42_RESIDUAL_ATOMS = prove
 (`!h (Om1:real^2->bool) (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1)
    (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ open Om1 /\
     smooth_map_on Om1 Fp /\ smooth_map_on Om1 U /\ smooth_map_on Om1 Pi /\
     smooth_map_on Om1 (\w. lift(ns_profV0X h U (w$1) (w$2))) /\
     drop(sndcart z) < &1 /\ ns_sim_map h z IN Om1 /\
     &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2
     ==> let R0 = ns_residual (&1) (ns_lead_velocity h Fp U) (ns_lead_pressure h Pi) z +
                  partial_derivative 3 (partial_derivative 3 (ns_lead_velocity h Fp U)) z
         and rho = fstcart z$1 pow 2 + fstcart z$2 pow 2
         and q = ns_qq h z
         and sm = vector[ns_XX h z; ns_eta h z]:real^2
         and V0 = ns_profV0X h U (ns_XX h z) (ns_eta h z) in
         (--(fstcart z$2) * R0$1 + fstcart z$1 * R0$2) / sqrt rho =
         sqrt rho *
         (q rpow (--(&1 + h) - &1) * ns_Tb h (--(&1 + h)) Fp sm +
          &2 * (V0 / (&2 * q)) * (q rpow (--(&1 + h)) * drop(Fp sm)) +
          &2 * rho * (V0 / (&2 * q)) *
            (q rpow (--(&1 + h) - &1) * drop(partial_derivative 1 Fp sm) / &2) +
          (q rpow (--(&1 / &2 + h)) * drop(U sm)) *
            (q rpow (--(&1 + h) - (&1 / &2 - h)) * ns_Zb h (--(&1 + h)) Fp sm) -
          (&8 * (q rpow (--(&1 + h) - &1) * drop(partial_derivative 1 Fp sm) / &2) +
           &4 * rho * (q rpow (--(&1 + h) - &2) *
                       drop(partial_derivative 1 (partial_derivative 1 Fp) sm) / &4))) /\
         R0$3 =
         q rpow (--(&1 / &2 + h) - &1) * ns_Tb h (--(&1 / &2 + h)) U sm +
         &2 * rho * (V0 / (&2 * q)) *
           (q rpow (--(&1 / &2 + h) - &1) * drop(partial_derivative 1 U sm) / &2) +
         (q rpow (--(&1 / &2 + h)) * drop(U sm)) *
           (q rpow (--(&1 / &2 + h) - (&1 / &2 - h)) * ns_Zb h (--(&1 / &2 + h)) U sm) -
         (&4 * (q rpow (--(&1 / &2 + h) - &1) * drop(partial_derivative 1 U sm) / &2) +
          &4 * rho * (q rpow (--(&1 / &2 + h) - &2) *
                      drop(partial_derivative 1 (partial_derivative 1 U) sm) / &4)) +
         q rpow (--(&1 + &2 * h) - (&1 / &2 - h)) * ns_Zb h (--(&1 + &2 * h)) Pi sm`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Om1:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                 `Pi:real^2->real^1`] NS_P42_COEFF_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`{w:real^3 | w$3 < &1 /\ vector[ns_w_X h w; ns_w_eta h w] IN (Om1:real^2->bool)}`;
    `ns_lead_al h (U:real^2->real^1)`; `ns_lead_be h (Fp:real^2->real^1)`;
    `ns_lead_ga h (U:real^2->real^1)`; `ns_lead_pr h (Pi:real^2->real^1)`;
    `z:real^(3,1)finite_sum`] NS_P42_TANGENTIAL_RESIDUAL) THEN
  ASM_SIMP_TAC[NS_P42_WDOM_OPEN; NS_P42_CYL_IN_WDOM] THEN
  REWRITE_TAC[ns_lead_velocity; NS_P42_LEAD_PRESSURE_EQ; LET_DEF; LET_END_DEF] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`h:real`; `--(&1 + h)`; `Om1:real^2->bool`; `Fp:real^2->real^1`;
                 `z:real^(3,1)finite_sum`] NS_P42_WPROF_AT_CYL) THEN
  MP_TAC(ISPECL [`h:real`; `--(&1 / &2 + h)`; `Om1:real^2->bool`; `U:real^2->real^1`;
                 `z:real^(3,1)finite_sum`] NS_P42_WPROF_AT_CYL) THEN
  MP_TAC(ISPECL [`h:real`; `--(&1 + &2 * h)`; `Om1:real^2->bool`; `Pi:real^2->real^1`;
                 `z:real^(3,1)finite_sum`] NS_P42_WPROF_AT_CYL) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[NS_P42_LEAD_FORMS] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_lead_al; LIFT_DROP; ns_w_prof; NS_P42_CYL_COORDS; NS_CYL_MAP_COMPONENTS;
              ns_sim_map]);;

(* The inner map s |-> s^2 / (2q) and its derivative r / q at s = r.        *)
let NS_P42_INNER_DERIV = prove
 (`!q r. &0 < q ==> ((\s. s pow 2 / (&2 * q)) has_real_derivative r / q) (atreal r)`,
  REPEAT STRIP_TAC THEN REAL_DIFF_TAC THEN UNDISCH_TAC `&0 < q` THEN
  CONV_TAC REAL_FIELD);;

let NS_P42_STRESS_THETA = prove
 (`!h (Om1:real^2->bool) (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1)
    X1 X0 q r e.
     open Om1 /\ smooth_map_on Om1 Fp /\
     smooth_map_on Om1 (\w. lift(ns_profSq h Fp U (w$1) (w$2))) /\
     smooth_map_on Om1 (\w. lift(ns_profSn h U Pi (w$1) (w$2))) /\
     &0 < q /\ &0 < r /\ r pow 2 / (&2 * q) = X0 /\ X0 < X1 /\ ~(ns_Lh h e = &0) /\
     (!x. &0 <= x /\ x < X1 ==> vector[x; e] IN Om1 /\ &0 < ns_pv Fp x e)
     ==> ((\s. ns_profT0th h Fp U (s pow 2 / (&2 * q)) e) has_real_derivative
          (ns_pv Fp X0 e * ns_profSq h Fp U X0 e / ns_Lh h e + &4 * ns_pX Fp X0 e +
           &2 * X0 * ns_pX (partial_derivative 1 Fp) X0 e -
           ns_profT0th h Fp U X0 e / X0) * (r / q)) (atreal r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < X0` ASSUME_TAC THENL
   [UNDISCH_TAC `r pow 2 / (&2 * q) = X0` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[REAL_POW_LT] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Om1:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                 `Pi:real^2->real^1`; `(X0 + X1) / &2`; `e:real`]
         NS_P42_INTEGRANDS_CONT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:real` o check (is_forall o concl)) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `X0:real`;
                 `(X0 + X1) / &2`; `e:real`;
                 `ns_pX (partial_derivative 1 (Fp:real^2->real^1)) X0 e`]
         NS_P42_T0TH_DERIV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      X_GEN_TAC `x:real` THEN STRIP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
      FIRST_ASSUM(MP_TAC o SPEC `x:real` o check (is_forall o concl)) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      MATCH_MP_TAC NS_P42_PX_DERIV THEN EXISTS_TAC `Om1:real^2->bool` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o SPEC `X0:real` o check (is_forall o concl)) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`\s. s pow 2 / (&2 * q)`;
    `\x. ns_profT0th h (Fp:real^2->real^1) (U:real^2->real^1) x e`; `r / q`;
    `ns_pv (Fp:real^2->real^1) X0 e * ns_profSq h Fp U X0 e / ns_Lh h e +
     &4 * ns_pX Fp X0 e + &2 * X0 * ns_pX (partial_derivative 1 Fp) X0 e -
     ns_profT0th h Fp U X0 e / X0`; `r:real`] REAL_DIFF_CHAIN_ATREAL) THEN
  REWRITE_TAC[o_DEF] THEN
  SUBGOAL_THEN `r pow 2 / (&2 * q) = X0` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_P42_INNER_DERIV]);;

let NS_P42_STRESS_Z = prove
 (`!h (Om1:real^2->bool) (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1)
    X1 X0 q r e.
     open Om1 /\ smooth_map_on Om1 Fp /\ smooth_map_on Om1 U /\
     smooth_map_on Om1 (\w. lift(ns_profSq h Fp U (w$1) (w$2))) /\
     smooth_map_on Om1 (\w. lift(ns_profSn h U Pi (w$1) (w$2))) /\
     &0 < q /\ &0 < r /\ r pow 2 / (&2 * q) = X0 /\ X0 < X1 /\ ~(ns_Lh h e = &0) /\
     (!x. &0 <= x /\ x < X1 ==> vector[x; e] IN Om1 /\ &0 < ns_pv Fp x e)
     ==> ((\s. ns_profT0z h Fp U Pi (s pow 2 / (&2 * q)) e) has_real_derivative
          ((sqrt(&2 * X0) * (ns_profSn h U Pi X0 e / ns_Lh h e + &2 * ns_pX U X0 e +
                             &2 * X0 * ns_pX (partial_derivative 1 U) X0 e) -
            ns_profT0z h Fp U Pi X0 e) / (&2 * X0)) * (r / q)) (atreal r)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < X0` ASSUME_TAC THENL
   [UNDISCH_TAC `r pow 2 / (&2 * q) = X0` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[REAL_POW_LT] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Om1:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                 `Pi:real^2->real^1`; `(X0 + X1) / &2`; `e:real`]
         NS_P42_INTEGRANDS_CONT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `x:real` o check (is_forall o concl)) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`;
                 `X0:real`; `(X0 + X1) / &2`; `e:real`;
                 `ns_pX (partial_derivative 1 (U:real^2->real^1)) X0 e`]
         NS_P42_T0Z_DERIV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      X_GEN_TAC `x:real` THEN STRIP_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
      FIRST_ASSUM(MP_TAC o SPEC `x:real` o check (is_forall o concl)) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      MATCH_MP_TAC NS_P42_PX_DERIV THEN EXISTS_TAC `Om1:real^2->bool` THEN
      ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM(MP_TAC o SPEC `X0:real` o check (is_forall o concl)) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]];
    DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`\s. s pow 2 / (&2 * q)`;
    `\x. ns_profT0z h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) x e`;
    `r / q`;
    `(sqrt(&2 * X0) * (ns_profSn h (U:real^2->real^1) (Pi:real^2->real^1) X0 e /
                       ns_Lh h e + &2 * ns_pX U X0 e +
                       &2 * X0 * ns_pX (partial_derivative 1 U) X0 e) -
      ns_profT0z h (Fp:real^2->real^1) U Pi X0 e) / (&2 * X0)`; `r:real`]
   REAL_DIFF_CHAIN_ATREAL) THEN
  REWRITE_TAC[o_DEF] THEN
  SUBGOAL_THEN `r pow 2 / (&2 * q) = X0` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_P42_INNER_DERIV]);;

(* ========================================================================= *)
(* Part 7: assembly.  NS_P42_MAIN is Proposition 4.2 under the extra        *)
(* hypothesis that the radial averages A_X(U), d_eta A_X(U) are smooth on   *)
(* an open set Om containing the closed-at-the-axis strip.                  *)
(* ========================================================================= *)

let NS_P42_RPOW_DIV = prove
 (`!q x y z. &0 < q /\ x = y - z ==> q rpow x = q rpow y / q rpow z`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`q:real`; `y - z`; `z:real`] RPOW_ADD) THEN
  ASM_REWRITE_TAC[REAL_SUB_ADD] THEN
  SUBGOAL_THEN `&0 < q rpow z` MP_TAC THENL [ASM_SIMP_TAC[RPOW_POS_LT]; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let NS_P42_RPOW_MUL = prove
 (`!q x y z. &0 < q /\ x = y + z ==> q rpow x = q rpow y * q rpow z`,
  SIMP_TAC[RPOW_ADD]);;

let NS_P42_RPOW_EXP = prove
 (`!q x y. x = y ==> q rpow x = q rpow y`,
  SIMP_TAC[]);;

(* The point: q > 0, |eta| < 1, 0 < X, rho = 2 q X, r^2 / (2q) = X, L > 0. *)
let NS_P42_POINT_FACTS = prove
 (`!h (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ drop(sndcart z) < &1 /\
     &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2
     ==> &0 < ns_qq h z /\ abs(ns_eta h z) < &1 /\ &0 < ns_XX h z /\
         fstcart z$1 pow 2 + fstcart z$2 pow 2 = &2 * ns_qq h z * ns_XX h z /\
         &0 < sqrt(fstcart z$1 pow 2 + fstcart z$2 pow 2) /\
         sqrt(fstcart z$1 pow 2 + fstcart z$2 pow 2) pow 2 / (&2 * ns_qq h z) =
         ns_XX h z /\
         ~(ns_Lh h (ns_eta h z) = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_qq h z` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_SIM_QQ_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_eta h z) < &1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_SIM_ETA_X_BOUNDS]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ns_XX; ns_rr2] THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[ns_XX; ns_rr2] THEN UNDISCH_TAC `&0 < ns_qq h z` THEN
    CONV_TAC REAL_FIELD;
    MATCH_MP_TAC SQRT_POS_LT THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE] THEN REWRITE_TAC[ns_XX; ns_rr2];
    REWRITE_TAC[ns_Lh] THEN MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
    MATCH_MP_TAC NS_SIM_L_POS THEN ASM_REWRITE_TAC[REAL_LE_POW_2; ABS_SQUARE_LT_1]]);;

(* The open set Om1 of the profile plane used in the proof.                  *)
let NS_P42_OM1 = prove
 (`!X1 V (Om:real^2->bool) (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     open V /\ {w:real^2 | &0 <= w$1 /\ w$1 < X1 /\ abs(w$2) < &1} SUBSET V /\
     smooth_map_on V Fp /\ smooth_map_on V U /\ smooth_map_on V Pi /\
     (!X eta. &0 <= X /\ X < X1 /\ abs eta < &1 ==> &0 < ns_pv Fp X eta) /\
     open Om /\ {w:real^2 | &0 <= w$1 /\ w$1 < X1 /\ abs(w$2) < &1} SUBSET Om /\
     smooth_map_on Om (\w. lift(ns_avg U (w$1) (w$2))) /\
     smooth_map_on Om (\w. lift(ns_avg_eta U (w$1) (w$2)))
     ==> let Om1 = {w:real^2 | w IN Om /\ w IN V /\ abs(w$2) < &1 /\ &0 < drop(Fp w)} in
         open Om1 /\
         smooth_map_on Om1 Fp /\ smooth_map_on Om1 U /\ smooth_map_on Om1 Pi /\
         smooth_map_on Om1 (\w. lift(ns_avg U (w$1) (w$2))) /\
         smooth_map_on Om1 (\w. lift(ns_avg_eta U (w$1) (w$2))) /\
         (!w. w IN Om1 ==> abs(w$2) < &1 /\ &0 < drop(Fp w)) /\
         (!x e. &0 <= x /\ x < X1 /\ abs e < &1
                ==> vector[x; e] IN Om1 /\ &0 < ns_pv Fp x e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LET_DEF; LET_END_DEF] THEN
  SUBGOAL_THEN
   `{w:real^2 | w IN Om /\ w IN V /\ abs(w$2) < &1 /\ &0 < drop((Fp:real^2->real^1) w)}
    SUBSET Om /\
    {w:real^2 | w IN Om /\ w IN V /\ abs(w$2) < &1 /\ &0 < drop((Fp:real^2->real^1) w)}
    SUBSET V`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN
     `{w:real^2 | w IN Om /\ w IN V /\ abs(w$2) < &1 /\
                  &0 < drop((Fp:real^2->real^1) w)} =
      Om INTER {w:real^2 | abs(w$2) < &1} INTER
      {w | w IN V /\ Fp w IN {y:real^1 | &0 < drop y}}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
    ASM_REWRITE_TAC[NS_P42_OPEN_ETA] THEN
    MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON; OPEN_DROP_POSITIVE];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `Om:real^2->bool` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `Om:real^2->bool` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[];
    REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < ns_pv (Fp:real^2->real^1) x e` ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN
    UNDISCH_TAC `&0 < ns_pv (Fp:real^2->real^1) x e` THEN
    REWRITE_TAC[ns_pv] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `vector[x; e] IN {w:real^2 | &0 <= w$1 /\ w$1 < X1 /\ abs(w$2) < &1}`
    MP_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM; VECTOR_2]; ALL_TAC] THEN
    ASM SET_TAC[]]);;

let NS_P42_RPOW_DIVQ = prove
 (`!q x y. &0 < q /\ x = y - &1 ==> q rpow x = q rpow y / q`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_SIM_RPOW_PRED THEN
  ASM_REWRITE_TAC[]);;

let NS_P42_RPOW_MULSQRT = prove
 (`!q x y. &0 < q /\ x = y + &1 / &2 ==> q rpow x = q rpow y * sqrt q`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RPOW_ADD] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC RPOW_SQRT THEN ASM_REAL_ARITH_TAC);;

(* Relations between the powers of q met in the assembly.                   *)
let NS_P42_RPOW_TAC =
  FIRST
   [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_SIM_RPOW_SUC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_P42_RPOW_DIVQ THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC NS_P42_RPOW_DIV THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC NS_P42_RPOW_MULSQRT THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC NS_P42_RPOW_EXP THEN REAL_ARITH_TAC];;

let NS_P42_MAIN = prove
 (`!h X1 V (Om:real^2->bool) (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1)
    (z:real^(3,1)finite_sum).
    &0 < h /\ h < &1 / &2 /\ open V /\
    {w:real^2 | &0 <= w$1 /\ w$1 < X1 /\ abs(w$2) < &1} SUBSET V /\
    smooth_map_on V Fp /\ smooth_map_on V U /\ smooth_map_on V Pi /\
    (!X eta. &0 <= X /\ X < X1 /\ abs eta < &1
             ==> &0 < ns_pv Fp X eta /\ ns_pX Pi X eta = ns_pv Fp X eta pow 2) /\
    open Om /\ {w:real^2 | &0 <= w$1 /\ w$1 < X1 /\ abs(w$2) < &1} SUBSET Om /\
    smooth_map_on Om (\w. lift(ns_avg U (w$1) (w$2))) /\
    smooth_map_on Om (\w. lift(ns_avg_eta U (w$1) (w$2))) /\
    drop(sndcart z) < &1 /\ &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2 /\
    ns_w_X h (ns_cyl_map z) < X1
    ==> let R0 = ns_residual (&1) (ns_lead_velocity h Fp U) (ns_lead_pressure h Pi) z +
                 partial_derivative 3 (partial_derivative 3 (ns_lead_velocity h Fp U)) z
        and r = sqrt(fstcart z$1 pow 2 + fstcart z$2 pow 2)
        and q = ns_qq h z
        and eta = ns_eta h z in
        (?dT. ((\s. ns_profT0th h Fp U (s pow 2 / (&2 * q)) eta) has_real_derivative dT)
              (atreal r) /\
              (--(fstcart z$2) * R0$1 + fstcart z$1 * R0$2) / r =
              --(q rpow (--(&1 + h)) *
                 (dT + &2 / r * ns_profT0th h Fp U (r pow 2 / (&2 * q)) eta))) /\
        (?dT. ((\s. ns_profT0z h Fp U Pi (s pow 2 / (&2 * q)) eta) has_real_derivative dT)
              (atreal r) /\
              R0$3 =
              --(q rpow (--(&1 + h)) *
                 (dT + &1 / r * ns_profT0z h Fp U Pi (r pow 2 / (&2 * q)) eta)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`X1:real`; `V:real^2->bool`; `Om:real^2->bool`; `Fp:real^2->real^1`;
                 `U:real^2->real^1`; `Pi:real^2->real^1`] NS_P42_OM1) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `Om1 = {w:real^2 | w IN Om /\ w IN V /\ abs(w$2) < &1 /\
                                &0 < drop((Fp:real^2->real^1) w)}` THEN
  REWRITE_TAC[LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Om1:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                 `Pi:real^2->real^1`] NS_P42_PROF_SMOOTH) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_P42_POINT_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `ns_XX h z < X1` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_w_X h (ns_cyl_map z) < X1` THEN REWRITE_TAC[NS_P42_CYL_COORDS];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_sim_map h z IN Om1` ASSUME_TAC THENL
   [REWRITE_TAC[ns_sim_map] THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Om1:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                 `Pi:real^2->real^1`; `z:real^(3,1)finite_sum`] NS_P42_RESIDUAL_ATOMS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[REWRITE_RULE[LET_DEF; LET_END_DEF] th]) THEN
  REWRITE_TAC[ASSUME `sqrt(fstcart(z:real^(3,1)finite_sum)$1 pow 2 + fstcart z$2 pow 2)
                      pow 2 / (&2 * ns_qq h z) = ns_XX h z`] THEN
  CONJ_TAC THENL
   [EXISTS_TAC
     `(ns_pv (Fp:real^2->real^1) (ns_XX h z) (ns_eta h z) *
       ns_profSq h Fp U (ns_XX h z) (ns_eta h z) / ns_Lh h (ns_eta h z) +
       &4 * ns_pX Fp (ns_XX h z) (ns_eta h z) +
       &2 * ns_XX h z * ns_pX (partial_derivative 1 Fp) (ns_XX h z) (ns_eta h z) -
       ns_profT0th h Fp U (ns_XX h z) (ns_eta h z) / ns_XX h z) *
      (sqrt(fstcart(z:real^(3,1)finite_sum)$1 pow 2 + fstcart z$2 pow 2) / ns_qq h z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_P42_STRESS_THETA THEN
      MAP_EVERY EXISTS_TAC [`Om1:real^2->bool`; `Pi:real^2->real^1`; `X1:real`] THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_P42_ALG_THETA THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      TRY NS_P42_RPOW_TAC THEN
      REWRITE_TAC[GSYM ns_pv] THEN MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    EXISTS_TAC
     `((sqrt(&2 * ns_XX h z) *
        (ns_profSn h (U:real^2->real^1) (Pi:real^2->real^1) (ns_XX h z) (ns_eta h z) /
         ns_Lh h (ns_eta h z) + &2 * ns_pX U (ns_XX h z) (ns_eta h z) +
         &2 * ns_XX h z * ns_pX (partial_derivative 1 U) (ns_XX h z) (ns_eta h z)) -
        ns_profT0z h (Fp:real^2->real^1) U Pi (ns_XX h z) (ns_eta h z)) /
       (&2 * ns_XX h z)) *
      (sqrt(fstcart(z:real^(3,1)finite_sum)$1 pow 2 + fstcart z$2 pow 2) / ns_qq h z)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_P42_STRESS_Z THEN
      MAP_EVERY EXISTS_TAC [`Om1:real^2->bool`; `X1:real`] THEN
      ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_P42_ALG_Z THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN NS_P42_RPOW_TAC]]);;

(* ========================================================================= *)
(* Part 8: Proposition 4.2.  The radial averages are smooth on the open set *)
(* Om of the points w with (s w1, w2) IN V for all s in [0,1], which is   *)
(* closed under the                                                        *)
(* radial contractions and contains the strip (unit ns_param_avg,          *)
(* NS_AVG_SMOOTH, NS_AVG_ETA_SMOOTH); then NS_P42_MAIN applies.            *)
(* ========================================================================= *)

let NS_P42_SEG_DIST = prove
 (`!(a:real^2) (b:real^2) s.
     &0 <= s /\ s <= &1
     ==> dist(vector[s * a$1; a$2]:real^2, vector[s * b$1; b$2]:real^2) <= dist(a,b)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[dist; NORM_LE; DOT_2; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
  SUBGOAL_THEN `s * s <= &1` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `s * s <= s * &1 /\ s <= &1 ==> s * s <= &1`) THEN
    ASM_SIMP_TAC[REAL_LE_LMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (&1 - s * s) * (((a:real^2)$1 - (b:real^2)$1) * (a$1 - b$1))`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_SQUARE] THEN ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

let NS_P42_SEG_POINT = prove
 (`!(w:real^2) u. (&1 - u) % vector[&0; w$2] + u % w = vector[u * w$1; w$2]:real^2`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT; VECTOR_2] THEN
  REAL_ARITH_TAC);;

let NS_P42_SEG_OPEN = prove
 (`!V:real^2->bool.
     open V
     ==> open {w:real^2 | !s. &0 <= s /\ s <= &1 ==> vector[s * w$1; w$2] IN V}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[open_def; IN_ELIM_THM] THEN
  X_GEN_TAC `w0:real^2` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`segment[vector[&0; (w0:real^2)$2]:real^2, w0]`;
                 `(:real^2) DIFF V`] SEPARATE_COMPACT_CLOSED) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[COMPACT_SEGMENT; GSYM OPEN_CLOSED] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[EXTENSION; IN_INTER; IN_DIFF; IN_UNIV; NOT_IN_EMPTY; IN_SEGMENT] THEN
    X_GEN_TAC `x:real^2` THEN
    MATCH_MP_TAC(TAUT `(p ==> q) ==> ~(p /\ ~q)`) THEN
    DISCH_THEN(X_CHOOSE_THEN `u:real` STRIP_ASSUME_TAC) THEN
    ASM_REWRITE_TAC[NS_P42_SEG_POINT] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN X_GEN_TAC `s:real` THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`vector[s * (w0:real^2)$1; w0$2]:real^2`;
                                `vector[s * (w:real^2)$1; w$2]:real^2`]) THEN
  MATCH_MP_TAC(TAUT `a /\ ~c ==> (a ==> c) ==> F`) THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[IN_DIFF; IN_UNIV] THEN
    REWRITE_TAC[IN_SEGMENT] THEN EXISTS_TAC `s:real` THEN
    ASM_REWRITE_TAC[NS_P42_SEG_POINT];
    REWRITE_TAC[REAL_NOT_LE] THEN
    MP_TAC(ISPECL [`w0:real^2`; `w:real^2`; `s:real`] NS_P42_SEG_DIST) THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `dist(w:real^2,w0) < d` THEN REWRITE_TAC[DIST_SYM] THEN
    REAL_ARITH_TAC]);;

let NS_P42_SEG_PROPS = prove
 (`!X1 (V:real^2->bool).
     {w:real^2 | &0 <= w$1 /\ w$1 < X1 /\ abs(w$2) < &1} SUBSET V
     ==> {w:real^2 | !s. &0 <= s /\ s <= &1 ==> vector[s * w$1; w$2] IN V} SUBSET V /\
         {w:real^2 | &0 <= w$1 /\ w$1 < X1 /\ abs(w$2) < &1} SUBSET
         {w:real^2 | !s. &0 <= s /\ s <= &1 ==> vector[s * w$1; w$2] IN V} /\
         (!w s. w IN {w:real^2 | !s. &0 <= s /\ s <= &1 ==> vector[s * w$1; w$2] IN V} /\
                s IN real_interval[&0,&1]
                ==> vector[s * w$1; w$2]:real^2 IN
                    {w:real^2 | !s. &0 <= s /\ s <= &1 ==> vector[s * w$1; w$2] IN V})`,
  REPEAT GEN_TAC THEN REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_REAL_INTERVAL; VECTOR_2] THEN
  DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `w:real^2` THEN DISCH_THEN(MP_TAC o SPEC `&1`) THEN
    REWRITE_TAC[REAL_POS; REAL_LE_REFL; REAL_MUL_LID; GSYM VECTOR_EXPAND_2];
    X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN X_GEN_TAC `s:real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[VECTOR_2] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `(w:real^2)$1` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `s * x <= &1 * x ==> s * x <= x`) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`w:real^2`; `t:real`] THEN STRIP_TAC THEN
    X_GEN_TAC `s:real` THEN STRIP_TAC THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC(REAL_ARITH `s * t <= &1 * t /\ t <= &1 ==> s * t <= &1`) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]]]);;

let NS_PROP_4_2 = prove
 (`!h X1 V (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) (z:real^(3,1)finite_sum).
    &0 < h /\ h < &1 / &2 /\ open V /\
    {w:real^2 | &0 <= w$1 /\ w$1 < X1 /\ abs(w$2) < &1} SUBSET V /\
    smooth_map_on V Fp /\ smooth_map_on V U /\ smooth_map_on V Pi /\
    (!X eta. &0 <= X /\ X < X1 /\ abs eta < &1
             ==> &0 < ns_pv Fp X eta /\ ns_pX Pi X eta = ns_pv Fp X eta pow 2) /\
    drop(sndcart z) < &1 /\ &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2 /\
    ns_w_X h (ns_cyl_map z) < X1
    ==> let R0 = ns_residual (&1) (ns_lead_velocity h Fp U) (ns_lead_pressure h Pi) z +
                 partial_derivative 3 (partial_derivative 3 (ns_lead_velocity h Fp U)) z
        and r = sqrt(fstcart z$1 pow 2 + fstcart z$2 pow 2)
        and q = ns_qq h z
        and eta = ns_eta h z in
        (?dT. ((\s. ns_profT0th h Fp U (s pow 2 / (&2 * q)) eta) has_real_derivative dT) (atreal r) /\
              (--(fstcart z$2) * R0$1 + fstcart z$1 * R0$2) / r =
              --(q rpow (--(&1 + h)) * (dT + &2 / r * ns_profT0th h Fp U (r pow 2 / (&2 * q)) eta))) /\
        (?dT. ((\s. ns_profT0z h Fp U Pi (s pow 2 / (&2 * q)) eta) has_real_derivative dT) (atreal r) /\
              R0$3 =
              --(q rpow (--(&1 + h)) * (dT + &1 / r * ns_profT0z h Fp U Pi (r pow 2 / (&2 * q)) eta)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`X1:real`; `V:real^2->bool`] NS_P42_SEG_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `V:real^2->bool` NS_P42_SEG_OPEN) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_P42_MAIN THEN
  MAP_EVERY EXISTS_TAC
   [`X1:real`; `V:real^2->bool`;
    `{w:real^2 | !s. &0 <= s /\ s <= &1 ==> vector[s * w$1; w$2] IN (V:real^2->bool)}`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  FIRST [MATCH_MP_TAC NS_AVG_SMOOTH; MATCH_MP_TAC NS_AVG_ETA_SMOOTH] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
  EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[]);;

