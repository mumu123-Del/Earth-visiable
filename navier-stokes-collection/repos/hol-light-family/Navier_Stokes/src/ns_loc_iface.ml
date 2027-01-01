(* ========================================================================= *)
(* Objects of the localization (paper, Section 10.1-10.2): the Theorem 3.1  *)
(* data as a predicate, the cutoff parameters and cutoff, and the localized *)
(* velocity, pressure and force.  Their properties are proved in            *)
(* ns_localize.ml (Prop 10.1) and ns_force_limits.ml (Lemma 10.2).          *)
(* ========================================================================= *)

needs "src/ns_local_iface.ml";;
needs "src/ns_cutoff.ml";;

type_invention_error := true;;

let ns_local_field = new_definition
 `ns_local_field h qstar Xa Xext Xin e0 (Hd:num->real->real)
                 (A:real^(3,1)finite_sum->real^3) (Bth:real^(3,1)finite_sum->real^3)
                 (p:real^(3,1)finite_sum->real^1) <=>
    &0 < h /\ h < &1 / &100 /\ &0 < qstar /\
    &0 < Xin /\ Xin < Xa /\ Xa < Xext /\ &0 < e0 /\
    smooth_map_on (ns_local_domain h qstar) A /\
    smooth_map_on (ns_local_domain h qstar) Bth /\
    smooth_map_on (ns_local_domain h qstar) p /\
    (!z. z IN ns_local_domain h qstar
         ==> Bth z$3 = &0 /\
             fstcart z$1 * Bth z$1 + fstcart z$2 * Bth z$2 = &0 /\
             ns_div Bth z = &0) /\
    (!K0 c c' l.
       compact K0 /\ &0 < c /\ c <= c' /\ c' < qstar /\ ALL (\i. 1 <= i /\ i <= 4) l
       ==> ?M. !z. z IN ns_local_domain h qstar /\ fstcart z IN K0 /\
                   c <= ns_qq h z /\ ns_qq h z <= c'
                   ==> norm(iterated_partial l A z) <= M /\
                       norm(iterated_partial l Bth z) <= M /\
                       norm(iterated_partial l p z) <= M) /\
    (!l N X1.
       ALL (\i. 1 <= i /\ i <= 4) l
       ==> ?C q1. &0 < q1 /\
                  !z. z IN ns_local_domain h qstar /\ ns_XX h z <= X1 /\ ns_qq h z <= q1
                      ==> norm(iterated_partial l
                                 (\z. ns_residual (&1) (\z. ns_curl A z + Bth z) p z) z)
                          <= C * ns_qq h z pow N) /\
    (!n x. &0 <= x
           ==> (Hd n has_real_derivative Hd (SUC n) x) (atreal x within {s | &0 <= s})) /\
    (!n. ?M. !x. &0 <= x ==> abs(Hd n x) <= M) /\
    (!z. z IN ns_local_domain h qstar /\ Xext <= ns_XX h z
         ==> ns_residual (&1) (\z. ns_curl A z + Bth z) p z = vec 0 /\
             A z = vec 0 /\
             Bth z = ns_swirl (ns_heat_swirl h (Hd 0) (sqrt(ns_rr2 z)) (&1 - drop(sndcart z)))
                              (fstcart z) /\
             (\rho. ns_heat_swirl h (Hd 0) rho (&1 - drop(sndcart z)) pow 2 / rho)
               real_integrable_on {rho | sqrt(ns_rr2 z) <= rho} /\
             p z = lift(--(real_integral {rho | sqrt(ns_rr2 z) <= rho}
                             (\rho. ns_heat_swirl h (Hd 0) rho (&1 - drop(sndcart z)) pow 2 / rho)))) /\
    (?C tau1.
       &0 < tau1 /\
       !tau. &0 < tau /\ tau < tau1
             ==> abs(tau rpow (&1 / &2 + h) *
                     (ns_curl A (pastecart (vector[sqrt(&2 * Xin * tau); &0; &0]) (lift(&1 - tau))) +
                      Bth (pastecart (vector[sqrt(&2 * Xin * tau); &0; &0]) (lift(&1 - tau))))$2 -
                     e0)
                 <= C * tau rpow (&2 * h))`;;

let NS_THEOREM_3_1_LOCAL_FIELD = prove
 (`NS_THEOREM_3_1_STATEMENT <=>
   ?h qstar Xa Xext Xin e0 Hd A Bth p. ns_local_field h qstar Xa Xext Xin e0 Hd A Bth p`,
  REWRITE_TAC[NS_THEOREM_3_1_STATEMENT; ns_local_field]);;

(* A smooth down-step: 1 for s <= a, 0 for s >= b (a < b).                  *)
let ns_down_step = new_definition
 `ns_down_step a b s = smooth_step((b - s) / (b - a))`;;

let NS_DOWN_STEP_1 = prove
 (`!a b s. a < b /\ s <= a ==> ns_down_step a b s = &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_down_step] THEN
  MATCH_MP_TAC SMOOTH_STEP_1 THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_SUB_LT] THEN ASM_REAL_ARITH_TAC);;

let NS_DOWN_STEP_0 = prove
 (`!a b s. a < b /\ b <= s ==> ns_down_step a b s = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_down_step] THEN
  MATCH_MP_TAC SMOOTH_STEP_0 THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_SUB_LT] THEN ASM_REAL_ARITH_TAC);;

let NS_DOWN_STEP_BOUNDS = prove
 (`!a b s. &0 <= ns_down_step a b s /\ ns_down_step a b s <= &1`,
  REWRITE_TAC[ns_down_step; SMOOTH_STEP_BOUNDS]);;

let NS_DOWN_STEP_SMOOTH = prove
 (`!a b. a < b ==> smooth_map_on (:real^1) (lift o ns_down_step a b o drop)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `lift o ns_down_step a b o drop =
                (\x:real^1. lift(smooth_step(drop(lift((b - drop x) / (b - a))))))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_down_step; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SMOOTH_STEP_COMPOSE THEN REWRITE_TAC[OPEN_UNIV] THEN
  SUBGOAL_THEN `(\x:real^1. lift((b - drop x) / (b - a))) =
                (\x. lift(inv(b - a) * b) - inv(b - a) % x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; GSYM DROP_EQ; DROP_SUB; DROP_CMUL; LIFT_DROP] THEN
    GEN_TAC THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN
  REWRITE_TAC[OPEN_UNIV; SMOOTH_MAP_ON_CONST] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN REWRITE_TAC[OPEN_UNIV; SMOOTH_MAP_ON_ID]);;

(* Cutoff parameters (paper, proof of Proposition 10.1): with these, q is   *)
(* below qstar / 2 wherever the cutoff is nonzero before time one.          *)
let ns_loc_tau0 = new_definition
 `ns_loc_tau0 (qstar:real) = min (&1 / &4) (qstar / &8)`;;

let ns_loc_z0 = new_definition
 `ns_loc_z0 h qstar = (qstar / &8) rpow (&1 / &2 - h) / sqrt(&2)`;;

(* The cutoff c = chi_x(x) chi_t(t), with chi_x = 1 for r <= 1/2, |z| <= z0/2 *)
(* and chi_x = 0 for r^2 >= 1/2 or z^2 >= z0^2/2; chi_t = 0 for t <= 1 - tau0 *)
(* and chi_t = 1 for t >= 1 - tau0/2.                                        *)
let ns_loc_cutoff = new_definition
 `ns_loc_cutoff h qstar (z:real^(3,1)finite_sum) =
    ns_down_step (&1 / &4) (&1 / &2) (fstcart z$1 pow 2 + fstcart z$2 pow 2) *
    ns_down_step (ns_loc_z0 h qstar pow 2 / &4) (ns_loc_z0 h qstar pow 2 / &2)
                 (fstcart z$3 pow 2) *
    smooth_step((drop(sndcart z) - (&1 - ns_loc_tau0 qstar)) / (ns_loc_tau0 qstar / &2))`;;

(* The fixed compact set K of Theorem 1.1.                                   *)
let ns_loc_support = new_definition
 `ns_loc_support h qstar =
    {x:real^3 | x$1 pow 2 + x$2 pow 2 <= &1 / &2 /\
                x$3 pow 2 <= ns_loc_z0 h qstar pow 2 / &2}`;;

(* The localized fields u = curl(cA) + c Bth and p = c p_loc on the local   *)
(* domain, extended by zero (paper, (10.4)), and their residual f (10.5).   *)
let ns_loc_velocity = new_definition
 `ns_loc_velocity h qstar (A:real^(3,1)finite_sum->real^3) (Bth:real^(3,1)finite_sum->real^3) z =
    if z IN ns_local_domain h qstar
    then ns_curl (\y. ns_loc_cutoff h qstar y % A y) z + ns_loc_cutoff h qstar z % Bth z
    else vec 0`;;

let ns_loc_pressure = new_definition
 `ns_loc_pressure h qstar (p:real^(3,1)finite_sum->real^1) z =
    if z IN ns_local_domain h qstar then ns_loc_cutoff h qstar z % p z else vec 0`;;

let ns_loc_force = new_definition
 `ns_loc_force h qstar A Bth p (z:real^(3,1)finite_sum) =
    ns_residual (&1) (ns_loc_velocity h qstar A Bth) (ns_loc_pressure h qstar p) z`;;

