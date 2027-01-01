(* ========================================================================= *)
(* The statement of the paper's Theorem 3.1 including the radial heat        *)
(* equation for the exterior profile: the body of NS_THEOREM_3_1_STATEMENT   *)
(* (ns_local_iface.ml) plus the similarity ODE of the profile.  Proved as    *)
(* NS_THEOREM_3_1_HEAT in ns_thm31_heat.ml.                                  *)
(* ========================================================================= *)

needs "src/ns_local_iface.ml";;

prioritize_real();;

type_invention_error := true;;

(* Theorem 3.1 with the heat equation of the exterior profile: the body of   *)
(* NS_THEOREM_3_1_STATEMENT (ns_local_iface.ml) with one extra conjunct,     *)
(* the ODE, right after the bound on the Hd n.                               *)
let NS_THEOREM_3_1_HEAT_STATEMENT = new_definition
 `NS_THEOREM_3_1_HEAT_STATEMENT <=>
  ?h qstar Xa Xext Xin e0 (Hd:num->real->real)
   (A:real^(3,1)finite_sum->real^3) (Bth:real^(3,1)finite_sum->real^3)
   (p:real^(3,1)finite_sum->real^1).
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
    (!x. &0 <= x ==> x pow 2 * Hd 2 x + (&1 / &4 + &2 * (&1 + h) * x) * Hd 1 x + h * (&1 + h) * Hd 0 x = &0) /\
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

(* The statement with the heat equation implies NS_THEOREM_3_1_STATEMENT:    *)
(* drop the extra conjunct.                                                  *)
let NS_THEOREM_3_1_HEAT_IMP = prove
 (`NS_THEOREM_3_1_HEAT_STATEMENT ==> NS_THEOREM_3_1_STATEMENT`,
  REWRITE_TAC[NS_THEOREM_3_1_HEAT_STATEMENT; NS_THEOREM_3_1_STATEMENT] THEN
  REPEAT(MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]));;
