(* ========================================================================= *)
(* Interface of the local construction: Theorem 3.1 of the paper (the local *)
(* field near the singular point, at viscosity one), stated in HOL.         *)
(*                                                                           *)
(* Notation (paper, Section 3.1): tau = 1 - t, h in (0, 1/100), and q is    *)
(* the concentration scale, for tau > 0 the unique positive root of         *)
(*   q - z^2 q^(2h) = tau;  X = r^2 / (2q),  r^2 = x1^2 + x2^2.              *)
(* The swirl part B e_theta of the velocity is represented directly by the  *)
(* azimuthal field Bth.                                                      *)
(* ========================================================================= *)

needs "src/ns_spacetime.ml";;

type_invention_error := true;;

let ns_q = new_definition
 `ns_q h z tau = @q. &0 < q /\ q - z pow 2 * q rpow (&2 * h) = tau`;;

let ns_qq = new_definition
 `ns_qq h (z:real^(3,1)finite_sum) = ns_q h (fstcart z$3) (&1 - drop(sndcart z))`;;

let ns_rr2 = new_definition
 `ns_rr2 (z:real^(3,1)finite_sum) = fstcart z$1 pow 2 + fstcart z$2 pow 2`;;

let ns_XX = new_definition
 `ns_XX h (z:real^(3,1)finite_sum) = ns_rr2 z / (&2 * ns_qq h z)`;;

let ns_local_domain = new_definition
 `ns_local_domain h qstar =
    {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ns_qq h z < qstar}`;;

let ns_curl = new_definition
 `ns_curl (a:real^(3,1)finite_sum->real^3) z =
    vector[partial_derivative 2 a z$3 - partial_derivative 3 a z$2;
           partial_derivative 3 a z$1 - partial_derivative 1 a z$3;
           partial_derivative 1 a z$2 - partial_derivative 2 a z$1]:real^3`;;

(* k e_theta at the point x, with e_theta = (-x2, x1, 0) / r. *)
let ns_swirl = new_definition
 `ns_swirl k (x:real^3) =
    (k / sqrt(x$1 pow 2 + x$2 pow 2)) % vector[--(x$2); x$1; &0]:real^3`;;

(* The heat exterior swirl K(r,tau) = r^(-1-2h) Hext(tau / r^2).             *)
let ns_heat_swirl = new_definition
 `ns_heat_swirl h (Hext:real->real) r tau =
    r rpow (--(&1 + &2 * h)) * Hext(tau / r pow 2)`;;

(* Theorem 3.1 of the paper.  The function Hext is given with its successive *)
(* one-sided derivatives Hd n on [0,oo), each bounded there.                 *)
let NS_THEOREM_3_1_STATEMENT = new_definition
 `NS_THEOREM_3_1_STATEMENT <=>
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

(* What the local construction is used for: blowup candidates at every     *)
(* positive viscosity (Theorem 1.1 without its energy bound).               *)
let NS_CANDIDATE_EXISTENCE_STATEMENT = new_definition
 `NS_CANDIDATE_EXISTENCE_STATEMENT <=>
  !nu. &0 < nu
       ==> ?(u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1)
            (f:real^(3,1)finite_sum->real^3) (K:real^3->bool).
             ns_blowup_candidate nu u p f K`;;

