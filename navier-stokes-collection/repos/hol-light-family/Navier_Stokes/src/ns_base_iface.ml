(* ========================================================================= *)
(* Interface of Proposition 5.5 (the realized base field), relative to a     *)
(* leading profile triple satisfying Theorem 4.6.  Additions to the printed *)
(* statement, used downstream: E_B = 0 for X >= Xb; the vector               *)
(* potential representation u_B = curl A_B + Bth_B; the axis velocity       *)
(* (1-t)^(-A) j0 e_z.                                                        *)
(*                                                                           *)
(* Chart: for t < 1, (r, z, t) <-> (q, X, eta) with tau = q (1 - eta^2),     *)
(* z = q^D eta, r = sqrt(2 q X); ns_sim_point h w is the space-time point at *)
(* angle 0 (x2 = 0, so e_theta = (0,1,0) and e_r = (1,0,0)) with chart       *)
(* coordinates w = (q, X, eta).  The normalized estimates (5.42)-(5.43),     *)
(* stated in the paper for compositions of q d_q, d_X, d_eta, are stated     *)
(* here equivalently for plain partials: |d_q^a d_X^b d_eta^c f| <= C q^(g-a).*)
(* ========================================================================= *)

needs "src/ns_leading_field.ml";;

prioritize_real();;

type_invention_error := true;;

let ns_sim_point = new_definition
 `ns_sim_point h (w:real^3) =
    pastecart (vector[sqrt(&2 * w$1 * w$2); &0; w$1 rpow (&1 / &2 - h) * w$3]:real^3)
              (lift(&1 - w$1 * (&1 - w$3 pow 2)))`;;

(* The number of q-derivatives in an index list (index 1 = q in the chart). *)
let ns_qcount = new_definition
 `ns_qcount (l:num list) = LENGTH (FILTER (\i. i = 1) l)`;;

(* -(d_r + 2/r) T_theta e_theta - (d_r + 1/r) T_z e_z for axisymmetric scalar *)
(* stresses, with d_r T = (x1 d_1 T + x2 d_2 T) / r (used where r > 0).     *)
let ns_radial_d = new_definition
 `ns_radial_d (sc:real^(3,1)finite_sum->real^1) z =
    (fstcart z$1 * drop(partial_derivative 1 sc z) + fstcart z$2 * drop(partial_derivative 2 sc z)) /
    sqrt(fstcart z$1 pow 2 + fstcart z$2 pow 2)`;;

let ns_stress_div = new_definition
 `ns_stress_div (Tth:real^(3,1)finite_sum->real^1) (Tz:real^(3,1)finite_sum->real^1) z =
    --((ns_radial_d Tth z + &2 / sqrt(fstcart z$1 pow 2 + fstcart z$2 pow 2) * drop(Tth z)) /
       sqrt(fstcart z$1 pow 2 + fstcart z$2 pow 2)) % vector[--(fstcart z$2); fstcart z$1; &0] -
    (ns_radial_d Tz z + &1 / sqrt(fstcart z$1 pow 2 + fstcart z$2 pow 2) * drop(Tz z)) %
    vector[&0; &0; &1]:real^3`;;

(* Rotations about the z-axis (c^2 + s^2 = 1) on points and on vectors.     *)
let ns_rot = new_definition
 `ns_rot c s (z:real^(3,1)finite_sum) =
    pastecart (vector[c * fstcart z$1 - s * fstcart z$2; s * fstcart z$1 + c * fstcart z$2;
                      fstcart z$3]:real^3) (sndcart z)`;;

let ns_rot3 = new_definition
 `ns_rot3 c s (v:real^3) = vector[c * v$1 - s * v$2; s * v$1 + c * v$2; v$3]:real^3`;;

let ns_base_field = new_definition
 `ns_base_field (h:real) (lam:real) (Xa:real) (Xb:real) (Xan:real) (Xv:real) (cinf:real)
                (cpatch:real) (p1:real) (p2:real) (m1:real) (m2:real)
                (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1)
                Xplus j0
                (AB:real^(3,1)finite_sum->real^3) (BB:real^(3,1)finite_sum->real^3)
                (pB:real^(3,1)finite_sum->real^1)
                (Tth:real^(3,1)finite_sum->real^1) (Tz:real^(3,1)finite_sum->real^1)
                (EB:real^(3,1)finite_sum->real^3) <=>
   let T1 = {z:real^(3,1)finite_sum | drop(sndcart z) < &1} in
   let uB = \z. ns_curl AB z + BB z in
   Xv <= Xplus /\ Xplus < Xb /\ ~(j0 = &0) /\
   smooth_map_on T1 AB /\ smooth_map_on T1 BB /\ smooth_map_on T1 pB /\
   smooth_map_on T1 Tth /\ smooth_map_on T1 Tz /\ smooth_map_on T1 EB /\
   (!z. z IN T1 ==> BB z$3 = &0 /\ fstcart z$1 * BB z$1 + fstcart z$2 * BB z$2 = &0 /\
                    ns_div BB z = &0) /\
   (!c s z. c pow 2 + s pow 2 = &1 /\ z IN T1
            ==> AB(ns_rot c s z) = ns_rot3 c s (AB z) /\ BB(ns_rot c s z) = ns_rot3 c s (BB z) /\
                EB(ns_rot c s z) = ns_rot3 c s (EB z) /\ pB(ns_rot c s z) = pB z /\
                Tth(ns_rot c s z) = Tth z /\ Tz(ns_rot c s z) = Tz z) /\
   (!z. z IN T1 /\ (ns_XX h z < Xa \/ Xb < ns_XX h z) ==> Tth z = vec 0 /\ Tz z = vec 0) /\
   (!z. z IN T1 /\ &0 < fstcart z$1 pow 2 + fstcart z$2 pow 2
        ==> ns_residual (&1) uB pB z = ns_stress_div Tth Tz z + EB z) /\
   (!z. z IN T1 /\ fstcart z$1 pow 2 + fstcart z$2 pow 2 = &0
        ==> ns_residual (&1) uB pB z = EB z) /\
   (!l Xmax M. ALL (\i. 1 <= i /\ i <= 4) l
        ==> ?C q1. &0 < q1 /\
                   !z. z IN T1 /\ ns_XX h z <= Xmax /\ ns_qq h z <= q1
                       ==> norm(iterated_partial l EB z) <= C * ns_qq h z pow M) /\
   (!z. z IN T1 /\ Xb <= ns_XX h z ==> EB z = vec 0) /\
   (!t. t < &1 ==> uB(pastecart (vec 0) (lift t)) = ((&1 - t) rpow (--(&1 / &2 + h)) * j0) % basis 3) /\
   (!K0 c c' l. compact K0 /\ &0 < c /\ c <= c' /\ ALL (\i. 1 <= i /\ i <= 4) l
        ==> ?M. !z. z IN T1 /\ fstcart z IN K0 /\ c <= ns_qq h z /\ ns_qq h z <= c'
                    ==> norm(iterated_partial l AB z) <= M /\ norm(iterated_partial l BB z) <= M /\
                        norm(iterated_partial l pB z) <= M /\ norm(iterated_partial l Tth z) <= M /\
                        norm(iterated_partial l Tz z) <= M /\ norm(iterated_partial l EB z) <= M) /\
   (!z. z IN T1 /\ Xplus <= ns_XX h z
        ==> uB z = ns_lead_velocity h Fp U z /\ pB z = ns_lead_pressure h Pi z) /\
   (!z. z IN T1 /\ m1 <= ns_XX h z /\ ns_XX h z <= m2
        ==> uB z = ns_lead_velocity h Fp U z) /\
   (!Xlo Xhi l. &0 < Xlo /\ Xlo < Xa /\ Xb < Xhi /\ ALL (\i. 1 <= i /\ i <= 3) l
        ==> ?C q1. &0 < q1 /\
              !w. &0 < w$1 /\ w$1 <= q1 /\ Xlo <= w$2 /\ w$2 <= Xhi /\ abs(w$3) < &1
                  ==> abs(drop(iterated_partial l
                         (\w. lift(w$1 rpow (&1 / &2 + h) * (uB(ns_sim_point h w))$2 -
                                   ns_profE Fp (w$2) (w$3))) w))
                      <= C * w$1 rpow (&2 * h - &(ns_qcount l)) /\
                      abs(drop(iterated_partial l
                         (\w. lift(w$1 rpow (&1 / &2 + h) * (uB(ns_sim_point h w))$3 -
                                   ns_pv U (w$2) (w$3))) w))
                      <= C * w$1 rpow (&2 * h - &(ns_qcount l)) /\
                      abs(drop(iterated_partial l
                         (\w. lift(w$1 rpow (&1 / &2) * (uB(ns_sim_point h w))$1 -
                                   ns_profV0X h U (w$2) (w$3) * w$2 / sqrt(&2 * w$2))) w))
                      <= C * w$1 rpow (&2 * h - &(ns_qcount l)) /\
                      abs(drop(iterated_partial l
                         (\w. lift(w$1 rpow (&1 / &2 + h) * (uB(ns_sim_point h w))$1)) w))
                      <= C * w$1 rpow (h - &(ns_qcount l))) /\
   (!l. ALL (\i. 1 <= i /\ i <= 3) l
        ==> ?C m. !w. &0 < w$1 /\ w$1 <= &1 /\ Xa < w$2 /\ w$2 < Xb /\ abs(w$3) < &1
                  ==> abs(drop(iterated_partial l
                         (\w. lift(w$1 rpow (&1 + h) * drop(Tth(ns_sim_point h w)) -
                                   ns_profT0th h Fp U (w$2) (w$3))) w)) +
                      abs(drop(iterated_partial l
                         (\w. lift(w$1 rpow (&1 + h) * drop(Tz(ns_sim_point h w)) -
                                   ns_profT0z h Fp U Pi (w$2) (w$3))) w))
                      <= C * w$1 rpow (&2 * h - &(ns_qcount l)) *
                         sqrt(ns_profT0th h Fp U (w$2) (w$3) pow 2 +
                              ns_profT0z h Fp U Pi (w$2) (w$3) pow 2) *
                         min (&1) (min (log(w$2 / Xa)) (log(Xb / w$2))) rpow (--(&m)))`;;

let NS_PROPOSITION_5_5_STATEMENT = new_definition
 `NS_PROPOSITION_5_5_STATEMENT <=>
  !h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
   (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
    ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
    ==> ?Xplus j0 AB BB pB Tth Tz EB.
          ns_base_field h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
                        Xplus j0 AB BB pB Tth Tz EB`;;

