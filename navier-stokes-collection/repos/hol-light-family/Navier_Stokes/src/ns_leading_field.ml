(* ========================================================================= *)
(* The physical leading field (4.3) of a profile triple (F, U, Pi), in the  *)
(* Cartesian axisymmetric form of ns_axisym: u = (x1 al - x2 be,             *)
(* x2 al + x1 be, ga), u_r = r al, u_theta = r be, u_z = ga, p = pr, with    *)
(* al = v0 / (2q), be = q^(-A-1/2) F, ga = q^(-A) U, pr = q^(-2A) Pi, all   *)
(* profiles at (X, eta) and v0 = V0 / X.  Coordinates w = (rho, z, t),       *)
(* rho = r^2, tau = 1 - t; A = 1/2 + h.                                      *)
(* ========================================================================= *)

needs "src/ns_profiles.ml";;
needs "src/ns_axisym.ml";;
needs "src/ns_similarity.ml";;

prioritize_real();;

type_invention_error := true;;

let ns_w_q = new_definition
 `ns_w_q h (w:real^3) = ns_q h (w$2) (&1 - w$3)`;;

let ns_w_X = new_definition
 `ns_w_X h (w:real^3) = w$1 / (&2 * ns_w_q h w)`;;

let ns_w_eta = new_definition
 `ns_w_eta h (w:real^3) = w$2 * ns_w_q h w rpow (--(&1 / &2 - h))`;;

let ns_w_prof = new_definition
 `ns_w_prof h (f:real^2->real^1) (w:real^3) = f(vector[ns_w_X h w; ns_w_eta h w])`;;

let ns_lead_al = new_definition
 `ns_lead_al h (U:real^2->real^1) (w:real^3) =
    lift(ns_profV0X h U (ns_w_X h w) (ns_w_eta h w) / (&2 * ns_w_q h w))`;;

let ns_lead_be = new_definition
 `ns_lead_be h (Fp:real^2->real^1) (w:real^3) =
    lift(ns_w_q h w rpow (--(&1 + h)) * drop(ns_w_prof h Fp w))`;;

let ns_lead_ga = new_definition
 `ns_lead_ga h (U:real^2->real^1) (w:real^3) =
    lift(ns_w_q h w rpow (--(&1 / &2 + h)) * drop(ns_w_prof h U w))`;;

let ns_lead_pr = new_definition
 `ns_lead_pr h (Pi:real^2->real^1) (w:real^3) =
    lift(ns_w_q h w rpow (--(&1 + &2 * h)) * drop(ns_w_prof h Pi w))`;;

let ns_lead_velocity = new_definition
 `ns_lead_velocity h (Fp:real^2->real^1) (U:real^2->real^1) =
    ns_axisym_field (ns_lead_al h U) (ns_lead_be h Fp) (ns_lead_ga h U)`;;

let ns_lead_pressure = new_definition
 `ns_lead_pressure h (Pi:real^2->real^1) (z:real^(3,1)finite_sum) =
    ns_lead_pr h Pi (ns_cyl_map z)`;;

