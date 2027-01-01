(* ========================================================================= *)
(* Leading-order profiles and their derived quantities (paper (4.6)-(4.11), *)
(* (4.15), (4.20)): definitions only.                                       *)
(*                                                                           *)
(* Profiles are maps real^2 -> real^1 of w = (X, eta); the primary ones are *)
(* Fp (= phi / C), U and Pi, smooth at the axis; E = sqrt(2X) Fp.  Exponents: *)
(* D = 1/2 - h, A = 1/2 + h, L = 1 - 2 h eta^2, d = 1 - eta^2.               *)
(* ========================================================================= *)

needs "src/ns_smooth_elem.ml";;

prioritize_real();;

type_invention_error := true;;

let ns_pv = new_definition
 `ns_pv (f:real^2->real^1) X eta = drop(f(vector[X; eta]))`;;

let ns_pX = new_definition
 `ns_pX (f:real^2->real^1) X eta = drop(partial_derivative 1 f (vector[X; eta]))`;;

let ns_peta = new_definition
 `ns_peta (f:real^2->real^1) X eta = drop(partial_derivative 2 f (vector[X; eta]))`;;

let ns_Lh = new_definition
 `ns_Lh h eta = &1 - &2 * h * eta pow 2`;;

let ns_dd = new_definition
 `ns_dd eta = &1 - eta pow 2`;;

(* E = sqrt(2X) Fp and the angular momentum profile H = sqrt(2X) E = 2 X Fp.  *)
let ns_profE = new_definition
 `ns_profE (Fp:real^2->real^1) X eta = sqrt(&2 * X) * ns_pv Fp X eta`;;

let ns_profH = new_definition
 `ns_profH (Fp:real^2->real^1) X eta = &2 * X * ns_pv Fp X eta`;;

(* The radial average A_X(U) = int_0^1 U(sX, eta) ds and its eta-derivative. *)
let ns_avg = new_definition
 `ns_avg (U:real^2->real^1) X eta =
    real_integral (real_interval[&0,&1]) (\s. ns_pv U (s * X) eta)`;;

let ns_avg_eta = new_definition
 `ns_avg_eta (U:real^2->real^1) X eta =
    real_integral (real_interval[&0,&1]) (\s. ns_peta U (s * X) eta)`;;

(* (4.7): V0 = (X/L)(2 eta U - 2 D eta A_X(U) - d d_eta A_X(U)).           *)
let ns_profV0 = new_definition
 `ns_profV0 h (U:real^2->real^1) X eta =
    X / ns_Lh h eta *
    (&2 * eta * ns_pv U X eta - &2 * (&1 / &2 - h) * eta * ns_avg U X eta -
     ns_dd eta * ns_avg_eta U X eta)`;;

(* (4.8): W, Hc and l = 1 + X F_X / Fp.                                        *)
let ns_profW = new_definition
 `ns_profW h (U:real^2->real^1) X eta =
    &1 - &2 * (&1 / &2 - h) * eta * ns_avg U X eta - ns_dd eta * ns_avg_eta U X eta`;;

let ns_profHc = new_definition
 `ns_profHc h (U:real^2->real^1) X eta = (&1 / &2 - h) * eta + ns_dd eta * ns_pv U X eta`;;

let ns_profl = new_definition
 `ns_profl (Fp:real^2->real^1) X eta = &1 + X * ns_pX Fp X eta / ns_pv Fp X eta`;;

(* (4.9): the sources Sq, Sn; (log E)_eta = F_eta / Fp, D_X = X d_X.          *)
let ns_profSq = new_definition
 `ns_profSq h (Fp:real^2->real^1) (U:real^2->real^1) X eta =
    --(ns_profW h U X eta * ns_profl Fp X eta) - h * (&1 - &2 * eta * ns_pv U X eta) -
    ns_profHc h U X eta * ns_peta Fp X eta / ns_pv Fp X eta`;;

let ns_profSn = new_definition
 `ns_profSn h (U:real^2->real^1) (Pi:real^2->real^1) X eta =
    --(ns_profW h U X eta * X * ns_pX U X eta) -
    (&1 / &2 + h) * (&1 - &2 * eta * ns_pv U X eta) * ns_pv U X eta -
    ns_profHc h U X eta * ns_peta U X eta - ns_dd eta * ns_peta Pi X eta +
    &4 * (&1 / &2 + h) * eta * ns_pv Pi X eta + &2 * eta * X * ns_pX Pi X eta`;;

(* (4.10) with C_Q = C_N = 0, in the rescaled form valid at X = 0.          *)
let ns_profQs = new_definition
 `ns_profQs h (Fp:real^2->real^1) (U:real^2->real^1) X eta =
    real_integral (real_interval[&0,&1])
      (\s. s * ns_pv Fp (s * X) eta * ns_profSq h Fp U (s * X) eta) / ns_pv Fp X eta`;;

let ns_profNs = new_definition
 `ns_profNs h (U:real^2->real^1) (Pi:real^2->real^1) X eta =
    real_integral (real_interval[&0,&1]) (\s. ns_profSn h U Pi (s * X) eta)`;;

(* (4.11): ps = (X Qs / L, X Ns / (L E)), a = -2 X F_X / Fp, bs = 2 X U_X / E, *)
(* T0 = Fp (ps - s) with s = (a, -bs): components (r theta, r z).             *)
let ns_profps1 = new_definition
 `ns_profps1 h (Fp:real^2->real^1) (U:real^2->real^1) X eta =
    X * ns_profQs h Fp U X eta / ns_Lh h eta`;;

let ns_profps2 = new_definition
 `ns_profps2 h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) X eta =
    X * ns_profNs h U Pi X eta / (ns_Lh h eta * ns_profE Fp X eta)`;;

let ns_profa = new_definition
 `ns_profa (Fp:real^2->real^1) X eta = --(&2 * X * ns_pX Fp X eta / ns_pv Fp X eta)`;;

let ns_profbs = new_definition
 `ns_profbs (Fp:real^2->real^1) (U:real^2->real^1) X eta =
    &2 * X * ns_pX U X eta / ns_profE Fp X eta`;;

let ns_profT0th = new_definition
 `ns_profT0th h (Fp:real^2->real^1) (U:real^2->real^1) X eta =
    ns_pv Fp X eta * (ns_profps1 h Fp U X eta - ns_profa Fp X eta)`;;

let ns_profT0z = new_definition
 `ns_profT0z h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) X eta =
    ns_pv Fp X eta * (ns_profps2 h Fp U Pi X eta + ns_profbs Fp U X eta)`;;

(* (4.15): the five cumulative integrals M, I, J, S, Cp (E^2 / (2x) = Fp^2). *)
let ns_momM = new_definition
 `ns_momM (U:real^2->real^1) X eta =
    real_integral (real_interval[&0,X]) (\x. ns_pv U x eta)`;;

let ns_momI = new_definition
 `ns_momI (Fp:real^2->real^1) X eta =
    real_integral (real_interval[&0,X]) (\x. ns_profH Fp x eta)`;;

let ns_momJ = new_definition
 `ns_momJ (Fp:real^2->real^1) (U:real^2->real^1) X eta =
    real_integral (real_interval[&0,X]) (\x. ns_pv U x eta * ns_profH Fp x eta)`;;

let ns_momS = new_definition
 `ns_momS (Fp:real^2->real^1) (U:real^2->real^1) X eta =
    real_integral (real_interval[&0,X])
      (\x. ns_pv U x eta pow 2 - ns_profE Fp x eta pow 2 / &2)`;;

let ns_momCp = new_definition
 `ns_momCp (Fp:real^2->real^1) X eta =
    real_integral (real_interval[&0,X]) (\x. ns_pv Fp x eta pow 2)`;;

(* ========================================================================= *)
(* The interface of Theorem 4.6 (leading profile theorem), stated on the    *)
(* open eta-range |eta| < 1 (one-sided regularity at eta = +-1 becomes      *)
(* uniform bounds) and with profiles smooth across the axis X = 0.          *)
(* Additions to the printed statement, used downstream:                     *)
(* M = J = 0 on [Xv, oo); the cone margin on the closed annulus.            *)
(* ========================================================================= *)

needs "src/ns_heat_factor.ml";;


prioritize_real();;

type_invention_error := true;;

(* V0 / X, smooth at the axis.                                                *)
let ns_profV0X = new_definition
 `ns_profV0X h (U:real^2->real^1) X eta =
    (&2 * eta * ns_pv U X eta - &2 * (&1 / &2 - h) * eta * ns_avg U X eta -
     ns_dd eta * ns_avg_eta U X eta) / ns_Lh h eta`;;

(* The strip of profile coordinates and its closed-in-X parts.               *)
let ns_strip = new_definition
 `ns_strip a b = {w:real^2 | a <= w$1 /\ w$1 <= b /\ abs(w$2) < &1}`;;

(* Clauses, in order: (i) smoothness across the axis, bounded derivatives on  *)
(* bounded X-ranges, positivity of F, the analytic collar, the pressure     *)
(* normalized at radial infinity (4.25); (ii) radial balance and stress     *)
(* support; (iii) positivity of F, a, vs - 2 and the admissible cone with a *)
(* margin kappa on the closed annulus; (iv) weighted stress bounds with a   *)
(* flat edge weight zeta (4.27); (v) vanishing moments, the angular         *)
(* momentum budget (4.28), the heat exterior (4.29), and U = V0 = M = J = 0 *)
(* beyond Xv; (vi) the reserved power-law patches Ipos = [p1,p2],           *)
(* Imean = [m1,m2] (4.30).                                                   *)
let ns_leading_profiles = new_definition
 `ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
                      (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) <=>
   &0 < h /\ h < &1 / &100 /\ &0 < lam /\ &0 < cinf /\ &0 < cpatch /\
   &0 < Xa /\ Xa < Xan /\ Xan < Xb /\ Xa < Xv /\ Xv < Xb /\
   Xa < p1 /\ p1 < p2 /\ p2 < m1 /\ m1 < m2 /\ m2 < Xv /\
   (?d0 V. &0 < d0 /\ open V /\ {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1} SUBSET V /\
           smooth_map_on V Fp /\ smooth_map_on V U /\ smooth_map_on V Pi /\
           smooth_map_on V (\w. lift(ns_profV0X h U (w$1) (w$2)))) /\
   (!R l. ALL (\i. 1 <= i /\ i <= 2) l
          ==> ?M. !w. w IN ns_strip (&0) R
                      ==> norm(iterated_partial l Fp w) <= M /\
                          norm(iterated_partial l U w) <= M /\
                          norm(iterated_partial l Pi w) <= M /\
                          norm(iterated_partial l (\w. lift(ns_profV0X h U (w$1) (w$2))) w) <= M) /\
   (!X eta. &0 <= X /\ abs eta < &1 ==> &0 < ns_pv Fp X eta) /\
   (?Om. open Om /\ (!eta. abs eta <= &1 ==> Cx eta IN Om) /\
         !X j g. &0 <= X /\ X <= Xan /\
                 (g = Fp \/ g = U \/ g = Pi \/ g = (\w. lift(ns_profV0X h U (w$1) (w$2))))
                 ==> ?G. G holomorphic_on Om /\
                         !eta. abs eta < &1
                               ==> G(Cx eta) =
                                   Cx(drop(iterated_partial (REPLICATE j 1) g (vector[X; eta])))) /\
   (!X eta. &0 <= X /\ abs eta < &1
            ==> (\x. ns_pv Fp x eta pow 2) real_integrable_on {x | X <= x} /\
                ns_pv Pi X eta = --(real_integral {x | X <= x} (\x. ns_pv Fp x eta pow 2))) /\
   (!X eta. &0 <= X /\ abs eta < &1 ==> ns_pX Pi X eta = ns_pv Fp X eta pow 2) /\
   (!X eta. &0 < X /\ abs eta < &1 /\ (X <= Xa \/ Xb <= X)
            ==> ns_profT0th h Fp U X eta = &0 /\ ns_profT0z h Fp U Pi X eta = &0) /\
   (!X eta. Xa < X /\ X < Xb /\ abs eta < &1
            ==> ~(ns_profT0th h Fp U X eta = &0 /\ ns_profT0z h Fp U Pi X eta = &0)) /\
   (?c. &0 < c /\
        !X eta. Xa <= X /\ X <= Xb /\ abs eta < &1
                ==> c <= ns_pv Fp X eta /\ c <= ns_profa Fp X eta /\
                    c <= ns_profa Fp X eta + ns_profbs Fp U X eta pow 2 / ns_profa Fp X eta - &2) /\
   (?nmap kappa.
      &0 < kappa /\ kappa < &2 /\
      (?V. open V /\ ns_strip Xa Xb SUBSET V /\ smooth_map_on V (nmap:real^2->real^2)) /\
      (!X eta. Xa < X /\ X < Xb /\ abs eta < &1
               ==> nmap(vector[X; eta]) =
                   inv(sqrt(ns_profT0th h Fp U X eta pow 2 + ns_profT0z h Fp U Pi X eta pow 2)) %
                   vector[ns_profT0th h Fp U X eta; ns_profT0z h Fp U Pi X eta]) /\
      (!eta. abs eta < &1
             ==> nmap(vector[Xa; eta]) =
                 inv(sqrt(&1 + (--(ns_profbs Fp U Xa eta) / ns_profa Fp Xa eta) pow 2)) %
                 vector[&1; --(ns_profbs Fp U Xa eta) / ns_profa Fp Xa eta] /\
                 nmap(vector[Xb; eta]) = vector[&1; &0] /\
                 ns_profbs Fp U Xb eta = &0) /\
      (!X eta. Xa <= X /\ X <= Xb /\ abs eta < &1
               ==> let ts = --(ns_profbs Fp U X eta) / ns_profa Fp X eta
                   and vs = ns_profa Fp X eta + ns_profbs Fp U X eta pow 2 / ns_profa Fp X eta
                   and n1 = nmap(vector[X; eta])$1 and n2 = nmap(vector[X; eta])$2 in
                   kappa <= n1 + ts * n2 /\
                   (vs - &2) * (n2 - ts * n1) pow 2 <= (&2 - kappa) * (n1 + ts * n2) pow 2)) /\
   (?zeta c.
      &0 < c /\ smooth_map_on (:real^1) (lift o zeta o drop) /\
      (!X. Xa < X /\ X < Xb ==> &0 < zeta X) /\ (!X. X <= Xa \/ Xb <= X ==> zeta X = &0) /\
      (!X eta. Xa < X /\ X < Xb /\ abs eta < &1
               ==> c * zeta X <= sqrt(ns_profT0th h Fp U X eta pow 2 +
                                      ns_profT0z h Fp U Pi X eta pow 2)) /\
      (!l. ALL (\i. 1 <= i /\ i <= 2) l
           ==> ?C m. !X eta. Xa < X /\ X < Xb /\ abs eta < &1
                     ==> norm(iterated_partial l
                                (\w:real^2. vector[ns_profT0th h Fp U (w$1) (w$2);
                                            ns_profT0z h Fp U Pi (w$1) (w$2)]:real^2)
                                (vector[X; eta]))
                         <= C * zeta X * min (&1) (min (log(X / Xa)) (log(Xb / X))) rpow (--(&m)))) /\
   (!eta. abs eta < &1
          ==> ((\X. ns_momM U X eta) ---> &0) at_posinfinity /\
              ((\X. ns_momJ Fp U X eta) ---> &0) at_posinfinity /\
              ((\X. ns_momS Fp U X eta) ---> &0) at_posinfinity /\
              (\X. ns_profH Fp X eta - sqrt(&2 * X) * cinf * X rpow (--(&1 / &2 + h)))
                real_integrable_on {X | &0 <= X} /\
              real_integral {X | &0 <= X}
                (\X. ns_profH Fp X eta - sqrt(&2 * X) * cinf * X rpow (--(&1 / &2 + h))) = &0) /\
   (!X eta. Xv <= X /\ abs eta < &1
            ==> ns_pv U X eta = &0 /\ ns_profV0 h U X eta = &0 /\
                ns_momM U X eta = &0 /\ ns_momJ Fp U X eta = &0) /\
   (!X eta. Xb <= X /\ abs eta < &1
            ==> ns_profE Fp X eta =
                cinf * X rpow (--(&1 / &2 + h)) * ns_heat_H h (&2 * ns_dd eta / X)) /\
   (!X eta. ((p1 <= X /\ X <= p2) \/ (m1 <= X /\ X <= m2)) /\ abs eta < &1
            ==> ns_pv U X eta = &0 /\
                ns_profE Fp X eta = cpatch * inv(&1 + eta pow 2) * X rpow (--(&1 / &2 + lam)))`;;

let NS_THEOREM_4_6_STATEMENT = new_definition
 `NS_THEOREM_4_6_STATEMENT <=>
  ?h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
   (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
    ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi`;;

