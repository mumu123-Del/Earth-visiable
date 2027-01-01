(* ========================================================================= *)
(* Unit ns_t46_l49r_base: the definitions for the proof of NS_T46L49_A4      *)
(* (Prop A.4 + Lemma A.5), fragment r0 of ns_t46_l49r.  Shared by the A4     *)
(* sub-units ns_t46_a4a ... ns_t46_a4e and the A4 assembly unit              *)
(* ns_t46_l49r.                                                              *)
(* ========================================================================= *)

(* ========================================================================= *)
(* Unit ns_t46_l49r: the proof of NS_T46L49_A4 (Prop A.4 with Lemma A.5:     *)
(* the normalized reference profile of the outer family, paper Sections      *)
(* A.2-A.5).                                                                 *)
(*   r0: the stage definitions (this fragment);                              *)
(*   r1: the sub-unit statements (proved in the sub-units);                  *)
(*   r2: the assembly of NS_T46L49_A4 from r1.                               *)
(*                                                                           *)
(* The profile is written in the logarithmic coordinate y = log x of        *)
(* x = X / XR, as functions E y eta and U y eta; the maps of ns_l49_ref are *)
(* Fn(x, eta) = E(log x, eta) / sqrt(2x) and Un(x, eta) = U(log x, eta).    *)
(* Stages in y (Lean: OutgoingSchedule, OutgoingTail, with the same         *)
(* numbers): reference inner y <= 0 (U = 4 eta, E = Pstar f e^(y/10));      *)
(* first transition [0,1] (l: 3/5 -> 0); axial transition [1, Td+1] (l = 0, *)
(* U = k(y) eta, k = 4(1 - sigma(log y / Md)), Td = e^Md + 10); transition  *)
(* [Td+1, Td+2] (l: 0 -> -lam); intermediate hold [Td+2, yps] (l = -lam,    *)
(* U = 0, Tw = 60 log(1/lam), the four patches); axial pulse [yps, yend]    *)
(* (yend = yps + 13/lam, U = E Rb, Rb = Amp R0(lam t) + c1 b1 + c2 b2);     *)
(* profile interpolation [yend, yend+200] (linear in the eta-shape:         *)
(* theta f + (1-theta)/2); uniform wait up to yrel = yend + 200 + 30        *)
(* log(1/lam) with two relative angular bumps a1 B1 + a2 B2; exterior       *)
(* transition [yrel, yre] (l: -lam -> -1, hold 4 log(1/h), -1 -> -h); hold  *)
(* l = -h up to ytail = yre + T7 (T7 makes Q reach Qp of (A.13)); terminal  *)
(* factor f_o (A.12) on [ytail, ytail+3].  Here l = d/dy log H, H = sqrt(2x) *)
(* E, and sigma = ns_l49_sig.  The amplitudes (Amp, c1, c2, a1, a2, T7)     *)
(* are explicit closed formulas: c1, c2 by Cramer's rule (M = J = 0 at      *)
(* yend), a1, a2 by the small root of the quadratic (I = X H/(1-lam) at     *)
(* yrel, pressure neutral), Amp by the positive root of the quadratic       *)
(* S(oo) = 0 (A.19), T7 by the explicit hold length.                        *)
(* ========================================================================= *)

needs "src/ns_t46_l49_base.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Fixed shapes: the bump (support [0,1]), the centred bump of width w, the *)
(* pulse ramp phi_b(z) = int_0^z sigma(50 v) dv, the main pulse R0, f.      *)
(* ------------------------------------------------------------------------- *)

let ns_l49r_bump = new_definition
 `ns_l49r_bump t = ns_bp_flatw (&1) t * ns_bp_flatw (&1) (&1 - t)`;;

let ns_l49r_bumpc = new_definition
 `ns_l49r_bumpc c w t = ns_l49r_bump((t - c) / w + &1 / &2)`;;

let ns_l49r_ramp = new_definition
 `ns_l49r_ramp z = real_integral (real_interval[&0,z]) (\v. ns_l49_sig(&50 * v))`;;

let ns_l49r_R0 = new_definition
 `ns_l49r_R0 z = ns_l49r_ramp z * (&1 - ns_l49_sig(z - &10))`;;

let ns_l49r_f = new_definition
 `ns_l49r_f eta = inv(&1 + eta pow 2)`;;

(* ------------------------------------------------------------------------- *)
(* Stage coordinates.                                                         *)
(* ------------------------------------------------------------------------- *)

let ns_l49r_Td = new_definition
 `ns_l49r_Td Md = exp Md + &10`;;

let ns_l49r_Tw = new_definition
 `ns_l49r_Tw lam = &60 * log(inv lam)`;;

let ns_l49r_yps = new_definition
 `ns_l49r_yps Md lam = ns_l49r_Td Md + &2 + ns_l49r_Tw lam`;;

let ns_l49r_yend = new_definition
 `ns_l49r_yend Md lam = ns_l49r_yps Md lam + &13 / lam`;;

let ns_l49r_yrel = new_definition
 `ns_l49r_yrel Md lam = ns_l49r_yend Md lam + &200 + &30 * log(inv lam)`;;

let ns_l49r_Tl = new_definition
 `ns_l49r_Tl h = &4 * log(inv h)`;;

(* ------------------------------------------------------------------------- *)
(* The exterior transition (local t = y - yrel): slope rs, the lag Q of     *)
(* Q' + (1 + rs) Q = - rs - h from Q(0) = (lam - h)/(1 - lam) (the exact    *)
(* value at yrel, Section A.3), its value Qre at the ramp end, the target   *)
(* Qp of (A.13) (integrated by parts, no derivative of f_o), the hold       *)
(* length T7 and the terminal start ytail.  rho = h / 1000.                  *)
(* ------------------------------------------------------------------------- *)

let ns_l49r_rs = new_definition
 `ns_l49r_rs lam h t =
    --lam - (&1 - lam) * ns_l49_sig t + (&1 - h) * ns_l49_sig(t - (&1 + ns_l49r_Tl h))`;;

let ns_l49r_rint = new_definition
 `ns_l49r_rint lam h t = real_integral (real_interval[&0,t]) (\s. &1 + ns_l49r_rs lam h s)`;;

let ns_l49r_Qre = new_definition
 `ns_l49r_Qre lam h =
    exp(--(ns_l49r_rint lam h (&2 + ns_l49r_Tl h))) *
    ((lam - h) / (&1 - lam) +
     real_integral (real_interval[&0, &2 + ns_l49r_Tl h])
       (\s. exp(ns_l49r_rint lam h s) * (--(ns_l49r_rs lam h s) - h)))`;;

let ns_l49r_rho = new_definition
 `ns_l49r_rho h = h / &1000`;;

let ns_l49r_Qp = new_definition
 `ns_l49r_Qp h =
    (exp(&3 * (&1 - h)) - (&1 - ns_l49r_rho h) -
     (&1 - h) * real_integral (real_interval[&0,&3])
                  (\v. exp((&1 - h) * v) * ns_l49_fo (ns_l49r_rho h) v)) /
    (&1 - ns_l49r_rho h)`;;

let ns_l49r_T7 = new_definition
 `ns_l49r_T7 lam h = log(ns_l49r_Qre lam h / ns_l49r_Qp h) / (&1 - h)`;;

let ns_l49r_yre = new_definition
 `ns_l49r_yre Md lam h = ns_l49r_yrel Md lam + &2 + ns_l49r_Tl h`;;

let ns_l49r_ytail = new_definition
 `ns_l49r_ytail Md lam h = ns_l49r_yre Md lam h + ns_l49r_T7 lam h`;;

(* ------------------------------------------------------------------------- *)
(* The base slope l0 (one smooth function of y, as in the Lean slope and    *)
(* releaseSlope) and the base amplitude A = Pstar exp(int_0^y (l0 - 1/2)), *)
(* A = Pstar e^(y/10) for y <= 0.                                            *)
(* ------------------------------------------------------------------------- *)

let ns_l49r_l0 = new_definition
 `ns_l49r_l0 Md lam h y =
    &3 / &5 * (&1 - ns_l49_sig y) - lam * ns_l49_sig(y - (ns_l49r_Td Md + &1)) -
    (&1 - lam) * ns_l49_sig(y - ns_l49r_yrel Md lam) +
    (&1 - h) * ns_l49_sig(y - (ns_l49r_yrel Md lam + &1 + ns_l49r_Tl h))`;;

let ns_l49r_LA = new_definition
 `ns_l49r_LA Md lam h y =
    if &0 <= y then real_integral (real_interval[&0,y]) (\s. ns_l49r_l0 Md lam h s - &1 / &2)
    else y / &10`;;

let ns_l49r_A = new_definition
 `ns_l49r_A Md Pstar lam h y = Pstar * exp(ns_l49r_LA Md lam h y)`;;

(* ------------------------------------------------------------------------- *)
(* The eta-shape: theta = 1 - sigma((y - yend)/200), linear interpolation   *)
(* theta f + (1 - theta)/2 (ROUTE: the paper interpolates log E, (A.10)); *)
(* the terminal factor Tm = f_o(y - ytail)/(1 - rho) (= 1 for y <= ytail+1); *)
(* E0 = A Sh Tm, the profile without the angular bumps.                     *)
(* ------------------------------------------------------------------------- *)

let ns_l49r_th = new_definition
 `ns_l49r_th Md lam y = &1 - ns_l49_sig((y - ns_l49r_yend Md lam) / &200)`;;

let ns_l49r_Sh = new_definition
 `ns_l49r_Sh Md lam y eta =
    ns_l49r_th Md lam y * ns_l49r_f eta + (&1 - ns_l49r_th Md lam y) / &2`;;

let ns_l49r_Tm = new_definition
 `ns_l49r_Tm Md lam h y =
    ns_l49_fo (ns_l49r_rho h) (y - ns_l49r_ytail Md lam h) / (&1 - ns_l49r_rho h)`;;

let ns_l49r_E0 = new_definition
 `ns_l49r_E0 Md Pstar lam h y eta =
    ns_l49r_A Md Pstar lam h y * ns_l49r_Sh Md lam y eta * ns_l49r_Tm Md lam h y`;;

(* The angular bumps (width 3/10, centred 3 and 1 units before yrel) and the *)
(* template profile E with given coefficient functions a1, a2.              *)
let ns_l49r_B1 = new_definition
 `ns_l49r_B1 Md lam y = ns_l49r_bumpc (ns_l49r_yrel Md lam - &3) (&3 / &10) y`;;

let ns_l49r_B2 = new_definition
 `ns_l49r_B2 Md lam y = ns_l49r_bumpc (ns_l49r_yrel Md lam - &1) (&3 / &10) y`;;

let ns_l49r_Et = new_definition
 `ns_l49r_Et Md Pstar lam h (a1:real->real) (a2:real->real) y eta =
    ns_l49r_E0 Md Pstar lam h y eta *
    (&1 + a1 eta * ns_l49r_B1 Md lam y + a2 eta * ns_l49r_B2 Md lam y)`;;

(* ------------------------------------------------------------------------- *)
(* The axial profile: the slow drop k (Lean dropCoefficient), the pulse     *)
(* corrections b1, b2 (width 3/10 at 13/lam - 3, 13/lam - 1, local t =      *)
(* y - yps), the pulse ratio Rb and the template U = k eta + E Rb.          *)
(* ------------------------------------------------------------------------- *)

let ns_l49r_k = new_definition
 `ns_l49r_k Md y = if y <= &1 then &4 else &4 * (&1 - ns_l49_sig(log y / Md))`;;

let ns_l49r_b1 = new_definition
 `ns_l49r_b1 lam t = ns_l49r_bumpc (&13 / lam - &3) (&3 / &10) t`;;

let ns_l49r_b2 = new_definition
 `ns_l49r_b2 lam t = ns_l49r_bumpc (&13 / lam - &1) (&3 / &10) t`;;

let ns_l49r_Rb = new_definition
 `ns_l49r_Rb lam (Amp:real->real) (c1:real->real) (c2:real->real) t eta =
    Amp eta * ns_l49r_R0(lam * t) + c1 eta * ns_l49r_b1 lam t + c2 eta * ns_l49r_b2 lam t`;;

let ns_l49r_Ut = new_definition
 `ns_l49r_Ut Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
             (a1:real->real) (a2:real->real) y eta =
    ns_l49r_k Md y * eta +
    ns_l49r_Et Md Pstar lam h a1 a2 y eta *
    ns_l49r_Rb lam Amp c1 c2 (y - ns_l49r_yps Md lam) eta`;;

(* The maps of x of a profile given in the log coordinate.                  *)
let ns_l49r_Fmap = new_definition
 `ns_l49r_Fmap (E:real->real->real) = \w:real^2. lift(E (log(w$1)) (w$2) / sqrt(&2 * w$1))`;;

let ns_l49r_Umap = new_definition
 `ns_l49r_Umap (U:real->real->real) = \w:real^2. lift(U (log(w$1)) (w$2))`;;

(* ------------------------------------------------------------------------- *)
(* The angular coefficients a1, a2 (Section A.2 (A.11), Section A.3): with  *)
(* p_i = int sqrt2 e^(3y/2) E0 B_i, q_i = int E0^2 B_i, r_i = int E0^2 B_i^2 *)
(* (E0 is independent of eta near yrel) and the discrepancy D(eta) =       *)
(* X H/(1-lam) - I_old at yrel, the conditions a1 p1 + a2 p2 = D and       *)
(* 2 a1 q1 + 2 a2 q2 + a1^2 r1 + a2^2 r2 = 0 give al a2^2 + be a2 + ga = 0, *)
(* solved by its small root a2 = -2 ga / (be - sqrt(be^2 - 4 al ga)).       *)
(* ------------------------------------------------------------------------- *)

let ns_l49r_wint = new_definition
 `ns_l49r_wint Md lam (g:real->real) =
    real_integral (real_interval[ns_l49r_yrel Md lam - &4, ns_l49r_yrel Md lam]) g`;;

let ns_l49r_ap1 = new_definition
 `ns_l49r_ap1 Md Pstar lam h =
    ns_l49r_wint Md lam (\y. sqrt(&2) * exp(&3 * y / &2) * ns_l49r_E0 Md Pstar lam h y (&0) *
                             ns_l49r_B1 Md lam y)`;;

let ns_l49r_ap2 = new_definition
 `ns_l49r_ap2 Md Pstar lam h =
    ns_l49r_wint Md lam (\y. sqrt(&2) * exp(&3 * y / &2) * ns_l49r_E0 Md Pstar lam h y (&0) *
                             ns_l49r_B2 Md lam y)`;;

let ns_l49r_aq1 = new_definition
 `ns_l49r_aq1 Md Pstar lam h =
    ns_l49r_wint Md lam (\y. ns_l49r_E0 Md Pstar lam h y (&0) pow 2 * ns_l49r_B1 Md lam y)`;;

let ns_l49r_aq2 = new_definition
 `ns_l49r_aq2 Md Pstar lam h =
    ns_l49r_wint Md lam (\y. ns_l49r_E0 Md Pstar lam h y (&0) pow 2 * ns_l49r_B2 Md lam y)`;;

let ns_l49r_ar1 = new_definition
 `ns_l49r_ar1 Md Pstar lam h =
    ns_l49r_wint Md lam (\y. ns_l49r_E0 Md Pstar lam h y (&0) pow 2 * ns_l49r_B1 Md lam y pow 2)`;;

let ns_l49r_ar2 = new_definition
 `ns_l49r_ar2 Md Pstar lam h =
    ns_l49r_wint Md lam (\y. ns_l49r_E0 Md Pstar lam h y (&0) pow 2 * ns_l49r_B2 Md lam y pow 2)`;;

(* I_old(yrel, eta) = int_0^Xrel H0 = (5/8) sqrt2 Pstar f + int_0^yrel ...  *)
let ns_l49r_Iold = new_definition
 `ns_l49r_Iold Md Pstar lam h eta =
    &5 / &8 * sqrt(&2) * Pstar * ns_l49r_f eta +
    real_integral (real_interval[&0, ns_l49r_yrel Md lam])
      (\y. sqrt(&2) * exp(&3 * y / &2) * ns_l49r_E0 Md Pstar lam h y eta)`;;

let ns_l49r_aD = new_definition
 `ns_l49r_aD Md Pstar lam h eta =
    exp(ns_l49r_yrel Md lam) * sqrt(&2 * exp(ns_l49r_yrel Md lam)) *
    ns_l49r_E0 Md Pstar lam h (ns_l49r_yrel Md lam) eta / (&1 - lam) -
    ns_l49r_Iold Md Pstar lam h eta`;;

let ns_l49r_aal = new_definition
 `ns_l49r_aal Md Pstar lam h =
    ns_l49r_ar1 Md Pstar lam h * (ns_l49r_ap2 Md Pstar lam h / ns_l49r_ap1 Md Pstar lam h) pow 2 +
    ns_l49r_ar2 Md Pstar lam h`;;

let ns_l49r_abe = new_definition
 `ns_l49r_abe Md Pstar lam h eta =
    &2 * ns_l49r_aq2 Md Pstar lam h -
    &2 * ns_l49r_aq1 Md Pstar lam h * ns_l49r_ap2 Md Pstar lam h / ns_l49r_ap1 Md Pstar lam h -
    &2 * ns_l49r_ar1 Md Pstar lam h * ns_l49r_aD Md Pstar lam h eta *
    ns_l49r_ap2 Md Pstar lam h / ns_l49r_ap1 Md Pstar lam h pow 2`;;

let ns_l49r_aga = new_definition
 `ns_l49r_aga Md Pstar lam h eta =
    &2 * ns_l49r_aq1 Md Pstar lam h * ns_l49r_aD Md Pstar lam h eta / ns_l49r_ap1 Md Pstar lam h +
    ns_l49r_ar1 Md Pstar lam h * ns_l49r_aD Md Pstar lam h eta pow 2 /
    ns_l49r_ap1 Md Pstar lam h pow 2`;;

let ns_l49r_a2 = new_definition
 `ns_l49r_a2 Md Pstar lam h eta =
    --(&2 * ns_l49r_aga Md Pstar lam h eta) /
    (ns_l49r_abe Md Pstar lam h eta -
     sqrt(ns_l49r_abe Md Pstar lam h eta pow 2 -
          &4 * ns_l49r_aal Md Pstar lam h * ns_l49r_aga Md Pstar lam h eta))`;;

let ns_l49r_a1 = new_definition
 `ns_l49r_a1 Md Pstar lam h eta =
    (ns_l49r_aD Md Pstar lam h eta -
     ns_l49r_a2 Md Pstar lam h eta * ns_l49r_ap2 Md Pstar lam h) / ns_l49r_ap1 Md Pstar lam h`;;

(* The specific E (with the angular coefficients).                          *)
let ns_l49r_E = new_definition
 `ns_l49r_E Md Pstar lam h =
    ns_l49r_Et Md Pstar lam h (ns_l49r_a1 Md Pstar lam h) (ns_l49r_a2 Md Pstar lam h)`;;

(* ------------------------------------------------------------------------- *)
(* The pulse corrections c1, c2 (Section A.3, (A.15)) as affine functions   *)
(* of the amplitude value A: with m_i, j_i the weights e^((1/2-lam)t),      *)
(* e^((1/2-2lam)t) against b_i, m0, j0 against R0(lam t), the history       *)
(* Kp = int_0^Xps k (in units of eta) and Jp = int_0^Xps k A sqrt(2x) x... *)
(* (in units of eta f), M = J = 0 at yend reads                             *)
(* c1 m1 + c2 m2 = rM, c1 j1 + c2 j2 = rJ (Cramer).                          *)
(* ------------------------------------------------------------------------- *)

let ns_l49r_pint = new_definition
 `ns_l49r_pint lam (g:real->real) = real_integral (real_interval[&0, &13 / lam]) g`;;

let ns_l49r_pm1 = new_definition
 `ns_l49r_pm1 lam = ns_l49r_pint lam (\t. exp((&1 / &2 - lam) * t) * ns_l49r_b1 lam t)`;;

let ns_l49r_pm2 = new_definition
 `ns_l49r_pm2 lam = ns_l49r_pint lam (\t. exp((&1 / &2 - lam) * t) * ns_l49r_b2 lam t)`;;

let ns_l49r_pj1 = new_definition
 `ns_l49r_pj1 lam = ns_l49r_pint lam (\t. exp((&1 / &2 - &2 * lam) * t) * ns_l49r_b1 lam t)`;;

let ns_l49r_pj2 = new_definition
 `ns_l49r_pj2 lam = ns_l49r_pint lam (\t. exp((&1 / &2 - &2 * lam) * t) * ns_l49r_b2 lam t)`;;

let ns_l49r_pm0 = new_definition
 `ns_l49r_pm0 lam = ns_l49r_pint lam (\t. exp((&1 / &2 - lam) * t) * ns_l49r_R0(lam * t))`;;

let ns_l49r_pj0 = new_definition
 `ns_l49r_pj0 lam = ns_l49r_pint lam (\t. exp((&1 / &2 - &2 * lam) * t) * ns_l49r_R0(lam * t))`;;

let ns_l49r_Kp = new_definition
 `ns_l49r_Kp Md lam =
    &4 + real_integral (real_interval[&0, ns_l49r_yps Md lam]) (\y. ns_l49r_k Md y * exp y)`;;

let ns_l49r_Jp = new_definition
 `ns_l49r_Jp Md Pstar lam h =
    &5 / &2 * sqrt(&2) * Pstar +
    real_integral (real_interval[&0, ns_l49r_yps Md lam])
      (\y. ns_l49r_k Md y * ns_l49r_A Md Pstar lam h y * sqrt(&2) * exp(&3 * y / &2))`;;

let ns_l49r_rM = new_definition
 `ns_l49r_rM Md Pstar lam h A eta =
    --(A * ns_l49r_pm0 lam) -
    eta * (&1 + eta pow 2) * ns_l49r_Kp Md lam /
    (ns_l49r_A Md Pstar lam h (ns_l49r_yps Md lam) * exp(ns_l49r_yps Md lam))`;;

let ns_l49r_rJ = new_definition
 `ns_l49r_rJ Md Pstar lam h A eta =
    --(A * ns_l49r_pj0 lam) -
    eta * (&1 + eta pow 2) * ns_l49r_Jp Md Pstar lam h /
    (ns_l49r_A Md Pstar lam h (ns_l49r_yps Md lam) pow 2 * sqrt(&2) *
     exp(&3 * ns_l49r_yps Md lam / &2))`;;

let ns_l49r_cc1 = new_definition
 `ns_l49r_cc1 Md Pstar lam h A eta =
    (ns_l49r_rM Md Pstar lam h A eta * ns_l49r_pj2 lam -
     ns_l49r_pm2 lam * ns_l49r_rJ Md Pstar lam h A eta) /
    (ns_l49r_pm1 lam * ns_l49r_pj2 lam - ns_l49r_pm2 lam * ns_l49r_pj1 lam)`;;

let ns_l49r_cc2 = new_definition
 `ns_l49r_cc2 Md Pstar lam h A eta =
    (ns_l49r_pm1 lam * ns_l49r_rJ Md Pstar lam h A eta -
     ns_l49r_rM Md Pstar lam h A eta * ns_l49r_pj1 lam) /
    (ns_l49r_pm1 lam * ns_l49r_pj2 lam - ns_l49r_pm2 lam * ns_l49r_pj1 lam)`;;

(* ------------------------------------------------------------------------- *)
(* The amplitude Amp (A.19): S(oo) as a function of the amplitude value A,  *)
(* SA A eta = (pulse part) + eta^2 K2 - Etot/2, is quadratic in A (the      *)
(* corrections are affine in A); G0, G1, G2 are its coefficients, read off  *)
(* from the values at A = 0, 1, -1; Amp is the positive root.               *)
(* ------------------------------------------------------------------------- *)

let ns_l49r_K2 = new_definition
 `ns_l49r_K2 Md =
    &16 + real_integral (real_interval[&0, exp Md]) (\y. ns_l49r_k Md y pow 2 * exp y)`;;

let ns_l49r_Etot = new_definition
 `ns_l49r_Etot Md Pstar lam h eta =
    &5 / &6 * Pstar pow 2 * ns_l49r_f eta pow 2 +
    real_integral {y | &0 <= y} (\y. ns_l49r_E Md Pstar lam h y eta pow 2 * exp y)`;;

let ns_l49r_SA = new_definition
 `ns_l49r_SA Md Pstar lam h A eta =
    ns_l49r_A Md Pstar lam h (ns_l49r_yps Md lam) pow 2 * ns_l49r_f eta pow 2 *
    exp(ns_l49r_yps Md lam) *
    ns_l49r_pint lam
      (\t. exp(--(&2 * lam * t)) *
           (A * ns_l49r_R0(lam * t) + ns_l49r_cc1 Md Pstar lam h A eta * ns_l49r_b1 lam t +
            ns_l49r_cc2 Md Pstar lam h A eta * ns_l49r_b2 lam t) pow 2) +
    eta pow 2 * ns_l49r_K2 Md - ns_l49r_Etot Md Pstar lam h eta / &2`;;

let ns_l49r_G0 = new_definition
 `ns_l49r_G0 Md Pstar lam h eta = ns_l49r_SA Md Pstar lam h (&0) eta`;;

let ns_l49r_G1 = new_definition
 `ns_l49r_G1 Md Pstar lam h eta =
    (ns_l49r_SA Md Pstar lam h (&1) eta - ns_l49r_SA Md Pstar lam h (-- &1) eta) / &4`;;

let ns_l49r_G2 = new_definition
 `ns_l49r_G2 Md Pstar lam h eta =
    (ns_l49r_SA Md Pstar lam h (&1) eta + ns_l49r_SA Md Pstar lam h (-- &1) eta) / &2 -
    ns_l49r_SA Md Pstar lam h (&0) eta`;;

let ns_l49r_Amp = new_definition
 `ns_l49r_Amp Md Pstar lam h eta =
    (--(ns_l49r_G1 Md Pstar lam h eta) +
     sqrt(ns_l49r_G1 Md Pstar lam h eta pow 2 -
          ns_l49r_G2 Md Pstar lam h eta * ns_l49r_G0 Md Pstar lam h eta)) /
    ns_l49r_G2 Md Pstar lam h eta`;;

let ns_l49r_c1 = new_definition
 `ns_l49r_c1 Md Pstar lam h eta =
    ns_l49r_cc1 Md Pstar lam h (ns_l49r_Amp Md Pstar lam h eta) eta`;;

let ns_l49r_c2 = new_definition
 `ns_l49r_c2 Md Pstar lam h eta =
    ns_l49r_cc2 Md Pstar lam h (ns_l49r_Amp Md Pstar lam h eta) eta`;;

(* The specific U, the normalized maps and the pressure datum (Lemma A.5;   *)
(* with the linear interpolation, -2 Pi0 is the polynomial                   *)
(* Th2 f^2 + Th1 f + Th0 in f, the Th_k integrals of A^2 Tm^2 theta-weights). *)
let ns_l49r_U = new_definition
 `ns_l49r_U Md Pstar lam h =
    ns_l49r_Ut Md Pstar lam h (ns_l49r_Amp Md Pstar lam h) (ns_l49r_c1 Md Pstar lam h)
                (ns_l49r_c2 Md Pstar lam h) (ns_l49r_a1 Md Pstar lam h) (ns_l49r_a2 Md Pstar lam h)`;;

let ns_l49r_Fn = new_definition
 `ns_l49r_Fn Md Pstar lam h = ns_l49r_Fmap (ns_l49r_E Md Pstar lam h)`;;

let ns_l49r_Un = new_definition
 `ns_l49r_Un Md Pstar lam h = ns_l49r_Umap (ns_l49r_U Md Pstar lam h)`;;

let ns_l49r_Th = new_definition
 `ns_l49r_Th Md Pstar lam h (w:real->real) =
    real_integral {y | &0 <= y}
      (\y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 * w y)`;;

let ns_l49r_Pi0 = new_definition
 `ns_l49r_Pi0 Md Pstar lam h eta =
    --((&5 * Pstar pow 2 +
        ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y pow 2)) * ns_l49r_f eta pow 2 +
       ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)) *
       ns_l49r_f eta +
       ns_l49r_Th Md Pstar lam h (\y. (&1 - ns_l49r_th Md lam y) pow 2 / &4)) / &2`;;

(* ------------------------------------------------------------------------- *)
(* Positions (in x) and the amplitude constants of ns_l49_ref.              *)
(*   xgood = e^(Td+3) (inside the intermediate hold, l = -lam);             *)
(*   I_j = (e^(yps + 6j - 29), e^(yps + 6j - 26)), j = 1..4 (strictly       *)
(*   separated, inside the intermediate hold for Tw > 24);                   *)
(*   xv = e^yend, xc = e^(ytail - 4) (inside the hold since T7 >= 4),        *)
(*   xtail = e^ytail; c1 = A(Td+2) e^((1/2+lam)(Td+2)) (E = c1 f x^(-1/2-lam) *)
(*   on the intermediate hold); cex = A(yre) e^((1/2+h) yre) / (2 (1-rho))  *)
(*   (E = cex x^(-1/2-h) f_o(log(x/xtail)) beyond xc).                       *)
(* ------------------------------------------------------------------------- *)

let ns_l49r_xgood = new_definition
 `ns_l49r_xgood Md = exp(ns_l49r_Td Md + &3)`;;

let ns_l49r_al = new_definition
 `ns_l49r_al Md lam (j:num) = exp(ns_l49r_yps Md lam + &6 * &j - &29)`;;

let ns_l49r_be = new_definition
 `ns_l49r_be Md lam (j:num) = exp(ns_l49r_yps Md lam + &6 * &j - &26)`;;

let ns_l49r_xv = new_definition
 `ns_l49r_xv Md lam = exp(ns_l49r_yend Md lam)`;;

let ns_l49r_xc = new_definition
 `ns_l49r_xc Md lam h = exp(ns_l49r_ytail Md lam h - &4)`;;

let ns_l49r_xtail = new_definition
 `ns_l49r_xtail Md lam h = exp(ns_l49r_ytail Md lam h)`;;

let ns_l49r_cpatch = new_definition
 `ns_l49r_cpatch Md Pstar lam h =
    ns_l49r_A Md Pstar lam h (ns_l49r_Td Md + &2) * exp((&1 / &2 + lam) * (ns_l49r_Td Md + &2))`;;

let ns_l49r_cex = new_definition
 `ns_l49r_cex Md Pstar lam h =
    ns_l49r_A Md Pstar lam h (ns_l49r_yre Md lam h) * exp((&1 / &2 + h) * ns_l49r_yre Md lam h) /
    (&2 * (&1 - ns_l49r_rho h))`;;

(* ------------------------------------------------------------------------- *)
(* The normalized cone on a radial interval [xa, xb] (the last clause of    *)
(* ns_l49_ref restricted to [xa, xb]), and the order of parameter choices   *)
(* (A.6): Md large, then Pstar large, then lam small, then h small.         *)
(* ------------------------------------------------------------------------- *)

let ns_l49r_cone = new_definition
 `ns_l49r_cone h (Pi0:real->real) (Fn:real^2->real^1) (Un:real^2->real^1) xgood xa xb <=>
   ?c0 Bd. &0 < c0 /\
      !x eta. xa <= x /\ x <= xb /\ abs eta <= &1
              ==> let a = ns_profa Fn x eta
                  and bs = ns_profbs Fn Un x eta
                  and p1 = ns_bp_ps1m h Fn Un x eta
                  and p2 = ns_bp_ps2m h Fn Un (ns_bp_press Pi0 Fn) x eta in
                  c0 <= p1 /\ c0 <= a /\ abs a <= Bd /\ abs bs <= Bd /\ abs(p2 / p1) <= Bd /\
                  c0 <= a - bs * (p2 / p1) /\
                  c0 <= &2 - (&2 * bs * (p2 / p1) + bs pow 2 / a + (a - &2) * (p2 / p1) pow 2) /\
                  (xgood <= x ==> c0 <= (a + bs pow 2 / a) - &2)`;;

let ns_l49r_ev = new_definition
 `ns_l49r_ev (P:real->real->real->real->bool) <=>
   ?M0. !Md. M0 <= Md
        ==> ?P0. !Pstar. P0 <= Pstar
                 ==> ?l0. &0 < l0 /\
                          !lam. &0 < lam /\ lam < l0
                                ==> ?h0. &0 < h0 /\
                                         !h. &0 < h /\ h < h0 ==> P Md Pstar lam h`;;

(* ------------------------------------------------------------------------- *)
(* Short names used by the sub-unit statements: the template maps, the     *)
(* regularity of the amplitude functions on a neighbourhood of [-1,1], the  *)
(* integrability block of ns_l49_ref, and a derivative bound at a point.   *)
(* ------------------------------------------------------------------------- *)

let ns_l49r_FT = new_definition
 `ns_l49r_FT Md Pstar lam h (a1:real->real) (a2:real->real) =
    ns_l49r_Fmap (ns_l49r_Et Md Pstar lam h a1 a2)`;;

let ns_l49r_UT = new_definition
 `ns_l49r_UT Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
             (a1:real->real) (a2:real->real) =
    ns_l49r_Umap (ns_l49r_Ut Md Pstar lam h Amp c1 c2 a1 a2)`;;

let ns_l49r_sm1 = new_definition
 `ns_l49r_sm1 e (g:real->real) <=>
    smooth_map_on {t:real^1 | abs(drop t) < &1 + e} (lift o g o drop)`;;

let ns_l49r_ampreg = new_definition
 `ns_l49r_ampreg e (Amp:real->real) (c1:real->real) (c2:real->real)
                 (a1:real->real) (a2:real->real) <=>
    &0 < e /\ ns_l49r_sm1 e Amp /\ ns_l49r_sm1 e c1 /\ ns_l49r_sm1 e c2 /\
    ns_l49r_sm1 e a1 /\ ns_l49r_sm1 e a2 /\
    (!eta. abs eta < &1 + e ==> abs(a1 eta) <= &1 / &2 /\ abs(a2 eta) <= &1 / &2)`;;

let ns_l49r_integ = new_definition
 `ns_l49r_integ (Fn:real^2->real^1) (Un:real^2->real^1) x eta <=>
    (\t. ns_pv Un t eta) real_integrable_on real_interval[&0,x] /\
    (\t. ns_profH Fn t eta) real_integrable_on real_interval[&0,x] /\
    (\t. ns_pv Un t eta * ns_profH Fn t eta) real_integrable_on real_interval[&0,x] /\
    (\t. ns_pv Un t eta pow 2 - ns_profE Fn t eta pow 2 / &2)
      real_integrable_on real_interval[&0,x] /\
    (\t. ns_pv Fn t eta pow 2) real_integrable_on real_interval[&0,x]`;;

let ns_l49r_dbound = new_definition
 `ns_l49r_dbound (g:real->real) eta b <=>
    ?D. (g has_real_derivative D) (atreal eta) /\ abs D <= b`;;

