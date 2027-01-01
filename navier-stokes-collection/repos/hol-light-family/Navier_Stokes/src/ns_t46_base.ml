(* ========================================================================= *)
(* Unit ns_t46_base: the definitions (fragment f0) of the proof of           *)
(* Theorem 4.6, the shared vocabulary of the units ns_t46_* and of the       *)
(* assembly ns_t46_asm.                                                      *)
(* ========================================================================= *)

needs "src/ns_profiles.ml";;
needs "src/ns_cone.ml";;
needs "src/ns_moment_matrix.ml";;
needs "src/ns_heat_factor.ml";;
needs "src/ns_cutoff.ml";;
needs "src/ns_param_avg.ml";;
needs "src/ns_moment_form.ml";;
needs "src/ns_iface46x.ml";;

prioritize_real();;

type_invention_error := true;;

(* ========================================================================= *)
(* The proof of Theorem 4.6 (the leading profile theorem, paper Section 4.6  *)
(* Steps 1-4; the same argument is Props C.2, C.3 of Appendix C):            *)
(*   f0: definitions (this file);                                            *)
(*   f1: the component results used by the proof (paper Section 4 and        *)
(*       Appendices A, B, C), proved in the units ns_t46_l44, ns_t46_l47,    *)
(*       ns_t46_l49, ns_t46_p410, ns_t46_l411 and ns_t46_mod;                *)
(*   f2 to f6: the assembly ns_t46_asm.                                      *)
(*                                                                           *)
(* Conventions for the component statements.  Profiles are maps real^2 to   *)
(* real^1 of w = (X, eta), as in ns_profiles.  A profile that the paper     *)
(* calls smooth on a closed region R (one-sided derivatives at the edges)   *)
(* is stated to be smooth on an open set containing R (a smooth extension   *)
(* exists by the Seeley extension theorem), and identities and inequalities *)
(* are stated on R itself, with the closed eta range abs eta <= 1, so that  *)
(* compactness arguments are available.  Profiles that are not regular at   *)
(* the axis (the temporary outer branch of Lemma 4.8) use the moment form   *)
(* (4.16) of Qs and Ns, written here with suffix m; the regular form of     *)
(* ns_profiles (ns_profQs, ns_profNs, ns_profT0th, ns_profT0z) is used for  *)
(* profiles regular at the axis.                                             *)
(* ========================================================================= *)

(* Closed strips (closed in eta) of profile coordinates.                     *)
let ns_bp_cstrip = new_definition
 `ns_bp_cstrip a b = {w:real^2 | a <= w$1 /\ w$1 <= b /\ abs(w$2) <= &1}`;;

let ns_bp_chalf = new_definition
 `ns_bp_chalf a = {w:real^2 | a <= w$1 /\ abs(w$2) <= &1}`;;

(* A scalar function m X eta as a profile map, and its eta-partial; this is  *)
(* how the eta-derivatives M_eta, I_eta, J_eta, S_eta of the cumulative     *)
(* integrals (4.15) enter (4.16).                                            *)
let ns_bp_mmap = new_definition
 `ns_bp_mmap (m:real->real->real) = \w:real^2. lift(m (w$1) (w$2))`;;

let ns_bp_deta = new_definition
 `ns_bp_deta (m:real->real->real) X eta =
    drop(partial_derivative 2 (ns_bp_mmap m) (vector[X; eta]))`;;

(* Moment form of W (4.8), of V0 (4.7) and of Qs, Ns (4.16), for X > 0:     *)
(*   W  = 1 - (2 D eta M + d M_eta) / X,                                     *)
(*   V0 = (X / L) (2 eta U - (2 D eta M + d M_eta) / X),                     *)
(*   Qs = -W + ((1 - h) I - D eta I_eta - d J_eta + 2 (h - D) eta J) / (X H),*)
(*   Ns = -W U + (D (M - eta M_eta) + 4 h eta S - d S_eta) / X              *)
(*        + 4 A eta Pi - d Pi_eta,                                           *)
(* with D = 1/2 - h, A = 1/2 + h, d = 1 - eta^2, L = 1 - 2 h eta^2.          *)
let ns_bp_Wm = new_definition
 `ns_bp_Wm h (U:real^2->real^1) X eta =
    &1 - (&2 * (&1 / &2 - h) * eta * ns_momM U X eta +
          ns_dd eta * ns_bp_deta (ns_momM U) X eta) / X`;;

let ns_bp_V0m = new_definition
 `ns_bp_V0m h (U:real^2->real^1) X eta =
    X / ns_Lh h eta *
    (&2 * eta * ns_pv U X eta -
     (&2 * (&1 / &2 - h) * eta * ns_momM U X eta +
      ns_dd eta * ns_bp_deta (ns_momM U) X eta) / X)`;;

let ns_bp_Qm = new_definition
 `ns_bp_Qm h (Fp:real^2->real^1) (U:real^2->real^1) X eta =
    --(ns_bp_Wm h U X eta) +
    ((&1 - h) * ns_momI Fp X eta -
     (&1 / &2 - h) * eta * ns_bp_deta (ns_momI Fp) X eta -
     ns_dd eta * ns_bp_deta (ns_momJ Fp U) X eta +
     &2 * (h - (&1 / &2 - h)) * eta * ns_momJ Fp U X eta) /
    (X * ns_profH Fp X eta)`;;

let ns_bp_Nm = new_definition
 `ns_bp_Nm h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) X eta =
    --(ns_bp_Wm h U X eta * ns_pv U X eta) +
    ((&1 / &2 - h) * (ns_momM U X eta - eta * ns_bp_deta (ns_momM U) X eta) +
     &4 * h * eta * ns_momS Fp U X eta -
     ns_dd eta * ns_bp_deta (ns_momS Fp U) X eta) / X +
    &4 * (&1 / &2 + h) * eta * ns_pv Pi X eta - ns_dd eta * ns_peta Pi X eta`;;

(* (4.11) in moment form: ps = (X Qs / L, X Ns / (L E)) and T0 = F (ps - s), *)
(* s = (a, -bs), components (r theta, r z).                                  *)
let ns_bp_ps1m = new_definition
 `ns_bp_ps1m h (Fp:real^2->real^1) (U:real^2->real^1) X eta =
    X * ns_bp_Qm h Fp U X eta / ns_Lh h eta`;;

let ns_bp_ps2m = new_definition
 `ns_bp_ps2m h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) X eta =
    X * ns_bp_Nm h Fp U Pi X eta / (ns_Lh h eta * ns_profE Fp X eta)`;;

let ns_bp_T0thm = new_definition
 `ns_bp_T0thm h (Fp:real^2->real^1) (U:real^2->real^1) X eta =
    ns_pv Fp X eta * (ns_bp_ps1m h Fp U X eta - ns_profa Fp X eta)`;;

let ns_bp_T0zm = new_definition
 `ns_bp_T0zm h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) X eta =
    ns_pv Fp X eta * (ns_bp_ps2m h Fp U Pi X eta + ns_profbs Fp U X eta)`;;

(* The stress vector map (r theta, r z), regular form and moment form.      *)
let ns_bp_T0vec = new_definition
 `ns_bp_T0vec h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) =
    \w:real^2. vector[ns_profT0th h Fp U (w$1) (w$2);
                      ns_profT0z h Fp U Pi (w$1) (w$2)]:real^2`;;

let ns_bp_T0vecm = new_definition
 `ns_bp_T0vecm h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) =
    \w:real^2. vector[ns_bp_T0thm h Fp U (w$1) (w$2);
                      ns_bp_T0zm h Fp U Pi (w$1) (w$2)]:real^2`;;

(* The relaxed and the admissible cone (4.21) at a profile point, for the   *)
(* moment form (suffix m) and the regular form (suffix r) of ps.            *)
let ns_bp_relm = new_definition
 `ns_bp_relm h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) X eta <=>
    ns_relaxed_cone (ns_profa Fp X eta) (ns_profbs Fp U X eta)
                    (ns_bp_ps1m h Fp U X eta) (ns_bp_ps2m h Fp U Pi X eta)`;;

let ns_bp_admm = new_definition
 `ns_bp_admm h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) X eta <=>
    ns_admissible_cone (ns_profa Fp X eta) (ns_profbs Fp U X eta)
                       (ns_bp_ps1m h Fp U X eta) (ns_bp_ps2m h Fp U Pi X eta)`;;

let ns_bp_relr = new_definition
 `ns_bp_relr h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) X eta <=>
    ns_relaxed_cone (ns_profa Fp X eta) (ns_profbs Fp U X eta)
                    (ns_profps1 h Fp U X eta) (ns_profps2 h Fp U Pi X eta)`;;

let ns_bp_admr = new_definition
 `ns_bp_admr h (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) X eta <=>
    ns_admissible_cone (ns_profa Fp X eta) (ns_profbs Fp U X eta)
                       (ns_profps1 h Fp U X eta) (ns_profps2 h Fp U Pi X eta)`;;

(* The gap map Psi of (4.35): with v = a + b^2/a, c = p1 - (b/a) p2 and     *)
(* j = p2 + (b/a) p1, Psi = (a, v - 2, c - v, 2 (c - v)^2 - (v - 2) j^2).   *)
(* All four components are positive iff ns_admissible_cone a b p1 p2.       *)
let ns_bp_Psi = new_definition
 `ns_bp_Psi a b p1 p2 =
    vector[a; (a + b pow 2 / a) - &2;
           (p1 - b / a * p2) - (a + b pow 2 / a);
           &2 * ((p1 - b / a * p2) - (a + b pow 2 / a)) pow 2 -
           ((a + b pow 2 / a) - &2) * (p2 + b / a * p1) pow 2]:real^4`;;

(* The pressure built from an axis datum Pax (4.31): Pi = Pax + Cp.         *)
let ns_bp_press = new_definition
 `ns_bp_press (Pax:real->real) (Fp:real^2->real^1) =
    \w:real^2. lift(Pax(w$2) + ns_momCp Fp (w$1) (w$2))`;;

(* The reference pair (A.7): U = 4 eta, E = Pstar f(eta) (X / XR)^(1/10),   *)
(* f = 1 / (1 + eta^2), as the pair (F, U) with F = E / sqrt(2 X).          *)
let ns_bp_refU = new_definition
 `ns_bp_refU = \w:real^2. lift(&4 * w$2)`;;

let ns_bp_refF = new_definition
 `ns_bp_refF Pstar XR =
    \w:real^2. lift(Pstar * inv(&1 + w$2 pow 2) * (w$1 / XR) rpow (&1 / &10) /
                    sqrt(&2 * w$1))`;;

(* The flat weight exp(-c / y^2) for y > 0, 0 for y <= 0 (the factors       *)
(* exp(-t1^2 / ya^2) of (4.33) and exp(-4 / yb^2) of (4.32)).                *)
let ns_bp_flatw = new_definition
 `ns_bp_flatw c y = if y <= &0 then &0 else exp(--(c / y pow 2))`;;

(* The quadratic form of a bilinear family given by its coefficients:      *)
(* (Q(x, y))_i = sum over j, l of q_ijl x_j y_l (Lemma 4.7, A.2).           *)
let ns_bp_qform = new_definition
 `ns_bp_qform (q:real^N^N^N) (x:real^N) (y:real^N) =
    (lambda i. sum(1..dimindex(:N))
                 (\j. sum(1..dimindex(:N)) (\l. q$i$j$l * x$j * y$l))):real^N`;;

(* ========================================================================= *)
(* The prepared exterior family of Lemma 4.8 as a predicate of its data.    *)
(* Data: exponents h, lam; amplitude Pstar; Md (Td = exp Md + 10);          *)
(* threshold Rstar; the axis pressure datum Pi0; the radius ratios xgood,   *)
(* xv, xtail (Xgood = XR xgood, Xv = XR xv, Xtail = XR xtail, Xb = e^3      *)
(* Xtail) and the reserved intervals I_j = (XR al j, XR be j), j = 1..4;    *)
(* for every XR >= Rstar the constants cpatch XR, cinf XR and the pair      *)
(* (Fo XR, Uo XR) (Fo = Eo / sqrt(2X)).  Clauses, in order: parameters;     *)
(* interval order; Pi0 smooth, analytic on one complex neighbourhood of     *)
(* [-1,1], even, Pi0 <= -(5/2) Pstar^2 f^2 and eta Pi0' > 0; then for each  *)
(* XR: constants, smoothness on (0,oo) x [-1,1] of the pair and of its five *)
(* cumulative integrals (needed by Lemma 4.4), Eo > 0, integrability, the   *)
(* pressure datum (4.31) independent of XR, (i) the reference pair for      *)
(* x <= 1, (ii) the four intervals, U = M = J = 0 beyond Xv, the four       *)
(* moment identities, (iii) the relaxed cone on [e^-5 XR, e^(1/2) Xtail]    *)
(* and the admissible cone on [Xgood, e^(1/2) Xtail] with a positive        *)
(* minimum mu of each gap, and the heat exterior beyond Xb.  The physical   *)
(* statements about K in (iii) are properties of the heat factor alone      *)
(* (Lemma A.6) and are not repeated.                                         *)
(* ========================================================================= *)

let ns_bp_outer = new_definition
 `ns_bp_outer h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail
              (al:num->real) (be:num->real) (cpatch:real->real) (cinf:real->real)
              (Fo:real->real^2->real^1) (Uo:real->real^2->real^1) <=>
   &0 < Md /\ exp(exp Md + &10) < Pstar /\ &0 < h /\ h < &1 / &100 /\ h < lam /\
   h < exp(--(exp Md + &10)) /\ &0 < Rstar /\
   &1 < xgood /\ xgood < al 1 /\ (!j. 1 <= j /\ j <= 4 ==> al j < be j) /\
   (!j. 1 <= j /\ j <= 3 ==> be j < al (j + 1)) /\ be 4 < xv /\ xv < xtail /\
   (?O. open O /\ (!eta. abs eta <= &1 ==> lift eta IN O) /\
        smooth_map_on O (lift o Pi0 o drop)) /\
   (?Om G. open Om /\ (!eta. abs eta <= &1 ==> Cx eta IN Om) /\ G holomorphic_on Om /\
           (!eta. abs eta <= &1 ==> G(Cx eta) = Cx(Pi0 eta))) /\
   (!eta. abs eta <= &1
          ==> Pi0(--eta) = Pi0 eta /\
              Pi0 eta <= --(&5 / &2 * Pstar pow 2 * inv(&1 + eta pow 2) pow 2)) /\
   (!eta. abs eta <= &1 /\ ~(eta = &0)
          ==> ?D. (Pi0 has_real_derivative D) (atreal eta) /\ &0 < eta * D) /\
   (!XR. Rstar <= XR
     ==> &0 < cpatch XR /\ &0 < cinf XR /\
         (?V. open V /\ {w:real^2 | &0 < w$1 /\ abs(w$2) <= &1} SUBSET V /\
              V SUBSET {w:real^2 | &0 < w$1} /\
              smooth_map_on V (Fo XR) /\ smooth_map_on V (Uo XR) /\
              smooth_map_on V (ns_bp_mmap (ns_momM (Uo XR))) /\
              smooth_map_on V (ns_bp_mmap (ns_momI (Fo XR))) /\
              smooth_map_on V (ns_bp_mmap (ns_momJ (Fo XR) (Uo XR))) /\
              smooth_map_on V (ns_bp_mmap (ns_momS (Fo XR) (Uo XR))) /\
              smooth_map_on V (ns_bp_mmap (ns_momCp (Fo XR)))) /\
         (!X eta. &0 < X /\ abs eta <= &1 ==> &0 < ns_pv (Fo XR) X eta) /\
         (!X eta. &0 <= X /\ abs eta <= &1
                  ==> (\x. ns_pv (Uo XR) x eta) real_integrable_on real_interval[&0,X] /\
                      (\x. ns_profH (Fo XR) x eta) real_integrable_on real_interval[&0,X] /\
                      (\x. ns_pv (Uo XR) x eta * ns_profH (Fo XR) x eta)
                        real_integrable_on real_interval[&0,X] /\
                      (\x. ns_pv (Uo XR) x eta pow 2 - ns_profE (Fo XR) x eta pow 2 / &2)
                        real_integrable_on real_interval[&0,X] /\
                      (\x. ns_pv (Fo XR) x eta pow 2) real_integrable_on real_interval[&0,X]) /\
         (!eta. abs eta <= &1
                ==> (\x. ns_pv (Fo XR) x eta pow 2) real_integrable_on {x | &0 <= x} /\
                    Pi0 eta = --(real_integral {x | &0 <= x} (\x. ns_pv (Fo XR) x eta pow 2))) /\
         (!X eta. &0 < X /\ X <= XR /\ abs eta <= &1
                  ==> ns_pv (Uo XR) X eta = &4 * eta /\
                      ns_profE (Fo XR) X eta =
                      Pstar * inv(&1 + eta pow 2) * (X / XR) rpow (&1 / &10)) /\
         (!j X eta. 1 <= j /\ j <= 4 /\ XR * al j < X /\ X < XR * be j /\ abs eta <= &1
                    ==> ns_pv (Uo XR) X eta = &0 /\
                        (~(j = 2)
                         ==> ns_profE (Fo XR) X eta =
                             cpatch XR * inv(&1 + eta pow 2) * X rpow (--(&1 / &2 + lam)))) /\
         (!X eta. XR * xv <= X /\ abs eta <= &1
                  ==> ns_pv (Uo XR) X eta = &0 /\ ns_momM (Uo XR) X eta = &0 /\
                      ns_momJ (Fo XR) (Uo XR) X eta = &0) /\
         (!eta. abs eta <= &1
                ==> ((\X. ns_momM (Uo XR) X eta) ---> &0) at_posinfinity /\
                    ((\X. ns_momJ (Fo XR) (Uo XR) X eta) ---> &0) at_posinfinity /\
                    ((\X. ns_momS (Fo XR) (Uo XR) X eta) ---> &0) at_posinfinity /\
                    (\X. ns_profH (Fo XR) X eta -
                         sqrt(&2 * X) * cinf XR * X rpow (--(&1 / &2 + h)))
                      real_integrable_on {X | &0 <= X} /\
                    real_integral {X | &0 <= X}
                      (\X. ns_profH (Fo XR) X eta -
                           sqrt(&2 * X) * cinf XR * X rpow (--(&1 / &2 + h))) = &0) /\
         (?mu. &0 < mu /\
            (!X eta. exp(--(&5)) * XR <= X /\ X <= exp(&1 / &2) * XR * xtail /\ abs eta <= &1
                     ==> let a = ns_profa (Fo XR) X eta
                         and bs = ns_profbs (Fo XR) (Uo XR) X eta
                         and p1 = ns_bp_ps1m h (Fo XR) (Uo XR) X eta
                         and p2 = ns_bp_ps2m h (Fo XR) (Uo XR) (ns_bp_press Pi0 (Fo XR)) X eta in
                         mu <= a /\ mu <= (p1 + (--bs / a) * p2) - &2 /\
                         mu <= ns_cone_U (p1 + (--bs / a) * p2) (p2 - (--bs / a) * p1) -
                               (a + bs pow 2 / a)) /\
            (!X eta. XR * xgood <= X /\ X <= exp(&1 / &2) * XR * xtail /\ abs eta <= &1
                     ==> mu <= (ns_profa (Fo XR) X eta +
                                ns_profbs (Fo XR) (Uo XR) X eta pow 2 / ns_profa (Fo XR) X eta) - &2)) /\
         (!X eta. exp(&3) * XR * xtail <= X /\ abs eta <= &1
                  ==> ns_pv (Uo XR) X eta = &0 /\ ns_bp_V0m h (Uo XR) X eta = &0 /\
                      ns_profE (Fo XR) X eta =
                      cinf XR * X rpow (--(&1 / &2 + h)) * ns_heat_H h (&2 * ns_dd eta / X)))`;;

(* ========================================================================= *)
(* The additional outer edge property of Lemma 4.9, for a family as above.  *)
(* For every XR >= Rstar and every leading field (Fp, U, Pi) regular at the *)
(* axis (smooth on a neighbourhood of [0,oo) x [-1,1], F > 0, Pi_X = F^2)   *)
(* that agrees with the family for X >= Xtail, satisfies the four moment    *)
(* identities (4.28) and has the canonical pressure (4.25): its stress T0   *)
(* (regular form) vanishes for X >= Xb; on [e^(1/2) Xtail, Xb) the          *)
(* admissible cone holds with bs = 0, 2 + h < a <= 2 + 2 h, T0_theta > 0    *)
(* and 2 - (a - 2) (T0_z / T0_theta)^2 >= kappao; near Xb the factorization *)
(* (4.32) holds with smooth b_theta, b_z, inf b_theta > 0, together with    *)
(* the derivative bounds (A.51) of Prop A.10.  The backward-integral form   *)
(* of the physical stress, which is how the paper proves T0 = 0 beyond Xb,  *)
(* is not restated.  The stress and the cone are written in the moment form *)
(* (4.16) with the pressure of the field; for a field regular at the axis  *)
(* it equals the axis-integrated stress for X > 0 (Lemma 4.3, NS_BP_BRIDGE *)
(* for abs eta < 1, and by continuity at eta = +-1).                        *)
(* ========================================================================= *)

let ns_bp_outer_edge = new_definition
 `ns_bp_outer_edge h Rstar xtail (cinf:real->real)
                   (Fo:real->real^2->real^1) (Uo:real->real^2->real^1) <=>
   !XR (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     Rstar <= XR /\
     (?V. open V /\ ns_bp_chalf (&0) SUBSET V /\
          smooth_map_on V Fp /\ smooth_map_on V U /\ smooth_map_on V Pi) /\
     (!X eta. &0 <= X /\ abs eta <= &1
              ==> &0 < ns_pv Fp X eta /\ ns_pX Pi X eta = ns_pv Fp X eta pow 2) /\
     (!X eta. XR * xtail <= X /\ abs eta <= &1
              ==> ns_pv Fp X eta = ns_pv (Fo XR) X eta /\ ns_pv U X eta = ns_pv (Uo XR) X eta) /\
     (!eta. abs eta <= &1
            ==> ((\X. ns_momM U X eta) ---> &0) at_posinfinity /\
                ((\X. ns_momJ Fp U X eta) ---> &0) at_posinfinity /\
                ((\X. ns_momS Fp U X eta) ---> &0) at_posinfinity /\
                (\X. ns_profH Fp X eta - sqrt(&2 * X) * cinf XR * X rpow (--(&1 / &2 + h)))
                  real_integrable_on {X | &0 <= X} /\
                real_integral {X | &0 <= X}
                  (\X. ns_profH Fp X eta - sqrt(&2 * X) * cinf XR * X rpow (--(&1 / &2 + h))) = &0) /\
     (!X eta. &0 <= X /\ abs eta <= &1
              ==> (\x. ns_pv Fp x eta pow 2) real_integrable_on {x | X <= x} /\
                  ns_pv Pi X eta = --(real_integral {x | X <= x} (\x. ns_pv Fp x eta pow 2)))
     ==> (!X eta. exp(&3) * XR * xtail <= X /\ abs eta <= &1
                  ==> ns_bp_T0thm h Fp U X eta = &0 /\ ns_bp_T0zm h Fp U Pi X eta = &0) /\
         (?kappao. &0 < kappao /\
            !X eta. exp(&1 / &2) * XR * xtail <= X /\ X < exp(&3) * XR * xtail /\ abs eta <= &1
                    ==> ns_bp_admm h Fp U Pi X eta /\ ns_profbs Fp U X eta = &0 /\
                        &2 + h < ns_profa Fp X eta /\ ns_profa Fp X eta <= &2 + &2 * h /\
                        &0 < ns_bp_T0thm h Fp U X eta /\
                        kappao <= &2 - (ns_profa Fp X eta - &2) *
                                       (ns_bp_T0zm h Fp U Pi X eta / ns_bp_T0thm h Fp U X eta) pow 2) /\
         (?eps c (bth:real^2->real^1) (bz:real^2->real^1).
            &0 < eps /\ eps < &1 /\ &0 < c /\
            (?W. open W /\ ns_bp_cstrip (&0) eps SUBSET W /\
                 smooth_map_on W bth /\ smooth_map_on W bz) /\
            (!y eta. &0 <= y /\ y <= eps /\ abs eta <= &1 ==> c <= drop(bth(vector[y; eta]))) /\
            (!X eta. exp(&3) * XR * xtail * exp(--eps) <= X /\ X < exp(&3) * XR * xtail /\
                     abs eta <= &1
                     ==> ns_bp_T0thm h Fp U X eta =
                         exp(--(&4 / log(exp(&3) * XR * xtail / X) pow 2)) /
                         log(exp(&3) * XR * xtail / X) pow 3 *
                         drop(bth(vector[log(exp(&3) * XR * xtail / X); eta])) /\
                         ns_bp_T0zm h Fp U Pi X eta =
                         exp(--(&4 / log(exp(&3) * XR * xtail / X) pow 2)) *
                         log(exp(&3) * XR * xtail / X) pow 3 *
                         drop(bz(vector[log(exp(&3) * XR * xtail / X); eta]))) /\
            (!l. ALL (\i. 1 <= i /\ i <= 2) l
                 ==> ?C m. !X eta. exp(&3) * XR * xtail * exp(--eps) <= X /\
                                   X < exp(&3) * XR * xtail /\ abs eta < &1
                                   ==> norm(iterated_partial l (ns_bp_T0vecm h Fp U Pi) (vector[X; eta]))
                                       <= C * exp(--(&4 / log(exp(&3) * XR * xtail / X) pow 2)) *
                                          log(exp(&3) * XR * xtail / X) rpow (--(&m))))`;;

(* The explicit flat edge weight of (4.27) / (6.23), ns_flatw, and the edge *)
(* distance ns_delta are the constants of ns_iface46x (loaded above).       *)


(* A pair together with its five cumulative integrals (4.15), as maps of     *)
(* (X, eta), is smooth on V (used by Lemma 4.4(ii) and Steps 2-3).          *)
let ns_bp_msmooth = new_definition
 `ns_bp_msmooth V (Fp:real^2->real^1) (U:real^2->real^1) <=>
    smooth_map_on V Fp /\ smooth_map_on V U /\
    smooth_map_on V (ns_bp_mmap (ns_momM U)) /\ smooth_map_on V (ns_bp_mmap (ns_momI Fp)) /\
    smooth_map_on V (ns_bp_mmap (ns_momJ Fp U)) /\ smooth_map_on V (ns_bp_mmap (ns_momS Fp U)) /\
    smooth_map_on V (ns_bp_mmap (ns_momCp Fp))`;;

(* The terminal collar of the outer profile near Xb = e^3 XR xtail (App A,  *)
(* (A.5), (A.12) and Lemma A.6): on the terminal interval E is the heat      *)
(* profile cinf X^(-1/2-h) H(2 d / X) times f_o(y), y = log(X / (XR xtail)), *)
(* and 1 - f_o = rho_o (1 - sigma((y - 1) / 2)) = exp(-4 / log(Xb / X)^2)    *)
(* times a smooth factor (sigma the flat step (A.5)).  This is the form      *)
(* ns_p55_terminal (fact G2 of ns_p55_base.ml) of the final profile.         *)
let ns_bp_outer_term = new_definition
 `ns_bp_outer_term h Rstar xtail (cinf:real->real) (Fo:real->real^2->real^1) <=>
   !XR. Rstar <= XR
        ==> ?Xt (g:real->real).
              XR * xtail < Xt /\ Xt < exp(&3) * XR * xtail /\
              smooth_map_on (:real^1) (lift o g o drop) /\
              !X eta. Xt <= X /\ X < exp(&3) * XR * xtail /\ abs eta <= &1
                      ==> ns_profE (Fo XR) X eta =
                          cinf XR * X rpow (--(&1 / &2 + h)) * ns_heat_H h (&2 * ns_dd eta / X) *
                          (&1 - exp(--(&4) / log((exp(&3) * XR * xtail) / X) pow 2) * g X)`;;

(* The axis value U(0, eta) = U* = 4 eta + j0, j0 > 0 (App B, (B.1); proof   *)
(* of Prop 4.10) and the uniform analytic collar on [0, Xan] (App B,         *)
(* Prop B.2 joint analyticity, Cor B.6; = ns_p55_uniform_collar, fact G3     *)
(* of ns_p55_base.ml) of the inner profile.                                  *)
let ns_bp_inner_x = new_definition
 `ns_bp_inner_x h Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1) <=>
   (?j0. &0 < j0 /\ !eta. abs eta <= &1 ==> ns_pv Ui (&0) eta = &4 * eta + j0) /\
   ns_p55_uniform_collar h Xan Fi Ui Pii`;;

(* ========================================================================= *)
(* Definitions used by the assembly (kept here so that all HOL definitions   *)
(* of the proof are in f0).                                                  *)
(* ========================================================================= *)

let ns_bp_cut = new_definition
 `ns_bp_cut a b t = smooth_step((b - t) / (b - a))`;;

let ns_bp_star = new_definition
 `ns_bp_star (V:real^2->bool) <=>
    !w s. w IN V /\ s IN real_interval[&0,&1] ==> vector[s * w$1; w$2]:real^2 IN V`;;

let ns_bp_box = new_definition
 `ns_bp_box a b e = {w:real^2 | a < w$1 /\ w$1 < b /\ abs(w$2) < e}`;;

let ns_bp_kcond = new_definition
 `ns_bp_kcond ts vs (r:real^2) <=>
    &0 < r$1 + ts * r$2 /\ (vs - &2) * (r$2 - ts * r$1) pow 2 < &2 * (r$1 + ts * r$2) pow 2`;;

let ns_bp_join = new_definition
 `ns_bp_join a b (f:real^2->real^1) (g:real^2->real^1) =
    \w:real^2. ns_bp_cut a b (w$1) % f w + (&1 - ns_bp_cut a b (w$1)) % g w`;;

let ns_bp_mclose = new_definition
 `ns_bp_mclose k del (F1:real^2->real^1) (U1:real^2->real^1)
                     (F2:real^2->real^1) (U2:real^2->real^1) <=>
    !r w. r <= 1 /\ w IN k
          ==> norm(iterated_partial (REPLICATE r 2)
                     (\w:real^2. lift(ns_profE F2 (w$1) (w$2) - ns_profE F1 (w$1) (w$2))) w)
              <= del /\
              norm(iterated_partial (REPLICATE r 2) (\w:real^2. U2 w - U1 w) w) <= del /\
              norm(iterated_partial (REPLICATE r 2)
                     (\w:real^2. lift(ns_momM U2 (w$1) (w$2) - ns_momM U1 (w$1) (w$2))) w)
              <= del /\
              norm(iterated_partial (REPLICATE r 2)
                     (\w:real^2. lift(ns_momI F2 (w$1) (w$2) - ns_momI F1 (w$1) (w$2))) w)
              <= del /\
              norm(iterated_partial (REPLICATE r 2)
                     (\w:real^2. lift(ns_momJ F2 U2 (w$1) (w$2) - ns_momJ F1 U1 (w$1) (w$2))) w)
              <= del /\
              norm(iterated_partial (REPLICATE r 2)
                     (\w:real^2. lift(ns_momS F2 U2 (w$1) (w$2) - ns_momS F1 U1 (w$1) (w$2))) w)
              <= del /\
              norm(iterated_partial (REPLICATE r 2)
                     (\w:real^2. lift(ns_momCp F2 (w$1) (w$2) - ns_momCp F1 (w$1) (w$2))) w)
              <= del`;;

let ns_bp_inner = new_definition
 `ns_bp_inner h (Pi0:real->real) Pstar Lam C t1 Xan
              (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1) <=>

                   &0 < t1 /\ &4 / Lam < Xan /\
                   Xan < (&110 * (C * Pstar) pow 10) * exp(--(&5)) /\
                   (?V. open V /\
                        ns_bp_cstrip (&0) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) SUBSET V /\
                        smooth_map_on V Fi /\ smooth_map_on V Ui /\ smooth_map_on V Pii /\
                        smooth_map_on V (\w:real^2. lift(ns_profV0X h Ui (w$1) (w$2)))) /\
                   (!X eta. &0 <= X /\ X <= (&110 * (C * Pstar) pow 10) * exp(--(&5)) /\
                            abs eta <= &1
                            ==> &0 < ns_pv Fi X eta /\
                                ns_pv Pii X eta = Pi0 eta + ns_momCp Fi X eta) /\
                   (?Om. open Om /\ (!eta. abs eta <= &1 ==> Cx eta IN Om) /\
                         !X j g. &0 <= X /\ X <= Xan /\
                                 (g = Fi \/ g = Ui \/ g = Pii \/
                                  g = (\w:real^2. lift(ns_profV0X h Ui (w$1) (w$2))))
                                 ==> ?G. G holomorphic_on Om /\
                                         !eta. abs eta < &1
                                               ==> G(Cx eta) =
                                                   Cx(drop(iterated_partial (REPLICATE j 1) g
                                                                            (vector[X; eta])))) /\
                   (!X eta. &0 < X /\ X <= &4 / Lam /\ abs eta <= &1
                            ==> ns_bp_T0thm h Fi Ui X eta = &0 /\
                                ns_bp_T0zm h Fi Ui (ns_bp_press Pi0 Fi) X eta = &0) /\
                   (!X eta. &4 / Lam < X /\ X <= (&110 * (C * Pstar) pow 10) * exp(--(&5)) /\
                            abs eta <= &1
                            ==> ns_bp_relm h Fi Ui (ns_bp_press Pi0 Fi) X eta) /\
                   (!X eta. &4 / Lam < X /\ X <= Xan /\ abs eta <= &1
                            ==> &2 < ns_profa Fi X eta +
                                     ns_profbs Fi Ui X eta pow 2 / ns_profa Fi X eta) /\
                   (?cex. &0 < cex /\
                          !eta. abs eta <= &1
                                ==> &0 < ns_profa Fi (&4 / Lam) eta /\
                                    &2 + cex < ns_profa Fi (&4 / Lam) eta +
                                               ns_profbs Fi Ui (&4 / Lam) eta pow 2 /
                                               ns_profa Fi (&4 / Lam) eta) /\
                   (?eps (ga:real^1->real^1) (Ba:real^2->real^2) c.
                      &0 < eps /\ &4 / Lam * exp eps <= Xan /\ &0 < c /\
                      (?W. open W /\ (!y. &0 <= y /\ y <= eps ==> lift y IN W) /\
                           smooth_map_on W ga) /\
                      &0 < drop(ga(lift(&0))) /\
                      (?W. open W /\ ns_bp_cstrip (&0) eps SUBSET W /\ smooth_map_on W Ba) /\
                      (!eta. abs eta <= &1
                             ==> Ba(vector[&0; eta]) =
                                 ns_pv Fi (&4 / Lam) eta %
                                 vector[ns_profa Fi (&4 / Lam) eta;
                                        --(ns_profbs Fi Ui (&4 / Lam) eta)]) /\
                      (!X eta. &4 / Lam < X /\ X <= &4 / Lam * exp eps /\ abs eta <= &1
                               ==> ns_bp_T0vecm h Fi Ui (ns_bp_press Pi0 Fi) (vector[X; eta]) =
                                   (exp(--(t1 pow 2 / log(X / (&4 / Lam)) pow 2)) *
                                    drop(ga(lift(log(X / (&4 / Lam)))))) %
                                   Ba(vector[log(X / (&4 / Lam)); eta])) /\
                      (!X eta. &4 / Lam < X /\ X <= &4 / Lam * exp eps /\ abs eta <= &1
                               ==> c * exp(--(t1 pow 2 / log(X / (&4 / Lam)) pow 2)) <=
                                   norm(ns_bp_T0vecm h Fi Ui (ns_bp_press Pi0 Fi) (vector[X; eta]))) /\
                      (!l. ALL (\i. 1 <= i /\ i <= 2) l
                           ==> ?C m. !X eta. &4 / Lam < X /\ X <= &4 / Lam * exp eps /\
                                             abs eta < &1
                                             ==> norm(iterated_partial l
                                                          (ns_bp_T0vecm h Fi Ui (ns_bp_press Pi0 Fi))
                                                                       (vector[X; eta])) <=
                                                 C * exp(--(t1 pow 2 / log(X / (&4 / Lam)) pow 2)) *
                                                 log(X / (&4 / Lam)) rpow (--(&m)))) /\
                   (?eps. &0 < eps /\
                          !X eta. ((&110 * (C * Pstar) pow 10) * exp(--(&5))) * exp(--eps) <= X /\
                                  X <= (&110 * (C * Pstar) pow 10) * exp(--(&5)) /\ abs eta <= &1
                                  ==> ns_pv Ui X eta = &4 * eta /\
                                      ns_pv Fi X eta =
                                      ns_pv (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10)) X eta) /\
                   (!eta. abs eta <= &1
                          ==> let XR = &110 * (C * Pstar) pow 10 in
                              let Xh = XR * exp(--(&5)) in
                              ns_momM Ui Xh eta = ns_momM ns_bp_refU Xh eta /\
                              ns_momI Fi Xh eta = ns_momI (ns_bp_refF Pstar XR) Xh eta /\
                              ns_momJ Fi Ui Xh eta = ns_momJ (ns_bp_refF Pstar XR) ns_bp_refU Xh eta /\
                              ns_momS Fi Ui Xh eta = ns_momS (ns_bp_refF Pstar XR) ns_bp_refU Xh eta /\
                              ns_momCp Fi Xh eta = ns_momCp (ns_bp_refF Pstar XR) Xh eta)`;;

let ns_bp_outerXR = new_definition
 `ns_bp_outerXR h lam Pstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
                (cpatch:real->real) (cinf:real->real)
                (Fo:real->real^2->real^1) (Uo:real->real^2->real^1) XR <=>
   &0 < cpatch XR /\ &0 < cinf XR /\
         (?V. open V /\ {w:real^2 | &0 < w$1 /\ abs(w$2) <= &1} SUBSET V /\
              V SUBSET {w:real^2 | &0 < w$1} /\
              smooth_map_on V (Fo XR) /\ smooth_map_on V (Uo XR) /\
              smooth_map_on V (ns_bp_mmap (ns_momM (Uo XR))) /\
              smooth_map_on V (ns_bp_mmap (ns_momI (Fo XR))) /\
              smooth_map_on V (ns_bp_mmap (ns_momJ (Fo XR) (Uo XR))) /\
              smooth_map_on V (ns_bp_mmap (ns_momS (Fo XR) (Uo XR))) /\
              smooth_map_on V (ns_bp_mmap (ns_momCp (Fo XR)))) /\
         (!X eta. &0 < X /\ abs eta <= &1 ==> &0 < ns_pv (Fo XR) X eta) /\
         (!X eta. &0 <= X /\ abs eta <= &1
                  ==> (\x. ns_pv (Uo XR) x eta) real_integrable_on real_interval[&0,X] /\
                      (\x. ns_profH (Fo XR) x eta) real_integrable_on real_interval[&0,X] /\
                      (\x. ns_pv (Uo XR) x eta * ns_profH (Fo XR) x eta)
                        real_integrable_on real_interval[&0,X] /\
                      (\x. ns_pv (Uo XR) x eta pow 2 - ns_profE (Fo XR) x eta pow 2 / &2)
                        real_integrable_on real_interval[&0,X] /\
                      (\x. ns_pv (Fo XR) x eta pow 2) real_integrable_on real_interval[&0,X]) /\
         (!eta. abs eta <= &1
                ==> (\x. ns_pv (Fo XR) x eta pow 2) real_integrable_on {x | &0 <= x} /\
                    Pi0 eta = --(real_integral {x | &0 <= x} (\x. ns_pv (Fo XR) x eta pow 2))) /\
         (!X eta. &0 < X /\ X <= XR /\ abs eta <= &1
                  ==> ns_pv (Uo XR) X eta = &4 * eta /\
                      ns_profE (Fo XR) X eta =
                      Pstar * inv(&1 + eta pow 2) * (X / XR) rpow (&1 / &10)) /\
         (!j X eta. 1 <= j /\ j <= 4 /\ XR * al j < X /\ X < XR * be j /\ abs eta <= &1
                    ==> ns_pv (Uo XR) X eta = &0 /\
                        (~(j = 2)
                         ==> ns_profE (Fo XR) X eta =
                             cpatch XR * inv(&1 + eta pow 2) * X rpow (--(&1 / &2 + lam)))) /\
         (!X eta. XR * xv <= X /\ abs eta <= &1
                  ==> ns_pv (Uo XR) X eta = &0 /\ ns_momM (Uo XR) X eta = &0 /\
                      ns_momJ (Fo XR) (Uo XR) X eta = &0) /\
         (!eta. abs eta <= &1
                ==> ((\X. ns_momM (Uo XR) X eta) ---> &0) at_posinfinity /\
                    ((\X. ns_momJ (Fo XR) (Uo XR) X eta) ---> &0) at_posinfinity /\
                    ((\X. ns_momS (Fo XR) (Uo XR) X eta) ---> &0) at_posinfinity /\
                    (\X. ns_profH (Fo XR) X eta -
                         sqrt(&2 * X) * cinf XR * X rpow (--(&1 / &2 + h)))
                      real_integrable_on {X | &0 <= X} /\
                    real_integral {X | &0 <= X}
                      (\X. ns_profH (Fo XR) X eta -
                           sqrt(&2 * X) * cinf XR * X rpow (--(&1 / &2 + h))) = &0) /\
         (?mu. &0 < mu /\
            (!X eta. exp(--(&5)) * XR <= X /\ X <= exp(&1 / &2) * XR * xtail /\ abs eta <= &1
                     ==> let a = ns_profa (Fo XR) X eta
                         and bs = ns_profbs (Fo XR) (Uo XR) X eta
                         and p1 = ns_bp_ps1m h (Fo XR) (Uo XR) X eta
                         and p2 = ns_bp_ps2m h (Fo XR) (Uo XR) (ns_bp_press Pi0 (Fo XR)) X eta in
                         mu <= a /\ mu <= (p1 + (--bs / a) * p2) - &2 /\
                         mu <= ns_cone_U (p1 + (--bs / a) * p2) (p2 - (--bs / a) * p1) -
                               (a + bs pow 2 / a)) /\
            (!X eta. XR * xgood <= X /\ X <= exp(&1 / &2) * XR * xtail /\ abs eta <= &1
                     ==> mu <= (ns_profa (Fo XR) X eta +
                                ns_profbs (Fo XR) (Uo XR) X eta pow 2 / ns_profa (Fo XR) X eta) - &2)) /\
         (!X eta. exp(&3) * XR * xtail <= X /\ abs eta <= &1
                  ==> ns_pv (Uo XR) X eta = &0 /\ ns_bp_V0m h (Uo XR) X eta = &0 /\
                      ns_profE (Fo XR) X eta =
                      cinf XR * X rpow (--(&1 / &2 + h)) * ns_heat_H h (&2 * ns_dd eta / X))`;;

let ns_bp_fcert = new_definition
 `ns_bp_fcert h (Pi0:real->real) Xq Xm Y1
              (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
              (Fo:real^2->real^1) (Uo:real^2->real^1)
              (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1) <=>
   &0 < Xq /\ Xq < Xm /\ Xm < Y1 /\
   (?d0 W. &0 < d0 /\ open W /\ ns_bp_chalf (--d0) SUBSET W /\
           smooth_map_on W Ff /\ smooth_map_on W Uf /\ smooth_map_on W Pif) /\
   (!w. w$1 < Xm ==> Ff w = Fi w /\ Uf w = Ui w) /\
   (!w. w$1 < Xq ==> Pif w = Pii w) /\
   (!w. Xm <= w$1 ==> Pif w = ns_bp_press Pi0 Ff w) /\
   (!X eta. &0 <= X /\ abs eta <= &1 ==> ns_pv Pif X eta = Pi0 eta + ns_momCp Ff X eta) /\
   (!w. Y1 <= w$1 ==> Ff w = Fo w /\ Uf w = Uo w) /\
   (!X eta. &0 <= X /\ abs eta <= &1 ==> &0 < ns_pv Ff X eta) /\
   (!eta. abs eta <= &1
          ==> ns_momM Uf Y1 eta = ns_momM Uo Y1 eta /\
              ns_momI Ff Y1 eta = ns_momI Fo Y1 eta /\
              ns_momJ Ff Uf Y1 eta = ns_momJ Fo Uo Y1 eta /\
              ns_momS Ff Uf Y1 eta = ns_momS Fo Uo Y1 eta /\
              ns_momCp Ff Y1 eta = ns_momCp Fo Y1 eta) /\
   (!X eta. Xm <= X /\ X <= Y1 /\ abs eta <= &1
            ==> ns_bp_admm h Ff Uf (ns_bp_press Pi0 Ff) X eta)`;;

let ns_bp_ctx = new_definition
 `ns_bp_ctx h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
            (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
            Lam C XR t1 Xan (Fi:real^2->real^1) (Ui:real^2->real^1) (Pii:real^2->real^1)
            Xq Xm Y1 (Ff:real^2->real^1) (Uf:real^2->real^1) (Pif:real^2->real^1) <=>
   ns_bp_outer h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo /\
   ns_bp_outer_edge h Rstar xtail cinf Fo Uo /\
   XR = &110 * (C * Pstar) pow 10 /\ Rstar <= XR /\ &0 < Lam /\
   ns_bp_inner h Pi0 Pstar Lam C t1 Xan Fi Ui Pii /\
   &4 / Lam < Xq /\ Xm < Xan /\ XR * xgood < Y1 /\ Y1 < XR * be 1 /\
   ns_bp_fcert h Pi0 Xq Xm Y1 Fi Ui Pii (Fo XR) (Uo XR) Ff Uf Pif`;;

(* ========================================================================= *)
(* Step 3 (moment repair): bumps, kernels, the E-block moment matrix, the   *)
(* patch property and the repaired pair.                                     *)
(* ========================================================================= *)

(* The moment-repair bumps of Step 3: a smooth bump on (a, b), the five     *)
(* ordered disjoint intervals [lo k, hi k] of (Y0, Y1), and the weighted     *)
(* bump kernels c x^p bump_k(x)^m whose integrals enter the five moments.    *)
let ns_bp_bump = new_definition
 `ns_bp_bump a b x = cutoff_flat(x - a) * cutoff_flat(b - x)`;;

let ns_bp_rlo = new_definition
 `ns_bp_rlo Y0 Y1 k = Y0 + (&2 * &k - &1) * (Y1 - Y0) / &11`;;

let ns_bp_rhi = new_definition
 `ns_bp_rhi Y0 Y1 k = Y0 + (&2 * &k) * (Y1 - Y0) / &11`;;

let ns_bp_rb = new_definition
 `ns_bp_rb Y0 Y1 k x = ns_bp_bump (ns_bp_rlo Y0 Y1 k) (ns_bp_rhi Y0 Y1 k) x`;;

let ns_bp_ker = new_definition
 `ns_bp_ker Y0 Y1 c p k m x = c * x rpow p * ns_bp_rb Y0 Y1 k x pow m`;;

(* The E-block moment matrix of Step 3 (weights x^(1/2), x^(-1/2-lam),     *)
(* x^(-3/2-lam) against the bumps 3, 4, 5), in the form of Lemma A.1        *)
(* (NS_POWER_MOMENT_DET).                                                    *)
let ns_bp_rME = new_definition
 `ns_bp_rME Y0 Y1 lam =
    (lambda i j. real_integral (real_interval[(vector[ns_bp_rlo Y0 Y1 3; ns_bp_rlo Y0 Y1 4;
                                                      ns_bp_rlo Y0 Y1 5]:real^3)$j,
                                              (vector[ns_bp_rhi Y0 Y1 3; ns_bp_rhi Y0 Y1 4;
                                                      ns_bp_rhi Y0 Y1 5]:real^3)$j])
                   (\x. x rpow (vector[&1 / &2; --(&1 / &2 + lam); --(&3 / &2 + lam)]:real^3)$i *
                        ns_bp_rb Y0 Y1 (j + 2) x)):real^3^3`;;

(* The quadratic part of the E block of the repair system in the form of    *)
(* Lemma 4.7: rows 2 and 3 are diagonal, with the bump-square integrals of  *)
(* the S and Cp moments divided by cp; row 1 is zero.                       *)
let ns_bp_rqE = new_definition
 `ns_bp_rqE Y0 Y1 cp =
    (lambda i j l. if j = l /\ i = 2
                   then real_integral (real_interval[ns_bp_rlo Y0 Y1 (j + 2),ns_bp_rhi Y0 Y1 (j + 2)])
                          (ns_bp_ker Y0 Y1 (&1 / &2) (&0) (j + 2) 2) / cp
                   else if j = l /\ i = 3
                   then real_integral (real_interval[ns_bp_rlo Y0 Y1 (j + 2),ns_bp_rhi Y0 Y1 (j + 2)])
                          (ns_bp_ker Y0 Y1 (&1 / &2) (--(&1)) (j + 2) 2) / cp
                   else &0):real^3^3^3`;;

(* The patch property of a pair on (A1, B1): U = 0, E = cp f(eta) X^(-1/2-lam). *)
let ns_bp_rpatch = new_definition
 `ns_bp_rpatch lam cp A1 B1 (F1:real^2->real^1) (U1:real^2->real^1) <=>
   !X eta. A1 < X /\ X < B1 /\ abs eta <= &1
           ==> ns_pv U1 X eta = &0 /\
               ns_profE F1 X eta = cp * inv(&1 + eta pow 2) * X rpow (--(&1 / &2 + lam))`;;

(* The repaired pair of Step 3: U-bumps 1, 2 with coefficients a1, a2, and  *)
(* E-bumps 3, 4, 5 with coefficients f(eta) y_j(eta), f = 1 / (1 + eta^2).  *)
let ns_bp_repU = new_definition
 `ns_bp_repU Y0 Y1 (a1:real->real) (a2:real->real) (U1:real^2->real^1) =
    \w:real^2. U1 w + lift(a1(w$2) * ns_bp_rb Y0 Y1 1 (w$1) + a2(w$2) * ns_bp_rb Y0 Y1 2 (w$1))`;;

let ns_bp_repF = new_definition
 `ns_bp_repF Y0 Y1 (y1:real->real) (y2:real->real) (y3:real->real) (F1:real^2->real^1) =
    \w:real^2. F1 w + lift(inv(&1 + w$2 pow 2) *
                         (y1(w$2) * ns_bp_ker Y0 Y1 (inv(sqrt(&2))) (--(&1 / &2)) 3 1 (w$1) +
                          y2(w$2) * ns_bp_ker Y0 Y1 (inv(sqrt(&2))) (--(&1 / &2)) 4 1 (w$1) +
                          y3(w$2) * ns_bp_ker Y0 Y1 (inv(sqrt(&2))) (--(&1 / &2)) 5 1 (w$1)))`;;

(* A common bound for the integrals over [0, X] of the repair kernels. *)
let ns_bp_rK = new_definition
 `ns_bp_rK cp lam Y0 Y1 =
    (abs(&1) * (Y0 rpow &0 + Y1 rpow &0) * Y1) +
    (abs(sqrt(&2)) * (Y0 rpow (&1 / &2) + Y1 rpow (&1 / &2)) * Y1) +
    (abs(sqrt(&2) * cp) * (Y0 rpow (--lam) + Y1 rpow (--lam)) * Y1) +
    (abs cp * (Y0 rpow (--(&1 / &2 + lam)) + Y1 rpow (--(&1 / &2 + lam))) * Y1) +
    (abs(&1 / &2) * (Y0 rpow &0 + Y1 rpow &0) * Y1) +
    (abs cp * (Y0 rpow (--(&3 / &2 + lam)) + Y1 rpow (--(&3 / &2 + lam))) * Y1) +
    (abs(&1 / &2) * (Y0 rpow (--(&1)) + Y1 rpow (--(&1))) * Y1)`;;

