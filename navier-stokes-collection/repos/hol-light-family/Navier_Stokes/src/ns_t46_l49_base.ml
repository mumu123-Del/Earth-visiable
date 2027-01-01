(* ========================================================================= *)
(* Unit ns_t46_l49_base: the definitions of the proof of Lemma 4.9 (fragment *)
(* f0 of ns_t46_l49), shared by the Lemma 4.9 units ns_t46_l49x (A8, A9,     *)
(* A10, the collar, the heat extension), ns_t46_l49h (Prop A.7), ns_t46_l49r *)
(* (Prop A.4 + Lemma A.5) and the assembly unit ns_t46_l49.                  *)
(* ========================================================================= *)

(* ========================================================================= *)
(* Lemma 4.9 (the outer family with outer edge and terminal collar; paper,   *)
(* Appendix A), NS_LEMMA_4_9 of ns_t46_l49.ml.                               *)
(*   f0: the definitions (this file);                                        *)
(*   the Appendix A components: ns_t46_l49x, ns_t46_l49h, ns_t46_l49r;       *)
(*   f2: the assembly of NS_LEMMA_4_9 from the components (ns_t46_l49.ml).   *)
(*                                                                           *)
(* Route.  The outer family is built from ONE normalized reference profile   *)
(* (Fn, Un) of x = X / XR (Prop A.4 with Lemma A.5): its five totals vanish, *)
(* its pressure datum Pi0 is fixed, it satisfies the cone conditions in      *)
(* normalized form on [e^-5, xc], and beyond xc (inside the last l = -h      *)
(* hold, at least four log units before xtail) it is the explicit power law  *)
(* cex x^(-1/2-h) times the terminal factor f_o of (A.12).  The family at XR *)
(* is the rescaled reference with the heat factor switched on near the tail  *)
(* and three compensating E-bumps placed in the hold (Prop A.7; the paper    *)
(* puts them in I2): every change happens beyond XR xc, where the profile is *)
(* explicit, so the cone there is checked directly and the cone before XR xc *)
(* is the rescaled reference cone.  Beyond e^(1/2) Xtail the family is       *)
(* exactly cinf X^(-1/2-h) H(2d/X) f_o(y), y = log(X / Xtail) (ns_l49_ext),  *)
(* which is all that Lemma A.8, Lemma A.9, Prop A.10 and the collar need.    *)
(* ========================================================================= *)

needs "src/ns_t46_base.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The smooth step sigma of (A.5): exp(-1/t^2) / (exp(-1/t^2) +             *)
(* exp(-1/(1-t)^2)) on (0,1), 0 for t <= 0, 1 for t >= 1 (built from the    *)
(* flat weight ns_bp_flatw 1 t = exp(-1/t^2) for t > 0).  Its flatness rate *)
(* exp(-1/t^2) is the one that gives the factor exp(-4/delta^2) of (4.32),  *)
(* (A.48) and of ns_bp_outer_term; the step smooth_step of ns_cutoff has    *)
(* rate exp(-1/t) and cannot be used for the terminal factor.               *)
(* ------------------------------------------------------------------------- *)

let ns_l49_sig = new_definition
 `ns_l49_sig t = ns_bp_flatw (&1) t / (ns_bp_flatw (&1) t + ns_bp_flatw (&1) (&1 - t))`;;

(* The terminal factor f_o of (A.12) in the tail coordinate y:              *)
(* f_o = 1 - rho psi_o, psi_o(y) = 1 - sigma((y - 1)/2); it equals 1 - rho  *)
(* for y <= 1 and 1 for y >= 3 (the paper's constant extensions).           *)
let ns_l49_fo = new_definition
 `ns_l49_fo rho y = &1 - rho * (&1 - ns_l49_sig((y - &1) / &2))`;;

(* The exterior heat profile with terminal factor, in absolute X:          *)
(* E = cinf X^(-1/2-h) H(2 d / X) f_o(log(X / xt)), xt = Xtail.             *)
let ns_l49_Eext = new_definition
 `ns_l49_Eext h rho cinf xt X eta =
    cinf * X rpow (--(&1 / &2 + h)) * ns_heat_H h (&2 * ns_dd eta / X) *
    ns_l49_fo rho (log(X / xt))`;;

(* ------------------------------------------------------------------------- *)
(* The exterior form of the outer family (output of Prop A.7, input of      *)
(* Lemma A.8, Prop A.10 and of the collar): for every XR >= Rstar, U = 0    *)
(* for X >= Xtail = XR xtail and E = ns_l49_Eext for X >= e^(1/2) Xtail;     *)
(* rho <= h/100 makes f_o'/f_o < h/4 (paper: rho_o = c_o h); Xtail >= 100   *)
(* makes - Z H'(Z) / H(Z) < h/4 on the tail; the amplitude bound           *)
(* E_pow(Xtail) <= rho h (the paper's E is far smaller, (A.17)) bounds the  *)
(* stress ratio T_z / T_theta on the terminal interval, (A.55).             *)
(* ------------------------------------------------------------------------- *)

let ns_l49_ext = new_definition
 `ns_l49_ext h Rstar xtail rho (cinf:real->real)
             (Fo:real->real^2->real^1) (Uo:real->real^2->real^1) <=>
   &0 < h /\ h < &1 / &100 /\ &0 < rho /\ rho <= h / &100 /\
   &0 < xtail /\ &0 < Rstar /\
   !XR. Rstar <= XR
        ==> &0 < cinf XR /\ &100 <= XR * xtail /\
            cinf XR * (XR * xtail) rpow (--(&1 / &2 + h)) <= rho * h /\
            (!X eta. XR * xtail <= X /\ abs eta <= &1 ==> ns_pv (Uo XR) X eta = &0) /\
            (!X eta. exp(&1 / &2) * XR * xtail <= X /\ abs eta <= &1
                     ==> ns_profE (Fo XR) X eta =
                         ns_l49_Eext h rho (cinf XR) (XR * xtail) X eta)`;;

(* ------------------------------------------------------------------------- *)
(* The normalized reference profile (output of Prop A.4 with Lemma A.5,     *)
(* input of Prop A.7), as a pair (Fn, Un) of x = X / XR, E = sqrt(2x) Fn.    *)
(* Clauses, in order: the parameter order (A.6) and the interval order of  *)
(* Lemma 4.8 (ii) (as in ns_bp_outer); xv <= xc <= e^-4 xtail (the          *)
(* explicit exterior starts inside the last hold); amplitudes c1 (patches), *)
(* cex (exterior power), rho (terminal factor) and the amplitude bound at  *)
(* xc; the pressure datum Pi0 of Lemma A.5 (smooth, holomorphic near        *)
(* [-1,1], even, Pi0 <= -(5/2) Pstar^2 f^2, eta Pi0' > 0); smoothness of    *)
(* the pair and its five cumulative integrals, and integrability of their   *)
(* integrands on every [0, x], for x > 0 and abs eta < 1 + e (a product     *)
(* neighbourhood of the closed strip, so that rescaling and editing keep   *)
(* the integrals meaningful near eta = +-1); E > 0;                         *)
(* Pi0 = - int_0^oo Fn^2; (A.7) for x <= 1; the four patches                *)
(* (U = 0, E = c1 f x^(-1/2-lam), all four unedited); U = 0 beyond xv for   *)
(* every eta and M = J = 0 there; S(oo) = 0 and the renormalized angular    *)
(* identity (A.8); the explicit exterior beyond xc, for every eta (E is     *)
(* independent of eta there); and the cone in normalized form on            *)
(* [e^-5, xc]: with                                                          *)
(* p1 = x Qs / L, p2 = x Ns / (L E) and w = p2 / p1 the large-ps1 test of   *)
(* Lemma 4.5 (A.24) holds with margin c0, a, bs, w are bounded, and         *)
(* vs - 2 >= c0 on [xgood, xc] (the paper's Prop A.4 cone, Section A.5).    *)
(* For the rescaled pair at XR the quantities a, bs are those at x = X/XR   *)
(* and ps1, ps2 are XR times them, so large XR gives ns_bp_outer's cone.    *)
(* ------------------------------------------------------------------------- *)

let ns_l49_ref = new_definition
 `ns_l49_ref h lam Pstar Md (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
             c1 cex rho xc (Fn:real^2->real^1) (Un:real^2->real^1) <=>
   &0 < Md /\ exp(exp Md + &10) < Pstar /\ &0 < h /\ h < &1 / &100 /\ h < lam /\
   h < exp(--(exp Md + &10)) /\
   &1 < xgood /\ xgood < al 1 /\ (!j. 1 <= j /\ j <= 4 ==> al j < be j) /\
   (!j. 1 <= j /\ j <= 3 ==> be j < al (j + 1)) /\ be 4 < xv /\ xv <= xc /\
   xc <= exp(--(&4)) * xtail /\
   &0 < c1 /\ &0 < cex /\ &0 < rho /\ rho <= h / &100 /\
   cex * xc rpow (--(&1 / &2 + h)) <= rho * h /\
   (?O. open O /\ (!eta. abs eta <= &1 ==> lift eta IN O) /\
        smooth_map_on O (lift o Pi0 o drop)) /\
   (?Om G. open Om /\ (!eta. abs eta <= &1 ==> Cx eta IN Om) /\ G holomorphic_on Om /\
           (!eta. abs eta <= &1 ==> G(Cx eta) = Cx(Pi0 eta))) /\
   (!eta. abs eta <= &1
          ==> Pi0(--eta) = Pi0 eta /\
              Pi0 eta <= --(&5 / &2 * Pstar pow 2 * inv(&1 + eta pow 2) pow 2)) /\
   (!eta. abs eta <= &1 /\ ~(eta = &0)
          ==> ?D. (Pi0 has_real_derivative D) (atreal eta) /\ &0 < eta * D) /\
   (?e. &0 < e /\
        ns_bp_msmooth {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e} Fn Un /\
        !x eta. &0 <= x /\ abs eta < &1 + e
            ==> (\t. ns_pv Un t eta) real_integrable_on real_interval[&0,x] /\
                (\t. ns_profH Fn t eta) real_integrable_on real_interval[&0,x] /\
                (\t. ns_pv Un t eta * ns_profH Fn t eta)
                  real_integrable_on real_interval[&0,x] /\
                (\t. ns_pv Un t eta pow 2 - ns_profE Fn t eta pow 2 / &2)
                  real_integrable_on real_interval[&0,x] /\
                (\t. ns_pv Fn t eta pow 2) real_integrable_on real_interval[&0,x]) /\
   (!x eta. &0 < x /\ abs eta <= &1 ==> &0 < ns_pv Fn x eta) /\
   (!eta. abs eta <= &1
          ==> (\t. ns_pv Fn t eta pow 2) real_integrable_on {t | &0 <= t} /\
              Pi0 eta = --(real_integral {t | &0 <= t} (\t. ns_pv Fn t eta pow 2))) /\
   (!x eta. &0 < x /\ x <= &1 /\ abs eta <= &1
            ==> ns_pv Un x eta = &4 * eta /\
                ns_profE Fn x eta = Pstar * inv(&1 + eta pow 2) * x rpow (&1 / &10)) /\
   (!j x eta. 1 <= j /\ j <= 4 /\ al j < x /\ x < be j /\ abs eta <= &1
              ==> ns_pv Un x eta = &0 /\
                  ns_profE Fn x eta = c1 * inv(&1 + eta pow 2) * x rpow (--(&1 / &2 + lam))) /\
   (!x eta. xv <= x ==> ns_pv Un x eta = &0) /\
   (!x eta. xv <= x /\ abs eta <= &1 ==> ns_momM Un x eta = &0 /\ ns_momJ Fn Un x eta = &0) /\
   (!eta. abs eta <= &1
          ==> ((\x. ns_momS Fn Un x eta) ---> &0) at_posinfinity /\
              (\x. ns_profH Fn x eta - sqrt(&2 * x) * cex * x rpow (--(&1 / &2 + h)))
                real_integrable_on {x | &0 <= x} /\
              real_integral {x | &0 <= x}
                (\x. ns_profH Fn x eta - sqrt(&2 * x) * cex * x rpow (--(&1 / &2 + h))) = &0) /\
   (!x eta. xc <= x
            ==> ns_profE Fn x eta =
                cex * x rpow (--(&1 / &2 + h)) * ns_l49_fo rho (log(x / xtail))) /\
   (?c0 Bd. &0 < c0 /\
      !x eta. exp(--(&5)) <= x /\ x <= xc /\ abs eta <= &1
              ==> let a = ns_profa Fn x eta
                  and bs = ns_profbs Fn Un x eta
                  and p1 = ns_bp_ps1m h Fn Un x eta
                  and p2 = ns_bp_ps2m h Fn Un (ns_bp_press Pi0 Fn) x eta in
                  c0 <= p1 /\ c0 <= a /\ abs a <= Bd /\ abs bs <= Bd /\ abs(p2 / p1) <= Bd /\
                  c0 <= a - bs * (p2 / p1) /\
                  c0 <= &2 - (&2 * bs * (p2 / p1) + bs pow 2 / a + (a - &2) * (p2 / p1) pow 2) /\
                  (xgood <= x ==> c0 <= (a + bs pow 2 / a) - &2))`;;

(* ------------------------------------------------------------------------- *)
(* The hypothesis block and the two conclusion blocks of ns_bp_outer_edge,  *)
(* copied verbatim (NS_T46L49_EDGE_EQ of ns_t46_l49 checks the copy):       *)
(* ns_l49_edge_c1 is T0 = 0 beyond Xb (Lemma A.8), ns_l49_edge_c23 the cone  *)
(* on [e^(1/2) Xtail, Xb) and the factorization (4.32) with the bounds      *)
(* (A.51) (Prop A.10, with Lemma A.9).                                       *)
(* ------------------------------------------------------------------------- *)

let ns_l49_edge_hyp = new_definition
 `ns_l49_edge_hyp h Rstar xtail (cinf:real->real)
                  (Fo:real->real^2->real^1) (Uo:real->real^2->real^1)
                  XR (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) <=>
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
                  ns_pv Pi X eta = --(real_integral {x | X <= x} (\x. ns_pv Fp x eta pow 2)))`;;

let ns_l49_edge_c1 = new_definition
 `ns_l49_edge_c1 h XR xtail (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) <=>
   !X eta. exp(&3) * XR * xtail <= X /\ abs eta <= &1
           ==> ns_bp_T0thm h Fp U X eta = &0 /\ ns_bp_T0zm h Fp U Pi X eta = &0`;;

let ns_l49_edge_c23 = new_definition
 `ns_l49_edge_c23 h XR xtail (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) <=>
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

