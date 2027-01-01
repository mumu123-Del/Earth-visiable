(* ========================================================================= *)
(* Unit ns_p55_base: definitions of the Proposition 5.5 layer (paper       *)
(* "Correcting the base flow to every order").                              *)
(* Definitions only.                                                         *)
(*                                                                           *)
(* Conventions.  h is the exponent of (4.1), A = 1/2 + h, D = 1/2 - h,      *)
(* lambda_n = 2 n h.  Profiles are maps real^2 -> real^1 of w = (X, eta),   *)
(* as in ns_profiles; ns_pv, ns_pX, ns_peta are value, X- and eta-partial.  *)
(* The azimuthal profile is Fp = phi / C (E = sqrt(2X) Fp), so the factor   *)
(* C of (5.1), (5.3), (5.5) and (5.9) disappears.  The operators T_b, Z_b   *)
(* of (4.2) are ns_Tb, ns_Zb of ns_similarity.  Order-n sequences are maps  *)
(* num -> profile: Fs (azimuthal Fp_n), Us (axial U_n), Ps (pressure Pi_n); *)
(* index 0 is the leading profile of Theorem 4.6.  V_n and F_n are derived  *)
(* from U_n through (5.2) and F_n = X A_X(U_n).  Radial integrals in the    *)
(* variable R = sqrt(2X) of (5.9)-(5.11) are written in X (R dR = dX).      *)
(* ========================================================================= *)

needs "src/ns_base_iface.ml";;
needs "src/ns_param_avg.ml";;
needs "src/ns_jet_bounds.ml";;
needs "src/ns_time_ext.ml";;
needs "src/ns_vcalc.ml";;
needs "src/ns_scaling.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Order-n coefficient system (5.1)-(5.7).                                   *)
(* ------------------------------------------------------------------------- *)

(* lambda_n = 2 n h. *)
let ns_p55_lam = new_definition
 `ns_p55_lam h n = &2 * &n * h`;;

(* Second X-derivative of a profile. *)
let ns_p55_pXX = new_definition
 `ns_p55_pXX (f:real^2->real^1) X eta =
    drop(partial_derivative 1 (partial_derivative 1 f) (vector[X; eta]))`;;

(* (5.2): V_n / X = (2 eta U_n - 2 eta (D + lambda_n) A_X(U_n)              *)
(*                    - d d_eta A_X(U_n)) / L; for n = 0 it is ns_profV0X.   *)
let ns_p55_V0X = new_definition
 `ns_p55_V0X h n (u:real^2->real^1) X eta =
    (&2 * eta * ns_pv u X eta -
     &2 * eta * ((&1 / &2 - h) + ns_p55_lam h n) * ns_avg u X eta -
     ns_dd eta * ns_avg_eta u X eta) / ns_Lh h eta`;;

(* The profiles V_n / X, V_n = X (V_n / X) and F_n / X = A_X(U_n).           *)
let ns_p55_V0Xm = new_definition
 `ns_p55_V0Xm h n (u:real^2->real^1) (w:real^2) =
    lift(ns_p55_V0X h n u (w$1) (w$2))`;;

let ns_p55_Vm = new_definition
 `ns_p55_Vm h n (u:real^2->real^1) (w:real^2) =
    lift(w$1 * ns_p55_V0X h n u (w$1) (w$2))`;;

let ns_p55_avgm = new_definition
 `ns_p55_avgm (u:real^2->real^1) (w:real^2) = lift(ns_avg u (w$1) (w$2))`;;

(* Z^[2]_a f = Z_(a - D) (Z_a f), for an index a that includes lambda_n.     *)
let ns_p55_Z2 = new_definition
 `ns_p55_Z2 h a (f:real^2->real^1) (w:real^2) =
    ns_Zb h (a - (&1 / &2 - h)) (\w. lift(ns_Zb h a f w)) w`;;

(* The angular residual coefficient of (5.9), divided by R = sqrt(2X):      *)
(* r_theta,n = R rth_n, with b = -A - 1/2; rth_n = 0 is (5.3).  The         *)
(* transport term V_i (Fp_j' + Fp_j / X) is written V_i/X (X Fp_j' + Fp_j). *)
(* Negative indices mean zero.                                              *)
let ns_p55_rth = new_definition
 `ns_p55_rth h (Fs:num->real^2->real^1) (Us:num->real^2->real^1) n X eta =
    ns_Tb h (--(&1 + h) + ns_p55_lam h n) (Fs n) (vector[X; eta]) +
    sum(0..n) (\i. ns_p55_V0X h i (Us i) X eta *
                   (X * ns_pX (Fs (n - i)) X eta + ns_pv (Fs (n - i)) X eta) +
                   ns_pv (Us i) X eta *
                   ns_Zb h (--(&1 + h) + ns_p55_lam h (n - i)) (Fs (n - i))
                         (vector[X; eta])) -
    &2 * (X * ns_p55_pXX (Fs n) X eta + &2 * ns_pX (Fs n) X eta) -
    (if n = 0 then &0
     else ns_p55_Z2 h (--(&1 + h) + ns_p55_lam h (n - 1)) (Fs (n - 1)) (vector[X; eta]))`;;

(* The axial residual coefficient r_z,n of (5.9), c = -A; rz_n = 0 is (5.4). *)
let ns_p55_rz = new_definition
 `ns_p55_rz h (Us:num->real^2->real^1) (Ps:num->real^2->real^1) n X eta =
    ns_Tb h (--(&1 / &2 + h) + ns_p55_lam h n) (Us n) (vector[X; eta]) +
    sum(0..n) (\i. ns_p55_V0X h i (Us i) X eta * X * ns_pX (Us (n - i)) X eta +
                   ns_pv (Us i) X eta *
                   ns_Zb h (--(&1 / &2 + h) + ns_p55_lam h (n - i)) (Us (n - i))
                         (vector[X; eta])) +
    ns_Zb h (--(&1 + &2 * h) + ns_p55_lam h n) (Ps n) (vector[X; eta]) -
    &2 * (X * ns_p55_pXX (Us n) X eta + ns_pX (Us n) X eta) -
    (if n = 0 then &0
     else ns_p55_Z2 h (--(&1 / &2 + h) + ns_p55_lam h (n - 1)) (Us (n - 1)) (vector[X; eta]))`;;

(* (5.6) divided by X: omega_k = Omega_k / X, regular at the axis since      *)
(* V_j = X (V_j / X), T_b (X g) = X T_(b-1) g and Z_b (X g) = X Z_(b-1) g.   *)
let ns_p55_omega = new_definition
 `ns_p55_omega h (Us:num->real^2->real^1) k X eta =
    ns_Tb h (ns_p55_lam h k - &1) (ns_p55_V0Xm h k (Us k)) (vector[X; eta]) +
    sum(0..k) (\i. ns_p55_V0X h i (Us i) X eta *
                   (ns_pX (ns_p55_Vm h (k - i) (Us (k - i))) X eta -
                    ns_p55_V0X h (k - i) (Us (k - i)) X eta / &2) +
                   ns_pv (Us i) X eta *
                   ns_Zb h (ns_p55_lam h (k - i) - &1) (ns_p55_V0Xm h (k - i) (Us (k - i)))
                         (vector[X; eta])) -
    &2 * ns_p55_pXX (ns_p55_Vm h k (Us k)) X eta -
    (if k = 0 then &0
     else ns_p55_Z2 h (ns_p55_lam h (k - 1) - &1) (ns_p55_V0Xm h (k - 1) (Us (k - 1)))
                    (vector[X; eta]))`;;

(* (5.5): Pi_n' = sum_(i+j=n) Fp_i Fp_j - Omega_(n-1) / (2X).                *)
let ns_p55_prhs = new_definition
 `ns_p55_prhs h (Fs:num->real^2->real^1) (Us:num->real^2->real^1) n X eta =
    sum(0..n) (\i. ns_pv (Fs i) X eta * ns_pv (Fs (n - i)) X eta) -
    (if n = 0 then &0 else ns_p55_omega h Us (n - 1) X eta / &2)`;;

(* ------------------------------------------------------------------------- *)
(* The stresses (5.9) and the moments (5.10)-(5.11).                         *)
(* ------------------------------------------------------------------------- *)

(* T_n,theta = -R^-2 int_0^R rho^2 r_theta,n = -X^-1 int_0^X x rth_n dx and  *)
(* T_n,z = -R^-1 int_0^R rho r_z,n = -(2X)^(-1/2) int_0^X rz_n dx.           *)
let ns_p55_Tth = new_definition
 `ns_p55_Tth h (Fs:num->real^2->real^1) (Us:num->real^2->real^1) n X eta =
    --(real_integral (real_interval[&0,X]) (\x. x * ns_p55_rth h Fs Us n x eta)) / X`;;

let ns_p55_Tz = new_definition
 `ns_p55_Tz h (Us:num->real^2->real^1) (Ps:num->real^2->real^1) n X eta =
    --(real_integral (real_interval[&0,X]) (\x. ns_p55_rz h Us Ps n x eta)) /
    sqrt(&2 * X)`;;

let ns_p55_Tthm = new_definition
 `ns_p55_Tthm h (Fs:num->real^2->real^1) (Us:num->real^2->real^1) n (w:real^2) =
    lift(ns_p55_Tth h Fs Us n (w$1) (w$2))`;;

let ns_p55_Tzm = new_definition
 `ns_p55_Tzm h (Us:num->real^2->real^1) (Ps:num->real^2->real^1) n (w:real^2) =
    lift(ns_p55_Tz h Us Ps n (w$1) (w$2))`;;

(* (5.10)-(5.11) in X: m1 = int U_n, m2 = int R^2 E_n dR = int 2X Fp_n,      *)
(* m3 = int d_X Pi_n, m4 = int sum U_i 2X Fp_j, m5 = int (sum U_i U_j -      *)
(* X d_X Pi_n), all over X >= 0.                                             *)
let ns_p55_mom1 = new_definition
 `ns_p55_mom1 (Us:num->real^2->real^1) n eta =
    real_integral {x | &0 <= x} (\x. ns_pv (Us n) x eta)`;;

let ns_p55_mom2 = new_definition
 `ns_p55_mom2 (Fs:num->real^2->real^1) n eta =
    real_integral {x | &0 <= x} (\x. &2 * x * ns_pv (Fs n) x eta)`;;

let ns_p55_mom3 = new_definition
 `ns_p55_mom3 (Ps:num->real^2->real^1) n eta =
    real_integral {x | &0 <= x} (\x. ns_pX (Ps n) x eta)`;;

let ns_p55_mom4 = new_definition
 `ns_p55_mom4 (Fs:num->real^2->real^1) (Us:num->real^2->real^1) n eta =
    real_integral {x | &0 <= x}
      (\x. sum(0..n) (\i. ns_pv (Us i) x eta * &2 * x * ns_pv (Fs (n - i)) x eta))`;;

let ns_p55_mom5 = new_definition
 `ns_p55_mom5 (Us:num->real^2->real^1) (Ps:num->real^2->real^1) n eta =
    real_integral {x | &0 <= x}
      (\x. sum(0..n) (\i. ns_pv (Us i) x eta * ns_pv (Us (n - i)) x eta) -
           x * ns_pX (Ps n) x eta)`;;

(* ------------------------------------------------------------------------- *)
(* Physical coefficients (5.1) and vector potentials (5.27), at a space-time *)
(* point z with q = ns_qq h z, X = ns_XX h z, eta = ns_eta h z:              *)
(*   A_n = (1/2) q^(-A + lambda_n) (F_n / X) (-x2, x1, 0)    potential      *)
(*   B_n = u_theta,n e_theta = q^(-A - 1/2 + lambda_n) Fp_n (-x2, x1, 0)    *)
(*   umer_n = u_r,n e_r + u_z,n e_z = (x1 al, x2 al, ga), al = (1/2)         *)
(*            q^(lambda_n - 1) V_n / X, ga = q^(-A + lambda_n) U_n           *)
(*   p_n = q^(-2A + lambda_n) Pi_n,  Sth_n, Sz_n = q^(-A - 1/2 + lambda_n)  *)
(*   times the stress profiles T_n,theta, T_n,z of (5.9).                   *)
(* ------------------------------------------------------------------------- *)

let ns_p55_A = new_definition
 `ns_p55_A h (Us:num->real^2->real^1) n (z:real^(3,1)finite_sum) =
    (&1 / &2 * ns_qq h z rpow (--(&1 / &2 + h) + ns_p55_lam h n) *
     ns_avg (Us n) (ns_XX h z) (ns_eta h z)) %
    vector[--(fstcart z$2); fstcart z$1; &0]:real^3`;;

let ns_p55_B = new_definition
 `ns_p55_B h (Fs:num->real^2->real^1) n (z:real^(3,1)finite_sum) =
    (ns_qq h z rpow (--(&1 + h) + ns_p55_lam h n) * drop(Fs n (ns_sim_map h z))) %
    vector[--(fstcart z$2); fstcart z$1; &0]:real^3`;;

let ns_p55_umer = new_definition
 `ns_p55_umer h (Us:num->real^2->real^1) n (z:real^(3,1)finite_sum) =
    vector[fstcart z$1 * (&1 / &2 * ns_qq h z rpow (ns_p55_lam h n - &1) *
                          ns_p55_V0X h n (Us n) (ns_XX h z) (ns_eta h z));
           fstcart z$2 * (&1 / &2 * ns_qq h z rpow (ns_p55_lam h n - &1) *
                          ns_p55_V0X h n (Us n) (ns_XX h z) (ns_eta h z));
           ns_qq h z rpow (--(&1 / &2 + h) + ns_p55_lam h n) * drop(Us n (ns_sim_map h z))]:real^3`;;

let ns_p55_p = new_definition
 `ns_p55_p h (Ps:num->real^2->real^1) n (z:real^(3,1)finite_sum) =
    lift(ns_qq h z rpow (--(&1 + &2 * h) + ns_p55_lam h n) * drop(Ps n (ns_sim_map h z)))`;;

let ns_p55_Sth = new_definition
 `ns_p55_Sth h (Fs:num->real^2->real^1) (Us:num->real^2->real^1) n (z:real^(3,1)finite_sum) =
    lift(ns_qq h z rpow (--(&1 + h) + ns_p55_lam h n) *
         ns_p55_Tth h Fs Us n (ns_XX h z) (ns_eta h z))`;;

let ns_p55_Sz = new_definition
 `ns_p55_Sz h (Us:num->real^2->real^1) (Ps:num->real^2->real^1) n (z:real^(3,1)finite_sum) =
    lift(ns_qq h z rpow (--(&1 + h) + ns_p55_lam h n) *
         ns_p55_Tz h Us Ps n (ns_XX h z) (ns_eta h z))`;;

(* (5.24): F_slow(u, p, T) = R(u, p) + (d_r + 2/r) T_theta e_theta +         *)
(* (d_r + 1/r) T_z e_z, for the velocity u = curl AA + BB.  At the axis     *)
(* ns_stress_div is 0 (division by zero), so this is the plain residual.   *)
let ns_p55_Fslow = new_definition
 `ns_p55_Fslow (AA:real^(3,1)finite_sum->real^3) (BB:real^(3,1)finite_sum->real^3)
               (pp:real^(3,1)finite_sum->real^1) (Tt:real^(3,1)finite_sum->real^1)
               (Tw:real^(3,1)finite_sum->real^1) (z:real^(3,1)finite_sum) =
    ns_residual (&1) (\z. ns_curl AA z + BB z) pp z - ns_stress_div Tt Tw z`;;

(* ------------------------------------------------------------------------- *)
(* The cutoff of Lemma 5.4 (equal to 1 on (-oo, 1/2], 0 on [1, oo)) and the  *)
(* locally finite cutoff sums of (5.34): sum over j >= 1 of chi(a_j q) Z_j. *)
(* ------------------------------------------------------------------------- *)

let ns_p55_chi = new_definition
 `ns_p55_chi s = smooth_step(&2 - &2 * s)`;;

let ns_p55_cutsum = new_definition
 `ns_p55_cutsum h (a:num->real) (Z:num->real^(3,1)finite_sum->real^N)
                (z:real^(3,1)finite_sum) =
    vsum {j | 1 <= j /\ a j * ns_qq h z < &1} (\j. ns_p55_chi(a j * ns_qq h z) % Z j z)`;;

(* ------------------------------------------------------------------------- *)
(* Properties of the leading profile used by Section 5 but absent from the   *)
(* statement ns_leading_profiles of Theorem 4.6 (ns_iface46x.ml adds them to *)
(* that statement).                                                          *)
(* ------------------------------------------------------------------------- *)

(* Uniform holomorphic collar: the analytic collar of Theorem 4.6(i) with   *)
(* the eta-extensions bounded uniformly in X on [0, Xan] (Prop B.2, Cor B.6; *)
(* Lean SlowRecursion.Regular asks joint smoothness of the extension).      *)
let ns_p55_uniform_collar = new_definition
 `ns_p55_uniform_collar h Xan (Fp:real^2->real^1) (U:real^2->real^1)
                        (Pi:real^2->real^1) <=>
    ?Om. open Om /\ (!eta. abs eta <= &1 ==> Cx eta IN Om) /\
         !j (g:real^2->real^1).
           (g = Fp \/ g = U \/ g = Pi \/ g = (\w:real^2. lift(ns_profV0X h U (w$1) (w$2))))
           ==> ?(G:real->complex->complex) B.
                 !X. &0 <= X /\ X <= Xan
                     ==> G X holomorphic_on Om /\
                         (!zz. zz IN Om ==> norm(G X zz) <= B) /\
                         !eta. abs eta < &1
                               ==> G X (Cx eta) =
                                   Cx(drop(iterated_partial (REPLICATE j 1) g (vector[X; eta])))`;;

(* Terminal collar (A.12), (A.48)-(A.51): near Xb the azimuthal profile is   *)
(* the heat profile times f_o, 1 - f_o = exp(-4 / delta_b^2) times a smooth  *)
(* factor, delta_b = log(Xb / X), and |T0| >= c exp(-4 / delta_b^2).         *)
let ns_p55_terminal = new_definition
 `ns_p55_terminal h Xa Xb cinf (Fp:real^2->real^1) (U:real^2->real^1)
                  (Pi:real^2->real^1) <=>
    ?Xt (g:real->real) c.
      Xa < Xt /\ Xt < Xb /\ &0 < c /\ smooth_map_on (:real^1) (lift o g o drop) /\
      !X eta. Xt <= X /\ X < Xb /\ abs eta < &1
              ==> ns_profE Fp X eta =
                  cinf * X rpow (--(&1 / &2 + h)) * ns_heat_H h (&2 * ns_dd eta / X) *
                  (&1 - exp(--(&4) / log(Xb / X) pow 2) * g X) /\
                  c * exp(--(&4) / log(Xb / X) pow 2) <=
                  sqrt(ns_profT0th h Fp U X eta pow 2 + ns_profT0z h Fp U Pi X eta pow 2)`;;

(* ------------------------------------------------------------------------- *)
(* The order-n conclusions of Lemmas 5.1 and 5.2, as predicates.            *)
(* ------------------------------------------------------------------------- *)

(* Lemma 5.1, built uncut as in the Lean (SlowRecursion.LocalHierarchy): the *)
(* inner hierarchy (Fs, Us, Ps) on the fixed radial interval [0, a^2],       *)
(* a^2 in the analytic collar (Xa, Xan]: smooth up to the axis, each radial  *)
(* derivative holomorphic in eta near [-1,1], zero axis traces, and the      *)
(* order-n equations (5.3), (5.4), (5.5) with sources from the uncut lower   *)
(* orders.                                                                   *)
let ns_p55_inner = new_definition
 `ns_p55_inner h Xa Xan a (Fs:num->real^2->real^1) (Us:num->real^2->real^1)
               (Ps:num->real^2->real^1) <=>
    &0 < a /\ Xa < a pow 2 /\ a pow 2 <= Xan /\
    !n. 1 <= n
        ==> (?V. open V /\ {w:real^2 | &0 <= w$1 /\ w$1 <= a pow 2 /\ abs(w$2) < &1} SUBSET V /\
                 smooth_map_on V (Fs n) /\ smooth_map_on V (Us n) /\ smooth_map_on V (Ps n)) /\
            (!j. ?Om. open Om /\ (!eta. abs eta <= &1 ==> Cx eta IN Om) /\
                      !X (g:real^2->real^1).
                        &0 <= X /\ X <= a pow 2 /\ (g = Fs n \/ g = Us n \/ g = Ps n)
                        ==> ?G. G holomorphic_on Om /\
                                !eta. abs eta < &1
                                      ==> G(Cx eta) =
                                          Cx(drop(iterated_partial (REPLICATE j 1) g
                                                                   (vector[X; eta])))) /\
            (!eta. abs eta < &1
                   ==> ns_pv (Fs n) (&0) eta = &0 /\ ns_pv (Us n) (&0) eta = &0 /\
                       ns_pv (Ps n) (&0) eta = &0) /\
            (!X eta. &0 <= X /\ X <= a pow 2 /\ abs eta < &1
                     ==> ns_p55_rth h Fs Us n X eta = &0 /\ ns_p55_rz h Us Ps n X eta = &0 /\
                         ns_pX (Ps n) X eta = ns_p55_prhs h Fs Us n X eta)`;;

(* Lemma 5.2 at order n (the lower orders being the entries < n of the      *)
(* sequences): smooth across the axis (on a strip X > -d0, as the leading   *)
(* profile in ns_leading_profiles), (5.5) for all X >= 0 ((5.2) is built    *)
(* into ns_p55_V0X), (5.12) moments and support in [0, Xp], agreement with   *)
(* the inner solution (Fi, Ui, Pin) on [0, Xm], (5.18) beyond the patch       *)
(* [p1, p2], zero axis traces, and (5.17) bounds for Fp_n, U_n, Pi_n, V_n/X, *)
(* F_n/X on X >= 0.                                                          *)
let ns_p55_final = new_definition
 `ns_p55_final h p2 Xm Xp (Fi:num->real^2->real^1) (Ui:num->real^2->real^1)
               (Pin:num->real^2->real^1) (Fs:num->real^2->real^1)
               (Us:num->real^2->real^1) (Ps:num->real^2->real^1) n <=>
    (?d0. &0 < d0 /\
          smooth_map_on {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1} (Fs n) /\
          smooth_map_on {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1} (Us n) /\
          smooth_map_on {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1} (Ps n)) /\
    (!X eta. &0 <= X /\ abs eta < &1 ==> ns_pX (Ps n) X eta = ns_p55_prhs h Fs Us n X eta) /\
    (!eta. abs eta < &1
           ==> ns_p55_mom1 Us n eta = &0 /\ ns_p55_mom2 Fs n eta = &0 /\
               ns_p55_mom3 Ps n eta = &0 /\ ns_p55_mom4 Fs Us n eta = &0 /\
               ns_p55_mom5 Us Ps n eta = &0) /\
    (!X eta. Xp <= X /\ abs eta < &1
             ==> ns_pv (Fs n) X eta = &0 /\ ns_pv (Us n) X eta = &0 /\
                 ns_pv (Ps n) X eta = &0 /\ ns_avg (Us n) X eta = &0 /\
                 ns_p55_V0X h n (Us n) X eta = &0) /\
    (!X eta. &0 <= X /\ X <= Xm /\ abs eta < &1
             ==> Fs n (vector[X; eta]) = Fi n (vector[X; eta]) /\
                 Us n (vector[X; eta]) = Ui n (vector[X; eta]) /\
                 Ps n (vector[X; eta]) = Pin n (vector[X; eta])) /\
    (!X eta. p2 <= X /\ abs eta < &1
             ==> ns_pv (Fs n) X eta = &0 /\ ns_pv (Us n) X eta = &0 /\
                 ns_avg (Us n) X eta = &0 /\ ns_p55_V0X h n (Us n) X eta = &0) /\
    (!eta. abs eta < &1
           ==> ns_pv (Fs n) (&0) eta = &0 /\ ns_pv (Us n) (&0) eta = &0 /\
               ns_pv (Ps n) (&0) eta = &0) /\
    (!l. ALL (\i. 1 <= i /\ i <= 2) l
         ==> ?M. !w. &0 <= w$1 /\ abs(w$2) < &1
                     ==> norm(iterated_partial l (Fs n) w) <= M /\
                         norm(iterated_partial l (Us n) w) <= M /\
                         norm(iterated_partial l (Ps n) w) <= M /\
                         norm(iterated_partial l (ns_p55_V0Xm h n (Us n)) w) <= M /\
                         norm(iterated_partial l (ns_p55_avgm (Us n)) w) <= M)`;;

(* The stress conclusions of Lemma 5.2 at order n: smoothness for X > 0,    *)
(* support in [Xm, Xb]                                                     *)
(* (in [Xm, Xp] for n >= 2) and the weighted bound (5.13), written with      *)
(* |T0| (c zeta <= |T0| <= C zeta delta^-m by Theorem 4.6(iv)); for n >= 2   *)
(* without a power of delta.                                                 *)
let ns_p55_fstress = new_definition
 `ns_p55_fstress h Xa Xb (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1)
                 Xm Xp (Fs:num->real^2->real^1) (Us:num->real^2->real^1)
                 (Ps:num->real^2->real^1) n <=>
    smooth_map_on {w:real^2 | &0 < w$1 /\ abs(w$2) < &1} (ns_p55_Tthm h Fs Us n) /\
    smooth_map_on {w:real^2 | &0 < w$1 /\ abs(w$2) < &1} (ns_p55_Tzm h Us Ps n) /\
    (!X eta. &0 <= X /\ abs eta < &1 /\ (X <= Xm \/ Xb <= X)
             ==> ns_p55_Tth h Fs Us n X eta = &0 /\ ns_p55_Tz h Us Ps n X eta = &0) /\
    (2 <= n ==> !X eta. Xp <= X /\ abs eta < &1
                        ==> ns_p55_Tth h Fs Us n X eta = &0 /\ ns_p55_Tz h Us Ps n X eta = &0) /\
    (!l. ALL (\i. 1 <= i /\ i <= 2) l
         ==> ?C N. !X eta. Xa < X /\ X < Xb /\ abs eta < &1
                   ==> norm(iterated_partial l (ns_p55_Tthm h Fs Us n) (vector[X; eta])) +
                       norm(iterated_partial l (ns_p55_Tzm h Us Ps n) (vector[X; eta]))
                       <= C * sqrt(ns_profT0th h Fp U X eta pow 2 +
                                   ns_profT0z h Fp U Pi X eta pow 2) *
                          min (&1) (min (log(X / Xa)) (log(Xb / X))) rpow (--(&N))) /\
    (2 <= n ==> !l. ALL (\i. 1 <= i /\ i <= 2) l
                    ==> ?C. !X eta. Xa < X /\ X < Xb /\ abs eta < &1
                            ==> norm(iterated_partial l (ns_p55_Tthm h Fs Us n) (vector[X; eta])) +
                                norm(iterated_partial l (ns_p55_Tzm h Us Ps n) (vector[X; eta]))
                                <= C * sqrt(ns_profT0th h Fp U X eta pow 2 +
                                            ns_profT0z h Fp U Pi X eta pow 2))`;;

