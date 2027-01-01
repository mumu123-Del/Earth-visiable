(* ========================================================================= *)
(* File ns_m6_base.ml: the shared vocabulary of the comparison lemma on R^3  *)
(* with unrestricted pressure (paper Lemma 10.5, statement                   *)
(* NS_R3_COMPARISON_STATEMENT of ns_r3_iface.ml), proved by a real-variable  *)
(* route.  Definitions only, followed by one sanity lemma on the kernels.    *)
(*                                                                           *)
(* Conventions.  Spatial points x, y, z : real^3.  Scalar fields at a fixed *)
(* time are real^3->real^1 (so smooth_map_on, partial_derivative, integral, *)
(* lnorm apply directly), vector fields real^3->real^3.  Integrals are over *)
(* the whole space (:real^3).  Prefix nsr_ for constants, NSR_ for theorems.*)
(* ========================================================================= *)

needs "src/ns_r3_iface.ml";;
needs "src/ns_energy.ml";;
needs "src/ns_periodic_uniq.ml";;
needs "src/ns_cutoff.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Spatial calculus vocabulary.                                              *)
(* ------------------------------------------------------------------------- *)

(* Test functions: smooth with bounded (hence compact closure) support.     *)
let nsr_test = new_definition
 `nsr_test (f:real^3->real^N) <=>
    smooth_map_on (:real^3) f /\ bounded {x | ~(f x = vec 0)}`;;

(* Divergence, gradient, Laplacian, squared gradient norm of spatial fields. *)
let nsr_div = new_definition
 `nsr_div (V:real^3->real^3) (x:real^3) =
    sum(1..3) (\i. partial_derivative i V x$i)`;;

let nsr_grad = new_definition
 `nsr_grad (f:real^3->real^1) (x:real^3) =
    (lambda k. drop(partial_derivative k f x)):real^3`;;

let nsr_lap = new_definition
 `nsr_lap (f:real^3->real^N) (x:real^3) =
    vsum(1..3) (\j. partial_derivative j (partial_derivative j f) x)`;;

let nsr_gradsq = new_definition
 `nsr_gradsq (f:real^3->real^N) (x:real^3) =
    sum(1..3) (\j. norm(partial_derivative j f x) pow 2)`;;

(* L2 norm of the gradient, the right side of the Sobolev inequality.       *)
let nsr_l2grad = new_definition
 `nsr_l2grad (f:real^3->real^N) =
    sqrt(drop(integral (:real^3) (\x. lift(nsr_gradsq f x))))`;;

(* Convolution of a scalar kernel with a field.                             *)
let nsr_conv = new_definition
 `nsr_conv (k:real^3->real) (f:real^3->real^N) (y:real^3) =
    integral (:real^3) (\x. k(y - x) % f x)`;;

(* ------------------------------------------------------------------------- *)
(* Newtonian kernels.  s = |z|^2 + e^2; for e = 0 and z = 0 every formula   *)
(* below is 0 by the HOL convention x / 0 = 0, so nsr_D (&0) i is the       *)
(* locally integrable kernel d_i N of the Newtonian potential N = c / |z|.  *)
(* The constant c (= 1 / (4 pi)) is defined as the reciprocal of the        *)
(* integral of the approximate identity, so no polar coordinates are used. *)
(* ------------------------------------------------------------------------- *)

let nsr_c = new_definition
 `nsr_c =
    inv(drop(integral (:real^3)
          (\z. lift(&3 / ((&1 + norm z pow 2) pow 2 * sqrt(&1 + norm z pow 2))))))`;;

let nsr_N = new_definition
 `nsr_N e (z:real^3) = nsr_c / sqrt(norm z pow 2 + e pow 2)`;;

let nsr_D = new_definition
 `nsr_D e i (z:real^3) =
    --(nsr_c * z$i) / ((norm z pow 2 + e pow 2) * sqrt(norm z pow 2 + e pow 2))`;;

let nsr_K = new_definition
 `nsr_K e i j (z:real^3) =
    nsr_c * (&3 * z$i * z$j /
             ((norm z pow 2 + e pow 2) pow 2 * sqrt(norm z pow 2 + e pow 2)) -
             (if i = j then &1 else &0) /
             ((norm z pow 2 + e pow 2) * sqrt(norm z pow 2 + e pow 2)))`;;

(* minus the Laplacian of nsr_N e: an approximate identity of integral 1.   *)
let nsr_rhoe = new_definition
 `nsr_rhoe e (z:real^3) =
    &3 * nsr_c * e pow 2 /
    ((norm z pow 2 + e pow 2) pow 2 * sqrt(norm z pow 2 + e pow 2))`;;

(* Regularized second-derivative operator d_i d_j (N_e * phi) and the        *)
(* singular one d_i d_j (N * phi) = (d_i N) * (d_j phi) on tests.  Since     *)
(* N * phi = (-Lap)^(-1) phi, the multiplier of nsr_riesz i j is            *)
(* -xi_i xi_j / |xi|^2: it is exactly the paper's R_i R_j, and the paper's   *)
(* Riesz pressure is pi* = sum_ij nsr_riesz i j g_ij (as a functional).      *)
let nsr_riesz_e = new_definition
 `nsr_riesz_e e i j (phi:real^3->real^1) = nsr_conv (nsr_K e i j) phi`;;

let nsr_riesz = new_definition
 `nsr_riesz i j (phi:real^3->real^1) =
    nsr_conv (nsr_D (&0) i) (partial_derivative j phi)`;;

(* Commutator majorant 4 c |z|^-3 min(L |z|, H).                            *)
let nsr_kappa = new_definition
 `nsr_kappa L H (z:real^3) = &4 * nsr_c * min (L * norm z) H / norm z pow 3`;;

(* ------------------------------------------------------------------------- *)
(* Radial mollifiers for the mean value argument.  theta = N_0 outside the  *)
(* unit ball (theta = c q(|x|^2), q(s) = s^(-1/2) for s >= 1), rho =        *)
(* -Lap theta is supported in the unit ball, and the scaled theta_ep equal  *)
(* N_0 outside the ball of radius ep, so rho_ep - rho_de = Lap(theta_de -   *)
(* theta_ep) with compact support: no 1D ODE and no polar coordinates.      *)
(* ------------------------------------------------------------------------- *)

let nsr_q = new_definition
 `nsr_q s = (&1 - smooth_step(&2 * s - &1)) * &2 +
            smooth_step(&2 * s - &1) * inv(sqrt s)`;;

let nsr_theta = new_definition
 `nsr_theta (x:real^3) = nsr_c * nsr_q(norm x pow 2)`;;

let nsr_rho = new_definition
 `nsr_rho (x:real^3) = --(drop(nsr_lap (\y. lift(nsr_theta y)) x))`;;

let nsr_theta_s = new_definition
 `nsr_theta_s ep (x:real^3) = inv ep * nsr_theta(inv ep % x)`;;

let nsr_rho_s = new_definition
 `nsr_rho_s ep (x:real^3) = inv(ep pow 3) * nsr_rho(inv ep % x)`;;

(* ------------------------------------------------------------------------- *)
(* One cutoff psi_R = smooth_bump R (2R) and its powers: weight psi^8,       *)
(* L6 cutoff psi^4, commutator multiplier psi^2 (the Lean repair).          *)
(* ------------------------------------------------------------------------- *)

let nsr_cut = new_definition
 `nsr_cut R (x:real^3) = smooth_bump R (&2 * R) x`;;

(* Derivative bounds of the cutoff, as chosen constants (their defining     *)
(* properties are lemma NSR_CUT_DERIV_BOUNDS of nsr_kernels.ml):            *)
(* |grad psi_R| <= C1 / R and |Hess psi_R| <= C2 / R^2 (Frobenius norm).     *)
let nsr_C1 = new_definition
 `nsr_C1 = @C. &1 <= C /\
               !R x. &0 < R ==> sqrt(nsr_gradsq (\y. lift(nsr_cut R y)) x) <= C / R`;;

let nsr_C2 = new_definition
 `nsr_C2 = @C. &1 <= C /\
               !R x. &0 < R
                     ==> sqrt(sum(1..3) (\k. nsr_gradsq
                               (partial_derivative k (\y. lift(nsr_cut R y))) x))
                         <= C / R pow 2`;;

(* E_R = int psi^8 |W|^2, A_R = (int psi^8 |grad W|^2)^(1/2),               *)
(* B_R = || psi^4 W ||_6 for a vector field W at a fixed time.              *)
let nsr_energy = new_definition
 `nsr_energy R (W:real^3->real^3) =
    drop(integral (:real^3) (\x. lift(nsr_cut R x pow 8 * norm(W x) pow 2)))`;;

let nsr_diss = new_definition
 `nsr_diss R (W:real^3->real^3) =
    sqrt(drop(integral (:real^3) (\x. lift(nsr_cut R x pow 8 * nsr_gradsq W x))))`;;

let nsr_bl6 = new_definition
 `nsr_bl6 R (W:real^3->real^3) =
    lnorm (:real^3) (&6) (\x. nsr_cut R x pow 4 % W x)`;;

(* The flux test grad(psi^8) . W = div(psi^8 W) when div W = 0.             *)
let nsr_fluxtest = new_definition
 `nsr_fluxtest R (W:real^3->real^3) (x:real^3) =
    lift(sum(1..3) (\k. drop(partial_derivative k (\y. lift(nsr_cut R y pow 8)) x) *
                        W x$k))`;;

(* The pressure flux envelope of the corrected argument (sqrt only):        *)
(* (B^(1/2) + 1) (A / R + R^-2) + R^(-3/2) B.                               *)
let nsr_envelope = new_definition
 `nsr_envelope R A B = (sqrt B + &1) * (A / R + &1 / R pow 2) + B / (R * sqrt R)`;;

(* The difference stress g_ij = v_i v_j - u_i u_j = W_i W_j + W_i U_j +      *)
(* U_i W_j at one time, W = v - u, U = u.                                   *)
let nsr_tensor = new_definition
 `nsr_tensor (W:real^3->real^3) (U:real^3->real^3) i j (x:real^3) =
    W x$i * W x$j + W x$i * U x$j + U x$i * W x$j`;;

(* Classical C-infinity regularity up to the closed slab, as in the        *)
(* hypotheses of NS_R3_COMPARISON_STATEMENT.                                *)
let nsr_regular = new_definition
 `nsr_regular tmax (u:real^3->real->real^3) (p:real^3->real->real) <=>
    (!m i. 1 <= i /\ i <= 3 ==> ns_regular_upto m tmax (\x t. u x t$i)) /\
    (!m. ns_regular_upto m tmax p)`;;

(* ------------------------------------------------------------------------- *)
(* Weak forms used by the pressure identification (space-time fields        *)
(* w x t, pr x t, g i j x t on R^3 x [0,T]).                                *)
(* ------------------------------------------------------------------------- *)

(* div w = 0 tested against scalar tests at every time.                     *)
let nsr_weak_div = new_definition
 `nsr_weak_div tmax (w:real^3->real->real^3) <=>
    !t (phi:real^3->real^1).
      &0 <= t /\ t <= tmax /\ nsr_test phi
      ==> drop(integral (:real^3) (\x. lift(w x t dot nsr_grad phi x))) = &0`;;

(* d/dt <w,Phi> = int pr div Phi + sum_ij int g_ij d_j Phi_i + nu <w, Lap Phi>, *)
(* the momentum equation dw/dt + div g = nu Lap w - grad pr tested against   *)
(* a time-independent test field (one-sided derivatives at 0 and T).        *)
let nsr_weak_ns = new_definition
 `nsr_weak_ns nu tmax (w:real^3->real->real^3) (pr:real^3->real->real)
              (g:num->num->real^3->real->real) <=>
    !(Phi:real^3->real^3) t.
      nsr_test Phi /\ &0 <= t /\ t <= tmax
      ==> ((\s. drop(integral (:real^3) (\x. lift(w x s dot Phi x))))
           has_real_derivative
           (drop(integral (:real^3) (\x. lift(pr x t * nsr_div Phi x))) +
            sum(1..3) (\i. sum(1..3) (\j.
              drop(integral (:real^3)
                     (\x. lift(g i j x t * partial_derivative j Phi x$i))))) +
            nu * drop(integral (:real^3) (\x. lift(w x t dot nsr_lap Phi x)))))
          (atreal t within real_interval[&0,tmax])`;;

(* The Riesz pairing sum_ij int g_ij (nsr_riesz i j psi) of a scalar test.   *)
let nsr_rpair = new_definition
 `nsr_rpair (g:num->num->real^3->real) (psi:real^3->real^1) =
    sum(1..3) (\i. sum(1..3) (\j.
      drop(integral (:real^3) (\x. lift(g i j x * drop(nsr_riesz i j psi x))))))`;;

print_string "NS_M6_DRAFT_F0_LOADED\n";;

(* ========================================================================= *)
(* A sanity lemma on the explicit kernel formulas above: the trace of the    *)
(* second-derivative kernel K_e is minus the approximate identity rho_e,     *)
(* i.e. -Lap N_e = rho_e.                                                    *)
(* ========================================================================= *)

let NSR_K_TRACE_ALG = prove
 (`!a b c e s r c0.
     s = a * a + b * b + c * c + e pow 2 /\ ~(s = &0) /\ ~(r = &0)
     ==> c0 * (&3 * a * a / (s pow 2 * r) - &1 / (s * r)) +
         c0 * (&3 * b * b / (s pow 2 * r) - &1 / (s * r)) +
         c0 * (&3 * c * c / (s pow 2 * r) - &1 / (s * r)) =
         --(&3 * c0 * e pow 2 / (s pow 2 * r))`,
  CONV_TAC REAL_FIELD);;

let NSR_K_TRACE = prove
 (`!e (z:real^3). &0 < e ==> sum(1..3) (\i. nsr_K e i i z) = --(nsr_rhoe e z)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[nsr_K; nsr_rhoe; SUM_3] THEN
  MATCH_MP_TAC NSR_K_TRACE_ALG THEN
  SUBGOAL_THEN `&0 < norm(z:real^3) pow 2 + e pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ &0 < v ==> &0 < x + v`) THEN
    ASM_SIMP_TAC[REAL_POW_LE; NORM_POS_LE; REAL_POW_LT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[SQRT_POS_LT; REAL_LT_IMP_NZ] THEN
  REWRITE_TAC[NORM_POW_2; DOT_3] THEN REAL_ARITH_TAC);;


