type_invention_error := true;;

(* ========================================================================= *)
(* An independent (blind) formalization of the Clay Millennium problem      *)
(* statements (C) and (D), breakdown of Navier-Stokes solutions on R^3 and  *)
(* on R^3/Z^3, written from the official problem description alone:         *)
(*   C. L. Fefferman, Existence and smoothness of the Navier-Stokes          *)
(*   equation, Clay Mathematics Institute, including its errata.             *)
(* Equation numbers (1) to (11) refer to that text.                          *)
(*                                                                           *)
(* Conventions.                                                              *)
(*  - The text fixes n = 3: points of R^3 are x:real^3, times are t:real.    *)
(*  - Fields on R^3 x [0,oo) are curried. A scalar field (the pressure) has  *)
(*    type real^3->real->real, a vector field (velocity, force) has type     *)
(*    real^3->real->real^3, with components u x t$i for i = 1,2,3. HOL       *)
(*    functions are total; the values at times t < 0 are junk and none of    *)
(*    the conditions below looks at them.                                    *)
(*  - Space-time coordinate directions are coded by numbers k <= 3:          *)
(*    k = 1,2,3 is the space coordinate x_k, and k = 0 is the time t         *)
(*    (as in the physics convention x_0 = t).                                *)
(*  - Iterated partial derivatives are indexed by finite sequences w of      *)
(*    directions: ITLIST D [k1;k2;...;kr] h is D k1 (D k2 (... (D kr h))).   *)
(*    For a smooth function the result only depends on how often each        *)
(*    direction occurs in w (symmetry of mixed partials), so quantifying     *)
(*    over all sequences w is the same as quantifying over all multi-indices *)
(*    alpha of the text, with d_x^alpha given by any w that contains         *)
(*    alpha_i copies of i.                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Partial derivatives of functions on R^3.                                  *)
(* clay_blind_has_pd3 i g d x: the partial derivative of g : R^3 -> R in the *)
(* direction e_i = basis i exists at x and equals d, i.e. the function       *)
(* s |-> g(x + s e_i) has (two-sided) derivative d at s = 0.                 *)
(* clay_blind_pd3 i g is that partial derivative as a function. Its value is *)
(* unspecified where the derivative does not exist; it is only ever applied  *)
(* to functions that are required to be smooth, where it is the genuine      *)
(* derivative (the derivative of a real function at a point is unique).      *)
(* ------------------------------------------------------------------------- *)

let clay_blind_has_pd3 = new_definition
 `clay_blind_has_pd3 (i:num) (g:real^3->real) (d:real) (x:real^3) <=>
    ((\s. g(x + s % basis i)) has_real_derivative d) (atreal (&0))`;;

let clay_blind_pd3 = new_definition
 `clay_blind_pd3 (i:num) (g:real^3->real) (x:real^3) =
    @d. clay_blind_has_pd3 i g d x`;;

(* ------------------------------------------------------------------------- *)
(* C-infinity on R^3 (used for the initial data u0): along every finite      *)
(* sequence w of coordinate directions in 1..3 the iterated partial          *)
(* derivative is continuous on R^3, and all its first partial derivatives    *)
(* exist at every point. Hence partial derivatives of all orders exist and   *)
(* are continuous, which is the usual definition of C-infinity(R^3).         *)
(* ------------------------------------------------------------------------- *)

let clay_blind_smooth3 = new_definition
 `clay_blind_smooth3 (g:real^3->real) <=>
    !w. ALL (\i. 1 <= i /\ i <= 3) w
        ==> (lift o ITLIST clay_blind_pd3 w g) continuous_on (:real^3) /\
            (!i x. 1 <= i /\ i <= 3
                   ==> ?d. clay_blind_has_pd3 i (ITLIST clay_blind_pd3 w g) d x)`;;

(* A vector field on R^3 is smooth when its three components are.           *)

let clay_blind_smooth3_field = new_definition
 `clay_blind_smooth3_field (g:real^3->real^3) <=>
    !i. 1 <= i /\ i <= 3 ==> clay_blind_smooth3 (\x. g x$i)`;;

(* The iterated derivative along w of a vector field on R^3, taken           *)
(* componentwise; this is the vector d_x^alpha u0(x) whose Euclidean norm    *)
(* appears in (4).                                                           *)

let clay_blind_vpd3 = new_definition
 `clay_blind_vpd3 (w:num list) (g:real^3->real^3) (x:real^3) =
    (lambda i. ITLIST clay_blind_pd3 w (\y. g y$i) x):real^3`;;

(* Divergence-free vector field on R^3: div u0 = 0 everywhere.               *)

let clay_blind_div_free3 = new_definition
 `clay_blind_div_free3 (g:real^3->real^3) <=>
    !x. sum (1..3) (\i. clay_blind_pd3 i (\y. g y$i) x) = &0`;;

(* ------------------------------------------------------------------------- *)
(* Partial derivatives of functions on R^3 x [0,oo).                         *)
(* clay_blind_has_pd k h d x t, for a point (x,t) with t >= 0:               *)
(*  - k = 0: the time derivative of h at (x,t) exists and equals d. It is    *)
(*    taken within [0,oo), so at t = 0 it is the one-sided derivative from   *)
(*    the right (the only one that makes sense on R^3 x [0,oo)); for t > 0   *)
(*    it is the ordinary two-sided derivative.                               *)
(*  - k = 1,2,3: the partial derivative in x_k, taken in the slice at the    *)
(*    fixed time t (two-sided, also at t = 0).                               *)
(* clay_blind_pd k h is that derivative as a function (unspecified where it  *)
(* does not exist; it is unique where it exists, also at t = 0, since every  *)
(* t >= 0 is a limit point of [0,oo)).                                       *)
(* ------------------------------------------------------------------------- *)

let clay_blind_has_pd = new_definition
 `clay_blind_has_pd (k:num) (h:real^3->real->real) (d:real) (x:real^3) (t:real) <=>
    if k = 0
    then ((\s. h x s) has_real_derivative d) (atreal t within {s | &0 <= s})
    else clay_blind_has_pd3 k (\y. h y t) d x`;;

let clay_blind_pd = new_definition
 `clay_blind_pd (k:num) (h:real^3->real->real) (x:real^3) (t:real) =
    @d. clay_blind_has_pd k h d x t`;;

(* ------------------------------------------------------------------------- *)
(* C-infinity on R^3 x [0,oo), as in (6) and (11). Along every finite        *)
(* sequence w of space-time directions the iterated partial derivative is    *)
(* jointly continuous in (x,t) on the closed set R^3 x [0,oo), and all its   *)
(* first partial derivatives exist at every point of R^3 x [0,oo), the time  *)
(* derivative being one-sided at t = 0.                                      *)
(* Reading of the text: C-infinity up to the boundary t = 0. This is         *)
(* equivalent to (a) h is C-infinity on R^3 x (0,oo) and every partial       *)
(* derivative extends continuously to R^3 x [0,oo), and, by the Seeley       *)
(* extension theorem, to (b) h is the restriction of a C-infinity function   *)
(* on R^3 x R. The continuity is the joint continuity of the uncurried       *)
(* function on the subset (:real^3) PCROSS {lift t | &0 <= t} of             *)
(* real^(3,1)finite_sum, i.e. R^3 x [0,oo).                                  *)
(* ------------------------------------------------------------------------- *)

let clay_blind_smooth = new_definition
 `clay_blind_smooth (h:real^3->real->real) <=>
    !w. ALL (\k. k <= 3) w
        ==> (\z. lift(ITLIST clay_blind_pd w h (fstcart z) (drop(sndcart z))))
              continuous_on ((:real^3) PCROSS {lift t | &0 <= t}) /\
            (!k x t. k <= 3 /\ &0 <= t
                     ==> ?d. clay_blind_has_pd k (ITLIST clay_blind_pd w h) d x t)`;;

(* A vector field on R^3 x [0,oo) is smooth when its three components are.  *)

let clay_blind_smooth_field = new_definition
 `clay_blind_smooth_field (u:real^3->real->real^3) <=>
    !i. 1 <= i /\ i <= 3 ==> clay_blind_smooth (\x t. u x t$i)`;;

(* The iterated derivative along w of a vector field on R^3 x [0,oo), taken  *)
(* componentwise; with w = APPEND a (REPLICATE m 0) it is the vector         *)
(* d_x^alpha d_t^m f(x,t) of (5) and (9).                                    *)

let clay_blind_vpd = new_definition
 `clay_blind_vpd (w:num list) (u:real^3->real->real^3) (x:real^3) (t:real) =
    (lambda i. ITLIST clay_blind_pd w (\y s. u y s$i) x t):real^3`;;

(* ------------------------------------------------------------------------- *)
(* The Navier-Stokes system with viscosity nu and force f, for the unknown   *)
(* velocity u and pressure p, on R^3 x [0,oo) (x in R^3, t >= 0, including   *)
(* t = 0 with the one-sided time derivative, as the text says t >= 0).       *)
(* (1) du_i/dt + sum_j u_j du_i/dx_j = nu Laplacian(u_i) - dp/dx_i + f_i,    *)
(*     for i = 1,2,3, the Laplacian being sum_j d^2/dx_j^2.                  *)
(* (2) div u = sum_i du_i/dx_i = 0.                                          *)
(* (3) u(x,0) = u0(x) for x in R^3.                                          *)
(* ------------------------------------------------------------------------- *)

let clay_blind_momentum = new_definition
 `clay_blind_momentum (nu:real) (f:real^3->real->real^3)
                      (p:real^3->real->real) (u:real^3->real->real^3) <=>
    !x t i. &0 <= t /\ 1 <= i /\ i <= 3
            ==> clay_blind_pd 0 (\y s. u y s$i) x t +
                sum (1..3) (\j. u x t$j * clay_blind_pd j (\y s. u y s$i) x t) =
                nu * sum (1..3) (\j. clay_blind_pd j (clay_blind_pd j (\y s. u y s$i)) x t) -
                clay_blind_pd i p x t + f x t$i`;;

let clay_blind_incompressible = new_definition
 `clay_blind_incompressible (u:real^3->real->real^3) <=>
    !x t. &0 <= t ==> sum (1..3) (\i. clay_blind_pd i (\y s. u y s$i) x t) = &0`;;

let clay_blind_initial_condition = new_definition
 `clay_blind_initial_condition (u0:real^3->real^3) (u:real^3->real->real^3) <=>
    !x. u x (&0) = u0 x`;;

(* ------------------------------------------------------------------------- *)
(* Conditions on the data in the R^3 case.                                   *)
(* (4) |d_x^alpha u0(x)| <= C_alphaK (1 + |x|)^(-K) on R^3, any alpha, K.     *)
(* (5) |d_x^alpha d_t^m f(x,t)| <= C_alphamK (1 + |x| + t)^(-K) on           *)
(*     R^3 x [0,oo), any alpha, m, K.                                        *)
(* |.| is the Euclidean norm (on R^3 for vector-valued quantities). The      *)
(* exponent K ranges over the natural numbers: since 1 + |x| >= 1, a bound   *)
(* for one K implies the bounds for all real exponents up to K, so this is   *)
(* the same as letting K range over all reals (or all positive reals). The   *)
(* constant C may depend on alpha, m and K but not on x or t. The spatial    *)
(* multi-index alpha is given by a sequence a of directions in 1..3 (see     *)
(* Conventions), and d_t^m is the sequence REPLICATE m 0 of m time           *)
(* directions, applied first as in d_x^alpha d_t^m.                          *)
(* ------------------------------------------------------------------------- *)

let clay_blind_initial_decay = new_definition
 `clay_blind_initial_decay (u0:real^3->real^3) <=>
    !a kk. ALL (\i. 1 <= i /\ i <= 3) a
           ==> ?C. !x. norm(clay_blind_vpd3 a u0 x) <= C / ((&1 + norm x) pow kk)`;;

let clay_blind_force_decay = new_definition
 `clay_blind_force_decay (f:real^3->real->real^3) <=>
    !a m kk. ALL (\i. 1 <= i /\ i <= 3) a
             ==> ?C. !x t. &0 <= t
                           ==> norm(clay_blind_vpd (APPEND a (REPLICATE m 0)) f x t)
                               <= C / ((&1 + norm x + t) pow kk)`;;

(* ------------------------------------------------------------------------- *)
(* (7) Bounded energy: there is a constant C with                            *)
(*     integral over R^3 of |u(x,t)|^2 dx < C for all t >= 0.                *)
(* The integral is the Lebesgue integral of the nonnegative function         *)
(* x |-> |u(x,t)|^2. It is required to be finite (absolutely_integrable_on   *)
(* is Lebesgue integrability; for a nonnegative function it is the same as   *)
(* integrable_on) and its value (the HOL integral, which agrees with the     *)
(* Lebesgue integral for such functions) is below C. C is one constant for   *)
(* all t (it may depend on the solution).                                    *)
(* ------------------------------------------------------------------------- *)

let clay_blind_bounded_energy = new_definition
 `clay_blind_bounded_energy (u:real^3->real->real^3) <=>
    ?C. !t. &0 <= t
            ==> (\x. lift(norm(u x t) pow 2)) absolutely_integrable_on (:real^3) /\
                drop(integral (:real^3) (\x. lift(norm(u x t) pow 2))) < C`;;

(* ------------------------------------------------------------------------- *)
(* The periodic setting, e_j = basis j the j-th unit vector of R^3.          *)
(* (8) u0(x + e_j) = u0(x) and f(x + e_j,t) = f(x,t), 1 <= j <= 3, for all   *)
(*     x in R^3 and t >= 0 (f lives on R^3 x [0,oo)).                        *)
(* (9) |d_x^alpha d_t^m f(x,t)| <= C_alphamK (1 + |t|)^(-K) on               *)
(*     R^3 x [0,oo), any alpha, m, K (conventions as for (5)).               *)
(* (10) u(x,t) = u(x + e_j,t) on R^3 x [0,oo), 1 <= j <= 3, together with    *)
(*     the condition p(x + e_j,t) = p(x,t) of the errata. The errata asks    *)
(*     for this pressure condition to be made explicit in (8); since it      *)
(*     constrains the unknown p, it can only be a requirement on solutions,  *)
(*     so it is added to the solution conditions (10). (The other erratum,   *)
(*     a sign correction of the weak formulation, does not affect (C), (D).) *)
(* ------------------------------------------------------------------------- *)

let clay_blind_periodic_data = new_definition
 `clay_blind_periodic_data (u0:real^3->real^3) (f:real^3->real->real^3) <=>
    !j. 1 <= j /\ j <= 3
        ==> (!x. u0(x + basis j) = u0 x) /\
            (!x t. &0 <= t ==> f (x + basis j) t = f x t)`;;

let clay_blind_force_time_decay = new_definition
 `clay_blind_force_time_decay (f:real^3->real->real^3) <=>
    !a m kk. ALL (\i. 1 <= i /\ i <= 3) a
             ==> ?C. !x t. &0 <= t
                           ==> norm(clay_blind_vpd (APPEND a (REPLICATE m 0)) f x t)
                               <= C / ((&1 + abs t) pow kk)`;;

let clay_blind_periodic_solution = new_definition
 `clay_blind_periodic_solution (p:real^3->real->real) (u:real^3->real->real^3) <=>
    !j x t. 1 <= j /\ j <= 3 /\ &0 <= t
            ==> u x t = u (x + basis j) t /\ p (x + basis j) t = p x t`;;

(* ------------------------------------------------------------------------- *)
(* (C) Breakdown of Navier-Stokes solutions on R^3. Take nu > 0 and n = 3.   *)
(* Then there exist a smooth, divergence-free vector field u0 on R^3 and a   *)
(* smooth f on R^3 x [0,oo), satisfying (4), (5), for which there exist no   *)
(* solutions (p,u) of (1), (2), (3), (6), (7) on R^3 x [0,oo).               *)
(* The viscosity nu > 0 is arbitrary: the statement is for every nu > 0,     *)
(* and the data may depend on nu.                                            *)
(* ------------------------------------------------------------------------- *)

let CLAY_BLIND_C = new_definition
 `CLAY_BLIND_C <=>
    !nu. &0 < nu
         ==> ?u0 f. clay_blind_smooth3_field u0 /\
                    clay_blind_div_free3 u0 /\
                    clay_blind_smooth_field f /\
                    clay_blind_initial_decay u0 /\
                    clay_blind_force_decay f /\
                    ~(?p u. clay_blind_momentum nu f p u /\
                            clay_blind_incompressible u /\
                            clay_blind_initial_condition u0 u /\
                            clay_blind_smooth p /\
                            clay_blind_smooth_field u /\
                            clay_blind_bounded_energy u)`;;

(* ------------------------------------------------------------------------- *)
(* (D) Breakdown of Navier-Stokes solutions on R^3/Z^3. Take nu > 0 and      *)
(* n = 3. Then there exist a smooth, divergence-free vector field u0 on R^3  *)
(* and a smooth f on R^3 x [0,oo), satisfying (8), (9), for which there      *)
(* exist no solutions (p,u) of (1), (2), (3), (10), (11) on R^3 x [0,oo),    *)
(* where (10) includes the periodicity of p from the errata and (11) is the  *)
(* smoothness of p and u, as in (6).                                         *)
(* ------------------------------------------------------------------------- *)

let CLAY_BLIND_D = new_definition
 `CLAY_BLIND_D <=>
    !nu. &0 < nu
         ==> ?u0 f. clay_blind_smooth3_field u0 /\
                    clay_blind_div_free3 u0 /\
                    clay_blind_smooth_field f /\
                    clay_blind_periodic_data u0 f /\
                    clay_blind_force_time_decay f /\
                    ~(?p u. clay_blind_momentum nu f p u /\
                            clay_blind_incompressible u /\
                            clay_blind_initial_condition u0 u /\
                            clay_blind_periodic_solution p u /\
                            clay_blind_smooth p /\
                            clay_blind_smooth_field u)`;;
