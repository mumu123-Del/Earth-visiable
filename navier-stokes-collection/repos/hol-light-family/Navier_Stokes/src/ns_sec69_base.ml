(* ========================================================================= *)
(* Unit ns_sec69_base: the definitions of Sections 6-9 (fragments f0-f4).    *)
(* No component theorems here: those are in the ns_pf_ files, and the        *)
(* assembly of Proposition 9.9 and Theorem 3.1 is ns_sec69_asm.ml.           *)
(*                                                                           *)
(* Fragment f0: auxiliary torus (6.2), lattice and descent, torus mean       *)
(* (3.8), band scales (6.1), (6.5), (6.6), charts, phase map (6.3), chart    *)
(* views of lifted fields, graph operators (6.4), (6.6), weights (6.23), and *)
(* the fixed-data records (Theorem 4.6, Proposition 5.5, geometry).          *)
(*                                                                           *)
(* Conventions. A meridional point is m = (r, z, t) in real^3; a chart       *)
(* point is x = (R, Z, T) = (r / sqrt Q, z / Q^D, (1 - t) / Q) in            *)
(* real^3; a lifted point is p = pastecart x H in real^(3,2)finite_sum       *)
(* (indices 1..3 slow, 4..5 torus). Global lifted fields live on             *)
(* (r, z, t; Y) with the absolute torus variable Y; band-chart               *)
(* coefficients live on (R, Z, T; H) with H = Jg^(clev n) Y the              *)
(* common-torus variable of band n. The torus is never a quotient: Y, H      *)
(* range over real^2 and periodicity is a predicate.                         *)
(* ========================================================================= *)

needs "src/ns_base_iface.ml";;
needs "src/ns_local_iface.ml";;
needs "src/ns_jet_bounds.ml";;
needs "src/ns_time_ext.ml";;
needs "src/ns_scaling.ml";;
needs "src/ns_force_limits.ml";;
needs "src/ns_torus_inv.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Exponents A = 1/2 + h, D = 1/2 - h and the torus data of (6.2).           *)
(* ------------------------------------------------------------------------- *)

let ns_aexp = new_definition `ns_aexp h = &1 / &2 + h`;;
let ns_dexp = new_definition `ns_dexp h = &1 / &2 - h`;;

let ns_Tg = new_definition `ns_Tg = &4 + sqrt(&2)`;;
let ns_Lg = new_definition `ns_Lg = &4 - sqrt(&2)`;;
(* ns_bg: from ns_torus_inv.ml (identical text). *)
(* ns_vr: from ns_torus_inv.ml (identical text). *)
(* ns_vt: from ns_torus_inv.ml (identical text). *)
let ns_rhog = new_definition `ns_rhog = log ns_Lg / log ns_Tg`;;
let ns_kap = new_definition `ns_kap = &1 / &100000`;;
let ns_dr = new_definition `ns_dr h = &2 * ((&1 + h) * ns_rhog - h * ns_kap)`;;

(* The covering matrix Jg = [[3,1],[1,5]] (det 14) and its inverse, as maps. *)
let ns_Jg = new_definition
 `ns_Jg (y:real^2) = vector[&3 * y$1 + y$2; y$1 + &5 * y$2]:real^2`;;

let ns_Jginv = new_definition
 `ns_Jginv (y:real^2) = vector[(&5 * y$1 - y$2) / &14; (&3 * y$2 - y$1) / &14]:real^2`;;

let ns_Jpow = define
 `(ns_Jpow 0 (y:real^2) = y) /\ (!i. ns_Jpow (SUC i) y = ns_Jg (ns_Jpow i y))`;;

let ns_Jipow = define
 `(ns_Jipow 0 (y:real^2) = y) /\ (!i. ns_Jipow (SUC i) y = ns_Jginv (ns_Jipow i y))`;;

(* ------------------------------------------------------------------------- *)
(* Lattice, periodicity, descent, torus mean and zero-mean part (3.8)-(3.9). *)
(* ------------------------------------------------------------------------- *)

(* ns_zvec: from ns_torus_inv.ml (identical text). *)

(* ns_tshift: from ns_torus_inv.ml (identical text). *)

(* Z^2-periodicity in the torus slot (a function on the torus). *)
(* ns_zper: from ns_torus_inv.ml (identical text). *)

(* A lifted field of the absolute variable Y descends to level i over the   *)
(* base set s: it is invariant under the deck translations a, Jg^i a in Z^2. *)
let ns_descends = new_definition
 `ns_descends i (s:real^3->bool) (G:real^(3,2)finite_sum->real^N) <=>
    !p a. fstcart p IN s /\ ns_zvec (ns_Jpow i a) ==> G(ns_tshift a p) = G p`;;

(* Haar mean over the torus (unit square of the covering plane).            *)
(* ns_ymean: from ns_torus_inv.ml (identical text). *)

let ns_yzero = new_definition
 `ns_yzero (f:real^(3,2)finite_sum->real^N) p = f p - ns_ymean f (fstcart p)`;;

(* Angular mean of a full field of (lifted point, angle).                    *)
let ns_thmean = new_definition
 `ns_thmean (f:real^(3,2)finite_sum->real->real^N) p =
    inv(&2 * pi) % integral (interval[lift(&0),lift(&2 * pi)]) (\s:real^1. f p (drop s))`;;

(* ------------------------------------------------------------------------- *)
(* Band scales (6.1), torus levels (6.5), (6.17), chart factors (6.6) and    *)
(* the carrier frequency k = ceil(eps^(-1/2)) of (6.27).                     *)
(* ------------------------------------------------------------------------- *)

let ns_bQ = new_definition `ns_bQ n = inv(&2 pow n)`;;
let ns_beps = new_definition `ns_beps h n = ns_bQ n rpow h`;;
let ns_bS = new_definition `ns_bS n = &n pow 2`;;

(* i(n) = floor(log_Tg(Q^(-1-h) / S)), characterized (n large).             *)
let ns_ilev = new_definition
 `ns_ilev h n =
    @i. ns_Tg pow i <= ns_bQ n rpow (--(&1 + h)) / ns_bS n /\
        ns_bQ n rpow (--(&1 + h)) / ns_bS n < ns_Tg pow (SUC i)`;;

(* Common (working) level of the chart of band n: every band meeting that    *)
(* chart (|l - n| <= 2) descends to it, since i is nondecreasing.            *)
let ns_clev = new_definition `ns_clev h n = ns_ilev h (n - 2)`;;

(* c and M of (6.6), at the band level and at the common level.             *)
let ns_cband = new_definition
 `ns_cband h n = ns_Tg pow (ns_ilev h n) * ns_bQ n rpow (&1 + h)`;;

let ns_cfac = new_definition
 `ns_cfac h n = ns_Tg pow (ns_clev h n) * ns_bQ n rpow (&1 + h)`;;

let ns_Mfac = new_definition
 `ns_Mfac h n = ns_Lg pow (ns_clev h n) * ns_bQ n rpow (ns_dr h / &2)`;;

let ns_kfreq = new_definition
 `ns_kfreq h n = --floor(--(ns_beps h n rpow (--(&1 / &2))))`;;

(* ------------------------------------------------------------------------- *)
(* Meridional points, charts, the fixed chart domain and the shell.          *)
(* By the similarity identity q(Q^D Z, Q T) = Q q(Z, T), the chart value of  *)
(* q / Q is ns_q h Z T and X = R^2 / (2 q(Z,T)): band independent.           *)
(* ------------------------------------------------------------------------- *)

let ns_mer = new_definition
 `ns_mer (z:real^(3,1)finite_sum) =
    vector[sqrt(ns_rr2 z); fstcart z$3; drop(sndcart z)]:real^3`;;

let ns_chart = new_definition
 `ns_chart h n (m:real^3) =
    vector[m$1 / sqrt(ns_bQ n); m$2 / ns_bQ n rpow ns_dexp h; (&1 - m$3) / ns_bQ n]:real^3`;;

let ns_unchart = new_definition
 `ns_unchart h n (x:real^3) =
    vector[sqrt(ns_bQ n) * x$1; ns_bQ n rpow ns_dexp h * x$2; &1 - ns_bQ n * x$3]:real^3`;;

let ns_qs = new_definition `ns_qs h (x:real^3) = ns_q h (x$2) (x$3)`;;

let ns_Xc = new_definition `ns_Xc h (x:real^3) = x$1 pow 2 / (&2 * ns_qs h x)`;;

let ns_cdom = new_definition
 `ns_cdom h = {x:real^3 | &0 < x$1 /\ &0 < x$3 /\ inv(&4) < ns_qs h x /\ ns_qs h x < &4}`;;

let ns_ldom = new_definition
 `ns_ldom h = {p:real^(3,2)finite_sum | fstcart p IN ns_cdom h}`;;

let ns_shell = new_definition
 `ns_shell h Xa Xb =
    {p:real^(3,2)finite_sum | fstcart p IN ns_cdom h /\
                              Xa < ns_Xc h (fstcart p) /\ ns_Xc h (fstcart p) < Xb}`;;

(* The (Z,T)-projection of the chart domain (domain of moment functions).   *)
let ns_ztdom = new_definition
 `ns_ztdom h = {y:real^2 | &0 < y$2 /\ inv(&4) < ns_q h (y$1) (y$2) /\ ns_q h (y$1) (y$2) < &4}`;;

(* ------------------------------------------------------------------------- *)
(* The phase map Y(r,t) = v_r r^(d_r) + v_t t (6.3), its chart form, the     *)
(* lifted chart point of a physical point, restriction, chart views.         *)
(* ------------------------------------------------------------------------- *)

let ns_yph = new_definition
 `ns_yph h (m:real^3) = (m$1 rpow ns_dr h) % ns_vr + (m$3) % ns_vt`;;

let ns_hph = new_definition
 `ns_hph h n (x:real^3) = ns_Jpow (ns_clev h n) (ns_yph h (ns_unchart h n x))`;;

let ns_lpt = new_definition
 `ns_lpt h n (z:real^(3,1)finite_sum) =
    pastecart (ns_chart h n (ns_mer z)) (ns_hph h n (ns_chart h n (ns_mer z)))`;;

(* Physical value of a global lifted meridional field (evaluation at Y(r,t)). *)
let ns_restrict = new_definition
 `ns_restrict h (G:real^(3,2)finite_sum->real^N) (z:real^(3,1)finite_sum) =
    G(pastecart (ns_mer z) (ns_yph h (ns_mer z)))`;;

(* Normalized band-n chart view of a global lifted field G, with physical    *)
(* normalization exponent a (velocity A, pressure 2A, residual 2A + 1/2,     *)
(* potentials A - 1/2).  Chart compatibility (6.20) is automatic.            *)
let ns_view = new_definition
 `ns_view h n a (G:real^(3,2)finite_sum->real^N) =
    \p. ns_bQ n rpow a %
        G(pastecart (ns_unchart h n (fstcart p)) (ns_Jipow (ns_clev h n) (sndcart p)))`;;

(* ------------------------------------------------------------------------- *)
(* Graph operators (6.4) on global lifted meridional fields and their chart  *)
(* forms (6.6) on band-chart coefficients (slot indices 1 R, 2 Z, 3 T).      *)
(* ------------------------------------------------------------------------- *)

(* ns_tdir: from ns_torus_inv.ml (identical text). *)

let ns_gop_t = new_definition
 `ns_gop_t (G:real^(3,2)finite_sum->real^N) p = partial_derivative 3 G p + ns_tdir ns_vt G p`;;

let ns_gop_r = new_definition
 `ns_gop_r h (G:real^(3,2)finite_sum->real^N) p =
    partial_derivative 1 G p +
    (ns_dr h * (fstcart p)$1 rpow (ns_dr h - &1)) % ns_tdir ns_vr G p`;;

(* t-star = -eps d_T + c N,  D_r = d_R + M d_r R^(d_r - 1) L,  D_z = eps d_Z.     *)
let ns_cop_t = new_definition
 `ns_cop_t h n (f:real^(3,2)finite_sum->real^N) p =
    --(ns_beps h n) % partial_derivative 3 f p + ns_cfac h n % ns_tdir ns_vt f p`;;

let ns_cop_r = new_definition
 `ns_cop_r h n (f:real^(3,2)finite_sum->real^N) p =
    partial_derivative 1 f p +
    (ns_Mfac h n * ns_dr h * (fstcart p)$1 rpow (ns_dr h - &1)) % ns_tdir ns_vr f p`;;

let ns_cop_z = new_definition
 `ns_cop_z h n (f:real^(3,2)finite_sum->real^N) p = ns_beps h n % partial_derivative 2 f p`;;

(* Physical graph partials of a curried lifted Cartesian field U z Y: the    *)
(* chain-rule operators of the restriction z |-> U z (Y(r(z), t(z))).        *)
let ns_ygrad = new_definition
 `ns_ygrad h i (z:real^(3,1)finite_sum) =
    if i = 1 \/ i = 2
    then ((fstcart z$i / sqrt(ns_rr2 z)) * ns_dr h * sqrt(ns_rr2 z) rpow (ns_dr h - &1)) % ns_vr
    else if i = 4 then ns_vt else vec 0:real^2`;;

let ns_gpartial = new_definition
 `ns_gpartial h i (U:real^(3,1)finite_sum->real^2->real^N) =
    \z y. partial_derivative i (\w. U w y) z + frechet_derivative (U z) (at y) (ns_ygrad h i z)`;;

(* The lifted (graph) Navier-Stokes residual at viscosity one.               *)
let ns_gresidual = new_definition
 `ns_gresidual h (U:real^(3,1)finite_sum->real^2->real^3)
                 (P:real^(3,1)finite_sum->real^2->real^1) z y =
    ns_gpartial h 4 U z y +
    vsum(1..3) (\j. U z y$j % ns_gpartial h j U z y) -
    vsum(1..3) (\j. ns_gpartial h j (ns_gpartial h j U) z y) +
    (lambda i. drop(ns_gpartial h i P z y)):real^3`;;

(* Cylindrical frame and the Cartesian field of cylindrical components.      *)
let ns_er = new_definition
 `ns_er (x:real^3) = inv(sqrt(x$1 pow 2 + x$2 pow 2)) % vector[x$1; x$2; &0]:real^3`;;

let ns_eth = new_definition
 `ns_eth (x:real^3) = inv(sqrt(x$1 pow 2 + x$2 pow 2)) % vector[--(x$2); x$1; &0]:real^3`;;

let ns_cyl2cart = new_definition
 `ns_cyl2cart (x:real^3) (c:real^3) = c$1 % ns_er x + c$2 % ns_eth x + c$3 % basis 3`;;

(* e^(i N theta) at x, N an integer (smooth off the axis).                  *)
let ns_cmode = new_definition
 `ns_cmode (N:int) (x:real^3) = cexp(ii * Cx(real_of_int N * Arg(complex(x$1,x$2))))`;;

(* ------------------------------------------------------------------------- *)
(* Flat edge weight (6.23) and edge distance.                                *)
(* ------------------------------------------------------------------------- *)

let ns_delta = new_definition
 `ns_delta Xa Xb X = min (&1) (min (log(X / Xa)) (log(Xb / X)))`;;

let ns_flatw = new_definition
 `ns_flatw aa ab Xa Xb X =
    if Xa < X /\ X < Xb then exp(--(aa / log(X / Xa) pow 2) - ab / log(Xb / X) pow 2) else &0`;;

(* ------------------------------------------------------------------------- *)
(* Fixed data, record 1: the leading profiles (Theorem 4.6), the explicit    *)
(* weight constants aa, ab of (6.23), and the base field (Proposition 5.5).  *)
(* ------------------------------------------------------------------------- *)

(* The record is a tuple type (define_type with 25 arguments is too slow).  *)
new_type_abbrev("ns69ctx",
 `:real#real#real#real#real#real#real#real#real#real#real#real#
   (real^2->real^1)#(real^2->real^1)#(real^2->real^1)#real#real#real#real#
   (real^(3,1)finite_sum->real^3)#(real^(3,1)finite_sum->real^3)#
   (real^(3,1)finite_sum->real^1)#(real^(3,1)finite_sum->real^1)#
   (real^(3,1)finite_sum->real^1)#(real^(3,1)finite_sum->real^3)`);;

(* Accessors ns69_h, ..., ns69_EB, generated from the field list.           *)
let ns69ctx_fields =
  ["h";"lam";"Xa";"Xb";"Xan";"Xv";"cinf";"cpatch";"p1";"p2";"m1";"m2";
   "Fp";"U";"Pi";"aa";"ab";"Xplus";"j0";"AB";"BB";"pB";"Tth";"Tz";"EB"];;

let ns69ctx_accessors =
  let pat = "((" ^ String.concat "," ns69ctx_fields ^ "):ns69ctx)" in
  map (fun f -> new_definition (parse_term ("ns69_" ^ f ^ " " ^ pat ^ " = " ^ f)))
      ns69ctx_fields;;

(* Base velocity u_B = curl A_B + B_B.                                       *)
let ns69_uB = new_definition
 `ns69_uB c = \z:real^(3,1)finite_sum. ns_curl (ns69_AB c) z + ns69_BB c z`;;

(* The fixed data are admissible: Theorem 4.6 and Proposition 5.5 hold for   *)
(* them, and the weight of Theorem 4.6 (iv) is the explicit weight (6.23)    *)
(* (an addition to the printed statement of Theorem 4.6, used by             *)
(* Sections 6-9 and supplied by the proof of Theorem 4.6 in the paper).      *)
let ns69_fixed = new_definition
 `ns69_fixed c <=>
   ns_leading_profiles (ns69_h c) (ns69_lam c) (ns69_Xa c) (ns69_Xb c) (ns69_Xan c)
     (ns69_Xv c) (ns69_cinf c) (ns69_cpatch c) (ns69_p1 c) (ns69_p2 c) (ns69_m1 c)
     (ns69_m2 c) (ns69_Fp c) (ns69_U c) (ns69_Pi c) /\
   ns_base_field (ns69_h c) (ns69_lam c) (ns69_Xa c) (ns69_Xb c) (ns69_Xan c)
     (ns69_Xv c) (ns69_cinf c) (ns69_cpatch c) (ns69_p1 c) (ns69_p2 c) (ns69_m1 c)
     (ns69_m2 c) (ns69_Fp c) (ns69_U c) (ns69_Pi c) (ns69_Xplus c) (ns69_j0 c)
     (ns69_AB c) (ns69_BB c) (ns69_pB c) (ns69_Tth c) (ns69_Tz c) (ns69_EB c) /\
   &0 < ns69_aa c /\ &0 < ns69_ab c /\
   (?c0. &0 < c0 /\
         !X eta. ns69_Xa c < X /\ X < ns69_Xb c /\ abs eta < &1
                 ==> c0 * ns_flatw (ns69_aa c) (ns69_ab c) (ns69_Xa c) (ns69_Xb c) X <=
                     sqrt(ns_profT0th (ns69_h c) (ns69_Fp c) (ns69_U c) X eta pow 2 +
                          ns_profT0z (ns69_h c) (ns69_Fp c) (ns69_U c) (ns69_Pi c) X eta pow 2)) /\
   (!l. ALL (\i. 1 <= i /\ i <= 2) l
        ==> ?C m. !X eta. ns69_Xa c < X /\ X < ns69_Xb c /\ abs eta < &1
                  ==> norm(iterated_partial l
                             (\w:real^2. vector[ns_profT0th (ns69_h c) (ns69_Fp c) (ns69_U c) (w$1) (w$2);
                                                ns_profT0z (ns69_h c) (ns69_Fp c) (ns69_U c) (ns69_Pi c)
                                                           (w$1) (w$2)]:real^2)
                             (vector[X; eta]))
                      <= C * ns_flatw (ns69_aa c) (ns69_ab c) (ns69_Xa c) (ns69_Xb c) X *
                         inv(ns_delta (ns69_Xa c) (ns69_Xb c) X) pow m)`;;

(* ------------------------------------------------------------------------- *)
(* Fixed data, record 2: the geometric choices of Section 6 and the fixed    *)
(* one-dimensional profiles of Sections 7-8.  Fields: first band n0; dyadic  *)
(* profile chi (chi_l(q) = chi(q / Q_l)); slow masks sm n a (chart points);  *)
(* torus centers cen (band-torus points) and radius r0; representatives x0   *)
(* (chart points); transverse cutoff chig; pulse cutoff psi (of v / L_s);    *)
(* collar cutoff chim (of X); bumps rhob (pressure), sgth, sgz (defects) and *)
(* the five-row profiles fiv (of x = r / sqrt q).                            *)
(* ------------------------------------------------------------------------- *)

new_type_abbrev("ns69geo",
 `:num#(real->real)#(num->int#int#int->real^3->real)#
   (num#(int#int#int)#bool->real^2)#real#(num#(int#int#int)#bool->real^3)#
   (real->real)#(real->real)#(real->real)#(real->real)#(real->real)#(real->real)#
   (num->real->real)`);;

let ns69geo_fields =
  ["n0";"chi";"sm";"cen";"r0";"x0";"chig";"psi";"chim";"rhob";"sgth";"sgz";"fiv"];;

let ns69geo_accessors =
  let pat = "((" ^ String.concat "," ns69geo_fields ^ "):ns69geo)" in
  map (fun f -> new_definition (parse_term ("ns69g_" ^ f ^ " " ^ pat ^ " = " ^ f)))
      ns69geo_fields;;

print_string "NS_BP_SEC69_F0_LOADED\n";;

(* ========================================================================= *)
(* Fragment f1: coefficient classes (Definitions 6.4-6.5), labels, slow      *)
(* partitions (6.8)-(6.9), rectangles and label domains (6.10)-(6.16),       *)
(* (6.28), the slot system of Lemma 6.1.                                     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The generic weighted class (Lean WeightedClasses.MemClass): for every     *)
(* multi-index l there are C and one degree b such that, for every index g   *)
(* (band or label) and point x of the domain s g,                            *)
(*   |d^l f_g(x)| <= C eps_g^alpha (S_g lg_g(x))^b w_g(x).                   *)
(* Constants come before the index and the point (uniformity).               *)
(* ------------------------------------------------------------------------- *)

let ns_wbound = new_definition
 `ns_wbound (s:A->real^M->bool) (E:A->real) (S:A->real) (lg:A->real^M->real)
            (w:A->real^M->real) alpha (f:A->real^M->real^N) <=>
    !l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l
        ==> ?C b. !g x. x IN s g
                        ==> norm(iterated_partial l (f g) x) <=
                            C * E g rpow alpha * (S g * lg g x) pow b * w g x`;;

(* Shell data of a context: open shell, weight zeta(X), inverse edge distance. *)
let ns_cshell = new_definition
 `ns_cshell (c:ns69ctx) = ns_shell (ns69_h c) (ns69_Xa c) (ns69_Xb c)`;;

let ns_shellw = new_definition
 `ns_shellw (c:ns69ctx) (p:real^(3,2)finite_sum) =
    ns_flatw (ns69_aa c) (ns69_ab c) (ns69_Xa c) (ns69_Xb c) (ns_Xc (ns69_h c) (fstcart p))`;;

let ns_shelld = new_definition
 `ns_shelld (c:ns69ctx) (p:real^(3,2)finite_sum) =
    inv(ns_delta (ns69_Xa c) (ns69_Xb c) (ns_Xc (ns69_h c) (fstcart p)))`;;

(* ------------------------------------------------------------------------- *)
(* Definition 6.4: mean class M_alpha for band-indexed chart families        *)
(* (bands n >= n0): smooth on the chart domain, Z^2-periodic in the          *)
(* common torus variable on the chart domain only (descent; global           *)
(* periodicity would make every global lifted field Y-constant on the chart  *)
(* regions), zero outside the open shell (smooth zero extension), and the    *)
(* weighted bounds (6.24) on the open shell. There is no angle variable, so  *)
(* d_theta f = 0 is automatic.                                               *)
(* ------------------------------------------------------------------------- *)

let ns_mcls = new_definition
 `ns_mcls (c:ns69ctx) n0 alpha (f:num->real^(3,2)finite_sum->real^N) <=>
    (!n. n0 <= n
         ==> smooth_map_on (ns_ldom (ns69_h c)) (f n) /\
             (!p a. p IN ns_ldom (ns69_h c) /\ ns_zvec a ==> f n (ns_tshift a p) = f n p) /\
             (!p. p IN ns_ldom (ns69_h c) /\ ~(p IN ns_cshell c) ==> f n p = vec 0)) /\
    ns_wbound (\n. if n0 <= n then ns_cshell c else {}) (ns_beps (ns69_h c)) ns_bS
              (\n. ns_shelld c) (\n. ns_shellw c) alpha f`;;

(* The same for ONE global lifted field read in all band charts, with        *)
(* physical normalization exponent a (a predicate on lifted fields).         *)
let ns_Mcls = new_definition
 `ns_Mcls (c:ns69ctx) n0 a alpha (G:real^(3,2)finite_sum->real^N) <=>
    ns_mcls c n0 alpha (\n. ns_view (ns69_h c) n a G)`;;

(* (6.25): moment class S_alpha of functions of (Z,T).                       *)
let ns_scls = new_definition
 `ns_scls h n0 alpha (G:num->real^2->real^N) <=>
    (!n. n0 <= n ==> smooth_map_on (ns_ztdom h) (G n)) /\
    ns_wbound (\n. if n0 <= n then ns_ztdom h else {}) (ns_beps h) ns_bS
              (\n y. &1) (\n y. &1) alpha G`;;

(* Flat families: in every class, i.e. O(eps^N) for all N (Lean "flat").     *)
let ns_flatcls = new_definition
 `ns_flatcls (c:ns69ctx) n0 (f:num->real^(3,2)finite_sum->real^N) <=>
    !alpha. ns_mcls c n0 alpha f`;;

(* ------------------------------------------------------------------------- *)
(* Labels gamma = (band, slow box, sign) (6.8), mesh S^(-3), boxes.          *)
(* ------------------------------------------------------------------------- *)

let ns_lband = new_definition `ns_lband (lab:num#(int#int#int)#bool) = FST lab`;;
let ns_lbox = new_definition `ns_lbox (lab:num#(int#int#int)#bool) = FST(SND lab)`;;
let ns_lsign = new_definition
 `ns_lsign (lab:num#(int#int#int)#bool) = if SND(SND lab) then &1 else --(&1)`;;

let ns_mesh = new_definition `ns_mesh n = inv(ns_bS n pow 3)`;;

let ns_gridpt = new_definition
 `ns_gridpt n (a:int#int#int) =
    ns_mesh n % vector[real_of_int(FST a); real_of_int(FST(SND a)); real_of_int(SND(SND a))]:real^3`;;

let ns_sbox = new_definition
 `ns_sbox K n (a:int#int#int) =
    {x:real^3 | !j. 1 <= j /\ j <= 3 ==> abs(x$j - ns_gridpt n a$j) <= K * ns_mesh n}`;;

(* Dyadic profile: chi_l(q) = chi(q 2^l), squares summing to one.            *)
let ns_dyadic_profile = new_definition
 `ns_dyadic_profile (chi:real->real) <=>
    smooth_map_on (:real^1) (lift o chi o drop) /\
    (!s. &0 <= chi s) /\ (!s. ~(chi s = &0) ==> &1 / &2 <= s /\ s <= &2) /\
    (!q. &0 < q /\ q <= &1 / &2 ==> ((\n. chi(q * &2 pow n) pow 2) real_sums &1) (from 0))`;;

(* The sum-of-squares clause is required only for bands n >= 1: for          *)
(* n = 0, ns_bS 0 = 0 makes every doubled box a point and the partition      *)
(* impossible (take sm 0 = 0).                                               *)
(* Slow masks of each band (chart variables), mesh S^(-3), squares summing to *)
(* one, supports in the doubled boxes, derivative bounds S^(3 |l|).          *)
let ns_slow_partition = new_definition
 `ns_slow_partition (sm:num->int#int#int->real^3->real) <=>
    (!n a. smooth_map_on (:real^3) (lift o sm n a)) /\
    (!n a x. ~(sm n a x = &0) ==> x IN ns_sbox (&2) n a) /\
    (!n x. 1 <= n
           ==> FINITE {a | ~(sm n a x = &0)} /\
               sum {a | ~(sm n a x = &0)} (\a. sm n a x pow 2) = &1) /\
    (!l. ALL (\i. 1 <= i /\ i <= 3) l
         ==> ?C. !n a x. norm(iterated_partial l (lift o sm n a) x) <= C * ns_bS n pow (3 * LENGTH l))`;;

(* Active chart region (closed, tau >= 0 included) and the label set         *)
(* Gamma. The condition 0 < x$3 is strict, so that every label               *)
(* representative has T > 0 (as the positive-time mask of the Lean).         *)
let ns_active = new_definition
 `ns_active (c:ns69ctx) =
    {x:real^3 | &0 < x$3 /\ &1 / &2 <= ns_qs (ns69_h c) x /\ ns_qs (ns69_h c) x <= &2 /\
                ns69_Xa c <= ns_Xc (ns69_h c) x /\ ns_Xc (ns69_h c) x <= ns69_Xb c}`;;

let ns_labels = new_definition
 `ns_labels (c:ns69ctx) (g:ns69geo) =
    {lab:num#(int#int#int)#bool |
       ns69g_n0 g <= ns_lband lab /\
       ~(ns_sbox (&2) (ns_lband lab) (ns_lbox lab) INTER ns_active c = {})}`;;

(* (6.9): slow cutoff eta_gamma in chart variables, its closed support Kstar. *)
let ns_lcut = new_definition
 `ns_lcut (c:ns69ctx) (g:ns69geo) (lab:num#(int#int#int)#bool) (x:real^3) =
    ns69g_chi g (ns_qs (ns69_h c) x) * ns69g_sm g (ns_lband lab) (ns_lbox lab) x`;;

let ns_Kstar = new_definition
 `ns_Kstar (c:ns69ctx) (g:ns69geo) lab = closure {x:real^3 | ~(ns_lcut c g lab x = &0)}`;;

(* The same support in physical meridional variables (r, z, t).              *)
let ns_Kphys = new_definition
 `ns_Kphys (c:ns69ctx) (g:ns69geo) lab =
    IMAGE (ns_unchart (ns69_h c) (ns_lband lab)) (ns_Kstar c g lab)`;;

(* ------------------------------------------------------------------------- *)
(* Rectangles (6.10): centers on the band torus (level i(l)), common radius  *)
(* r0; read in the common variable H of the label's chart (level clev l),    *)
(* and in the absolute variable Y.  Coordinates (xi, eta), pulse coordinate  *)
(* v = (eta + r0) / c_i in [0, L_s], L_s = 2 r0 / c_i (6.11).                 *)
(* ------------------------------------------------------------------------- *)

let ns_rect = new_definition
 `ns_rect (c:ns69ctx) (g:ns69geo) w (lab:num#(int#int#int)#bool) =
    {H:real^2 | ?xi et k. abs xi <= w /\ abs et <= w /\ ns_zvec k /\
                ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) H =
                ns69g_cen g lab + xi % ns_vr + et % ns_vt + k}`;;

let ns_orect = new_definition
 `ns_orect (c:ns69ctx) (g:ns69geo) w (lab:num#(int#int#int)#bool) =
    {H:real^2 | ?xi et k. abs xi < w /\ abs et < w /\ ns_zvec k /\
                ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) H =
                ns69g_cen g lab + xi % ns_vr + et % ns_vt + k}`;;

let ns_arect = new_definition
 `ns_arect (c:ns69ctx) (g:ns69geo) w (lab:num#(int#int#int)#bool) =
    {Y:real^2 | ?xi et k. abs xi < w /\ abs et < w /\ ns_zvec k /\
                ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab)) Y =
                ns69g_cen g lab + xi % ns_vr + et % ns_vt + k}`;;

let ns_rpair = new_definition
 `ns_rpair (c:ns69ctx) (g:ns69geo) (lab:num#(int#int#int)#bool) (H:real^2) =
    @pr:real#real. ?k. abs(FST pr) < &2 * ns69g_r0 g /\ abs(SND pr) < &2 * ns69g_r0 g /\ ns_zvec k /\
       ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) H =
       ns69g_cen g lab + FST pr % ns_vr + SND pr % ns_vt + k`;;

let ns_vcoord = new_definition
 `ns_vcoord (c:ns69ctx) (g:ns69geo) lab (H:real^2) =
    (SND(ns_rpair c g lab H) + ns69g_r0 g) / ns_cband (ns69_h c) (ns_lband lab)`;;

let ns_Ls = new_definition
 `ns_Ls (c:ns69ctx) (g:ns69geo) (lab:num#(int#int#int)#bool) =
    &2 * ns69g_r0 g / ns_cband (ns69_h c) (ns_lband lab)`;;

(* Label domains (6.28): E+ (open, radius 2 r0), E (closed, radius r0),      *)
(* Omega (slow, transverse and shell supports), Omega_cut (pulse cutoff).    *)
let ns_Edom = new_definition
 `ns_Edom (c:ns69ctx) (g:ns69geo) lab =
    {p:real^(3,2)finite_sum | p IN ns_ldom (ns69_h c) /\ sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}`;;

let ns_Ecl = new_definition
 `ns_Ecl (c:ns69ctx) (g:ns69geo) lab =
    {p:real^(3,2)finite_sum | p IN ns_ldom (ns69_h c) /\ sndcart p IN ns_rect c g (ns69g_r0 g) lab}`;;

let ns_Om = new_definition
 `ns_Om (c:ns69ctx) (g:ns69geo) lab =
    {p:real^(3,2)finite_sum |
       p IN ns_Ecl c g lab /\ fstcart p IN ns_Kstar c g lab /\
       lift(FST(ns_rpair c g lab (sndcart p))) IN closure (IMAGE lift {s:real | ~(ns69g_chig g s = &0)}) /\
       ns69_Xa c <= ns_Xc (ns69_h c) (fstcart p) /\ ns_Xc (ns69_h c) (fstcart p) <= ns69_Xb c}`;;

let ns_Omcut = new_definition
 `ns_Omcut (c:ns69ctx) (g:ns69geo) lab =
    {p:real^(3,2)finite_sum |
       p IN ns_Om c g lab /\
       lift(ns_vcoord c g lab (sndcart p) / ns_Ls c g lab) IN closure (IMAGE lift {s:real | ~(ns69g_psi g s = &0)})}`;;

(* ------------------------------------------------------------------------- *)
(* Definition 6.5: labelled wave class W_alpha for label-indexed amplitude   *)
(* families (one harmonic; complex amplitudes have codomain complex =        *)
(* real^2), with envelope family P (weights sqrt(zeta) P(v) on 0 <= v <= L_s).*)
(* ------------------------------------------------------------------------- *)

let ns_wcls = new_definition
 `ns_wcls (c:ns69ctx) (g:ns69geo) (P:num#(int#int#int)#bool->real->real) alpha
          (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) <=>
    (!lab. lab IN ns_labels c g
           ==> smooth_map_on (ns_Edom c g lab) (a lab) /\
               (!p. p IN ns_Ecl c g lab /\ ~(p IN ns_Om c g lab) ==> a lab p = vec 0)) /\
    ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                          &0 <= ns_vcoord c g lab (sndcart p) /\
                          ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
              (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
              (\lab. ns_shelld c)
              (\lab p. sqrt(ns_shellw c p) * P lab (ns_vcoord c g lab (sndcart p))) alpha a`;;

(* Chart-local descent: a label-l amplitude is invariant under the torus     *)
(* shifts of every band n with |n - l| <= 2, at the points whose             *)
(* physical location lies in chart n's domain (there is no n >= n0 clause,   *)
(* so that raising n0 keeps it). Chart readings of global fields satisfy it  *)
(* (ns_mcls zper on ldom), it is preserved by the pulse ODE, by products and *)
(* by sums, and it makes band-n readings of wave products Z^2-periodic in    *)
(* band n's torus. For clev n <= clev l the shift is a plain integer shift   *)
(* (num cutoff).                                                             *)
let ns_cdesc = new_definition
 `ns_cdesc (c:ns69ctx) (lab:num#(int#int#int)#bool) (a:real^(3,2)finite_sum->real^N) <=>
    !n p k. ns_lband lab <= n + 2 /\ n <= ns_lband lab + 2 /\ ns_zvec k /\
            ns_chart (ns69_h c) n (ns_unchart (ns69_h c) (ns_lband lab) (fstcart p)) IN ns_cdom (ns69_h c)
            ==> a (ns_tshift (ns_Jipow (ns_clev (ns69_h c) n - ns_clev (ns69_h c) (ns_lband lab)) k) p) = a p`;;

(* Cut-off wave coefficients: support in Omega_cut, extended by zero to a    *)
(* smooth Z^2-periodic function on the whole lifted chart domain.            *)
let ns_wcls_cut = new_definition
 `ns_wcls_cut (c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) <=>
    ns_wcls c g P alpha a /\
    (!lab. lab IN ns_labels c g
           ==> smooth_map_on (ns_ldom (ns69_h c)) (a lab) /\ ns_zper (a lab) /\
               (!p. ~(p IN ns_Omcut c g lab) /\
                    (!k. ns_zvec k ==> ~(ns_tshift k p IN ns_Omcut c g lab))
                    ==> a lab p = vec 0)) /\
    (!lab. lab IN ns_labels c g ==> ns_cdesc c lab (a lab))`;;

(* ------------------------------------------------------------------------- *)
(* Lemma 6.1 data: the slot system.  (a) small parallelograms embed in the   *)
(* torus; (b) labels whose physical slow supports meet have disjoint         *)
(* absolute enlarged rectangles (6.13).                                      *)
(* ------------------------------------------------------------------------- *)

let ns_slot_system = new_definition
 `ns_slot_system (c:ns69ctx) (g:ns69geo) <=>
    &0 < ns69g_r0 g /\
    (!d1 d2 k. abs d1 < &4 * ns69g_r0 g /\ abs d2 < &4 * ns69g_r0 g /\ ns_zvec k /\
               d1 % ns_vr + d2 % ns_vt = k ==> d1 = &0 /\ d2 = &0) /\
    (!lab lab'. lab IN ns_labels c g /\ lab' IN ns_labels c g /\ ~(lab = lab') /\
                ~(ns_Kphys c g lab INTER ns_Kphys c g lab' = {})
                ==> ns_arect c g (&2 * ns69g_r0 g) lab INTER ns_arect c g (&2 * ns69g_r0 g) lab' = {})`;;

(* Replace the slot fields (centers, radius) of a geometry record.           *)
let ns69g_with_slots = new_definition
 `ns69g_with_slots ((n0,chi,sm,cen,r0,x0,chig,psi,chim,rhob,sgth,sgz,fiv):ns69geo)
                   (cen':num#(int#int#int)#bool->real^2) (r0':real) =
    ((n0,chi,sm,cen',r0',x0,chig,psi,chim,rhob,sgth,sgz,fiv):ns69geo)`;;

(* The geometric choices other than the slots: profiles, partition, chosen   *)
(* representatives x0 in box INTER active region, the fixed 1D cutoffs, with *)
(* a nonzero transverse cutoff, 0 <= chig <= 1, and 0 <= psi <= 1            *)
(* ((6.16)).                                                                 *)
let ns_geo_base = new_definition
 `ns_geo_base (c:ns69ctx) (g:ns69geo) <=>
    4 <= ns69g_n0 g /\ ns_dyadic_profile (ns69g_chi g) /\ ns_slow_partition (ns69g_sm g) /\
    (!lab. lab IN ns_labels c g
           ==> ns69g_x0 g lab IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) INTER ns_active c) /\
    smooth_map_on (:real^1) (lift o ns69g_chig g o drop) /\
    (!s. ~(ns69g_chig g s = &0) ==> abs s < ns69g_r0 g) /\
    smooth_map_on (:real^1) (lift o ns69g_psi g o drop) /\
    (!s. abs(s - &1 / &2) <= &1 / &5 ==> ns69g_psi g s = &1) /\
    (!s. ~(ns69g_psi g s = &0) ==> abs(s - &1 / &2) < &1 / &3) /\
    (?s. ~(ns69g_chig g s = &0)) /\
    (!s. &0 <= ns69g_chig g s /\ ns69g_chig g s <= &1) /\
    (!s. &0 <= ns69g_psi g s /\ ns69g_psi g s <= &1)`;;

print_string "NS_BP_SEC69_F1_LOADED\n";;

(* ========================================================================= *)
(* Fragment f2: wave data of Section 7 (base chart fields, phase (7.3),      *)
(* phase normal (7.4), shear matrix (7.6), label wave numbers (7.2),         *)
(* envelope (7.12), covariance algebra (7.23)-(7.31), curl potentials        *)
(* (7.38)) and the mean-correction operators of Section 8 (radial            *)
(* primitives (8.5)-(8.6), pressure (8.12), stream potential (8.14),         *)
(* defects (8.15), torus inverse (8.19), five rows (8.25)).                  *)
(* Complex vectors are maps num->complex (components 1..3 = r, theta, z).    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Base fields in charts.  Cylindrical components of u_B at the meridional   *)
(* point m (angle 0, where e_r = e1, e_theta = e2), chart normalization Q^A. *)
(* ------------------------------------------------------------------------- *)

let ns_bcyl = new_definition
 `ns_bcyl (c:ns69ctx) (m:real^3) =
    ns69_uB c (pastecart (vector[m$1; &0; m$2]:real^3) (lift(m$3)))`;;

let ns_bchart = new_definition
 `ns_bchart (c:ns69ctx) n (x:real^3) =
    ns_bQ n rpow ns_aexp (ns69_h c) % ns_bcyl c (ns_unchart (ns69_h c) n x)`;;

(* Chart base b, F = V / R, G and their slow partials.                       *)
let ns_bb = new_definition `ns_bb (c:ns69ctx) n x = ns_bchart c n x$1`;;
let ns_bF = new_definition `ns_bF (c:ns69ctx) n (x:real^3) = ns_bchart c n x$2 / x$1`;;
let ns_bG = new_definition `ns_bG (c:ns69ctx) n x = ns_bchart c n x$3`;;

let ns_d1 = new_definition
 `ns_d1 i (f:real^3->real) (x:real^3) = drop(partial_derivative i (lift o f) x)`;;

(* Profile point (X, eta) of a chart point and the chart stress T0-star =     *)
(* (Q/q)^(A+1/2) T0 (components (r theta, r z)), used in (7.1), (7.24).     *)
let ns_ceta = new_definition
 `ns_ceta h (x:real^3) = x$2 / ns_qs h x rpow ns_dexp h`;;

let ns_T0star = new_definition
 `ns_T0star (c:ns69ctx) (x:real^3) =
    inv(ns_qs (ns69_h c) x) rpow (ns_aexp (ns69_h c) + &1 / &2) %
    vector[ns_profT0th (ns69_h c) (ns69_Fp c) (ns69_U c) (ns_Xc (ns69_h c) x) (ns_ceta (ns69_h c) x);
           ns_profT0z (ns69_h c) (ns69_Fp c) (ns69_U c) (ns69_Pi c) (ns_Xc (ns69_h c) x)
                      (ns_ceta (ns69_h c) x)]:real^2`;;

(* ------------------------------------------------------------------------- *)
(* Phase (7.3) as a function of chart point, angle and pulse coordinate     *)
(* (Lean PhaseCalculus.phase), its normal (7.4) and the matrix of (7.6).     *)
(* ------------------------------------------------------------------------- *)

let ns_phase = new_definition
 `ns_phase eps p pz x0 (Fb:real^3->real) (Gb:real^3->real) (x:real^3) th v =
    p * th + pz / eps * x$2 + x0 * x$1 - v * (p * Fb x + pz * Gb x)`;;

let ns_pnormal = new_definition
 `ns_pnormal eps p pz x0 (Fb:real^3->real) (Gb:real^3->real) (x:real^3) v =
    vector[x0 - v * (p * ns_d1 1 Fb x + pz * ns_d1 1 Gb x);
           p / x$1;
           pz - eps * v * (p * ns_d1 2 Fb x + pz * ns_d1 2 Gb x)]:real^3`;;

let ns_Kmat = new_definition
 `ns_Kmat (Fb:real^3->real) (Gb:real^3->real) (x:real^3) =
    vector[vector[&0; --(&2 * Fb x); &0];
           vector[&2 * Fb x + x$1 * ns_d1 1 Fb x; &0; &0];
           vector[ns_d1 1 Gb x; &0; &0]]:real^3^3`;;

(* Projected operator A_Phi = -K + n (n^T K - n'^T) / |n|^2 of (7.6).       *)
let ns_Aphi = new_definition
 `ns_Aphi (K:real^3^3) (n:real^3) (n':real^3) (t:real^3) =
    --(K ** t) + ((n dot (K ** t) - n' dot t) / (n dot n)) % n`;;

(* ------------------------------------------------------------------------- *)
(* Label wave numbers (7.2) from the base at the representative x0 of the    *)
(* label: shear g0 = (R F_R, G_R), N = g0/|g0|, K = (-N_z, N_theta),         *)
(* lambda0^2 = -2 F0 N_th (2 F0 N_th + |g0|), c0 = lambda0 / (2 F0 N_th),    *)
(* B_s, wave numbers (p, pz), radial offset x0, slope s(v), envelope.       *)
(* The cone constant u-star > 0 is a fixed parameter us.                     *)
(* ------------------------------------------------------------------------- *)

let ns_shear = new_definition
 `ns_shear (c:ns69ctx) n (x:real^3) =
    vector[x$1 * ns_d1 1 (ns_bF c n) x; ns_d1 1 (ns_bG c n) x]:real^2`;;

let ns_lN = new_definition
 `ns_lN (c:ns69ctx) (g:ns69geo) lab =
    inv(norm(ns_shear c (ns_lband lab) (ns69g_x0 g lab))) % ns_shear c (ns_lband lab) (ns69g_x0 g lab)`;;

let ns_lK = new_definition
 `ns_lK (c:ns69ctx) (g:ns69geo) lab = vector[--(ns_lN c g lab$2); ns_lN c g lab$1]:real^2`;;

let ns_lF0 = new_definition
 `ns_lF0 (c:ns69ctx) (g:ns69geo) lab = ns_bF c (ns_lband lab) (ns69g_x0 g lab)`;;

let ns_llam0 = new_definition
 `ns_llam0 (c:ns69ctx) (g:ns69geo) lab =
    sqrt(--(&2 * ns_lF0 c g lab * ns_lN c g lab$1) *
         (&2 * ns_lF0 c g lab * ns_lN c g lab$1 +
          norm(ns_shear c (ns_lband lab) (ns69g_x0 g lab))))`;;

let ns_lc0 = new_definition
 `ns_lc0 (c:ns69ctx) (g:ns69geo) lab = ns_llam0 c g lab / (&2 * ns_lF0 c g lab * ns_lN c g lab$1)`;;

let ns_lBs = new_definition
 `ns_lBs (c:ns69ctx) (g:ns69geo) us lab =
    sqrt(ns_llam0 c g lab /
         (ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2 *
          (&1 + us pow 2) rpow (&3 / &2)))`;;

(* (p-tilde / R0, pz) = B_s (K - sigma u g0 / (L_s |g0|^2)).                 *)
let ns_lptil = new_definition
 `ns_lptil (c:ns69ctx) (g:ns69geo) us lab =
    ns_lBs c g us lab %
    (ns_lK c g lab -
     (ns_lsign lab * us /
      (ns_Ls c g lab * norm(ns_shear c (ns_lband lab) (ns69g_x0 g lab)) pow 2)) %
     ns_shear c (ns_lband lab) (ns69g_x0 g lab))`;;

(* k p = a nearest nonzero integer to k p-tilde (ties rounded up).           *)
let ns_rnz = new_definition
 `ns_rnz y = if floor(y + &1 / &2) = &0 then (if &0 <= y then &1 else --(&1))
             else floor(y + &1 / &2)`;;

let ns_lp = new_definition
 `ns_lp (c:ns69ctx) (g:ns69geo) us lab =
    ns_rnz(ns_kfreq (ns69_h c) (ns_lband lab) * (ns69g_x0 g lab)$1 * ns_lptil c g us lab$1) /
    ns_kfreq (ns69_h c) (ns_lband lab)`;;

let ns_lpz = new_definition `ns_lpz (c:ns69ctx) (g:ns69geo) us lab = ns_lptil c g us lab$2`;;

let ns_lx0 = new_definition
 `ns_lx0 (c:ns69ctx) (g:ns69geo) us lab = ns_lsign lab * ns_lBs c g us lab * us / &2`;;

(* The label phase on its lifted chart domain (angle th).                    *)
let ns_lphase = new_definition
 `ns_lphase (c:ns69ctx) (g:ns69geo) us lab (p:real^(3,2)finite_sum) th =
    ns_phase (ns_beps (ns69_h c) (ns_lband lab)) (ns_lp c g us lab) (ns_lpz c g us lab)
             (ns_lx0 c g us lab) (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab))
             (fstcart p) th (ns_vcoord c g lab (sndcart p))`;;

(* Slope s(v), reference rate lambda(v), reference damping d_ref(v) and the  *)
(* envelope P(v) = exp(int_{L_s/2}^v (lambda - d_ref)) of (7.12).            *)
let ns_lslope = new_definition
 `ns_lslope (c:ns69ctx) (g:ns69geo) us lab v =
    ns_lsign lab * (us / &2 + us * v / ns_Ls c g lab)`;;

let ns_lrate = new_definition
 `ns_lrate (c:ns69ctx) (g:ns69geo) us lab v =
    ns_llam0 c g lab / sqrt(&1 + ns_lslope c g us lab v pow 2) -
    ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2 *
    ns_lBs c g us lab pow 2 * (&1 + ns_lslope c g us lab v pow 2)`;;

let ns_lenv = new_definition
 `ns_lenv (c:ns69ctx) (g:ns69geo) us lab v =
    if ns_Ls c g lab / &2 <= v
    then exp(real_integral (real_interval[ns_Ls c g lab / &2,v]) (ns_lrate c g us lab))
    else exp(--(real_integral (real_interval[v,ns_Ls c g lab / &2]) (ns_lrate c g us lab)))`;;

(* ------------------------------------------------------------------------- *)
(* Covariance algebra.  A real wave A cos(Theta) + B sin(Theta) with real    *)
(* amplitude vectors A, B (complex amplitude a = A - i B) has angular        *)
(* products <w_i w_j>_theta = (A_i A_j + B_i B_j) / 2.  The radial-          *)
(* tangential covariance (7.23) of a family of real amplitudes, the 2x2      *)
(* Cramer reconstruction of Prop 7.5 and the signed increment (7.31)         *)
(* (Lean SmoothCovariance.weights/amplitudes, SignedCovariance.increment).   *)
(* ------------------------------------------------------------------------- *)

let ns_rtcov = new_definition
 `ns_rtcov (A:real^3) (B:real^3) = (&1 / &2) % vector[A$1 * A$2 + B$1 * B$2; A$1 * A$3 + B$1 * B$3]:real^2`;;

let ns_det2 = new_definition
 `ns_det2 (H:real^2^2) = H$1$1 * H$2$2 - H$1$2 * H$2$1`;;

let ns_cramer = new_definition
 `ns_cramer (H:real^2^2) (Tv:real^2) =
    vector[(Tv$1 * H$2$2 - H$1$2 * Tv$2) / ns_det2 H; (H$1$1 * Tv$2 - Tv$1 * H$2$1) / ns_det2 H]:real^2`;;

let ns_strict_cone = new_definition
 `ns_strict_cone (H:real^2^2) (Tv:real^2) <=> &0 < ns_cramer H Tv$1 /\ &0 < ns_cramer H Tv$2`;;

let ns_ampl = new_definition
 `ns_ampl (H:real^2^2) (Tv:real^2) = vector[sqrt(ns_cramer H Tv$1); sqrt(ns_cramer H Tv$2)]:real^2`;;

let ns_incr = new_definition
 `ns_incr (H:real^2^2) (Tv:real^2) (S:real^2) =
    vector[ns_cramer H S$1 / (&2 * ns_ampl H Tv$1); ns_cramer H S$2 / (&2 * ns_ampl H Tv$2)]:real^2`;;

(* ------------------------------------------------------------------------- *)
(* Curl potentials (7.38): C = i n x t / (k m |n|^2) for the amplitude t,    *)
(* and the curl remainder r of chart graph derivatives of C (phase factored  *)
(* out): r = (-D_z C_th, D_z C_r - D_r C_z, (D_r + 1/R) C_th).               *)
(* ------------------------------------------------------------------------- *)

let ns_ccross = new_definition
 `ns_ccross (n:real^3) (t:num->complex) i =
    if i = 1 then Cx(n$2) * t 3 - Cx(n$3) * t 2
    else if i = 2 then Cx(n$3) * t 1 - Cx(n$1) * t 3
    else Cx(n$1) * t 2 - Cx(n$2) * t 1`;;

let ns_curlpot = new_definition
 `ns_curlpot kk (n:real^3) (t:num->complex) i = ii * ns_ccross n t i / Cx(kk * (n dot n))`;;

(* The curl remainder is cut off outside ns_ldom (the chart derivatives are  *)
(* junk at T <= 0).                                                          *)
let ns_curlrem = new_definition
 `ns_curlrem h n (C:num->real^(3,2)finite_sum->complex) i (p:real^(3,2)finite_sum) =
    if p IN ns_ldom h
    then (if i = 1 then --(ns_cop_z h n (C 2) p)
          else if i = 2 then ns_cop_z h n (C 1) p - ns_cop_r h n (C 3) p
          else ns_cop_r h n (C 2) p + inv((fstcart p)$1) % C 2 p)
    else Cx(&0)`;;

(* ------------------------------------------------------------------------- *)
(* Section 8.  Phase-following radial integrals at fixed (Z, T) in a band    *)
(* chart (8.5), with M = Mfac: I g(R,H) = int_0^R g(R', H + M(R'^d - R^d) v_r) *)
(* and J the integral over (0, oo); I_c = I - chi_m(X) J; the operators T_e, *)
(* A_e of (8.6).  Scalar coefficients have codomain real^1.                  *)
(* ------------------------------------------------------------------------- *)

let ns_rshift = new_definition
 `ns_rshift h n (p:real^(3,2)finite_sum) s =
    pastecart (vector[s; (fstcart p)$2; (fstcart p)$3]:real^3)
              (sndcart p + (ns_Mfac h n * (s rpow ns_dr h - (fstcart p)$1 rpow ns_dr h)) % ns_vr)`;;

let ns_rI = new_definition
 `ns_rI h n (gf:real^(3,2)finite_sum->real^1) p =
    real_integral (real_interval[&0,(fstcart p)$1]) (\s. drop(gf(ns_rshift h n p s)))`;;

let ns_rJ = new_definition
 `ns_rJ h n (gf:real^(3,2)finite_sum->real^1) p =
    real_integral {s | &0 <= s} (\s. drop(gf(ns_rshift h n p s)))`;;

let ns_rIc = new_definition
 `ns_rIc (c:ns69ctx) (g:ns69geo) n (gf:real^(3,2)finite_sum->real^1) p =
    lift(ns_rI (ns69_h c) n gf p -
         ns69g_chim g (ns_Xc (ns69_h c) (fstcart p)) * ns_rJ (ns69_h c) n gf p)`;;

let ns_Te = new_definition
 `ns_Te (c:ns69ctx) (g:ns69geo) n e (f:real^(3,2)finite_sum->real^1) p =
    inv((fstcart p)$1 pow e) %
    ns_rIc c g n (\q. ((fstcart q)$1 pow e) % f q) p`;;

let ns_Ae = new_definition
 `ns_Ae (c:ns69ctx) (g:ns69geo) n e (f:real^(3,2)finite_sum->real^1) p =
    lift(inv((fstcart p)$1 pow e) *
         ns_d1 1 (\x. ns69g_chim g (ns_Xc (ns69_h c) x)) (fstcart p) *
         ns_rJ (ns69_h c) n (\q. ((fstcart q)$1 pow e) % f q) p)`;;

(* Weighted radial moment int R^e <f>_Y dR at a (Z,T) point (6.26).          *)
let ns_rmom = new_definition
 `ns_rmom e (f:real^(3,2)finite_sum->real^1) (y:real^2) =
    real_integral {s | &0 <= s}
      (\s. s pow e * drop(ns_ymean f (vector[s; y$1; y$2]:real^3)))`;;

(* Pressure (8.12): P = int <g_r>_Y dR and p_m = T_0(g_r - rho P), with the  *)
(* chart bump rho(R) of the reserved interval I_m (variable gauge sqrt q).   *)
let ns_rhoc = new_definition
 `ns_rhoc (c:ns69ctx) (g:ns69geo) (x:real^3) =
    inv(sqrt(ns_qs (ns69_h c) x)) * ns69g_rhob g (x$1 / sqrt(ns_qs (ns69_h c) x))`;;

let ns_pmean = new_definition
 `ns_pmean (c:ns69ctx) (g:ns69geo) n (gr:real^(3,2)finite_sum->real^1) =
    ns_Te c g n 0
      (\p. gr p - (ns_rhoc c g (fstcart p) *
                   ns_rmom 0 gr (vector[(fstcart p)$2; (fstcart p)$3]:real^2)) % vec 1)`;;

(* Stream potential of an axial target (8.14): Psi = T_1 gamma_d, giving the *)
(* divergence-free pair (Delta beta, Delta gamma) = (-D_z Psi, (D_r + 1/R) Psi).*)
let ns_streampot = new_definition
 `ns_streampot (c:ns69ctx) (g:ns69geo) n (gd:real^(3,2)finite_sum->real^1) = ns_Te c g n 1 gd`;;

(* Torus inverse (8.19) of N = v_t . d_H, fibrewise over the slow point:    *)
(* the unique smooth periodic zero-mean solution on each torus fibre.        *)
(* ns_tinv: from ns_torus_inv.ml (identical text). *)

(* Five rows (8.25): increments (dv, gd) (chart, Y- and theta-independent),  *)
(* targets (Pt, Jth, Jz) at one (Z, T) point (radial integrals over R > 0).   *)
let ns_five_rows = new_definition
 `ns_five_rows (Vb:real->real) (Gb:real->real) (dv:real->real) (gd:real->real) Pt Jth Jz <=>
    real_integral {s | &0 <= s} (\s. s pow 2 * dv s) = &0 /\
    real_integral {s | &0 <= s} (\s. s * gd s) = &0 /\
    real_integral {s | &0 <= s} (\s. &2 * Vb s / s * dv s) = --Pt /\
    real_integral {s | &0 <= s} (\s. s pow 2 * (Gb s * dv s + Vb s * gd s)) = --Jth /\
    real_integral {s | &0 <= s} (\s. &2 * s * Gb s * gd s - s * Vb s * dv s) = --Jz`;;

print_string "NS_BP_SEC69_F2_LOADED\n";;

(* ========================================================================= *)
(* Fragment f3: exponent ledger (9.8)-(9.9), assembly of the lifted fields   *)
(* of a correction state, derived mean quantities (8.3), (8.12), (8.15) as   *)
(* explicit functionals of the lifted fields, the correction-state invariant *)
(* of Definition 9.4 (replacing the meta-statement Prop 9.3), and the link   *)
(* to Theorem 3.1 (stage estimates for the summation Lemma 5.4).             *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Exponent ledger (9.8), Prop 9.6 proof (Lean ExponentLedger).              *)
(* ------------------------------------------------------------------------- *)

let ns_sig = new_definition `ns_sig j = &1 / &5 + &j / &10`;;
let ns_Bexp = new_definition `ns_Bexp j = &1 / &2 + ns_sig j`;;
let ns_Cexp = new_definition `ns_Cexp j = &1 + ns_sig j`;;
let ns_Hexp = new_definition `ns_Hexp j = ns_Cexp j - &2 * ns_kap`;;

let ns_gain_part = new_definition
 `ns_gain_part sg =
    min (min (min (&1 / &2 - &3 * ns_kap) (&1 / &2 - ns_kap)) (&1 / &2 + sg - ns_kap)) (&2 / &5)`;;

let ns_gain_sign = new_definition
 `ns_gain_sign sg =
    min (min (min (&1 / &2 - &4 * ns_kap) (&2 / &5 - ns_kap)) (&1 / &2 - &2 * ns_kap))
        (&1 / &2 + sg - &3 * ns_kap)`;;

let ns_gain_bar = new_definition
 `ns_gain_bar sg =
    min (min (min (min (&9 / &50 - &2 * ns_kap) (&1 / &2 - &3 * ns_kap)) (sg - &3 * ns_kap))
             (&1 - ns_kap)) (&1 - &2 * ns_kap)`;;

(* Physical gain of stage j (9.17) and residual order (9.18).                *)
let ns_pgain = new_definition `ns_pgain h j = h * &j / &10`;;
let ns_pres = new_definition `ns_pres h j = h * ns_sig j`;;

(* ------------------------------------------------------------------------- *)
(* Assembly of the lifted fields of a state.  Data of a state:               *)
(*   Hs   : int->bool, the finite harmonic set (band independent);           *)
(*   wpot : label -> harmonic -> component -> chart coefficient (complex),   *)
(*          the normalized wave vector-potential amplitudes C_(gamma,m);      *)
(*   wpr  : label -> harmonic -> chart coefficient, the wave pressures;      *)
(*   Psi, vth : global lifted scalars on (r, z, t; Y): azimuthal potential   *)
(*          and direct azimuthal mean velocity;                              *)
(*   pm   : global lifted scalar, the mean pressure correction.              *)
(* Lifted Cartesian fields are curried maps z |-> Y |-> value; the physical  *)
(* fields are their values at Y = Y(r, t).                                   *)
(* ------------------------------------------------------------------------- *)

let ns_lpt2 = new_definition
 `ns_lpt2 h n (z:real^(3,1)finite_sum) (y:real^2) =
    pastecart (ns_chart h n (ns_mer z)) (ns_Jpow (ns_clev h n) y)`;;

let ns_angle = new_definition
 `ns_angle (z:real^(3,1)finite_sum) = Arg(complex(fstcart z$1,fstcart z$2))`;;

(* Re(sum_i a_i e^(i Phi)) e_i in Cartesian components.                      *)
let ns_wave_term = new_definition
 `ns_wave_term Phi (a:num->complex) (x:real^3) =
    ns_cyl2cart x (vector[Re(a 1 * cexp(ii * Cx Phi)); Re(a 2 * cexp(ii * Cx Phi));
                          Re(a 3 * cexp(ii * Cx Phi))]:real^3)`;;

(* Labels whose enlarged lifted domain contains the lifted point.            *)
let ns_labs_at = new_definition
 `ns_labs_at (c:ns69ctx) (g:ns69geo) (z:real^(3,1)finite_sum) (y:real^2) =
    {lab | lab IN ns_labels c g /\ ns_lpt2 (ns69_h c) (ns_lband lab) z y IN ns_Edom c g lab}`;;

(* Full phase k m Phi_gamma at the lifted point.                             *)
let ns_kmphase = new_definition
 `ns_kmphase (c:ns69ctx) (g:ns69geo) us lab (m:int) (z:real^(3,1)finite_sum) (y:real^2) =
    ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m *
    ns_lphase c g us lab (ns_lpt2 (ns69_h c) (ns_lband lab) z y) (ns_angle z)`;;

(* Lifted Cartesian wave field of an amplitude family f (label, harmonic,   *)
(* component), physical normalization Q^(-a) per label band.                 *)
let ns_wave_field = new_definition
 `ns_wave_field (c:ns69ctx) (g:ns69geo) us (Hs:int->bool) a
                (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) z y =
    vsum (ns_labs_at c g z y)
      (\lab. ns_bQ (ns_lband lab) rpow (--a) %
             vsum Hs (\m. ns_wave_term (ns_kmphase c g us lab m z y)
                                       (\i. f lab m i (ns_lpt2 (ns69_h c) (ns_lband lab) z y))
                                       (fstcart z)))`;;

(* Lifted wave vector potential: normalization Q^(1/2 - A).                  *)
let ns_wave_pot = new_definition
 `ns_wave_pot (c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
              (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) =
    ns_wave_field c g us Hs (ns_aexp (ns69_h c) - &1 / &2) wpot`;;

(* Lifted wave pressure (scalar), normalization Q^(-2A).                     *)
let ns_wave_pr = new_definition
 `ns_wave_pr (c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
             (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) z y =
    lift(sum (ns_labs_at c g z y)
          (\lab. ns_bQ (ns_lband lab) rpow (--(&2 * ns_aexp (ns69_h c))) *
                 sum Hs (\m. Re(wpr lab m (ns_lpt2 (ns69_h c) (ns_lband lab) z y) *
                                cexp(ii * Cx(ns_kmphase c g us lab m z y))))))`;;

(* Graph curl of a lifted Cartesian vector field.                            *)
let ns_gcurl = new_definition
 `ns_gcurl h (A:real^(3,1)finite_sum->real^2->real^3) =
    \z y. vector[ns_gpartial h 2 A z y$3 - ns_gpartial h 3 A z y$2;
                 ns_gpartial h 3 A z y$1 - ns_gpartial h 1 A z y$3;
                 ns_gpartial h 1 A z y$2 - ns_gpartial h 2 A z y$1]:real^3`;;

(* The lifted potential, velocity and pressure of a state.                   *)
let ns_st_pot = new_definition
 `ns_st_pot (c:ns69ctx) (g:ns69geo) us Hs wpot (Psi:real^(3,2)finite_sum->real^1) =
    \z:real^(3,1)finite_sum. \y:real^2.
      ns69_AB c z + ns_wave_pot c g us Hs wpot z y +
      drop(Psi(pastecart (ns_mer z) y)) % ns_eth (fstcart z)`;;

let ns_st_vel = new_definition
 `ns_st_vel (c:ns69ctx) (g:ns69geo) us Hs wpot Psi (vth:real^(3,2)finite_sum->real^1) =
    \z:real^(3,1)finite_sum. \y:real^2.
      ns_gcurl (ns69_h c) (ns_st_pot c g us Hs wpot Psi) z y + ns69_BB c z +
      drop(vth(pastecart (ns_mer z) y)) % ns_eth (fstcart z)`;;

let ns_st_pr = new_definition
 `ns_st_pr (c:ns69ctx) (g:ns69geo) us Hs wpr (pm:real^(3,2)finite_sum->real^1) =
    \z:real^(3,1)finite_sum. \y:real^2.
      ns69_pB c z + pm(pastecart (ns_mer z) y) + ns_wave_pr c g us Hs wpr z y`;;

(* Physical fields: values at the phase map.                                 *)
let ns_phys = new_definition
 `ns_phys h (V:real^(3,1)finite_sum->real^2->real^N) (z:real^(3,1)finite_sum) =
    V z (ns_yph h (ns_mer z))`;;

(* Cylindrical components and the angular mean of a lifted Cartesian field  *)
(* (rotations ns_rot of the point about the axis).                           *)
let ns_cylc = new_definition
 `ns_cylc (x:real^3) (u:real^3) = vector[u dot ns_er x; u dot ns_eth x; u$3]:real^3`;;

let ns_amean = new_definition
 `ns_amean (V:real^(3,1)finite_sum->real^2->real^3) z y =
    ns_cyl2cart (fstcart z)
      (inv(&2 * pi) %
       integral (interval[lift(&0),lift(&2 * pi)])
         (\s:real^1. ns_cylc (fstcart (ns_rot (cos(drop s)) (sin(drop s)) z))
                             (V (ns_rot (cos(drop s)) (sin(drop s)) z) y)))`;;

(* ------------------------------------------------------------------------- *)
(* Chart readings of lifted Cartesian fields: cylindrical components at the  *)
(* chart point p of band n and angle th, normalized by Q^a; angular means.   *)
(* ------------------------------------------------------------------------- *)

let ns_cpoint = new_definition
 `ns_cpoint h n (p:real^(3,2)finite_sum) th =
    pastecart (vector[ns_unchart h n (fstcart p)$1 * cos th; ns_unchart h n (fstcart p)$1 * sin th;
                      ns_unchart h n (fstcart p)$2]:real^3)
              (lift(ns_unchart h n (fstcart p)$3))`;;

let ns_ccyl = new_definition
 `ns_ccyl h n a (V:real^(3,1)finite_sum->real^2->real^3) (p:real^(3,2)finite_sum) th =
    let z = ns_cpoint h n p th in
    let u = V z (ns_Jipow (ns_clev h n) (sndcart p)) in
    ns_bQ n rpow a % vector[u dot ns_er (fstcart z); u dot ns_eth (fstcart z); u$3]:real^3`;;

let ns_cmean = new_definition
 `ns_cmean h n a (V:real^(3,1)finite_sum->real^2->real^3) p = ns_thmean (ns_ccyl h n a V) p`;;

(* Normalized lifted residual of a state minus the base flat error, and its  *)
(* angular mean (E_r, E_theta, E_z) (8.3), (9.6).                            *)
let ns_st_res = new_definition
 `ns_st_res (c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm =
    \z:real^(3,1)finite_sum. \y:real^2.
      ns_gresidual (ns69_h c) (ns_st_vel c g us Hs wpot Psi vth) (ns_st_pr c g us Hs wpr pm) z y -
      ns69_EB c z`;;

let ns_st_mres = new_definition
 `ns_st_mres (c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm n =
    ns_cmean (ns69_h c) n (&2 * ns_aexp (ns69_h c) + &1 / &2)
             (ns_st_res c g us Hs wpot wpr Psi vth pm)`;;

(* g_r: minus the radial mean residual computed WITHOUT the mean pressure.   *)
let ns_st_gr = new_definition
 `ns_st_gr (c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth n =
    \p. lift(--(ns_st_mres c g us Hs wpot wpr Psi vth (\q. vec 0) n p$1))`;;

(* Mean velocity correction (beta, v, gamma) and wave covariances W_ab.       *)
let ns_st_meanc = new_definition
 `ns_st_meanc (c:ns69ctx) (g:ns69geo) us Hs wpot Psi vth n p =
    ns_cmean (ns69_h c) n (ns_aexp (ns69_h c)) (ns_st_vel c g us Hs wpot Psi vth) p -
    ns_bchart c n (fstcart p)`;;

let ns_st_cov = new_definition
 `ns_st_cov (c:ns69ctx) (g:ns69geo) us Hs wpot Psi vth n i j p =
    ns_thmean (\q th. lift((ns_ccyl (ns69_h c) n (ns_aexp (ns69_h c))
                                  (ns_st_vel c g us Hs wpot Psi vth) q th -
                           ns_cmean (ns69_h c) n (ns_aexp (ns69_h c))
                                  (ns_st_vel c g us Hs wpot Psi vth) q)$i *
                          (ns_ccyl (ns69_h c) n (ns_aexp (ns69_h c))
                                  (ns_st_vel c g us Hs wpot Psi vth) q th -
                           ns_cmean (ns69_h c) n (ns_aexp (ns69_h c))
                                  (ns_st_vel c g us Hs wpot Psi vth) q)$j)) p`;;

(* Defects (8.15) at a (Z, T) point: P, J_theta, J_z (with the base chart     *)
(* velocities V = bchart$2, G = bchart$3).                                    *)
let ns_st_defects = new_definition
 `ns_st_defects (c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth n (y:real^2) =
    let mc = ns_st_meanc c g us Hs wpot Psi vth n in
    let W = ns_st_cov c g us Hs wpot Psi vth n in
    vector[ns_rmom 0 (ns_st_gr c g us Hs wpot wpr Psi vth n) y;
           ns_rmom 2 (\p. lift(ns_bchart c n (fstcart p)$3 * mc p$2 + ns_bchart c n (fstcart p)$2 * mc p$3 +
                               mc p$3 * mc p$2 + drop(W 3 2 p))) y;
           ns_rmom 1 (\p. lift(&2 * ns_bchart c n (fstcart p)$3 * mc p$3 + mc p$3 pow 2 + drop(W 3 3 p))) y -
           &1 / &2 * ns_rmom 2 (ns_st_gr c g us Hs wpot wpr Psi vth n) y]:real^3`;;

(* Velocity amplitude of a wave potential (7.38): a = i k m n x C + r(C).     *)
let ns_vamp = new_definition
 `ns_vamp (c:ns69ctx) (g:ns69geo) us (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
          lab (m:int) i (p:real^(3,2)finite_sum) =
    ii * Cx(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) *
    ns_ccross (ns_pnormal (ns_beps (ns69_h c) (ns_lband lab)) (ns_lp c g us lab) (ns_lpz c g us lab)
                          (ns_lx0 c g us lab) (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab))
                          (fstcart p) (ns_vcoord c g lab (sndcart p)))
              (\k. wpot lab m k p) i +
    ns_curlrem (ns69_h c) (ns_lband lab) (\k. wpot lab m k) i p`;;

(* ------------------------------------------------------------------------- *)
(* Definition 9.4: correction state at stage j, as an explicit invariant.    *)
(* Parameters: context c, geometry g, cone constant us, primary velocity     *)
(* amplitudes w0 (harmonics +1, -1), stage j; state data as above. Clauses:  *)
(* (S) harmonic set and supports (the global lifted mean fields vanish on    *)
(* the axis r = 0, which no chart domain covers); (C) wave classes and       *)
(* cumulative bounds (9.9); (R) residual orders (9.8) with the decomposition *)
(* (9.3)-(9.5) on the lift; (Z) exact moments (9.10); (P) pressure           *)
(* reconstruction. Exponents of the normalized classes are those of          *)
(* (9.8)-(9.9); physical normalizations: potential A - 1/2, velocity A,      *)
(* pressure 2A, residual 2A + 1/2.                                           *)
(* ------------------------------------------------------------------------- *)

(* In (R) the residual wave amplitudes f are cut (ns_wcls_cut), so that      *)
(* Prop 9.1 can take them as sources. (R) has no zeta-weighted flat clause   *)
(* (tails are only sqrt(zeta)-flat); flatness is the physical bound (9.5),   *)
(* the paper's notion of flat. The class of the radial mean residual row g_r *)
(* and the physical flat-remainder bound (9.5) are both part of the paper's  *)
(* Definition 9.4 (Prop 9.3 decomposition).                                  *)
let ns_cstate = new_definition
 `ns_cstate (c:ns69ctx) (g:ns69geo) us
            (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) j
            (Hs:int->bool) (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
            (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
            (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1)
            (pm:real^(3,2)finite_sum->real^1) <=>
   let h = ns69_h c and n0 = ns69g_n0 g and P = ns_lenv c g us in
   FINITE Hs /\ ~(&0 IN Hs) /\ (!m. m IN Hs ==> --m IN Hs) /\
   (!p. (fstcart p)$1 = &0 ==> Psi p = vec 0 /\ vth p = vec 0 /\ pm p = vec 0) /\
   (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g P (&1) (\lab. wpot lab m i)) /\
   (!m. m IN Hs ==> ns_wcls_cut c g P (&1) (\lab. wpr lab m)) /\
   (!lab m i p. wpot lab (--m) i p = cnj(wpot lab m i p) /\ wpr lab (--m) p = cnj(wpr lab m p)) /\
   (!m. ~(m IN Hs) ==> !lab i. wpot lab m i = (\p. Cx(&0)) /\ wpr lab m = (\p. Cx(&0))) /\
   (!m i. 1 <= i /\ i <= 3
          ==> ns_wcls c g P (&1 / &2) (\lab. ns_vamp c g us wpot lab m i) /\
              ns_wcls c g P (&17 / &25) (\lab p. ns_vamp c g us wpot lab m i p - w0 lab m i p)) /\
   ns_Mcls c n0 (ns_aexp h - &1 / &2) (&9 / &10) Psi /\
   ns_Mcls c n0 (ns_aexp h) (&9 / &10) vth /\
   ns_Mcls c n0 (&2 * ns_aexp h) (&9 / &10) pm /\
   ns_mcls c n0 (&19 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$1)) /\
   ns_mcls c n0 (&9 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3)) /\
   (?mu. ns_mcls c n0 mu (ns_st_gr c g us Hs wpot wpr Psi vth)) /\
   (?f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex.
      (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g P (ns_Bexp j) (\lab. f lab m i)) /\
      (!lab m i p. f lab (--m) i p = cnj(f lab m i p)) /\
      (!l N. ALL (\i. 1 <= i /\ i <= 4) l
             ==> ?C. !z. z IN ns_local_domain h (ns_bQ n0 / &2)
                         ==> norm(iterated_partial l
                                    (ns_phys h (\z y. ns_st_res c g us Hs wpot wpr Psi vth pm z y -
                                                      ns_amean (ns_st_res c g us Hs wpot wpr Psi vth pm) z y -
                                                      ns_wave_field c g us Hs (&2 * ns_aexp h + &1 / &2) f z y))
                                    z)
                             <= C * ns_qq h z pow N)) /\
   ns_mcls c n0 (ns_Cexp j) (\n p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$2)) /\
   ns_mcls c n0 (ns_Cexp j) (\n p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$3)) /\
   ns_scls h n0 (ns_Cexp j) (ns_st_defects c g us Hs wpot wpr Psi vth) /\
   (!n y. n0 <= n /\ y IN ns_ztdom h
          ==> ns_rmom 2 (\p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$2)) y = &0 /\
              ns_rmom 1 (\p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3)) y = &0) /\
   (!n p. n0 <= n /\ p IN ns_ldom h
          ==> ns_view h n (&2 * ns_aexp h) pm p =
              ns_pmean c g n (ns_st_gr c g us Hs wpot wpr Psi vth n) p)`;;

(* ------------------------------------------------------------------------- *)
(* The link to Theorem 3.1: stage fields A j (potentials), B j (direct       *)
(* azimuthal fields), P j (pressures) on the local domain, in the form of    *)
(* the hypotheses of the summation Lemma 5.4: (5.30) for the increments      *)
(* j >= 1 with gains gn j -> oo and losses ell independent of j; the         *)
(* bound of the stage-0 velocity U_0 (only on the windows X1 <= X <= X2,     *)
(* X1 > 0, which contain the supports of the increments: this is all the     *)
(* residual comparison (5.39) uses, and all that the statement of Prop 5.5   *)
(* provides); the residual hypothesis (5.33) for the partial sums, uniform   *)
(* on the domain, with rates rho J -> oo, log factors and a flat             *)
(* remainder. The partial sum velocity is the curl of the summed potentials  *)
(* plus the summed direct fields (the potentials are summed before the       *)
(* curl).                                                                    *)
(* ------------------------------------------------------------------------- *)

let ns_prefix_vel = new_definition
 `ns_prefix_vel (A:num->real^(3,1)finite_sum->real^3) (B:num->real^(3,1)finite_sum->real^3) J =
    \z. ns_curl (\w. vsum(0..J) (\j. A j w)) z + vsum(0..J) (\j. B j z)`;;

let ns_prefix_pr = new_definition
 `ns_prefix_pr (P:num->real^(3,1)finite_sum->real^1) J = \z. vsum(0..J) (\j. P j z)`;;

let ns_qlog = new_definition
 `ns_qlog h (z:real^(3,1)finite_sum) = &1 + abs(log(ns_qq h z))`;;

let ns_stage_estimates = new_definition
 `ns_stage_estimates h qbig (A:num->real^(3,1)finite_sum->real^3)
                     (B:num->real^(3,1)finite_sum->real^3) (P:num->real^(3,1)finite_sum->real^1) <=>
   &0 < qbig /\ qbig <= &1 /\
   (!j. smooth_map_on (ns_local_domain h qbig) (A j) /\
        smooth_map_on (ns_local_domain h qbig) (B j) /\
        smooth_map_on (ns_local_domain h qbig) (P j)) /\
   (?gn ell.
      (!j. 1 <= j ==> &0 < gn j) /\ (!i j. 1 <= i /\ i <= j ==> gn i <= gn j) /\
      (!M. ?j. M <= gn j) /\
      (!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 4) l
             ==> ?C b. !z. z IN ns_local_domain h qbig
                           ==> norm(iterated_partial l (A j) z) +
                               norm(iterated_partial l (B j) z) +
                               norm(iterated_partial l (P j) z)
                               <= C * ns_qlog h z pow b * ns_qq h z rpow (gn j - ell (LENGTH l)))) /\
   (!X1 X2. &0 < X1
            ==> ?K. !l. ALL (\i. 1 <= i /\ i <= 4) l
                        ==> ?C b. !z. z IN ns_local_domain h qbig /\
                                      X1 <= ns_XX h z /\ ns_XX h z <= X2
                                      ==> norm(iterated_partial l (\z. ns_curl (A 0) z + B 0 z) z)
                                          <= C * ns_qlog h z pow b * ns_qq h z rpow (--(K (LENGTH l)))) /\
   (?rho Kr.
      (!M. ?J. M <= rho J) /\
      (!J l. ALL (\i. 1 <= i /\ i <= 4) l
             ==> ?C b. !N. ?C'.
                   !z. z IN ns_local_domain h qbig
                       ==> norm(iterated_partial l
                                  (\z. ns_residual (&1) (ns_prefix_vel A B J) (ns_prefix_pr P J) z) z)
                           <= C * ns_qlog h z pow b * ns_qq h z rpow (rho J - Kr (LENGTH l)) +
                              C' * ns_qq h z pow N))`;;

(* Additional structure needed for Theorem 3.1 (i), (iii), (iv) beyond the   *)
(* summation: azimuthal divergence-free direct fields; vanishing of every    *)
(* increment for X <= Xin and X >= Xext.                                     *)
let ns_stage_structure = new_definition
 `ns_stage_structure h qbig Xin Xext (A:num->real^(3,1)finite_sum->real^3)
                     (B:num->real^(3,1)finite_sum->real^3) (P:num->real^(3,1)finite_sum->real^1) <=>
   (!j z. z IN ns_local_domain h qbig
          ==> B j z$3 = &0 /\ fstcart z$1 * B j z$1 + fstcart z$2 * B j z$2 = &0 /\
              ns_div (B j) z = &0) /\
   (!j z. 1 <= j /\ z IN ns_local_domain h qbig /\ (ns_XX h z <= Xin \/ Xext <= ns_XX h z)
          ==> A j z = vec 0 /\ B j z = vec 0 /\ P j z = vec 0)`;;

(* The diagonal summation of Lemma 5.4 with cutoffs chi(a_j q); stage 0 is   *)
(* not cut (so the threshold q_star stays qbig).                             *)
let ns_cutsum = new_definition
 `ns_cutsum h (chi:real->real) (a:num->real) (X:num->real^(3,1)finite_sum->real^N) z =
    X 0 z + vsum {j | 1 <= j /\ ~(chi(a j * ns_qq h z) = &0)} (\j. chi(a j * ns_qq h z) % X j z)`;;

(* The difference sequence of a sequence of fields: D 0 = F 0 and            *)
(* D j = F j - F (j - 1) for j >= 1 (stage fields from a run of states).     *)
let ns_dseq = new_definition
 `ns_dseq (Fs:num->real^(3,1)finite_sum->real^N) j =
    if j = 0 then Fs 0 else \z. Fs j z - Fs (j - 1) z`;;

print_string "NS_BP_SEC69_F3_LOADED\n";;

(* ========================================================================= *)
(* Fragment f4: helper definitions for the statements: setup and band        *)
(* thresholds, phase normal and pulse system, linearized residual, primary   *)
(* data and covariance matrices; Section 8 profiles, the fixed data before   *)
(* the iteration, Theorem 4.6W, the exterior gauge, state regularity, chart  *)
(* stress; the physical fields of a state, the cycle step relation, the loss *)
(* ell_m of (9.17).                                                          *)
(* ========================================================================= *)

(* Setup: admissible fixed data, geometric choices, slot system, cone u.     *)
let ns69_setup = new_definition
 `ns69_setup (c:ns69ctx) (g:ns69geo) us <=>
    ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ &0 < us`;;

(* Raise the first band (the paper's "decrease q_star").                    *)
let ns69g_with_n0 = new_definition
 `ns69g_with_n0 ((n0,chi,sm,cen,r0,x0,chig,psi,chim,rhob,sgth,sgz,fiv):ns69geo) n1 =
    ((n1,chi,sm,cen,r0,x0,chig,psi,chim,rhob,sgth,sgz,fiv):ns69geo)`;;

let ns_eventually_g = new_definition
 `ns_eventually_g (g:ns69geo) (Q:ns69geo->bool) <=>
    ?N. !n1. N <= n1 ==> Q(ns69g_with_n0 g n1)`;;

(* Phase normal, its v-derivative and the damping d at a lifted point of a  *)
(* label (7.4), (7.5); the projected matrix A_Phi (7.6); complex actions.    *)
let ns_lnorm = new_definition
 `ns_lnorm (c:ns69ctx) (g:ns69geo) us lab (p:real^(3,2)finite_sum) =
    ns_pnormal (ns_beps (ns69_h c) (ns_lband lab)) (ns_lp c g us lab) (ns_lpz c g us lab)
               (ns_lx0 c g us lab) (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab))
               (fstcart p) (ns_vcoord c g lab (sndcart p))`;;

let ns_lnormd = new_definition
 `ns_lnormd (c:ns69ctx) (g:ns69geo) us lab (p:real^(3,2)finite_sum) =
    let F0 = ns_bF c (ns_lband lab) and G0 = ns_bG c (ns_lband lab) and x = fstcart p in
    vector[--(ns_lp c g us lab * ns_d1 1 F0 x + ns_lpz c g us lab * ns_d1 1 G0 x); &0;
           --(ns_beps (ns69_h c) (ns_lband lab) *
              (ns_lp c g us lab * ns_d1 2 F0 x + ns_lpz c g us lab * ns_d1 2 G0 x))]:real^3`;;

let ns_ldamp = new_definition
 `ns_ldamp (c:ns69ctx) (g:ns69geo) us lab (p:real^(3,2)finite_sum) =
    ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2 *
    (ns_lnorm c g us lab p dot ns_lnorm c g us lab p)`;;

let ns_Amat = new_definition
 `ns_Amat (K:real^3^3) (n:real^3) (n':real^3) =
    (lambda i k. --(K$i$k) + n$i * ((transp K ** n)$k - n'$k) / (n dot n)):real^3^3`;;

let ns_cmatv = new_definition
 `ns_cmatv (M:real^3^3) (t:num->complex) i = vsum (1..3) (\k. Cx(M$i$k) * t k)`;;

let ns_cdot = new_definition
 `ns_cdot (n:real^3) (t:num->complex) = vsum (1..3) (\k. Cx(n$k) * t k)`;;

let ns_cproj = new_definition
 `ns_cproj (n:real^3) (f:num->complex) i = f i - Cx(n$i / (n dot n)) * ns_cdot n f`;;

(* The pulse system (7.13) along v at a lifted point: residual of a          *)
(* candidate amplitude t (velocity) and pressure pi for source f.            *)
let ns_pulse_eq = new_definition
 `ns_pulse_eq (c:ns69ctx) (g:ns69geo) us lab (m:int)
              (t:num->real^(3,2)finite_sum->complex) (pi0:real^(3,2)finite_sum->complex)
              (f:num->real^(3,2)finite_sum->complex) (p:real^(3,2)finite_sum) <=>
    let n = ns_lnorm c g us lab p and n' = ns_lnormd c g us lab p
    and K = ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p)
    and kk = ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m in
    ns_cdot n (\k. t k p) = Cx(&0) /\
    (!i. 1 <= i /\ i <= 3
         ==> ns_cfac (ns69_h c) (ns_lband lab) % ns_tdir ns_vt (t i) p =
             ns_cmatv (ns_Amat K n n') (\k. t k p) i -
             Cx(real_of_int m pow 2 * ns_ldamp c g us lab p) * t i p -
             ns_cproj n (\k. f k p) i) /\
    pi0 p = ii * (ns_cdot n (ns_cmatv K (\k. t k p)) - ns_cdot n' (\k. t k p) +
                  ns_cdot n (\k. f k p)) / Cx(kk * (n dot n))`;;

(* Lifted linearized residual about U, P of a perturbation (W, Pw): the      *)
(* residual change minus the quadratic term (W.grad)W (graph operators).     *)
let ns_glin = new_definition
 `ns_glin h (U:real^(3,1)finite_sum->real^2->real^3) (P:real^(3,1)finite_sum->real^2->real^1)
            (W:real^(3,1)finite_sum->real^2->real^3) (Pw:real^(3,1)finite_sum->real^2->real^1) z y =
    ns_gresidual h (\z y. U z y + W z y) (\z y. P z y + Pw z y) z y - ns_gresidual h U P z y -
    vsum(1..3) (\j. W z y$j % ns_gpartial h j W z y)`;;

(* Real and imaginary part vectors of a complex amplitude family.           *)
let ns_revec = new_definition
 `ns_revec (a:num->real^(3,2)finite_sum->complex) p = vector[Re(a 1 p); Re(a 2 p); Re(a 3 p)]:real^3`;;

let ns_imvec = new_definition
 `ns_imvec (a:num->real^(3,2)finite_sum->complex) p = vector[Im(a 1 p); Im(a 2 p); Im(a 3 p)]:real^3`;;

(* Primary data (Prop 7.5): harmonics +-1 only, amplitudes in W_(1/2) with   *)
(* cutoff, and for each slow box (n, a) the auxiliary-averaged covariance    *)
(* of its two signed waves equals eps eta^2 T0-star (7.26), (7.30). The real *)
(* wave of the conjugate pair (a, cnj a) at harmonics +1, -1 is              *)
(* 2 Re(a e^(i Phi)) = 2 Re a cos Phi - 2 Im a sin Phi, hence the            *)
(* factors 2.                                                                *)
let ns_primary = new_definition
 `ns_primary (c:ns69ctx) (g:ns69geo) us
             (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) <=>
    (!lab m i. ~(m = &1) /\ ~(m = --(&1)) ==> w0 lab m i = (\p. Cx(&0))) /\
    (!lab i p. w0 lab (--(&1)) i p = cnj(w0 lab (&1) i p)) /\
    (!i. 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) (&1 / &2) (\lab. w0 lab (&1) i)) /\
    (!n a x k. ns69g_n0 g <= n /\ x IN ns_cdom (ns69_h c) /\
               ns69_Xa c < ns_Xc (ns69_h c) x /\ ns_Xc (ns69_h c) x < ns69_Xb c /\ (k = 1 \/ k = 2)
               ==> drop(ns_ymean (\p. lift(sum {T, F}
                          (\s. ns_rtcov (&2 % ns_revec (w0 (n,a,s) (&1)) p)
                                         (&2 % ns_imvec (w0 (n,a,s) (&1)) p)$k))) x) =
                   ns_beps (ns69_h c) n * ns_lcut c g (n,a,T) x pow 2 * ns_T0star c x$k)`;;

(* Properties of the primary covariance matrices Hm n a (one per slow box):  *)
(* strict cone for T0-star, Cramer weights y comparable to sqrt(S) zeta, and *)
(* their derivative bounds (7.25), uniformly over boxes; also the            *)
(* determinant bound |det H| >= c / S and jet bounds of the entries of H     *)
(* (7.29), needed to differentiate H^(-1) in Proposition 7.6. The entries    *)
(* of Hm are smooth on the shell, and the upper Cramer bound is as in        *)
(* (7.29), relative to the norm of T0.                                       *)
let ns_covmat_ok = new_definition
 `ns_covmat_ok (c:ns69ctx) (g:ns69geo) (Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2) <=>
    let dom = \na:num#(int#int#int). {p | ns69g_n0 g <= FST na /\ p IN ns_cshell c /\
                                          ~(ns_lcut c g (FST na,SND na,T) (fstcart p) = &0)} in
    (?c1 C. &0 < c1 /\
            !n a p. p IN dom (n,a)
                    ==> ns_strict_cone (Hm n a p) (ns_T0star c (fstcart p)) /\
                        c1 * sqrt(ns_bS n) * ns_shellw c p <= ns_cramer (Hm n a p) (ns_T0star c (fstcart p))$1 /\
                        c1 * sqrt(ns_bS n) * ns_shellw c p <= ns_cramer (Hm n a p) (ns_T0star c (fstcart p))$2 /\
                        norm(ns_cramer (Hm n a p) (ns_T0star c (fstcart p))) <=
                        C * sqrt(ns_bS n) * norm(ns_T0star c (fstcart p))) /\
    (!n a i j. smooth_map_on (ns_cshell c) (\p. lift(Hm n a p$i$j))) /\
    ns_wbound dom (\na. ns_beps (ns69_h c) (FST na)) (\na. ns_bS (FST na)) (\na. ns_shelld c)
              (\na. ns_shellw c) (&0)
              (\na p. ns_cramer (Hm (FST na) (SND na) p) (ns_T0star c (fstcart p))) /\
    (?c2. &0 < c2 /\
          !n a p. p IN dom (n,a) ==> c2 / ns_bS n <= abs(ns_det2 (Hm n a p))) /\
    ns_wbound dom (\na. ns_beps (ns69_h c) (FST na)) (\na. ns_bS (FST na)) (\na. ns_shelld c)
              (\na p. &1) (&0)
              (\na p. vector[Hm (FST na) (SND na) p$1$1; Hm (FST na) (SND na) p$1$2;
                              Hm (FST na) (SND na) p$2$1; Hm (FST na) (SND na) p$2$2]:real^4)`;;


(* Fixed one-dimensional profiles of Section 8: collar cutoff chi_m of X (0  *)
(* on an inner collar, 1 on an outer collar), the pressure bump rho-hat with *)
(* unit mass and the defect bumps (unit second, first moments), supported in *)
(* the reserved interval I_m = sqrt(2 [m1, m2]) of Theorem 4.6 (vi).         *)
let ns_geo_mean = new_definition
 `ns_geo_mean (c:ns69ctx) (g:ns69geo) <=>
    let i1 = sqrt(&2 * ns69_m1 c) and i2 = sqrt(&2 * ns69_m2 c) in
    smooth_map_on (:real^1) (lift o ns69g_chim g o drop) /\
    (?Xl Xr. ns69_Xa c < Xl /\ Xl < Xr /\ Xr < ns69_Xb c /\
             (!X. X <= Xl ==> ns69g_chim g X = &0) /\ (!X. Xr <= X ==> ns69g_chim g X = &1)) /\
    (!f. f IN {ns69g_rhob g, ns69g_sgth g, ns69g_sgz g}
         ==> smooth_map_on (:real^1) (lift o f o drop) /\ (!x. ~(f x = &0) ==> i1 < x /\ x < i2)) /\
    real_integral (real_interval[i1,i2]) (ns69g_rhob g) = &1 /\
    real_integral (real_interval[i1,i2]) (\x. x pow 2 * ns69g_sgth g x) = &1 /\
    real_integral (real_interval[i1,i2]) (\x. x * ns69g_sgz g x) = &1 /\
    (!j. j < 5 ==> smooth_map_on (:real^1) (lift o ns69g_fiv g j o drop) /\
                   (!x. ~(ns69g_fiv g j x = &0) ==> i1 < x /\ x < i2))`;;

(* The conclusion of Proposition 7.2 at a fixed geometry, with cut sources:  *)
(* the solutions are periodic, smooth on Edom and vanish off the slow,       *)
(* transverse and shell supports (support propagation along v), as Prop 9.1  *)
(* needs.                                                                    *)
let ns_pulse_solvable = new_definition
 `ns_pulse_solvable (c:ns69ctx) (g:ns69geo) us <=>
    !alpha (m:int) (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex).
      ~(m = &0) /\ (!i. 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. f lab i))
      ==> ?(t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
           (pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex).
            (!lab p. lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\
                     &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab
                     ==> ns_pulse_eq c g us lab m (t lab) (pr lab) (f lab) p) /\
            (!lab p i. lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ ns_vcoord c g lab (sndcart p) = &0
                       ==> t lab i p = Cx(&0)) /\
            (!i. 1 <= i /\ i <= 3 ==> ns_wcls c g (ns_lenv c g us) alpha (\lab. t lab i)) /\
            ns_wcls c g (ns_lenv c g us) (alpha + &1 / &2) pr /\
            (!lab. lab IN ns_labels c g
                   ==> (!i. ns_zper (t lab i)) /\ ns_zper (pr lab) /\
                       (!i. smooth_map_on (ns_Edom c g lab) (t lab i)) /\
                       smooth_map_on (ns_Edom c g lab) (pr lab)) /\
            (!lab. lab IN ns_labels c g
                   ==> (!i. ns_cdesc c lab (t lab i)) /\ ns_cdesc c lab (pr lab)) /\
            (!lab p. lab IN ns_labels c g /\ p IN ns_Edom c g lab /\
                     (~(fstcart p IN ns_Kstar c g lab) \/
                      ~(lift(FST(ns_rpair c g lab (sndcart p))) IN
                        closure (IMAGE lift {s:real | ~(ns69g_chig g s = &0)})) \/
                      ns_Xc (ns69_h c) (fstcart p) < ns69_Xa c \/ ns69_Xb c < ns_Xc (ns69_h c) (fstcart p))
                     ==> (!i. t lab i p = Cx(&0)) /\ pr lab p = Cx(&0))`;;

(* Everything fixed before the iteration (paper: q_big chosen once).         *)
let ns69_cyclable = new_definition
 `ns69_cyclable (c:ns69ctx) (g:ns69geo) us w0 <=>
    ns69_setup c g us /\ ns_geo_mean c g /\ ns_pulse_solvable c g us /\
    (?Hm. ns_covmat_ok c g Hm) /\ ns_primary c g us w0`;;

(* Profile part of the fixed data (Theorem 4.6 with the explicit weight).    *)
let ns69_prof_ok = new_definition
 `ns69_prof_ok (c:ns69ctx) <=>
   ns_leading_profiles (ns69_h c) (ns69_lam c) (ns69_Xa c) (ns69_Xb c) (ns69_Xan c)
     (ns69_Xv c) (ns69_cinf c) (ns69_cpatch c) (ns69_p1 c) (ns69_p2 c) (ns69_m1 c)
     (ns69_m2 c) (ns69_Fp c) (ns69_U c) (ns69_Pi c) /\
   &0 < ns69_aa c /\ &0 < ns69_ab c /\
   (?c0. &0 < c0 /\
         !X eta. ns69_Xa c < X /\ X < ns69_Xb c /\ abs eta < &1
                 ==> c0 * ns_flatw (ns69_aa c) (ns69_ab c) (ns69_Xa c) (ns69_Xb c) X <=
                     sqrt(ns_profT0th (ns69_h c) (ns69_Fp c) (ns69_U c) X eta pow 2 +
                          ns_profT0z (ns69_h c) (ns69_Fp c) (ns69_U c) (ns69_Pi c) X eta pow 2)) /\
   (!l. ALL (\i. 1 <= i /\ i <= 2) l
        ==> ?C m. !X eta. ns69_Xa c < X /\ X < ns69_Xb c /\ abs eta < &1
                  ==> norm(iterated_partial l
                             (\w:real^2. vector[ns_profT0th (ns69_h c) (ns69_Fp c) (ns69_U c) (w$1) (w$2);
                                                ns_profT0z (ns69_h c) (ns69_Fp c) (ns69_U c) (ns69_Pi c)
                                                           (w$1) (w$2)]:real^2)
                             (vector[X; eta]))
                      <= C * ns_flatw (ns69_aa c) (ns69_ab c) (ns69_Xa c) (ns69_Xb c) X *
                         inv(ns_delta (ns69_Xa c) (ns69_Xb c) X) pow m)`;;

(* Theorem 4.6 strengthened by the explicit weight (6.23).                   *)
let NS_THEOREM_4_6W_STATEMENT = new_definition
 `NS_THEOREM_4_6W_STATEMENT <=> ?c:ns69ctx. ns69_prof_ok c`;;

(* Exterior gauge of the base potential: A_B vanishes beyond some            *)
(* X_ext (true for the potential (5.27): zero axial moments).                *)
let ns_base_ext_gauge = new_definition
 `ns_base_ext_gauge (c:ns69ctx) <=>
    ?Xe. ns69_Xb c <= Xe /\
         !z. drop(sndcart z) < &1 /\ Xe <= ns_XX (ns69_h c) z ==> ns69_AB c z = vec 0`;;

(* Union of the band chart regions of the bands n >= n0, in the lifted       *)
(* global space: r > 0, t < 1, q < 4 Q_n0. The L8.6 / L8.8 / P8.3            *)
(* increments are smooth only there, and a cutoff would spoil the exact      *)
(* band-n0 cancellation.                                                     *)
let ns_creg = new_definition
 `ns_creg (c:ns69ctx) (g:ns69geo) =
    {p:real^(3,2)finite_sum | &0 < (fstcart p)$1 /\ (fstcart p)$3 < &1 /\
                              ns_q (ns69_h c) ((fstcart p)$2) (&1 - (fstcart p)$3) < &4 * ns_bQ (ns69g_n0 g)}`;;

(* Regularity of state data (all clauses (S) of Definition 9.4 except the    *)
(* exponents): finite harmonic set, cut-off smooth wave amplitudes, smooth   *)
(* Z^2-periodic mean fields off the axis (smooth and periodic on the chart   *)
(* regions ns_creg only).                                                    *)
let ns_st_regular = new_definition
 `ns_st_regular (c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
                (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
                (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
                (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1)
                (pm:real^(3,2)finite_sum->real^1) <=>
    FINITE Hs /\ ~(&0 IN Hs) /\
    (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) (&0) (\lab. wpot lab m i)) /\
    (!m. m IN Hs ==> ns_wcls_cut c g (ns_lenv c g us) (&0) (\lab. wpr lab m)) /\
    (!G. G IN {Psi, vth, pm}
         ==> smooth_map_on (ns_creg c g) G /\
             (!p a. p IN ns_creg c g /\ ns_zvec a ==> G (ns_tshift a p) = G p))`;;

(* Chart stress Sigma = Q^(2A) T_phys (8.3).                                 *)
let ns_bstress = new_definition
 `ns_bstress (c:ns69ctx) n (x:real^3) =
    let m = ns_unchart (ns69_h c) n x in
    let z = pastecart (vector[m$1; &0; m$2]:real^3) (lift(m$3)) in
    ns_bQ n rpow (&2 * ns_aexp (ns69_h c)) % vector[drop(ns69_Tth c z); drop(ns69_Tz c z)]:real^2`;;

(* c_rho = (1/2) int R^2 rho dR at a (Z, T) point (8.15).                    *)
let ns_crho = new_definition
 `ns_crho (c:ns69ctx) (g:ns69geo) (y:real^2) =
    &1 / &2 * real_integral {s | &0 <= s} (\s. s pow 2 * ns_rhoc c g (vector[s; y$1; y$2]:real^3))`;;

let ns_zt = new_definition `ns_zt (p:real^(3,2)finite_sum) = vector[(fstcart p)$2; (fstcart p)$3]:real^2`;;


(* ------------------------------------------------------------------------- *)
(* Further definitions. The common threshold qbig = Q_(n0) / 2 of            *)
(* Lemma 9.7 and its local domain; the physical potential, direct azimuthal  *)
(* field, pressure and velocity of a state; the loss ell_m of (9.17); the    *)
(* relation between consecutive states produced by Proposition 9.6 (the      *)
(* increment classes of its conclusion).                                     *)
(* ------------------------------------------------------------------------- *)

let ns69_qbig = new_definition `ns69_qbig (g:ns69geo) = ns_bQ (ns69g_n0 g) / &2`;;

let ns69_dom = new_definition
 `ns69_dom (c:ns69ctx) (g:ns69geo) = ns_local_domain (ns69_h c) (ns69_qbig g)`;;

let ns_st_ppot = new_definition
 `ns_st_ppot (c:ns69ctx) (g:ns69geo) us Hs wpot Psi =
    ns_phys (ns69_h c) (ns_st_pot c g us Hs wpot Psi)`;;

let ns_st_dir = new_definition
 `ns_st_dir (c:ns69ctx) (vth:real^(3,2)finite_sum->real^1) =
    \z:real^(3,1)finite_sum. ns69_BB c z + drop(ns_restrict (ns69_h c) vth z) % ns_eth (fstcart z)`;;

let ns_st_ppr = new_definition
 `ns_st_ppr (c:ns69ctx) (g:ns69geo) us Hs wpr pm = ns_phys (ns69_h c) (ns_st_pr c g us Hs wpr pm)`;;

let ns_st_pvel = new_definition
 `ns_st_pvel (c:ns69ctx) (g:ns69geo) us Hs wpot Psi vth =
    ns_phys (ns69_h c) (ns_st_vel c g us Hs wpot Psi vth)`;;

let ns_ell = new_definition
 `ns_ell h m = &2 * ns_aexp h + &8 * &(m + 1) pow 4`;;

let ns_cstep = new_definition
 `ns_cstep (c:ns69ctx) (g:ns69geo) us j
           (Hs:int->bool) (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
           (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
           (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1)
           (pm:real^(3,2)finite_sum->real^1)
           (Hs':int->bool) (wpot':num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
           (wpr':num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
           (Psi':real^(3,2)finite_sum->real^1) (vth':real^(3,2)finite_sum->real^1)
           (pm':real^(3,2)finite_sum->real^1) <=>
    Hs SUBSET Hs' /\
    (!m i. m IN Hs' /\ 1 <= i /\ i <= 3
           ==> ns_wcls_cut c g (ns_lenv c g us) (ns_Bexp j + &1 / &2 - ns_kap)
                 (\lab p. wpot' lab m i p - wpot lab m i p)) /\
    (!m. m IN Hs'
         ==> ns_wcls_cut c g (ns_lenv c g us) (ns_Bexp j + &1 / &2 - ns_kap)
               (\lab p. wpr' lab m p - wpr lab m p)) /\
    ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) (ns_Hexp j) (\p. Psi' p - Psi p) /\
    ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) (ns_Hexp j) (\p. vth' p - vth p) /\
    ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) (ns_Hexp j) (\p. pm' p - pm p)`;;

print_string "NS_BP_SEC69_F4_LOADED\n";;

