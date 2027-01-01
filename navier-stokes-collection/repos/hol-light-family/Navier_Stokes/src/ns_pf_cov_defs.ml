(* ========================================================================= *)
(* Unit ns_pf_cov_defs: shared definitions for the explicit Proposition 7.5: *)
(* bhat, covariance columns, H, the primary amplitudes w0, the u_star cone   *)
(* condition (7.1) and the strengthened homogeneous-pulse predicate (7.21).  *)
(* Loaded by ns_pf_cov, ns_pf_pulse and ns_pf_cycle so that all three use    *)
(* the SAME constants.                                                       *)
(* ========================================================================= *)

needs "src/ns_sec69_base.ml";;

prioritize_real();;

type_invention_error := true;;

let ns_pf_cov_bhat = new_definition
 `ns_pf_cov_bhat (c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
                 (lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum) =
    if sndcart p IN ns_rect c g (ns69g_r0 g) lab
    then (ns69g_chig g (FST(ns_rpair c g lab (sndcart p))) *
          ns69g_psi g (ns_vcoord c g lab (sndcart p) / ns_Ls c g lab)) % th lab p
    else vec 0`;;

(* Covariance column (7.23), (7.27): C(b) = <<b_r b_tan>_theta>_Y = (1/2) <bhat_r bhat_tan>_Y. *)
let ns_pf_cov_col = new_definition
 `ns_pf_cov_col (c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
                (lab:num#(int#int#int)#bool) (x:real^3) =
    ns_ymean (\p. ns_rtcov (ns_pf_cov_bhat c g th lab p) (vec 0)) x`;;

(* H = [C(b+) | C(b-)] of the slow box (n, a), columns indexed by the sign T, F; *)
(* zero for boxes that are not labels.                                         *)
let ns_pf_cov_H = new_definition
 `ns_pf_cov_H (c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
              n (a:int#int#int) (p:real^(3,2)finite_sum) =
    if (n,a,T) IN ns_labels c g
    then (lambda i j. if j = 1 then ns_pf_cov_col c g th (n,a,T) (fstcart p)$i
                      else ns_pf_cov_col c g th (n,a,F) (fstcart p)$i):real^2^2
    else mat 0`;;

(* Harmonic +-1 coefficients of eta_beta W0, W0 = sqrt(eps) sum_s a_s b_s (7.24),        *)
(* a_s = sqrt(y_s), y = H^-1 T0star (Cramer), on the open shell, zero elsewhere.          *)
let ns_pf_cov_w0 = new_definition
 `ns_pf_cov_w0 (c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
               (lab:num#(int#int#int)#bool) (m:int) i (p:real^(3,2)finite_sum) =
    if (m = &1 \/ m = --(&1)) /\ p IN ns_cshell c
    then Cx(sqrt(ns_beps (ns69_h c) (ns_lband lab)) / &2 *
            ns_lcut c g (ns_lband lab,ns_lbox lab,T) (fstcart p) *
            sqrt(ns_cramer (ns_pf_cov_H c g th (ns_lband lab) (ns_lbox lab) p)
                           (ns_T0star c (fstcart p))$(if SND(SND lab) then 1 else 2)) *
            ns_pf_cov_bhat c g th lab p$i)
    else Cx(&0)`;;

(* The paper's choice (7.1) of u_star: strict cone of T0star with margin e0 in the frame  *)
(* N, K, c0 fixed at the label representatives, on every doubled slow box of a label.    *)
let ns_pf_cov_ucone = new_definition
 `ns_pf_cov_ucone (c:ns69ctx) (g:ns69geo) us <=>
    ?e0. &0 < e0 /\
         !lab x. lab IN ns_labels c g /\ x IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
                 x IN ns_cdom (ns69_h c) /\ ns69_Xa c < ns_Xc (ns69_h c) x /\
                 ns_Xc (ns69_h c) x < ns69_Xb c
                 ==> ns_T0star c x dot ns_lN c g lab < &0 /\
                     abs(ns_lc0 c g lab * (ns_T0star c x dot ns_lK c g lab)) * sqrt(&1 + us pow 2) <=
                     (&1 - e0) * us * abs(ns_T0star c x dot ns_lN c g lab)`;;

(* Strengthened Lemma 7.4 (7.21) with fixed constants C, c1: real homogeneous m = 1 pulses, *)
(* smooth on E+, independent of xi, radial component x = th$1 with c1 P <= x <= C P, the   *)
(* frame ratio y / x = c0 sqrt(1 + s^2) + O(1/S) with y = th_tan . N_a, N_a = (K_z, -K_th), *)
(* K_a = n_tan / |n_tan|, and polynomial jets C S^b P, on the doubled-box label domain.     *)
let ns_pf_cov_hpulse = new_definition
 `ns_pf_cov_hpulse (c:ns69ctx) (g:ns69geo) us C c1
                   (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) <=>
    (!lab. lab IN ns_labels c g
       ==> smooth_map_on (ns_Edom c g lab) (th lab) /\
           (!p q. p IN ns_Edom c g lab /\ q IN ns_Edom c g lab /\ fstcart p = fstcart q /\
                  ns_vcoord c g lab (sndcart p) = ns_vcoord c g lab (sndcart q)
                  ==> th lab p = th lab q) /\
           (!p. p IN ns_Ecl c g lab /\ fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
                &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab
                ==> ns_cfac (ns69_h c) (ns_lband lab) % ns_tdir ns_vt (th lab) p =
                    ns_Amat (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p))
                            (ns_lnorm c g us lab p) (ns_lnormd c g us lab p) ** th lab p -
                    ns_ldamp c g us lab p % th lab p /\
                    ns_lnorm c g us lab p dot th lab p = &0 /\
                    c1 * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)) <= th lab p$1 /\
                    th lab p$1 <= C * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)) /\
                    abs((th lab p$2 * ns_lnorm c g us lab p$3 - th lab p$3 * ns_lnorm c g us lab p$2) /
                        sqrt(ns_lnorm c g us lab p$2 pow 2 + ns_lnorm c g us lab p$3 pow 2) -
                        ns_lc0 c g lab *
                        sqrt(&1 + ns_lslope c g us lab (ns_vcoord c g lab (sndcart p)) pow 2) *
                        th lab p$1)
                    <= C / ns_bS (ns_lband lab) * th lab p$1)) /\
    (!l. ALL (\i. 1 <= i /\ i <= 5) l
         ==> ?C' b. !lab p. lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\
                            fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
                            &0 <= ns_vcoord c g lab (sndcart p) /\
                            ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab
                            ==> norm(iterated_partial l (th lab) p) <=
                                C' * ns_bS (ns_lband lab) pow b *
                                ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))`;;

