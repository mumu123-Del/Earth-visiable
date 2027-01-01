(* ========================================================================= *)
(* Unit ns_t46_p410_base: the definitions and generic tools (fragments f0,   *)
(* f2, f3 of ns_t46_p410) for the proof of Prop 4.10, shared by the units    *)
(* ns_t46_p410a (B.1 and Prop B.2), ns_t46_p410b (B.3-B.6) and ns_t46_p410c  *)
(* (B.7-B.8) and by the assembly unit ns_t46_p410.                           *)
(* ========================================================================= *)

(* ========================================================================= *)
(* Unit ns_t46_p410: Proposition 4.10 of the paper, the inner axis profile   *)
(* (Appendix B), as NS_PROP_4_10.                                            *)
(*                                                                           *)
(* The proof of NS_PROP_4_10 is reduced to four component statements of      *)
(* Appendix B (fragment f1):                                                 *)
(*   NS_T46P410_B1   (B.1: choice of the axis thresholds delta, sigma),     *)
(*   NS_T46P410_B2   (Prop B.2: the analytic stress-free axis profile with  *)
(*                    the approximation (B.13)),                             *)
(*   NS_T46P410_B3B6 (Prop B.3, Lemma B.4, Prop B.5, Cor B.6 and the bounds *)
(*                    (B.32) of Lemma B.7: continuation to Xi = 110),        *)
(*   NS_T46P410_B7B8 (the transition (B.33)-(B.34) of B.7 and Prop B.8:      *)
(*                    continuation from Xi to Xh with matched moments).      *)
(* Fragment f0: the definitions of the interfaces between these results.   *)
(* ========================================================================= *)

needs "src/ns_t46_base.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Axis data (B.1): U_s = 4 eta + j0, H_s = D eta + d U_s,                    *)
(* Z_s = -A (1 - 2 eta U_s) U_s - H_s U_s' - d Pi0' + 4 A eta Pi0,            *)
(* chi = H_s^2 / (H_s^2 + sigma^2), zeta = -L H_s / (H_s^2 + sigma^2) and the *)
(* axis amplitude phi_s = exp(Lam int_0^eta zeta) of (B.3), written with the *)
(* change of variables w = s eta so that it is one formula for all eta.     *)
(* ------------------------------------------------------------------------- *)

let p410_Us = new_definition
 `p410_Us j0 eta = &4 * eta + j0`;;

let p410_Hs = new_definition
 `p410_Hs h j0 eta = (&1 / &2 - h) * eta + ns_dd eta * p410_Us j0 eta`;;

let p410_Zs = new_definition
 `p410_Zs h j0 (Pi0:real->real) eta =
    --((&1 / &2 + h) * (&1 - &2 * eta * p410_Us j0 eta) * p410_Us j0 eta) -
    p410_Hs h j0 eta * &4 - ns_dd eta * real_derivative Pi0 eta +
    &4 * (&1 / &2 + h) * eta * Pi0 eta`;;

let p410_chi = new_definition
 `p410_chi h j0 sg eta =
    p410_Hs h j0 eta pow 2 / (p410_Hs h j0 eta pow 2 + sg pow 2)`;;

let p410_zeta = new_definition
 `p410_zeta h j0 sg eta =
    --(ns_Lh h eta * p410_Hs h j0 eta) / (p410_Hs h j0 eta pow 2 + sg pow 2)`;;

let p410_phis = new_definition
 `p410_phis h j0 sg Lam eta =
    exp(Lam * eta * real_integral (real_interval[&0,&1]) (\s. p410_zeta h j0 sg (s * eta)))`;;

(* The comparison function f0(z) = sum over n of (-z/2)^n / (n! (n+1)!).     *)
let p410_f0 = new_definition
 `p410_f0 z = real_infsum (from 0) (\n. (--(z / &2)) pow n / (&(FACT n) * &(FACT(n + 1))))`;;

(* ------------------------------------------------------------------------- *)
(* The natural axis profile (B.12) from its normalized parts (Phi, u), maps  *)
(* of (Y, eta) with Y = Lam X:  F = phi_s Phi(Lam X, eta) / C (F = phi / C), *)
(* U = U_s + u(Lam X, eta) / Lam.                                            *)
(* ------------------------------------------------------------------------- *)

let p410_natF = new_definition
 `p410_natF h j0 sg Lam C (Phi:real^2->real^1) =
    \w:real^2. lift(p410_phis h j0 sg Lam (w$2) * drop(Phi(vector[Lam * w$1; w$2])) / C)`;;

let p410_natU = new_definition
 `p410_natU j0 Lam (u:real^2->real^1) =
    \w:real^2. lift(p410_Us j0 (w$2) + drop(u(vector[Lam * w$1; w$2])) / Lam)`;;

(* The pressure Pi0 + Cp, smooth across the axis: Cp = X times the radial    *)
(* average of F^2 (equal to the cumulative integral of F^2 for X >= 0).      *)
let p410_sq = new_definition
 `p410_sq (Fp:real^2->real^1) = \w:real^2. lift(drop(Fp w) pow 2)`;;

let p410_press = new_definition
 `p410_press (Pi0:real->real) (Fp:real^2->real^1) =
    \w:real^2. lift(Pi0(w$2) + w$1 * ns_avg (p410_sq Fp) (w$1) (w$2))`;;

let p410_pXX = new_definition
 `p410_pXX (f:real^2->real^1) X eta = drop(iterated_partial [1;1] f (vector[X; eta]))`;;

(* The equations (B.15) with vanishing leading residual stress, in the      *)
(* regular (axis-integrated) form, with radial pressure balance built into  *)
(* the pressure p410_press:                                                  *)
(*   -2 L (X F_XX + 2 F_X) = F Sq,   -2 L (X U_XX + U_X) = Sn.               *)
let p410_sfree = new_definition
 `p410_sfree h (Pi0:real->real) (Fp:real^2->real^1) (U:real^2->real^1) X eta <=>
    --(&2 * ns_Lh h eta * (X * p410_pXX Fp X eta + &2 * ns_pX Fp X eta)) =
      ns_pv Fp X eta * ns_profSq h Fp U X eta /\
    --(&2 * ns_Lh h eta * (X * p410_pXX U X eta + ns_pX U X eta)) =
      ns_profSn h U (p410_press Pi0 Fp) X eta`;;

(* ------------------------------------------------------------------------- *)
(* Representation of real analyticity in eta.  A profile g has a holomorphic *)
(* collar on [a,b] if there is one complex neighbourhood Om of [-1,1] such   *)
(* that every mixed derivative of g (multi-index l) has, for a <= Y <= b, a  *)
(* holomorphic extension in eta to Om, jointly continuous in (Y, z) and      *)
(* uniformly bounded.                                                        *)
(* ------------------------------------------------------------------------- *)

let p410_hcol = new_definition
 `p410_hcol a b (g:real^2->real^1) <=>
    ?Om. open Om /\ (!eta. abs eta <= &1 ==> Cx eta IN Om) /\
         !l. ALL (\i. i = 1 \/ i = 2) l
             ==> ?(G:real->complex->complex) B.
                   (!Y. a <= Y /\ Y <= b ==> G Y holomorphic_on Om) /\
                   (\p:real^(1,2)finite_sum. G (drop(fstcart p)) (sndcart p))
                     continuous_on (interval[lift a,lift b] PCROSS Om) /\
                   (!Y zz. a <= Y /\ Y <= b /\ zz IN Om ==> norm(G Y zz) <= B) /\
                   (!Y eta. a <= Y /\ Y <= b /\ abs eta < &1
                            ==> G Y (Cx eta) =
                                Cx(drop(iterated_partial l g (vector[Y; eta]))))`;;

(* ------------------------------------------------------------------------- *)
(* Output of Prop B.2 for one (Lam, C): the normalized parts (Phi, u) are    *)
(* smooth near [0, 4.1] x [-1,1], Phi(0,eta) = 1, u(0,eta) = 0, analytic in  *)
(* eta (holomorphic collar), the profile (B.12) solves (B.15) on            *)
(* 0 <= Lam X <= 4.1, and (B.13) holds with constants Cf l (l = multi-index) *)
(* independent of Lam and C.                                                 *)
(* ------------------------------------------------------------------------- *)

let p410_natprof = new_definition
 `p410_natprof h (Pi0:real->real) j0 sg Lam C (Cf:num list->real)
               (Phi:real^2->real^1) (u:real^2->real^1) <=>
    (?V. open V /\ ns_bp_cstrip (&0) (&41 / &10) SUBSET V /\
         smooth_map_on V Phi /\ smooth_map_on V u) /\
    (!eta. abs eta <= &1 ==> Phi(vector[&0; eta]) = lift(&1) /\ u(vector[&0; eta]) = vec 0) /\
    p410_hcol (&0) (&41 / &10) Phi /\ p410_hcol (&0) (&41 / &10) u /\
    (!X eta. &0 <= X /\ Lam * X <= &41 / &10 /\ abs eta <= &1
             ==> p410_sfree h Pi0 (p410_natF h j0 sg Lam C Phi) (p410_natU j0 Lam u) X eta) /\
    (!l Y eta. ALL (\i. i = 1 \/ i = 2) l /\ &0 <= Y /\ Y <= &41 / &10 /\ abs eta <= &1
       ==> abs(drop(iterated_partial l
                      (\w:real^2. Phi w - lift(p410_f0(w$1 * p410_chi h j0 sg (w$2))))
                      (vector[Y; eta]))) <= Cf l / Lam /\
           abs(drop(iterated_partial l
                      (\w:real^2. u w + lift(w$1 * p410_Zs h j0 Pi0 (w$2) /
                                             (&2 * ns_Lh h (w$2))))
                      (vector[Y; eta]))) <= Cf l / Lam)`;;

(* ------------------------------------------------------------------------- *)
(* Output of Props B.3-B.6 for the inner part [0, Xi), Xi = 110: the        *)
(* clauses of Prop 4.10 that concern X < 110 (axis value, T0 = 0 on         *)
(* (0, Xa], relaxed cone on (Xa, 110), vs > 2 on the first collar, the      *)
(* endpoint margin at Xa, the factorization (4.33) and the uniform analytic *)
(* collar on [0, Xan]), with Xa = 4 / Lam.                                   *)
(* ------------------------------------------------------------------------- *)

let p410_stage2 = new_definition
 `p410_stage2 h (Pi0:real->real) j0 Lam t1 Xan (Fp:real^2->real^1) (U:real^2->real^1) <=>
   &0 < t1 /\ &4 / Lam < Xan /\ Xan < &110 /\
   (!eta. abs eta <= &1 ==> ns_pv U (&0) eta = &4 * eta + j0) /\
   (!X eta. &0 < X /\ X <= &4 / Lam /\ abs eta <= &1
            ==> ns_bp_T0thm h Fp U X eta = &0 /\
                ns_bp_T0zm h Fp U (ns_bp_press Pi0 Fp) X eta = &0) /\
   (!X eta. &4 / Lam < X /\ X < &110 /\ abs eta <= &1
            ==> ns_bp_relm h Fp U (ns_bp_press Pi0 Fp) X eta) /\
   (!X eta. &4 / Lam < X /\ X <= Xan /\ abs eta <= &1
            ==> &2 < ns_profa Fp X eta + ns_profbs Fp U X eta pow 2 / ns_profa Fp X eta) /\
   (?cex. &0 < cex /\
          !eta. abs eta <= &1
                ==> &0 < ns_profa Fp (&4 / Lam) eta /\
                    &2 + cex < ns_profa Fp (&4 / Lam) eta +
                               ns_profbs Fp U (&4 / Lam) eta pow 2 /
                               ns_profa Fp (&4 / Lam) eta) /\
   (?eps (ga:real^1->real^1) (Ba:real^2->real^2) c.
      &0 < eps /\ &4 / Lam * exp eps <= Xan /\ &0 < c /\
      (?W. open W /\ (!y. &0 <= y /\ y <= eps ==> lift y IN W) /\
           smooth_map_on W ga) /\
      &0 < drop(ga(lift(&0))) /\
      (?W. open W /\ ns_bp_cstrip (&0) eps SUBSET W /\ smooth_map_on W Ba) /\
      (!eta. abs eta <= &1
             ==> Ba(vector[&0; eta]) =
                 ns_pv Fp (&4 / Lam) eta %
                 vector[ns_profa Fp (&4 / Lam) eta;
                        --(ns_profbs Fp U (&4 / Lam) eta)]) /\
      (!X eta. &4 / Lam < X /\ X <= &4 / Lam * exp eps /\ abs eta <= &1
               ==> ns_bp_T0vecm h Fp U (ns_bp_press Pi0 Fp) (vector[X; eta]) =
                   (exp(--(t1 pow 2 / log(X / (&4 / Lam)) pow 2)) *
                    drop(ga(lift(log(X / (&4 / Lam)))))) %
                   Ba(vector[log(X / (&4 / Lam)); eta])) /\
      (!X eta. &4 / Lam < X /\ X <= &4 / Lam * exp eps /\ abs eta <= &1
               ==> c * exp(--(t1 pow 2 / log(X / (&4 / Lam)) pow 2)) <=
                   norm(ns_bp_T0vecm h Fp U (ns_bp_press Pi0 Fp) (vector[X; eta]))) /\
      (!l. ALL (\i. 1 <= i /\ i <= 2) l
           ==> ?C m. !X eta. &4 / Lam < X /\ X <= &4 / Lam * exp eps /\
                             abs eta < &1
                             ==> norm(iterated_partial l
                                          (ns_bp_T0vecm h Fp U (ns_bp_press Pi0 Fp))
                                          (vector[X; eta])) <=
                                 C * exp(--(t1 pow 2 / log(X / (&4 / Lam)) pow 2)) *
                                 log(X / (&4 / Lam)) rpow (--(&m)))) /\
   ns_p55_uniform_collar h Xan Fp U (p410_press Pi0 Fp)`;;

(* ------------------------------------------------------------------------- *)
(* The exit data at Xi = 110 (end of Prop B.5, bounds (B.32)), the input of *)
(* the transition (B.34) and of Prop B.8.  The profile is smooth near       *)
(* [0, oo) x [-1,1] with F > 0; from some Xe < 110 on, U is independent of  *)
(* X and F is proportional to X^(-2/5) (a = .8, D_X U = 0); at Xi: p1 > 2,  *)
(* W <= -2.7, the gradient term -Hc (log E)_eta >= -dl, U is ep-close to    *)
(* 4 eta in C^1, and log(C E), (log E)_eta and the five cumulative integrals *)
(* with their eta-derivatives (scaled by the powers of C that make them of  *)
(* order one) are bounded by B.                                              *)
(* ------------------------------------------------------------------------- *)

let p410_exit = new_definition
 `p410_exit h ep dl B C (Fp:real^2->real^1) (U:real^2->real^1) <=>
   ?V Xe. open V /\ ns_bp_chalf (&0) SUBSET V /\ smooth_map_on V Fp /\ smooth_map_on V U /\
          &0 < Xe /\ Xe < &110 /\
          (!X eta. &0 <= X /\ abs eta <= &1 ==> &0 < ns_pv Fp X eta) /\
          (!w:real^2. w IN V /\ Xe <= w$1
                      ==> U w = U(vector[&110; w$2]) /\
                          Fp w = (w$1 / &110) rpow (--(&2 / &5)) % Fp(vector[&110; w$2])) /\
          (!eta. abs eta <= &1
             ==> &2 < ns_bp_ps1m h Fp U (&110) eta /\
                 ns_bp_Wm h U (&110) eta <= --(&27 / &10) /\
                 --dl <= --(((&1 / &2 - h) * eta + ns_dd eta * ns_pv U (&110) eta) *
                            ns_peta Fp (&110) eta / ns_pv Fp (&110) eta) /\
                 abs(ns_pv U (&110) eta - &4 * eta) <= ep /\
                 abs(ns_peta U (&110) eta - &4) <= ep /\
                 abs(log(C * ns_profE Fp (&110) eta)) <= B /\
                 abs(ns_peta Fp (&110) eta / ns_pv Fp (&110) eta) <= B /\
                 abs(ns_momM U (&110) eta) <= B /\
                 abs(ns_bp_deta (ns_momM U) (&110) eta) <= B /\
                 C * abs(ns_momI Fp (&110) eta) <= B /\
                 C * abs(ns_bp_deta (ns_momI Fp) (&110) eta) <= B /\
                 C * abs(ns_momJ Fp U (&110) eta) <= B /\
                 C * abs(ns_bp_deta (ns_momJ Fp U) (&110) eta) <= B /\
                 abs(ns_momS Fp U (&110) eta) <= B /\
                 abs(ns_bp_deta (ns_momS Fp U) (&110) eta) <= B /\
                 C pow 2 * abs(ns_momCp Fp (&110) eta) <= B /\
                 C pow 2 * abs(ns_bp_deta (ns_momCp Fp) (&110) eta) <= B)`;;

(* ------------------------------------------------------------------------- *)
(* Output of B.7 (transition (B.34)) and Prop B.8 for one amplitude C: a    *)
(* continuation (F2, U2) of (Fp, U), equal to it for X <= 110, smooth near  *)
(* [0, Xh] x [-1,1] (XR = 110 (C Pstar)^10, Xh = XR e^-5), F2 > 0, the       *)
(* relaxed cone on [110, Xh], the reference pair near Xh and the five        *)
(* cumulative integrals of the reference pair at Xh.                         *)
(* ------------------------------------------------------------------------- *)

let p410_stage3 = new_definition
 `p410_stage3 h (Pi0:real->real) Pstar C (Fp:real^2->real^1) (U:real^2->real^1)
              (F2:real^2->real^1) (U2:real^2->real^1) <=>
   (!w:real^2. w$1 <= &110 ==> F2 w = Fp w /\ U2 w = U w) /\
   (?V. open V /\ ns_bp_cstrip (&0) ((&110 * (C * Pstar) pow 10) * exp(--(&5))) SUBSET V /\
        smooth_map_on V F2 /\ smooth_map_on V U2) /\
   (!X eta. &0 <= X /\ X <= (&110 * (C * Pstar) pow 10) * exp(--(&5)) /\ abs eta <= &1
            ==> &0 < ns_pv F2 X eta) /\
   (!X eta. &110 <= X /\ X <= (&110 * (C * Pstar) pow 10) * exp(--(&5)) /\ abs eta <= &1
            ==> ns_bp_relm h F2 U2 (ns_bp_press Pi0 F2) X eta) /\
   (?eps. &0 < eps /\
          !X eta. ((&110 * (C * Pstar) pow 10) * exp(--(&5))) * exp(--eps) <= X /\
                  X <= (&110 * (C * Pstar) pow 10) * exp(--(&5)) /\ abs eta <= &1
                  ==> ns_pv U2 X eta = &4 * eta /\
                      ns_pv F2 X eta =
                      ns_pv (ns_bp_refF Pstar (&110 * (C * Pstar) pow 10)) X eta) /\
   (!eta. abs eta <= &1
          ==> let XR = &110 * (C * Pstar) pow 10 in
              let Xh = XR * exp(--(&5)) in
              ns_momM U2 Xh eta = ns_momM ns_bp_refU Xh eta /\
              ns_momI F2 Xh eta = ns_momI (ns_bp_refF Pstar XR) Xh eta /\
              ns_momJ F2 U2 Xh eta = ns_momJ (ns_bp_refF Pstar XR) ns_bp_refU Xh eta /\
              ns_momS F2 U2 Xh eta = ns_momS (ns_bp_refF Pstar XR) ns_bp_refU Xh eta /\
              ns_momCp F2 Xh eta = ns_momCp (ns_bp_refF Pstar XR) Xh eta)`;;

(* ========================================================================= *)
(* Fragment f2: generic tools for the assembly, copied from fragment f2 of   *)
(* the proof of Theorem 4.6 (also in ns_t46_asm.ml, which cannot be loaded   *)
(* here since it loads this unit), with the theorem prefix NS_BP_ renamed    *)
(* NS_T46P410_.                                                              *)
(* Compact strips, boxes, locality of the profile quantities, smoothness   *)
(* of V0 / X.                                                                *)
(* ========================================================================= *)

let NS_T46P410_CSTRIP_INTERVAL = prove
 (`!a b. ns_bp_cstrip a b = interval[vector[a; -- &1], vector[b; &1]]`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_bp_cstrip; EXTENSION; IN_ELIM_THM; IN_INTERVAL; DIMINDEX_2;
              FORALL_2; VECTOR_2] THEN
  REAL_ARITH_TAC);;

let NS_T46P410_CSTRIP_COMPACT = prove
 (`!a b. compact(ns_bp_cstrip a b)`,
  REWRITE_TAC[NS_T46P410_CSTRIP_INTERVAL; COMPACT_INTERVAL]);;

let NS_T46P410_IN_CSTRIP = prove
 (`!a b X eta. vector[X; eta] IN ns_bp_cstrip a b <=>
               a <= X /\ X <= b /\ abs eta <= &1`,
  REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM; VECTOR_2]);;

let NS_T46P410_THICKEN = prove
 (`!(k:real^N->bool) v.
     compact k /\ open v /\ k SUBSET v
     ==> ?d. &0 < d /\ !x y. x IN k /\ dist(x,y) < d ==> y IN v`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:real^N->bool`; `(:real^N) DIFF v`] SEPARATE_COMPACT_CLOSED) THEN
  ASM_REWRITE_TAC[GSYM OPEN_CLOSED] THEN ANTS_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `(y:real^N) IN v` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`x:real^N`; `y:real^N`]) THEN
  ASM_REWRITE_TAC[IN_DIFF; IN_UNIV] THEN ASM_REAL_ARITH_TAC);;

let NS_T46P410_ITERATED_PARTIAL_LOCAL_OPEN = prove
 (`!l (f:real^M->real^N) g s.
     open s /\ (!y. y IN s ==> f y = g y)
     ==> !x. x IN s ==> iterated_partial l f x = iterated_partial l g x`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
  EXISTS_TAC `s:real^M->bool` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let NS_T46P410_HALFPLANE_OPEN = prove
 (`!c. open {w:real^2 | w$1 < c}`,
  GEN_TAC THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT]);;

let NS_T46P410_LOCAL_PV = prove
 (`!(f:real^2->real^1) g c x eta.
     (!w:real^2. w$1 < c ==> f w = g w) /\ x < c
     ==> ns_pv f x eta = ns_pv g x eta /\ ns_pX f x eta = ns_pX g x eta /\
         ns_peta f x eta = ns_peta g x eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. partial_derivative i (f:real^2->real^1) (vector[x;eta]) =
                    partial_derivative i (g:real^2->real^1) (vector[x;eta])`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `{w:real^2 | w$1 < c}` THEN
    ASM_SIMP_TAC[NS_T46P410_HALFPLANE_OPEN; IN_ELIM_THM; VECTOR_2];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ns_pv; ns_pX; ns_peta; VECTOR_2]);;

let NS_T46P410_LOCAL_AVG = prove
 (`!(U1:real^2->real^1) U2 c x eta.
     (!w:real^2. w$1 < c ==> U1 w = U2 w) /\ &0 < c /\ x < c
     ==> ns_avg U1 x eta = ns_avg U2 x eta /\
         ns_avg_eta U1 x eta = ns_avg_eta U2 x eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_avg; ns_avg_eta] THEN
  SUBGOAL_THEN `!s. &0 <= s /\ s <= &1 ==> s * x < c` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_CASES_TAC `&0 <= x` THENL
     [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `&1 * x` THEN
      CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `&0` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[REAL_ARITH `a * b <= &0 <=> &0 <= a * --b`] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_EQ THEN
  X_GEN_TAC `s:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`U1:real^2->real^1`; `U2:real^2->real^1`; `c:real`; `s * x`; `eta:real`]
                NS_T46P410_LOCAL_PV) THEN
  ASM_SIMP_TAC[]);;

let NS_T46P410_BOX_OPEN = prove
 (`!a b e. open(ns_bp_box a b e)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `ns_bp_box a b e =
                {w:real^2 | w$1 > a} INTER {w | w$1 < b} INTER
                {w | w$2 < e} INTER {w | w$2 > --e}` SUBST1_TAC THENL
   [REWRITE_TAC[ns_bp_box; EXTENSION; IN_INTER; IN_ELIM_THM; real_gt] THEN REAL_ARITH_TAC;
    REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
    REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; OPEN_HALFSPACE_COMPONENT_GT]]);;

let NS_T46P410_SCALE_BETWEEN = prove
 (`!s x. &0 <= s /\ s <= &1 ==> min (&0) x <= s * x /\ s * x <= max (&0) x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`s:real`; `x:real`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`&1 - s`; `x:real`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`s:real`; `--x`] REAL_LE_MUL) THEN
  MP_TAC(SPECL [`&1 - s`; `--x`] REAL_LE_MUL) THEN
  ASM_CASES_TAC `&0 <= x` THEN ASM_REWRITE_TAC[] THEN
  ASM_REAL_ARITH_TAC);;

let NS_T46P410_BOX_STAR = prove
 (`!a b e. a < &0 /\ &0 < b ==> ns_bp_star(ns_bp_box a b e)`,
  REWRITE_TAC[ns_bp_star; ns_bp_box; IN_ELIM_THM; VECTOR_2; IN_REAL_INTERVAL] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`s:real`; `(w:real^2)$1`] NS_T46P410_SCALE_BETWEEN) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NS_T46P410_CSTRIP_BOX = prove
 (`!W a b. open W /\ ns_bp_cstrip a b SUBSET W /\ a < b
           ==> ?e. &0 < e /\ ns_bp_box (a - e) b (&1 + e) SUBSET W`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_bp_cstrip a b`; `W:real^2->bool`] NS_T46P410_THICKEN) THEN
  ASM_REWRITE_TAC[NS_T46P410_CSTRIP_COMPACT] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d / &2` THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  REWRITE_TAC[SUBSET; ns_bp_box; IN_ELIM_THM] THEN X_GEN_TAC `y:real^2` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `vector[max a (min b ((y:real^2)$1)); max (-- &1) (min (&1) (y$2))]:real^2` THEN
  REWRITE_TAC[NS_T46P410_IN_CSTRIP] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[dist] THEN
  MP_TAC(ISPEC `vector[max a (min b ((y:real^2)$1));
                       max (-- &1) (min (&1) (y$2))] - y:real^2` NORM_LE_L1) THEN
  REWRITE_TAC[DIMINDEX_2; SUM_2; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
  ASM_REAL_ARITH_TAC);;

let NS_T46P410_LIFT_COMP_SMOOTH = prove
 (`!(p:real->real) O. open O /\ smooth_map_on O (lift o p o drop)
     ==> open {w:real^2 | lift(w$2) IN O} /\
         smooth_map_on {w:real^2 | lift(w$2) IN O} (\w. lift(p(w$2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open {w:real^2 | lift(w$2) IN O}` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\w:real^2. lift(w$2)`; `O:real^1->bool`]
                  CONTINUOUS_OPEN_PREIMAGE_UNIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    GEN_TAC THEN MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN
    REWRITE_TAC[linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; LIFT_ADD; LIFT_CMUL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(\w:real^2. lift(p(w$2))) = (lift o p o drop) o (\w. lift(w$2))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `O:real^1->bool` THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM]);;

let NS_T46P410_LOCAL_MOMENT_FORM = prove
 (`!h (F1:real^2->real^1) (U1:real^2->real^1) F2 U2 (Pax:real->real) c X eta.
     (!w:real^2. w$1 < c ==> F1 w = F2 w /\ U1 w = U2 w) /\ &0 < c /\ X < c
     ==> ns_momM U1 X eta = ns_momM U2 X eta /\
         ns_momI F1 X eta = ns_momI F2 X eta /\
         ns_momJ F1 U1 X eta = ns_momJ F2 U2 X eta /\
         ns_momS F1 U1 X eta = ns_momS F2 U2 X eta /\
         ns_momCp F1 X eta = ns_momCp F2 X eta /\
         ns_bp_V0m h U1 X eta = ns_bp_V0m h U2 X eta /\
         ns_bp_Qm h F1 U1 X eta = ns_bp_Qm h F2 U2 X eta /\
         ns_bp_Nm h F1 U1 (ns_bp_press Pax F1) X eta = ns_bp_Nm h F2 U2 (ns_bp_press Pax F2) X eta /\
         ns_bp_ps1m h F1 U1 X eta = ns_bp_ps1m h F2 U2 X eta /\
         ns_bp_ps2m h F1 U1 (ns_bp_press Pax F1) X eta =
         ns_bp_ps2m h F2 U2 (ns_bp_press Pax F2) X eta /\
         ns_profa F1 X eta = ns_profa F2 X eta /\
         ns_profbs F1 U1 X eta = ns_profbs F2 U2 X eta /\
         ns_bp_T0thm h F1 U1 X eta = ns_bp_T0thm h F2 U2 X eta /\
         ns_bp_T0zm h F1 U1 (ns_bp_press Pax F1) X eta =
         ns_bp_T0zm h F2 U2 (ns_bp_press Pax F2) X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x e. x < c ==> ns_momM (U1:real^2->real^1) x e = ns_momM U2 x e /\
                    ns_momI (F1:real^2->real^1) x e = ns_momI F2 x e /\
                    ns_momJ F1 U1 x e = ns_momJ F2 U2 x e /\
                    ns_momS F1 U1 x e = ns_momS F2 U2 x e /\
                    ns_momCp F1 x e = ns_momCp F2 x e`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    REWRITE_TAC[ns_momM; ns_momI; ns_momJ; ns_momS; ns_momCp] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_EQ THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    (SUBGOAL_THEN `(F1:real^2->real^1) (vector[t;e]) = (F2:real^2->real^1) (vector[t;e]) /\
                   (U1:real^2->real^1) (vector[t;e]) = (U2:real^2->real^1) (vector[t;e])`
     STRIP_ASSUME_TAC THENL
      [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[VECTOR_2] THEN ASM_REAL_ARITH_TAC;
       ASM_REWRITE_TAC[ns_pv; ns_profH; ns_profE]]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m1 m2:real->real->real.
      (!x e. x < c ==> m1 x e = m2 x e)
      ==> ns_bp_deta m1 X eta = ns_bp_deta m2 X eta`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_deta] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `{w:real^2 | w$1 < c}` THEN
    ASM_SIMP_TAC[NS_T46P410_HALFPLANE_OPEN; IN_ELIM_THM; VECTOR_2; ns_bp_mmap];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w:real^2. w$1 < c ==> ns_bp_press Pax F1 w = ns_bp_press Pax F2 w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_press] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_bp_press Pax (F1:real^2->real^1)`; `ns_bp_press Pax (F2:real^2->real^1)`;
                 `c:real`; `X:real`; `eta:real`] NS_T46P410_LOCAL_PV) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`F1:real^2->real^1`; `F2:real^2->real^1`; `c:real`; `X:real`; `eta:real`]
                NS_T46P410_LOCAL_PV) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`U1:real^2->real^1`; `U2:real^2->real^1`; `c:real`; `X:real`; `eta:real`]
                NS_T46P410_LOCAL_PV) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `ns_bp_deta (ns_momM (U1:real^2->real^1)) X eta = ns_bp_deta (ns_momM U2) X eta /\
    ns_bp_deta (ns_momI (F1:real^2->real^1)) X eta = ns_bp_deta (ns_momI F2) X eta /\
    ns_bp_deta (ns_momJ F1 U1) X eta = ns_bp_deta (ns_momJ F2 U2) X eta /\
    ns_bp_deta (ns_momS F1 U1) X eta = ns_bp_deta (ns_momS F2 U2) X eta`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ns_bp_V0m; ns_bp_Qm; ns_bp_Nm; ns_bp_Wm; ns_bp_ps1m; ns_bp_ps2m;
               ns_profa; ns_profbs; ns_bp_T0thm; ns_bp_T0zm; ns_profE; ns_profH]);;

let NS_T46P410_SL_ADD = prove
 (`!s (f:real^M->real) g. open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x + g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
                SMOOTH_MAP_ON_LIFT_ADD) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46P410_SL_SUB = prove
 (`!s (f:real^M->real) g. open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x - g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
                SMOOTH_MAP_ON_LIFT_SUB) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46P410_SL_MUL = prove
 (`!s (f:real^M->real) g. open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x * g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
                SMOOTH_MAP_ON_LIFT_MUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46P410_SL_NEG = prove
 (`!s (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(--(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_NEG) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46P410_SL_POW = prove
 (`!s (f:real^M->real) n. open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(f x pow n))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `n:num`] SMOOTH_MAP_ON_LIFT_POW) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46P410_SL_DIV = prove
 (`!s (f:real^M->real) g. open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x)) /\
     (!x. x IN s ==> ~(g x = &0))
     ==> smooth_map_on s (\x. lift(f x / g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
                SMOOTH_MAP_ON_LIFT_DIV) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NS_T46P410_SL_EXP = prove
 (`!s (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(exp(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_EXP) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46P410_SL_CONST = prove
 (`!s c. smooth_map_on s (\x:real^M. lift c)`,
  REWRITE_TAC[SMOOTH_MAP_ON_CONST]);;

let NS_T46P410_SL_COORD = prove
 (`!s k. open s ==> smooth_map_on s (\x:real^M. lift(x$k))`,
  REWRITE_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE]);;

let NS_T46P410_SL_DROP = prove
 (`!s (f:real^M->real^1). smooth_map_on s f ==> smooth_map_on s (\x. lift(drop(f x)))`,
  REWRITE_TAC[LIFT_DROP; ETA_AX]);;

let NS_T46P410_SMOOTH_LIFT_TAC =
  REPEAT CONJ_TAC THEN
  REPEAT((MATCH_MP_TAC NS_T46P410_SL_ADD ORELSE MATCH_MP_TAC NS_T46P410_SL_SUB ORELSE
          MATCH_MP_TAC NS_T46P410_SL_MUL ORELSE MATCH_MP_TAC NS_T46P410_SL_NEG ORELSE
          MATCH_MP_TAC NS_T46P410_SL_POW ORELSE MATCH_MP_TAC NS_T46P410_SL_EXP ORELSE
          MATCH_MP_TAC NS_T46P410_SL_DROP) THEN REPEAT CONJ_TAC) THEN
  ASM_SIMP_TAC[NS_T46P410_SL_CONST; NS_T46P410_SL_COORD];;

let NS_T46P410_V0X_SMOOTH = prove
 (`!h a b e (U:real^2->real^1).
     &0 < h /\ h < &1 / &100 /\ a < &0 /\ &0 < b /\ e <= &2 /\
     smooth_map_on (ns_bp_box a b e) U
     ==> smooth_map_on (ns_bp_box a b e) (\w. lift(ns_profV0X h U (w$1) (w$2)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `B = ns_bp_box a b e` THEN
  SUBGOAL_THEN `open (B:real^2->bool) /\ ns_bp_star B` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN ASM_SIMP_TAC[NS_T46P410_BOX_OPEN; NS_T46P410_BOX_STAR]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on B (\w:real^2. lift(ns_avg U (w$1) (w$2))) /\
                smooth_map_on B (\w:real^2. lift(ns_avg_eta U (w$1) (w$2)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_AVG_ETA_EQ] THEN CONJ_TAC THEN MATCH_MP_TAC NS_AVG_SMOOTH THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ns_bp_star]) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w IN B ==> ~(drop(lift(&1 - &2 * h * w$2 pow 2)) = &0)` ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN REWRITE_TAC[ns_bp_box; IN_ELIM_THM; LIFT_DROP] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(w:real^2)$2 pow 2 <= &4` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`2`; `abs((w:real^2)$2)`; `&2`] REAL_POW_LE2) THEN
      REWRITE_TAC[REAL_POW2_ABS] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `h * (w:real^2)$2 pow 2 <= h * &4` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\w:real^2. lift(ns_profV0X h U (w$1) (w$2))) =
    (\w. lift((&2 * w$2 * drop(U w) -
               &2 * (&1 / &2 - h) * w$2 * ns_avg U (w$1) (w$2) -
               (&1 - w$2 pow 2) * ns_avg_eta U (w$1) (w$2)) /
              (&1 - &2 * h * w$2 pow 2)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_profV0X; ns_pv; ns_dd; ns_Lh] THEN
    X_GEN_TAC `w:real^2` THEN
    SUBGOAL_THEN `vector[(w:real^2)$1; w$2] = w` (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410_SL_DIV THEN
  RULE_ASSUM_TAC(REWRITE_RULE[LIFT_DROP]) THEN ASM_REWRITE_TAC[] THEN
  NS_T46P410_SMOOTH_LIFT_TAC);;

let NS_T46P410_ANALYTIC_TRANSFER = prove
 (`!(g1:real^2->real^1) g2 c X l Om.
     (!w:real^2. w$1 < c ==> g1 w = g2 w) /\ X < c /\
     (?G. G holomorphic_on Om /\
          !eta. abs eta < &1 ==> G(Cx eta) = Cx(drop(iterated_partial l g2 (vector[X; eta]))))
     ==> ?G. G holomorphic_on Om /\
             !eta. abs eta < &1 ==> G(Cx eta) = Cx(drop(iterated_partial l g1 (vector[X; eta])))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EXISTS_TAC `G:complex->complex` THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`l:num list`; `g1:real^2->real^1`; `g2:real^2->real^1`; `{w:real^2 | w$1 < c}`]
                NS_T46P410_ITERATED_PARTIAL_LOCAL_OPEN) THEN
  ASM_SIMP_TAC[NS_T46P410_HALFPLANE_OPEN; IN_ELIM_THM; VECTOR_2]);;

let NS_T46P410_VECTOR2_ETA = prove
 (`!w:real^2. vector[w$1; w$2] = w`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2]);;

(* ========================================================================= *)
(* Fragment f3: generic lemmas of the assembly: two-sided boxes              *)
(* around closed strips, the smooth pressure p410_press (smoothness, value  *)
(* Pi0 + Cp, locality), locality of V0 / X and of the stress map, transfer  *)
(* of the uniform analytic collar.                                           *)
(* ========================================================================= *)

let NS_T46P410_CSTRIP_BOX2 = prove
 (`!W a b. open W /\ ns_bp_cstrip a b SUBSET W /\ a <= b
           ==> ?e. &0 < e /\ e <= &1 /\ ns_bp_box (a - e) (b + e) (&1 + e) SUBSET W`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_bp_cstrip a b`; `W:real^2->bool`] NS_T46P410_THICKEN) THEN
  ASM_REWRITE_TAC[NS_T46P410_CSTRIP_COMPACT] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min (&1) (d / &3)` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[SUBSET; ns_bp_box; IN_ELIM_THM] THEN X_GEN_TAC `y:real^2` THEN STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `vector[max a (min b ((y:real^2)$1)); max (-- &1) (min (&1) (y$2))]:real^2` THEN
  REWRITE_TAC[NS_T46P410_IN_CSTRIP] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[dist] THEN
  MP_TAC(ISPEC `vector[max a (min b ((y:real^2)$1));
                       max (-- &1) (min (&1) (y$2))] - y:real^2` NORM_LE_L1) THEN
  REWRITE_TAC[DIMINDEX_2; SUM_2; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
  ASM_REAL_ARITH_TAC);;

let NS_T46P410_LINE_THICK = prove
 (`!O. open O /\ (!eta. abs eta <= &1 ==> lift eta IN O)
       ==> ?e. &0 < e /\ !t. abs t < &1 + e ==> lift t IN O`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`interval[lift(-- &1),lift(&1)]`; `O:real^1->bool`] NS_T46P410_THICKEN) THEN
  REWRITE_TAC[COMPACT_INTERVAL] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUBSET; FORALL_LIFT; IN_INTERVAL_1; LIFT_DROP] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  EXISTS_TAC `lift(max (-- &1) (min (&1) t))` THEN
  REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP; DIST_LIFT] THEN ASM_REAL_ARITH_TAC);;

let NS_T46P410_SQ_SMOOTH = prove
 (`!s (Fp:real^2->real^1). open s /\ smooth_map_on s Fp ==> smooth_map_on s (p410_sq Fp)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410_sq] THEN
  MATCH_MP_TAC NS_T46P410_SL_POW THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_T46P410_SL_DROP THEN ASM_REWRITE_TAC[ETA_AX]);;

let NS_T46P410_PRESS_SMOOTH = prove
 (`!(Pi0:real->real) (Fp:real^2->real^1) a b e O.
     a < &0 /\ &0 < b /\ open O /\ (!t. abs t < e ==> lift t IN O) /\
     smooth_map_on O (lift o Pi0 o drop) /\ smooth_map_on (ns_bp_box a b e) Fp
     ==> smooth_map_on (ns_bp_box a b e) (p410_press Pi0 Fp)`,
  REPEAT STRIP_TAC THEN ABBREV_TAC `BB = ns_bp_box a b e` THEN
  SUBGOAL_THEN `open (BB:real^2->bool) /\ ns_bp_star BB` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "BB" THEN ASM_SIMP_TAC[NS_T46P410_BOX_OPEN; NS_T46P410_BOX_STAR]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on BB (\w:real^2. lift(ns_avg (p410_sq Fp) (w$1) (w$2)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_AVG_SMOOTH THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ns_bp_star]) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46P410_SQ_SMOOTH THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on BB (\w:real^2. lift((Pi0:real->real)(w$2)))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{w:real^2 | lift(w$2) IN O}` THEN
    ASM_SIMP_TAC[NS_T46P410_LIFT_COMP_SMOOTH] THEN
    EXPAND_TAC "BB" THEN REWRITE_TAC[SUBSET; ns_bp_box; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[p410_press] THEN
  MATCH_MP_TAC NS_T46P410_SL_ADD THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_T46P410_SL_MUL THEN ASM_SIMP_TAC[NS_T46P410_SL_COORD]);;

let NS_T46P410_PRESS_EQ = prove
 (`!(Pi0:real->real) (Fp:real^2->real^1) V X eta.
     open V /\ smooth_map_on V Fp /\ &0 <= X /\
     (!x. x IN real_interval[&0,X] ==> vector[x;eta]:real^2 IN V)
     ==> ns_pv (p410_press Pi0 Fp) X eta = Pi0 eta + ns_momCp Fp X eta`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `p410_sq (Fp:real^2->real^1)`; `X:real`; `eta:real`]
                NSMF_AVG_MOMENT) THEN
  ASM_SIMP_TAC[NS_T46P410_SQ_SMOOTH] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[ns_pv; p410_press; p410_sq; ns_momCp; VECTOR_2; LIFT_DROP] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let NS_T46P410_PRESS_LOCAL = prove
 (`!(Pi0:real->real) (F1:real^2->real^1) F2 c.
     (!w:real^2. w$1 < c ==> F1 w = F2 w) /\ &0 < c
     ==> !w:real^2. w$1 < c ==> p410_press Pi0 F1 w = p410_press Pi0 F2 w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410_press] THEN
  MP_TAC(ISPECL [`p410_sq (F1:real^2->real^1)`; `p410_sq (F2:real^2->real^1)`; `c:real`;
                 `(w:real^2)$1`; `(w:real^2)$2`] NS_T46P410_LOCAL_AVG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[p410_sq] THEN
    ASM_SIMP_TAC[];
    SIMP_TAC[]]);;

let NS_T46P410_V0X_LOCAL = prove
 (`!h (U1:real^2->real^1) U2 c.
     (!w:real^2. w$1 < c ==> U1 w = U2 w) /\ &0 < c
     ==> !w:real^2. w$1 < c
                    ==> lift(ns_profV0X h U1 (w$1) (w$2)) = lift(ns_profV0X h U2 (w$1) (w$2))`,
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[ns_profV0X] THEN
  MP_TAC(ISPECL [`U1:real^2->real^1`; `U2:real^2->real^1`; `c:real`;
                 `(w:real^2)$1`; `(w:real^2)$2`] NS_T46P410_LOCAL_AVG) THEN
  MP_TAC(ISPECL [`U1:real^2->real^1`; `U2:real^2->real^1`; `c:real`;
                 `(w:real^2)$1`; `(w:real^2)$2`] NS_T46P410_LOCAL_PV) THEN
  ASM_SIMP_TAC[]);;

let NS_T46P410_T0VECM_LOCAL = prove
 (`!h (Pi0:real->real) (F1:real^2->real^1) (U1:real^2->real^1) F2 U2 c.
     (!w:real^2. w$1 < c ==> F1 w = F2 w /\ U1 w = U2 w) /\ &0 < c
     ==> !w:real^2. w$1 < c
                    ==> ns_bp_T0vecm h F1 U1 (ns_bp_press Pi0 F1) w =
                        ns_bp_T0vecm h F2 U2 (ns_bp_press Pi0 F2) w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_T0vecm] THEN
  MP_TAC(ISPECL [`h:real`; `F1:real^2->real^1`; `U1:real^2->real^1`; `F2:real^2->real^1`;
                 `U2:real^2->real^1`; `Pi0:real->real`; `c:real`;
                 `(w:real^2)$1`; `(w:real^2)$2`] NS_T46P410_LOCAL_MOMENT_FORM) THEN
  ASM_SIMP_TAC[]);;

let NS_T46P410_COLLAR_TRANSFER = prove
 (`!h Xan (Fp:real^2->real^1) (U:real^2->real^1) (P:real^2->real^1) F2 U2 P2 c.
     Xan < c /\
     (!w:real^2. w$1 < c ==> F2 w = Fp w /\ U2 w = U w /\ P2 w = P w /\
                             lift(ns_profV0X h U2 (w$1) (w$2)) = lift(ns_profV0X h U (w$1) (w$2))) /\
     ns_p55_uniform_collar h Xan Fp U P
     ==> ns_p55_uniform_collar h Xan F2 U2 P2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_p55_uniform_collar] THEN STRIP_TAC THEN
  EXISTS_TAC `Om:complex->bool` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!(g2:real^2->real^1) g X j eta.
      (!w:real^2. w$1 < c ==> g2 w = g w) /\ X < c
      ==> iterated_partial (REPLICATE j 1) g2 (vector[X; eta]) =
          iterated_partial (REPLICATE j 1) g (vector[X; eta])`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`REPLICATE j 1`; `g2:real^2->real^1`; `g:real^2->real^1`;
                   `{w:real^2 | w$1 < c}`] NS_T46P410_ITERATED_PARTIAL_LOCAL_OPEN) THEN
    ASM_SIMP_TAC[NS_T46P410_HALFPLANE_OPEN; IN_ELIM_THM; VECTOR_2];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `g2:real^2->real^1`] THEN STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`j:num`; `Fp:real^2->real^1`]);
    FIRST_X_ASSUM(MP_TAC o SPECL [`j:num`; `U:real^2->real^1`]);
    FIRST_X_ASSUM(MP_TAC o SPECL [`j:num`; `P:real^2->real^1`]);
    FIRST_X_ASSUM(MP_TAC o SPECL [`j:num`; `\w:real^2. lift(ns_profV0X h U (w$1) (w$2))`])] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:real->complex->complex` (X_CHOOSE_TAC `B:real`)) THEN
  MAP_EVERY EXISTS_TAC [`G:real->complex->complex`; `B:real`] THEN
  X_GEN_TAC `X:real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `X:real`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `eta:real` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  (CONJ_TAC THENL [ASM_SIMP_TAC[]; ASM_REAL_ARITH_TAC]));;

let NS_T46P410_UCOLLAR_ANALYTIC = prove
 (`!h Xan (Fp:real^2->real^1) (U:real^2->real^1) (P:real^2->real^1).
     ns_p55_uniform_collar h Xan Fp U P
     ==> ?Om. open Om /\ (!eta. abs eta <= &1 ==> Cx eta IN Om) /\
              !X j g. &0 <= X /\ X <= Xan /\
                      (g = Fp \/ g = U \/ g = P \/
                       g = (\w:real^2. lift(ns_profV0X h U (w$1) (w$2))))
                      ==> ?G. G holomorphic_on Om /\
                              !eta. abs eta < &1
                                    ==> G(Cx eta) =
                                        Cx(drop(iterated_partial (REPLICATE j 1) g
                                                                 (vector[X; eta])))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_p55_uniform_collar] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `Om:complex->bool` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`X:real`; `j:num`; `g:real^2->real^1`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`j:num`; `g:real^2->real^1`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:real->complex->complex` (X_CHOOSE_TAC `B:real`)) THEN
  EXISTS_TAC `(G:real->complex->complex) X` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `X:real`) THEN ASM_SIMP_TAC[]);;

