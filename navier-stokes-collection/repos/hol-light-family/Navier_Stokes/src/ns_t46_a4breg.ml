(* ========================================================================= *)
(* Unit ns_t46_a4breg: NS_T46L49R_AMPREG_COND, the regularity conjunct of    *)
(* NS_T46L49R_MOMENTS (Prop A.4). Given aD = D0 - f Z1, the Etot             *)
(* decomposition with abstract constants and the pointwise nondegeneracy on  *)
(* |eta| < 2, the closed-form amplitudes Amp, c1, c2, a1, a2 are smooth on   *)
(* |eta| < 2 (ns_l49r_ampreg with e = 1). Route: aga, abe are                *)
(* polynomials in aD, hence in f(eta); a2 by its root formula and            *)
(* a1 = (aD - a2 ap2) / ap1; Etot by the hypothesis; G2, G1, G0 by           *)
(* NS_T46A4B_G_FORMS; Amp by its root formula; c1, c2 by                     *)
(* NS_T46A4B_CC_AFFINE. Divisions by constants are products with inverse     *)
(* constants, so ap1 and the Cramer determinant need not be nonzero. Loads   *)
(* ns_t46_a4tools.ml (with ns_t46_a4a and ns_t46_l49r_base) and              *)
(* ns_t46_a4b_pressure.ml.                                                   *)
(* ========================================================================= *)

needs "src/ns_t46_a4tools.ml";;
needs "src/ns_t46_a4b_pressure.ml";;

prioritize_real();;

type_invention_error := true;;

(* ns_t46_a4breg f1: the regularity of the closed-form amplitudes.          *)

(* The open interval |eta| < 2 of real^1.                                      *)
let NS_T46A4BREG_OPEN2 = prove
 (`open {t:real^1 | abs(drop t) < &2}`,
  SUBGOAL_THEN `{t:real^1 | abs(drop t) < &2} = ball(vec 0,&2)` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_BALL_0; NORM_REAL; drop];
    REWRITE_TAC[OPEN_BALL]]);;

(* The side conditions left by the SL lemmas: pointwise facts on the interval. *)
let NS_T46A4BREG_SIDE_TAC : tactic =
  REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `drop x` o check (fun th ->
    is_forall (concl th) &&
    (let b = snd(dest_forall(concl th)) in
     is_imp b && fst(dest_imp b) = `abs(eta:real) < &2`))) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])];;

(* NS_T46L49R_AMPREG_COND: the closed-form amplitudes are smooth on |eta| < 2. *)
let NS_T46L49R_AMPREG_COND = prove
 (`!Md Pstar lam h D0 Z1 k2 k1 k0 x1 x2 y1 y2.
   (!eta. ns_l49r_aD Md Pstar lam h eta = D0 - ns_l49r_f eta * Z1) /\
   (!eta. ns_l49r_Etot Md Pstar lam h eta =
          k2 * ns_l49r_f eta pow 2 + k1 * ns_l49r_f eta + k0 +
          &2 * ns_l49r_a1 Md Pstar lam h eta * x1 + &2 * ns_l49r_a2 Md Pstar lam h eta * x2 +
          ns_l49r_a1 Md Pstar lam h eta pow 2 * y1 + ns_l49r_a2 Md Pstar lam h eta pow 2 * y2) /\
   (!eta. abs eta < &2
          ==> &0 < ns_l49r_abe Md Pstar lam h eta pow 2 -
                   &4 * ns_l49r_aal Md Pstar lam h * ns_l49r_aga Md Pstar lam h eta /\
              ~(ns_l49r_abe Md Pstar lam h eta -
                sqrt(ns_l49r_abe Md Pstar lam h eta pow 2 -
                     &4 * ns_l49r_aal Md Pstar lam h * ns_l49r_aga Md Pstar lam h eta) = &0) /\
              abs(ns_l49r_a1 Md Pstar lam h eta) <= &1 / &2 /\
              abs(ns_l49r_a2 Md Pstar lam h eta) <= &1 / &2 /\
              ~(ns_l49r_G2 Md Pstar lam h eta = &0) /\
              &0 < ns_l49r_G1 Md Pstar lam h eta pow 2 -
                   ns_l49r_G2 Md Pstar lam h eta * ns_l49r_G0 Md Pstar lam h eta)
   ==> ns_l49r_ampreg (&1) (ns_l49r_Amp Md Pstar lam h) (ns_l49r_c1 Md Pstar lam h)
                      (ns_l49r_c2 Md Pstar lam h) (ns_l49r_a1 Md Pstar lam h)
                      (ns_l49r_a2 Md Pstar lam h)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ns_l49r_ampreg; ns_l49r_sm1; o_DEF; REAL_LT_01; REAL_ARITH `&1 + &1 = &2`] THEN
  ASSUME_TAC NS_T46A4BREG_OPEN2 THEN
  SUBGOAL_THEN `smooth_map_on {t:real^1 | abs(drop t) < &2}
                  (\x. lift(ns_l49r_aD Md Pstar lam h (drop x)))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN NS_T46A4A_SL2_TAC NS_T46A4A_SHAPES_1D []; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {t:real^1 | abs(drop t) < &2}
                  (\x. lift(ns_l49r_aga Md Pstar lam h (drop x))) /\
                smooth_map_on {t:real^1 | abs(drop t) < &2}
                  (\x. lift(ns_l49r_abe Md Pstar lam h (drop x)))` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_l49r_aga; ns_l49r_abe; real_div] THEN CONJ_TAC THEN
    NS_T46A4A_SL2_TAC NS_T46A4A_SHAPES_1D [];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {t:real^1 | abs(drop t) < &2}
                  (\x. lift(ns_l49r_a2 Md Pstar lam h (drop x)))` ASSUME_TAC THENL
   [REWRITE_TAC[ns_l49r_a2] THEN NS_T46A4A_SL2_TAC NS_T46A4A_SHAPES_1D [] THEN
    NS_T46A4BREG_SIDE_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {t:real^1 | abs(drop t) < &2}
                  (\x. lift(ns_l49r_a1 Md Pstar lam h (drop x)))` ASSUME_TAC THENL
   [REWRITE_TAC[ns_l49r_a1; real_div] THEN NS_T46A4A_SL2_TAC NS_T46A4A_SHAPES_1D []; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {t:real^1 | abs(drop t) < &2}
                  (\x. lift(ns_l49r_Etot Md Pstar lam h (drop x)))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN NS_T46A4A_SL2_TAC NS_T46A4A_SHAPES_1D []; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {t:real^1 | abs(drop t) < &2}
                  (\x. lift(ns_l49r_G2 Md Pstar lam h (drop x))) /\
                smooth_map_on {t:real^1 | abs(drop t) < &2}
                  (\x. lift(ns_l49r_G1 Md Pstar lam h (drop x))) /\
                smooth_map_on {t:real^1 | abs(drop t) < &2}
                  (\x. lift(ns_l49r_G0 Md Pstar lam h (drop x)))` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_T46A4B_G_FORMS; real_div] THEN REPEAT CONJ_TAC THEN
    NS_T46A4A_SL2_TAC NS_T46A4A_SHAPES_1D [];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {t:real^1 | abs(drop t) < &2}
                  (\x. lift(ns_l49r_Amp Md Pstar lam h (drop x)))` ASSUME_TAC THENL
   [REWRITE_TAC[ns_l49r_Amp] THEN NS_T46A4A_SL2_TAC NS_T46A4A_SHAPES_1D [] THEN
    NS_T46A4BREG_SIDE_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_ASSUM ACCEPT_TAC;
    REWRITE_TAC[ns_l49r_c1; NS_T46A4B_CC_AFFINE] THEN NS_T46A4A_SL2_TAC NS_T46A4A_SHAPES_1D [];
    REWRITE_TAC[ns_l49r_c2; NS_T46A4B_CC_AFFINE] THEN NS_T46A4A_SL2_TAC NS_T46A4A_SHAPES_1D [];
    FIRST_ASSUM ACCEPT_TAC;
    FIRST_ASSUM ACCEPT_TAC;
    X_GEN_TAC `eta:real` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `eta:real` o check (fun th ->
      is_forall (concl th) &&
      (let b = snd(dest_forall(concl th)) in
       is_imp b && fst(dest_imp b) = `abs(eta:real) < &2`))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]]);;

