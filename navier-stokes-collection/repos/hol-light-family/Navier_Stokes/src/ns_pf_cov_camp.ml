(* ========================================================================= *)
(* Unit ns_pf_cov_camp: the class lemmas of the cut amplitudes of a slow    *)
(* scalar factor a (ns_pf_pp_camp of ns_pf_prim_pulse, defined here         *)
(* identically, a benign redefinition).  From the covariance                *)
(* conditions (ns_covmat_ok at a fixed geometry, or ns_pf_cov_sbox2_ok) the  *)
(* camp of the signed increment of a stress pair in M_alpha lies in          *)
(* W_(alpha - 1/2) with cutoff (Proposition 7.6 times the pulse), and the   *)
(* camp of the primary factor sqrt(cramer) lies in W_(1/2) with cutoff       *)
(* (7.24).                                                                   *)
(*                                                                           *)
(* Route: one generic core for a slow factor a that is smooth on an open U  *)
(* containing the part of the closed support Kstar inside the shell, with a  *)
(* weighted jet bound there.  The bounds of Proposition 7.6 on the set       *)
(* dom = {lcut <> 0} pass to the closure by continuity; the shell edges are *)
(* handled by the flat weight (NS_PF_COV_SHELL_FE) and the label domain by  *)
(* NS_PF_CE_BHAT_WB.                                                         *)
(*                                                                           *)
(* Fragment c0: definitions and generic tools.                               *)
(* ========================================================================= *)

needs "src/ns_pf_cov.ml";;
needs "src/ns_pf_cov_bhat.ml";;

prioritize_real();;

type_invention_error := true;;

(* Also defined, identically, in ns_pf_prim_pulse.ml.                         *)
(* The generic cut amplitude of a slow scalar factor a (harmonic 1): the     *)
(* primary data ns_pf_cov_w0 with sqrt(cramer)_s replaced by a.             *)
let ns_pf_pp_camp = new_definition
 `ns_pf_pp_camp (c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
                (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real)
                (lab:num#(int#int#int)#bool) (i:num) (p:real^(3,2)finite_sum) =
    if p IN ns_cshell c
    then Cx(sqrt(ns_beps (ns69_h c) (ns_lband lab)) / &2 *
            ns_lcut c g (ns_lband lab,ns_lbox lab,T) (fstcart p) * a lab p *
            ns_pf_cov_bhat c g th lab p$i)
    else Cx(&0)`;;

(* Also defined, identically, in ns_pf_cov_hsbox.ml.                          *)
let ns_pf_cov_sbox2_ok = new_definition
 `ns_pf_cov_sbox2_ok (c:ns69ctx) (g:ns69geo) (Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2) <=>
   let D = \na:num#(int#int#int). {p | (FST na,SND na,T) IN ns_labels c g /\ p IN ns_cshell c /\
                                       fstcart p IN ns_sbox (&2) (FST na) (SND na)} in
   (!n a i j. smooth_map_on (ns_cshell c) (\p. lift(Hm n a p$i$j))) /\
   (?U. !n a. open (U n a) /\ D (n,a) SUBSET U n a /\ U n a SUBSET ns_cshell c /\
              !p. p IN U n a ==> ~(ns_det2 (Hm n a p) = &0) /\ ns_strict_cone (Hm n a p) (ns_T0star c (fstcart p))) /\
   (?c2 C2. &0 < c2 /\
            !n a p. p IN D (n,a)
                    ==> c2 * sqrt(ns_bS n) * ns_shellw c p <= ns_cramer (Hm n a p) (ns_T0star c (fstcart p))$1 /\
                        c2 * sqrt(ns_bS n) * ns_shellw c p <= ns_cramer (Hm n a p) (ns_T0star c (fstcart p))$2 /\
                        norm(ns_cramer (Hm n a p) (ns_T0star c (fstcart p))) <= C2 * sqrt(ns_bS n) * norm(ns_T0star c (fstcart p)) /\
                        c2 / ns_bS n <= abs(ns_det2 (Hm n a p))) /\
   ns_wbound D (\na. ns_beps (ns69_h c) (FST na)) (\na. ns_bS (FST na)) (\na. ns_shelld c) (\na. ns_shellw c) (&0)
     (\na p. ns_cramer (Hm (FST na) (SND na) p) (ns_T0star c (fstcart p))) /\
   ns_wbound D (\na. ns_beps (ns69_h c) (FST na)) (\na. ns_bS (FST na)) (\na. ns_shelld c) (\na p. &1) (&0)
     (\na p. vector[Hm (FST na) (SND na) p$1$1; Hm (FST na) (SND na) p$1$2;
                    Hm (FST na) (SND na) p$2$1; Hm (FST na) (SND na) p$2$2]:real^4) /\
   (!k. k = 1 \/ k = 2
        ==> ns_wbound D (\na. ns_beps (ns69_h c) (FST na)) (\na. ns_bS (FST na)) (\na. ns_shelld c)
                        (\na p. sqrt(ns_shellw c p)) (&0)
                        (\na p. lift(sqrt(ns_cramer (Hm (FST na) (SND na) p) (ns_T0star c (fstcart p))$k))))`;;


(* ------------------------------------------------------------------------- *)
(* Small facts on the slow cutoff and its closed support.                    *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CC_LCUT_LAB = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (x:real^3).
     ns_lcut c g (ns_lband lab,ns_lbox lab,T) x = ns_lcut c g lab x`,
  REWRITE_TAC[ns_lcut; ns_lband; ns_lbox; FST; SND]);;

let NS_PF_CC_KSTAR_LCUT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (x:real^3).
     ~(ns_lcut c g lab x = &0) ==> x IN ns_Kstar c g lab`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_Kstar] THEN
  MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_SUBSET) THEN ASM_REWRITE_TAC[IN_ELIM_THM]);;

let NS_PF_CC_KSTAR_OFF_OPEN = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     open {p:real^(3,2)finite_sum | ~(fstcart p IN ns_Kstar c g lab)}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `{p:real^(3,2)finite_sum | ~(fstcart p IN ns_Kstar c g lab)} =
                {p | fstcart p IN (:real^3) DIFF ns_Kstar c g lab}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DIFF; IN_UNIV]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART] THEN
  REWRITE_TAC[GSYM closed; ns_Kstar; CLOSED_CLOSURE]);;

(* A component chosen by the index.                                         *)
let NS_PF_CC_WB_COMPONENT_J = prove
 (`!(s:A->real^M->bool) (U:A->real^M->bool) E S lg w alpha (f:A->real^M->real^N) (k:A->num).
     (!j. open (U j) /\ s j SUBSET U j /\ smooth_map_on (U j) (f j)) /\
     ns_wbound s E S lg w alpha f
     ==> ns_wbound s E S lg w alpha (\j x. lift(f j x$(k j)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wbound] THEN STRIP_TAC THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_TAC `b:num`)) THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `b:num`] THEN
  MAP_EVERY X_GEN_TAC [`j:A`; `x:real^M`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `U (j:A):real^M->bool`; `(f:A->real^M->real^N) j`; `(k:A->num) j`;
                 `x:real^M`] NS_PF_COV_ITERATED_PARTIAL_COMPONENT) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NORM_LIFT] THEN
  TRANS_TAC REAL_LE_TRANS `norm(iterated_partial l ((f:A->real^M->real^N) j) x)` THEN
  REWRITE_TAC[COMPONENT_LE_NORM] THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Continuity tools and the passage of a weighted bound to the closure.      *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CC_CONT_MUL = prove
 (`!s (f:real^M->real) g.
     (\x. lift(f x)) continuous_on s /\ (\x. lift(g x)) continuous_on s
     ==> (\x. lift(f x * g x)) continuous_on s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_CMUL] THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `f:real^M->real`; `\x:real^M. lift((g:real^M->real) x)`]
         CONTINUOUS_ON_MUL) THEN
  ASM_REWRITE_TAC[o_DEF]);;

let NS_PF_CC_WB_CLOSURE = prove
 (`!(s:A->real^M->bool) (U:A->real^M->bool) E S lg w alpha (f:A->real^M->real^N).
     (!j. open (U j) /\ smooth_map_on (U j) (f j) /\
          (\x. lift(lg j x)) continuous_on (U j) /\ (\x. lift(w j x)) continuous_on (U j)) /\
     ns_wbound s E S lg w alpha f
     ==> ns_wbound (\j. closure(s j) INTER U j) E S lg w alpha f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wbound] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "U") (LABEL_TAC "wb")) THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  USE_THEN "wb" (fun th -> MP_TAC(MATCH_MP th
    (ASSUME `ALL (\i. 1 <= i /\ i <= dimindex(:M)) (l:num list)`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `b:num` (LABEL_TAC "bd"))) THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `b:num`] THEN
  MAP_EVERY X_GEN_TAC [`j:A`; `x:real^M`] THEN REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
  USE_THEN "U" (STRIP_ASSUME_TAC o SPEC `j:A`) THEN
  SUBGOAL_THEN `?e. &0 < e /\ cball(x:real^M,e) SUBSET (U:A->real^M->bool) j` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[OPEN_CONTAINS_CBALL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\y:real^M. C * (E:A->real) j rpow alpha * ((S:A->real) j * (lg:A->real^M->real) j y) pow b *
                             (w:A->real^M->real) j y -
                             norm(iterated_partial l ((f:A->real^M->real^N) j) y)`;
                 `ball(x:real^M,e) INTER (s:A->real^M->bool) j`; `&0`] CONTINUOUS_GE_ON_CLOSURE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(U:A->real^M->bool) j` THEN CONJ_TAC THENL
       [REWRITE_TAC[o_DEF; LIFT_SUB] THEN MATCH_MP_TAC CONTINUOUS_ON_SUB THEN CONJ_TAC THENL
         [REPEAT(MATCH_MP_TAC NS_PF_CC_CONT_MUL THEN CONJ_TAC) THEN
          TRY(MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW) THEN
          REPEAT(MATCH_MP_TAC NS_PF_CC_CONT_MUL THEN CONJ_TAC) THEN
          ASM_REWRITE_TAC[CONTINUOUS_ON_CONST];
          MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
          REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC SMOOTH_MAP_ON_ITERATED_PARTIAL THEN ASM_REWRITE_TAC[]];
        MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `cball(x:real^M,e)` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC CLOSURE_MINIMAL THEN REWRITE_TAC[CLOSED_CBALL] THEN
        MP_TAC(ISPECL [`x:real^M`; `e:real`] BALL_SUBSET_CBALL) THEN SET_TAC[]];
      X_GEN_TAC `y:real^M` THEN REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
      USE_THEN "bd" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(y:real^M) IN (s:A->real^M->bool) j`))) THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:real^M`) THEN ANTS_TAC THENL
   [MP_TAC(ISPECL [`ball(x:real^M,e)`; `(s:A->real^M->bool) j`] OPEN_INTER_CLOSURE_SUBSET) THEN
    REWRITE_TAC[OPEN_BALL; SUBSET; IN_INTER] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[CENTRE_IN_BALL];
    REAL_ARITH_TAC]);;

(* Continuity of the shell weights on the open shell.                       *)
let NS_PF_CC_SHELL_CONT_GEN = prove
 (`!(s:real^M->bool) (X:real^M->real) Xa Xb aa ab.
     open s /\ smooth_map_on s (\p. lift(X p)) /\ &0 < Xa /\
     (!p. p IN s ==> Xa < X p /\ X p < Xb)
     ==> (\p. lift(inv(ns_delta Xa Xb (X p)))) continuous_on s /\
         (\p. lift(sqrt(ns_flatw aa ab Xa Xb (X p)))) continuous_on s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!p. p IN s ==> &0 < log((X:real^M->real) p / Xa) /\ &0 < log(Xb / X p)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC LOG_POS_LT THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:real^M`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    (SUBGOAL_THEN `&0 < (X:real^M->real) p` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
    ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_LT_LDIV_EQ; REAL_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on s (\p. lift(log((X:real^M->real) p / Xa))) /\
                smooth_map_on s (\p. lift(log(Xb / (X:real^M->real) p)))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`s:real^M->bool`; `\p:real^M. lift((X:real^M->real) p / Xa)`] SMOOTH_MAP_ON_LIFT_LOG);
      MP_TAC(ISPECL [`s:real^M->bool`; `\p:real^M. lift(Xb / (X:real^M->real) p)`] SMOOTH_MAP_ON_LIFT_LOG)] THEN
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    (CONJ_TAC THENL
      [MATCH_MP_TAC NS_PF_COV_SM_DIV THEN ASM_REWRITE_TAC[NS_PF_COV_SM_CONST] THEN
       X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:real^M` o
         check (fun th -> can (find_term (fun t -> t = `Xb:real`)) (concl th) &&
                          not (can (find_term (fun t -> t = `log`)) (concl th)))) THEN
       ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
       X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:real^M` o
         check (fun th -> can (find_term (fun t -> t = `Xb:real`)) (concl th) &&
                          not (can (find_term (fun t -> t = `log`)) (concl th)))) THEN
       ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
       (SUBGOAL_THEN `&0 < (X:real^M->real) x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
       MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC]);
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ns_delta] THEN
    SUBGOAL_THEN `(\p:real^M. lift(inv(min (&1) (min (log((X:real^M->real) p / Xa)) (log(Xb / X p)))))) =
                  lift o inv o (\p. min (&1) (min (log(X p / Xa)) (log(Xb / X p))))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_INV THEN CONJ_TAC THENL
     [REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC CONTINUOUS_ON_MIN_1 THEN
      REWRITE_TAC[CONTINUOUS_ON_CONST] THEN MATCH_MP_TAC CONTINUOUS_ON_MIN_1 THEN
      CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `p:real^M` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `p:real^M` o
        check (fun th -> can (find_term (fun t -> t = `log`)) (concl th) && is_forall(concl th))) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC `\p:real^M. lift(sqrt(exp(--(aa / log((X:real^M->real) p / Xa) pow 2)) *
                                   exp(--(ab / log(Xb / X p) pow 2))))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `p:real^M` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC NS_PF_CLASSES_FLATW_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_COV_SM_SQRT THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[REAL_LT_MUL; REAL_EXP_POS_LT] THEN
  MATCH_MP_TAC NS_PF_COV_SM_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`s:real^M->bool`; `\p:real^M. lift(--(aa / log((X:real^M->real) p / Xa) pow 2))`]
           SMOOTH_MAP_ON_LIFT_EXP);
    MP_TAC(ISPECL [`s:real^M->bool`; `\p:real^M. lift(--(ab / log(Xb / (X:real^M->real) p) pow 2))`]
           SMOOTH_MAP_ON_LIFT_EXP)] THEN
  REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_COV_SM_NEG THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_COV_SM_DIV THEN ASM_REWRITE_TAC[NS_PF_COV_SM_CONST] THEN
  (CONJ_TAC THENL
    [MATCH_MP_TAC NS_PF_COV_SM_POW THEN ASM_REWRITE_TAC[];
     X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN REWRITE_TAC[REAL_POW_EQ_0] THEN
     FIRST_X_ASSUM(MP_TAC o SPEC `x:real^M` o
       check (fun th -> can (find_term (fun t -> t = `log`)) (concl th) && is_forall(concl th))) THEN
     ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]));;

let NS_PF_CC_SHELL_CONT = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> (\p. lift(ns_shelld c p)) continuous_on ns_cshell c /\
         (\p. lift(sqrt(ns_shellw c p))) continuous_on ns_cshell c`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  REWRITE_TAC[ns_shelld; ns_shellw] THEN MATCH_MP_TAC NS_PF_CC_SHELL_CONT_GEN THEN
  ASM_SIMP_TAC[NS_PF_COV_OPEN_CSHELL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
    REWRITE_TAC[NS_PF_CLASSES_CSHELL_LDOM] THEN MATCH_MP_TAC NS_PF_COV_XC_LDOM_SMOOTH THEN
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* Fragment c1: the generic slow factor.  ns_pf_cc_slow c g a U beta says   *)
(* that a is independent of the torus variable, smooth on open sets U lab   *)
(* inside the shell containing the part of Kstar(lab) in the shell, with    *)
(* the weighted bound (eps^beta, sqrt(zeta)) there.  Then lcut a is smooth  *)
(* on the shell with the same bound, its zero extension is smooth on the    *)
(* lifted chart domain (flat weight), and so is the cut amplitude.          *)
(* ========================================================================= *)

let ns_pf_cc_slow = new_definition
 `ns_pf_cc_slow (c:ns69ctx) (g:ns69geo) (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real)
                (U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) beta <=>
    (!lab p q. fstcart p = fstcart q ==> a lab p = a lab q) /\
    (!lab. lab IN ns_labels c g
           ==> open (U lab) /\ U lab SUBSET ns_cshell c /\
               (!p. p IN ns_cshell c /\ fstcart p IN ns_Kstar c g lab ==> p IN U lab) /\
               smooth_map_on (U lab) (\p. lift(a lab p))) /\
    ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_cshell c /\ fstcart p IN ns_Kstar c g lab})
              (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
              (\lab. ns_shelld c) (\lab p. sqrt(ns_shellw c p)) beta (\lab p. lift(a lab p))`;;

let NS_PF_CC_ARITH1 = prove
 (`!C A P D W. &0 <= A /\ &0 <= P /\ &0 <= D /\ &0 <= W
               ==> C * A * (P * D) * W <= (abs C * A * P) * W * D`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(abs C * A * P) * W * D = abs C * (A * P * D * W) /\
                C * A * (P * D) * W = C * (A * P * D * W)` (fun th -> REWRITE_TAC[th]) THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_ABS_LE]);;

(* Facts at the points of the shell part of Kstar.                           *)
let NS_PF_CC_SETUP_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_setup c g us
     ==> ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ &0 < us /\
         &0 < ns69_h c /\ ns69_h c < &1 / &2 /\ 4 <= ns69g_n0 g /\ ns_slow_partition (ns69g_sm g) /\
         (!lab. lab IN ns_labels c g ==> ns69g_n0 g <= ns_lband lab) /\
         open (ns_cshell c) /\ open (ns_ldom (ns69_h c)) /\ &0 < ns69g_r0 g`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_LABELS_GEO_BASE_PARTS) THEN
  ASM_SIMP_TAC[NS_PF_COV_OPEN_CSHELL] THEN REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC;
    UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]]);;

let NS_PF_CC_SHELL_PT = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (p:real^(3,2)finite_sum).
     ns69_setup c g us /\ lab IN ns_labels c g /\ p IN ns_cshell c
     ==> &1 <= ns_bS (ns_lband lab) * ns_shelld c p /\ &0 < ns_shellw c p /\
         &0 <= sqrt(ns_shellw c p) /\ &1 <= ns_shelld c p /\ &0 < ns_beps (ns69_h c) (ns_lband lab) /\
         &0 < ns_bS (ns_lband lab) /\ p IN ns_ldom (ns69_h c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CC_SETUP_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `1 <= ns_lband lab` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_GROWTH; SQRT_POS_LE; REAL_LT_IMP_LE; NS_PF_CLASSES_BEPS] THEN
  REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC);;

(* Step A: the bound of lcut a on the shell part of Kstar.                   *)
let NS_PF_CC_PROD_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) us a U beta.
     ns69_setup c g us /\ ns_pf_cc_slow c g a U beta
     ==> ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_cshell c /\ fstcart p IN ns_Kstar c g lab})
                   (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                   (\lab. ns_shelld c) (\lab p. sqrt(ns_shellw c p)) beta
                   (\lab p. lift(ns_lcut c g lab (fstcart p) * a lab p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CC_SETUP_FACTS) THEN
  UNDISCH_TAC `ns_pf_cc_slow c g a U beta` THEN REWRITE_TAC[ns_pf_cc_slow] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "U") ASSUME_TAC)) THEN
  ABBREV_TAC `K = \lab. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_cshell c /\
                                                 fstcart p IN ns_Kstar c g lab}` THEN
  SUBGOAL_THEN `!lab (x:real^(3,2)finite_sum). x IN K lab
                ==> lab IN ns_labels c g /\ x IN ns_cshell c /\ fstcart x IN ns_Kstar c g lab`
  (LABEL_TAC "K") THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "K" THEN REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`K:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                 `\lab. if lab IN ns_labels c g then (U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab
                        else {}`;
                 `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`;
                 `\lab:num#(int#int#int)#bool. ns_shelld c`;
                 `\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. &1`;
                 `\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. sqrt(ns_shellw c p)`;
                 `&0`; `beta:real`;
                 `\lab p:real^(3,2)finite_sum. lift(ns_lcut c g lab (fstcart p))`;
                 `\lab p:real^(3,2)finite_sum. lift((a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab p)`]
        NS_PF_CLASSES_WB_DROPMUL) THEN
  REWRITE_TAC[REAL_MUL_LID; REAL_ADD_LID; LIFT_DROP; GSYM LIFT_CMUL] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[OPEN_EMPTY; NS_PF_CLASSES_SMOOTH_EMPTY] THENL
     [USE_THEN "U" (fun th -> MP_TAC(MATCH_MP th (ASSUME `lab IN ns_labels c g`))) THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `x:real^(3,2)finite_sum` THEN DISCH_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[];
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
        ASM_SIMP_TAC[NS_PF_COV_LCUT_PSMOOTH] THEN
        ASM_MESON_TAC[NS_PF_CLASSES_CSHELL_LDOM; SUBSET_TRANS]];
      REWRITE_TAC[SUBSET; NOT_IN_EMPTY] THEN ASM_MESON_TAC[]];
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
    USE_THEN "K" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(x:real^(3,2)finite_sum) IN (K:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                  `x:real^(3,2)finite_sum`] NS_PF_CC_SHELL_PT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
    MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_BEPS) THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_COV_LCUT_WB THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
      USE_THEN "K" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(x:real^(3,2)finite_sum) IN (K:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o
        check (fun th -> is_forall(concl th) && can (find_term (fun t -> t = `ns_lband`)) (concl th) &&
                         not (can (find_term (fun t -> t = `open`)) (concl th)))) THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
      MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_BEPS) THEN ASM_SIMP_TAC[]]]);;

(* Step B: lcut a is smooth on the open shell.                               *)
let NS_PF_CC_PROD_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us a U beta lab.
     ns69_setup c g us /\ ns_pf_cc_slow c g a U beta /\ lab IN ns_labels c g
     ==> smooth_map_on (ns_cshell c) (\p. lift(ns_lcut c g lab (fstcart p) * a lab p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CC_SETUP_FACTS) THEN
  UNDISCH_TAC `ns_pf_cc_slow c g a U beta` THEN REWRITE_TAC[ns_pf_cc_slow] THEN
  DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_CE_SMOOTH_LOCAL THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:real^(3,2)finite_sum` THEN DISCH_TAC THEN
  ASM_CASES_TAC `fstcart(x:real^(3,2)finite_sum) IN ns_Kstar c g lab` THENL
   [EXISTS_TAC `(U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab` THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC NS_PF_COV_SM_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
    ASM_SIMP_TAC[NS_PF_COV_LCUT_PSMOOTH] THEN
    ASM_MESON_TAC[NS_PF_CLASSES_CSHELL_LDOM; SUBSET_TRANS];
    ALL_TAC] THEN
  EXISTS_TAC `ns_cshell c INTER {p:real^(3,2)finite_sum | ~(fstcart p IN ns_Kstar c g lab)}` THEN
  ASM_SIMP_TAC[OPEN_INTER; NS_PF_CC_KSTAR_OFF_OPEN; IN_INTER; IN_ELIM_THM; INTER_SUBSET] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN EXISTS_TAC `\p:real^(3,2)finite_sum. (vec 0:real^1)` THEN
  ASM_SIMP_TAC[OPEN_INTER; NS_PF_CC_KSTAR_OFF_OPEN; SMOOTH_MAP_ON_CONST; IN_INTER; IN_ELIM_THM] THEN
  X_GEN_TAC `q:real^(3,2)finite_sum` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_lcut c g lab (fstcart(q:real^(3,2)finite_sum)) = &0`
    (fun th -> REWRITE_TAC[th; REAL_MUL_LZERO; LIFT_NUM]) THEN
  ASM_MESON_TAC[NS_PF_CC_KSTAR_LCUT]);;

(* Step C: the zero extension of lcut a across the shell edges is smooth.    *)
let NS_PF_CC_PROD_FLAT = prove
 (`!(c:ns69ctx) (g:ns69geo) us a U beta lab.
     ns69_setup c g us /\ ns_pf_cc_slow c g a U beta /\ lab IN ns_labels c g
     ==> smooth_map_on (ns_ldom (ns69_h c))
           (\p. if p IN ns_cshell c then lift(ns_lcut c g lab (fstcart p) * a lab p) else vec 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CC_SETUP_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real`;
                `U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`; `beta:real`] NS_PF_CC_PROD_WB) THEN
  ASM_REWRITE_TAC[ns_wbound; NS_PF_CLASSES_DIM5] THEN DISCH_THEN(LABEL_TAC "wb") THEN
  MATCH_MP_TAC NS_PF_COV_SHELL_FE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_CC_PROD_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`us:real`; `U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`; `beta:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  USE_THEN "wb" (fun th -> MP_TAC(MATCH_MP th (ASSUME `ALL (\i. 1 <= i /\ i <= 5) (l:num list)`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `b:num` (LABEL_TAC "bd"))) THEN
  EXISTS_TAC `abs C * ns_beps (ns69_h c) (ns_lband lab) rpow beta * ns_bS (ns_lband lab) pow b` THEN
  EXISTS_TAC `b:num` THEN X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                `q:real^(3,2)finite_sum`] NS_PF_CC_SHELL_PT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= ns_beps (ns69_h c) (ns_lband lab) rpow beta /\ &0 <= ns_bS (ns_lband lab) pow b /\
                &0 <= ns_shelld c q pow b` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE; REAL_POW_LE] THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `fstcart(q:real^(3,2)finite_sum) IN ns_Kstar c g lab` THENL
   [USE_THEN "bd" (MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`]) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
    REWRITE_TAC[REAL_POW_MUL] THEN MATCH_MP_TAC NS_PF_CC_ARITH1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `iterated_partial l (\p:real^(3,2)finite_sum. lift(ns_lcut c g lab (fstcart p) *
                  (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab p)) q = vec 0` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_COV_ITERATED_ZERO_NEAR THEN
    EXISTS_TAC `{p:real^(3,2)finite_sum | ~(fstcart p IN ns_Kstar c g lab)}` THEN
    ASM_REWRITE_TAC[NS_PF_CC_KSTAR_OFF_OPEN; IN_ELIM_THM] THEN
    X_GEN_TAC `y:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ns_lcut c g lab (fstcart(y:real^(3,2)finite_sum)) = &0`
      (fun th -> REWRITE_TAC[th; REAL_MUL_LZERO; LIFT_NUM]) THEN
    ASM_MESON_TAC[NS_PF_CC_KSTAR_LCUT];
    REWRITE_TAC[NORM_0] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[REAL_ABS_POS]]);;

(* The cut amplitude in product form.                                        *)
let NS_PF_CC_CAMP_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) th (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab i
    (p:real^(3,2)finite_sum).
     ns_pf_pp_camp c g th a lab i p =
     Cx(sqrt(ns_beps (ns69_h c) (ns_lband lab)) / &2 *
        drop(if p IN ns_cshell c then lift(ns_lcut c g lab (fstcart p) * a lab p) else vec 0) *
        ns_pf_cov_bhat c g th lab p$i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_pp_camp; NS_PF_CC_LCUT_LAB] THEN
  COND_CASES_TAC THEN REWRITE_TAC[LIFT_DROP; DROP_VEC; REAL_MUL_LZERO; REAL_MUL_RZERO] THEN
  AP_TERM_TAC THEN REAL_ARITH_TAC);;

(* Step D: the cut amplitude is smooth on the lifted chart domain.           *)
let NS_PF_CC_CAMP_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 th a U beta lab i.
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us Cp c1 th /\ ns_pf_cc_slow c g a U beta /\
     lab IN ns_labels c g
     ==> smooth_map_on (ns_ldom (ns69_h c)) (ns_pf_pp_camp c g th a lab i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CC_SETUP_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real`;
                `U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`; `beta:real`;
                `lab:num#(int#int#int)#bool`] NS_PF_CC_PROD_FLAT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `smooth_map_on (ns_ldom (ns69_h c)) (ns_pf_cov_bhat c g th lab)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CE_BHAT_SMOOTH THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ns_pf_cov_hpulse c g us Cp c1 th` THEN REWRITE_TAC[ns_pf_cov_hpulse] THEN
    DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o CONJUNCT1) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_pf_pp_camp c g th a lab i =
    (\p. drop(lift(sqrt(ns_beps (ns69_h c) (ns_lband lab)) / &2 *
                   drop(if p IN ns_cshell c then lift(ns_lcut c g lab (fstcart p) * a lab p) else vec 0) *
                   ns_pf_cov_bhat c g th lab p$i)) % Cx(&1))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; NS_PF_CC_CAMP_EQ; LIFT_DROP; COMPLEX_CMUL; COMPLEX_MUL_RID]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
  MATCH_MP_TAC NS_PF_COV_SM_MUL THEN ASM_REWRITE_TAC[NS_PF_COV_SM_CONST] THEN
  MATCH_MP_TAC NS_PF_COV_SM_MUL THEN ASM_REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[ETA_AX]);;

(* ========================================================================= *)
(* Fragment c2: the weighted jets of the cut amplitude on the wave domain   *)
(* (product of lcut a, bhat and sqrt(eps)/2; zero off Kstar), its torus     *)
(* invariances and support, and the generic core NS_PF_CC_CORE.             *)
(* ========================================================================= *)

(* Step E1: on the Kstar part of the wave domain.                            *)
let NS_PF_CC_CAMP_WB1 = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 th a U beta i.
     ns69_setup c g us /\ 8 <= ns69g_n0 g /\ ns_pf_cov_hpulse c g us Cp c1 th /\
     ns_pf_cc_slow c g a U beta
     ==> ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                               &0 <= ns_vcoord c g lab (sndcart p) /\
                               ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab /\
                               fstcart p IN ns_Kstar c g lab})
                   (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                   (\lab. ns_shelld c)
                   (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))
                   (beta + &1 / &2) (\lab. ns_pf_pp_camp c g th a lab i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CC_SETUP_FACTS) THEN
  ABBREV_TAC `D1 = \lab. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\
                           p IN ns_cshell c /\ &0 <= ns_vcoord c g lab (sndcart p) /\
                           ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab /\
                           fstcart p IN ns_Kstar c g lab}` THEN
  SUBGOAL_THEN
   `!lab (x:real^(3,2)finite_sum).
      x IN (D1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab
      ==> lab IN ns_labels c g /\ x IN ns_Ecl c g lab /\ x IN ns_cshell c /\
          &0 <= ns_vcoord c g lab (sndcart x) /\ ns_vcoord c g lab (sndcart x) <= ns_Ls c g lab /\
          fstcart x IN ns_Kstar c g lab /\
          fstcart x IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
          &1 <= ns_bS (ns_lband lab) * ns_shelld c x /\ &0 <= sqrt(ns_shellw c x) /\
          &0 < ns_lenv c g us lab (ns_vcoord c g lab (sndcart x))`
  (LABEL_TAC "D1") THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "D1" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[NS_PF_COV_LENV_POS] THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_COV_KSTAR_SBOX) THEN
      ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                    `x:real^(3,2)finite_sum`] NS_PF_CC_SHELL_PT) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!lab. ~((D1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab = {})
                      ==> lab IN ns_labels c g` (LABEL_TAC "ne") THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!lab. lab IN ns_labels c g
                      ==> smooth_map_on (ns_ldom (ns69_h c)) (ns_pf_cov_bhat c g th lab)`
  (LABEL_TAC "bsm") THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC NS_PF_CE_BHAT_SMOOTH THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ns_pf_cov_hpulse c g us Cp c1 th` THEN REWRITE_TAC[ns_pf_cov_hpulse] THEN
    DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o CONJUNCT1) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!lab. lab IN ns_labels c g
                      ==> smooth_map_on (ns_cshell c)
                            (\p. lift(ns_lcut c g lab (fstcart p) *
                                      (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab p))`
  (LABEL_TAC "psm") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CC_PROD_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`us:real`; `U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`; `beta:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!lab. lab IN ns_labels c g
                      ==> smooth_map_on (ns_cshell c) (\p. lift(ns_pf_cov_bhat c g th lab p$i))`
  (LABEL_TAC "bism") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_CSHELL_LDOM];
    ALL_TAC] THEN
  (* S1: lcut a *)
  SUBGOAL_THEN
   `ns_wbound (D1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool)
      (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
      (\lab p. sqrt(ns_shellw c p)) beta
      (\lab p. lift(ns_lcut c g lab (fstcart p) * (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab p))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_COV_WB_SUBSET THEN
    EXISTS_TAC `\lab. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_cshell c /\
                                               fstcart p IN ns_Kstar c g lab}` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
      MATCH_MP_TAC NS_PF_CC_PROD_WB THEN EXISTS_TAC `us:real` THEN
      EXISTS_TAC `U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* S2: the pulse component *)
  SUBGOAL_THEN
   `ns_wbound (D1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool)
      (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
      (\lab p. ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) (&0)
      (\lab p. lift(ns_pf_cov_bhat c g th lab p$i))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_COV_WB_COMPONENT THEN
    EXISTS_TAC `\lab. if lab IN ns_labels c g then ns_ldom (ns69_h c) else {}` THEN CONJ_TAC THENL
     [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN BETA_TAC THEN REWRITE_TAC[ETA_AX] THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[OPEN_EMPTY; NS_PF_CLASSES_SMOOTH_EMPTY] THEN
      REWRITE_TAC[SUBSET; NOT_IN_EMPTY] THEN
      ASM_MESON_TAC[NS_PF_CLASSES_CSHELL_LDOM; SUBSET];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_COV_WB_SUBSET THEN
    EXISTS_TAC `\lab. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\
                          p IN ns_cshell c /\ fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab)}` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
      REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC NS_PF_CE_BHAT_WB THEN
      MAP_EVERY EXISTS_TAC [`Cp:real`; `c1:real`] THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  (* S3: the product *)
  SUBGOAL_THEN
   `ns_wbound (D1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool)
      (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
      (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) beta
      (\lab p. lift((ns_lcut c g lab (fstcart p) * (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab p) *
                    ns_pf_cov_bhat c g th lab p$i))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`D1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                   `\lab. if lab IN ns_labels c g then ns_cshell c else {}`;
                   `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`;
                   `\lab:num#(int#int#int)#bool. ns_shelld c`;
                   `\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. sqrt(ns_shellw c p)`;
                   `\lab p:real^(3,2)finite_sum. ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`;
                   `beta:real`; `&0`;
                   `\lab p:real^(3,2)finite_sum. lift(ns_lcut c g lab (fstcart p) *
                                       (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab p)`;
                   `\lab p:real^(3,2)finite_sum. lift(ns_pf_cov_bhat c g th lab p$i)`]
          NS_PF_CLASSES_WB_DROPMUL) THEN
    REWRITE_TAC[REAL_ADD_RID; LIFT_DROP; GSYM LIFT_CMUL] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[OPEN_EMPTY; NS_PF_CLASSES_SMOOTH_EMPTY] THEN
      REWRITE_TAC[SUBSET; NOT_IN_EMPTY] THEN ASM_MESON_TAC[];
      MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
      USE_THEN "D1" (fun th -> MP_TAC(MATCH_MP th (ASSUME
        `(x:real^(3,2)finite_sum) IN (D1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
      SIMP_TAC[REAL_LT_IMP_LE];
      X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
      MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_BEPS) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* S4: the factor sqrt(eps)/2 *)
  SUBGOAL_THEN
   `ns_wbound (D1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool)
      (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
      (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) (beta + &1 / &2)
      (\lab p. lift(sqrt(ns_beps (ns69_h c) (ns_lband lab)) / &2 *
                    (ns_lcut c g lab (fstcart p) * (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab p) *
                    ns_pf_cov_bhat c g th lab p$i))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`D1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                   `\lab. if lab IN ns_labels c g then ns_cshell c else {}`;
                   `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`;
                   `\lab:num#(int#int#int)#bool. ns_shelld c`;
                   `\lab p:real^(3,2)finite_sum. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`;
                   `beta:real`; `&1 / &2`;
                   `\lab. sqrt(ns_beps (ns69_h c) (ns_lband lab)) / &2`; `&1`;
                   `\lab p:real^(3,2)finite_sum. lift((ns_lcut c g lab (fstcart p) *
                                       (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab p) *
                                       ns_pf_cov_bhat c g th lab p$i)`]
          NS_PF_CLASSES_WB_CMUL) THEN
    REWRITE_TAC[GSYM LIFT_CMUL] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
      COND_CASES_TAC THEN ASM_SIMP_TAC[OPEN_EMPTY; NS_PF_CLASSES_SMOOTH_EMPTY] THENL
       [CONJ_TAC THENL [REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC NS_PF_COV_SM_MUL THEN ASM_SIMP_TAC[];
        REWRITE_TAC[SUBSET; NOT_IN_EMPTY] THEN ASM_MESON_TAC[]];
      MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
      USE_THEN "D1" (fun th -> MP_TAC(MATCH_MP th (ASSUME
        `(x:real^(3,2)finite_sum) IN (D1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
      SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE];
      X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
      MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_BEPS) THEN ASM_SIMP_TAC[];
      X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_BEPS) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[RPOW_SQRT; REAL_LT_IMP_LE; REAL_MUL_LID] THEN
      MP_TAC(SPEC `ns_beps (ns69_h c) (ns_lband lab)` SQRT_POS_LE) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* S5: complexify and pass to the cut amplitude on the shell *)
  MATCH_MP_TAC NS_PF_CLASSES_WB_LOCAL THEN
  EXISTS_TAC `\lab:num#(int#int#int)#bool. ns_cshell c` THEN
  EXISTS_TAC `\lab p:real^(3,2)finite_sum.
                drop(lift(sqrt(ns_beps (ns69_h c) (ns_lband lab)) / &2 *
                          (ns_lcut c g lab (fstcart p) * (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab p) *
                          ns_pf_cov_bhat c g th lab p$i)) % Cx(&1)` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `x:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[NS_PF_CC_CAMP_EQ; LIFT_DROP; COMPLEX_CMUL; COMPLEX_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`D1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                 `\lab. if lab IN ns_labels c g then ns_cshell c else {}`;
                 `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`;
                 `\lab:num#(int#int#int)#bool. ns_shelld c`;
                 `\lab p:real^(3,2)finite_sum. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`;
                 `\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. &1`;
                 `beta + &1 / &2`; `&0`;
                 `\lab p:real^(3,2)finite_sum. lift(sqrt(ns_beps (ns69_h c) (ns_lband lab)) / &2 *
                                    (ns_lcut c g lab (fstcart p) *
                                     (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab p) *
                                    ns_pf_cov_bhat c g th lab p$i)`;
                 `\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. Cx(&1)`] NS_PF_CLASSES_WB_DROPMUL) THEN
  REWRITE_TAC[REAL_ADD_RID; REAL_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[OPEN_EMPTY; NS_PF_CLASSES_SMOOTH_EMPTY; SMOOTH_MAP_ON_CONST] THENL
     [CONJ_TAC THENL [REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC NS_PF_COV_SM_MUL THEN ASM_SIMP_TAC[NS_PF_COV_SM_CONST] THEN
      MATCH_MP_TAC NS_PF_COV_SM_MUL THEN ASM_SIMP_TAC[];
      REWRITE_TAC[SUBSET; NOT_IN_EMPTY] THEN ASM_MESON_TAC[]];
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
    USE_THEN "D1" (fun th -> MP_TAC(MATCH_MP th (ASSUME
      `(x:real^(3,2)finite_sum) IN (D1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
    SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE; REAL_POS];
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
    MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_BEPS) THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_COV_WB_CONST THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
      USE_THEN "D1" (fun th -> MP_TAC(MATCH_MP th (ASSUME
        `(x:real^(3,2)finite_sum) IN (D1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
      SIMP_TAC[];
      X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
      MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_BEPS) THEN ASM_SIMP_TAC[]]]);;

(* The cut amplitude vanishes where fstcart is off Kstar.                    *)
let NS_PF_CC_CAMP_ZERO = prove
 (`!(c:ns69ctx) (g:ns69geo) th (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab i
    (p:real^(3,2)finite_sum).
     ~(fstcart p IN ns_Kstar c g lab) ==> ns_pf_pp_camp c g th a lab i p = vec 0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_pf_pp_camp; NS_PF_CC_LCUT_LAB] THEN
  COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
  SUBGOAL_THEN `ns_lcut c g lab (fstcart(p:real^(3,2)finite_sum)) = &0` SUBST1_TAC THENL
   [ASM_MESON_TAC[NS_PF_CC_KSTAR_LCUT]; REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO]]);;

(* Step E: the bound on the whole wave domain.                               *)
let NS_PF_CC_CAMP_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 th a U beta i.
     ns69_setup c g us /\ 8 <= ns69g_n0 g /\ ns_pf_cov_hpulse c g us Cp c1 th /\
     ns_pf_cc_slow c g a U beta
     ==> ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                               &0 <= ns_vcoord c g lab (sndcart p) /\
                               ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
                   (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                   (\lab. ns_shelld c)
                   (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))
                   (beta + &1 / &2) (\lab. ns_pf_pp_camp c g th a lab i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CC_SETUP_FACTS) THEN
  MATCH_MP_TAC NS_PF_COV_WB_EXTEND_ZERO THEN
  EXISTS_TAC `\lab. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\
                       p IN ns_cshell c /\ &0 <= ns_vcoord c g lab (sndcart p) /\
                       ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab /\ fstcart p IN ns_Kstar c g lab}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_CC_CAMP_WB1 THEN
    MAP_EVERY EXISTS_TAC [`Cp:real`; `c1:real`; `U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`] THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(fstcart(x:real^(3,2)finite_sum) IN ns_Kstar c g lab)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `l:num list` THEN MATCH_MP_TAC NS_PF_COV_ITERATED_ZERO_NEAR THEN
    EXISTS_TAC `{p:real^(3,2)finite_sum | ~(fstcart p IN ns_Kstar c g lab)}` THEN
    ASM_REWRITE_TAC[NS_PF_CC_KSTAR_OFF_OPEN; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CC_CAMP_ZERO THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                  `x:real^(3,2)finite_sum`] NS_PF_CC_SHELL_PT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[NS_PF_COV_LENV_POS; REAL_LT_IMP_LE]];
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
    MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_BEPS) THEN ASM_SIMP_TAC[]]);;

(* Step F: invariance under the deck shifts of the label, and the support.  *)
let NS_PF_CC_CAMP_TSHIFT = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 th (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab i
    (p:real^(3,2)finite_sum) d.
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us Cp c1 th /\
     (!lab p q. fstcart p = fstcart q ==> a lab p = a lab q) /\ lab IN ns_labels c g /\
     ns_zvec(ns_Jpow (ns_pf_cov_dl c lab) d)
     ==> ns_pf_pp_camp c g th a lab i (ns_tshift d p) = ns_pf_pp_camp c g th a lab i p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CC_SETUP_FACTS) THEN
  SUBGOAL_THEN `fstcart(ns_tshift d (p:real^(3,2)finite_sum)) = fstcart p` ASSUME_TAC THENL
   [REWRITE_TAC[ns_tshift; FSTCART_PASTECART]; ALL_TAC] THEN
  SUBGOAL_THEN `(ns_tshift d (p:real^(3,2)finite_sum) IN ns_cshell c <=> p IN ns_cshell c)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_cshell; ns_shell; IN_ELIM_THM]; ALL_TAC] THEN
  REWRITE_TAC[ns_pf_pp_camp] THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `(a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab (ns_tshift d p) = a lab p /\
                ns_pf_cov_bhat c g th lab (ns_tshift d p) = ns_pf_cov_bhat c g th lab p`
    (fun th -> REWRITE_TAC[th]) THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_CE_BHAT_TSHIFT THEN MAP_EVERY EXISTS_TAC [`us:real`; `Cp:real`; `c1:real`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[NS_PF_CLASSES_CSHELL_LDOM; SUBSET]]);;

let NS_PF_CC_CAMP_ZPER_CDESC = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 th (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab i.
     ns69_setup c g us /\ 8 <= ns69g_n0 g /\ ns_pf_cov_hpulse c g us Cp c1 th /\
     (!lab p q. fstcart p = fstcart q ==> a lab p = a lab q) /\ lab IN ns_labels c g
     ==> ns_zper (ns_pf_pp_camp c g th a lab i) /\ ns_cdesc c lab (ns_pf_pp_camp c g th a lab i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CC_SETUP_FACTS) THEN
  SUBGOAL_THEN `8 <= ns_lband lab` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o
      check (fun th -> is_forall(concl th) && can (find_term (fun t -> t = `ns_lband`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_zper; ns_cdesc] THEN CONJ_TAC THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_CC_CAMP_TSHIFT THEN MAP_EVERY EXISTS_TAC [`us:real`; `Cp:real`; `c1:real`] THEN
  ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_ZVEC_JPOW];
    REWRITE_TAC[ns_pf_cov_dl] THEN MATCH_MP_TAC NS_PF_COV_DECK_ZVEC THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC]);;

let NS_PF_CC_CAMP_OMCUT = prove
 (`!(c:ns69ctx) (g:ns69geo) us th (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab i
    (p:real^(3,2)finite_sum).
     ns69_setup c g us /\ ~(p IN ns_Omcut c g lab) ==> ns_pf_pp_camp c g th a lab i p = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CC_SETUP_FACTS) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  UNDISCH_TAC `~((p:real^(3,2)finite_sum) IN ns_Omcut c g lab)` THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `p IN ns_cshell c /\ ~(ns_lcut c g lab (fstcart(p:real^(3,2)finite_sum)) = &0) /\
                ~(ns_pf_cov_bhat c g th lab p = vec 0)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~(ns_pf_pp_camp c g th a lab i (p:real^(3,2)finite_sum) = vec 0)` THEN
    REWRITE_TAC[ns_pf_pp_camp; NS_PF_CC_LCUT_LAB] THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
    ASM_CASES_TAC `ns_lcut c g lab (fstcart(p:real^(3,2)finite_sum)) = &0` THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO] THEN
    ASM_CASES_TAC `ns_pf_cov_bhat c g th lab (p:real^(3,2)finite_sum) = vec 0` THEN
    ASM_REWRITE_TAC[VEC_COMPONENT; REAL_MUL_RZERO];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CE_BHAT_SUPPORT) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_Omcut; ns_Om; ns_Ecl; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[NS_PF_CC_KSTAR_LCUT; REAL_LT_IMP_LE] THEN CONJ_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_SUBSET) THEN REWRITE_TAC[IN_IMAGE; IN_ELIM_THM] THEN
  ASM_MESON_TAC[]);;

(* The generic core.                                                         *)
let NS_PF_CC_CORE = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 th a U beta i.
     ns69_setup c g us /\ 8 <= ns69g_n0 g /\ ns_pf_cov_hpulse c g us Cp c1 th /\
     ns_pf_cc_slow c g a U beta
     ==> ns_wcls_cut c g (ns_lenv c g us) (beta + &1 / &2) (\lab. ns_pf_pp_camp c g th a lab i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_PF_COV_CUT_INTRO THEN CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN `!lab p q. fstcart p = fstcart q
                    ==> (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real) lab p = a lab q`
    ASSUME_TAC THENL [ASM_MESON_TAC[ns_pf_cc_slow]; ALL_TAC] THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Cp:real`; `c1:real`;
                  `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                  `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real`;
                  `lab:num#(int#int#int)#bool`; `i:num`] NS_PF_CC_CAMP_ZPER_CDESC) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_CC_CAMP_SMOOTH THEN
      MAP_EVERY EXISTS_TAC [`us:real`; `Cp:real`; `c1:real`;
                            `U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`; `beta:real`] THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CC_CAMP_OMCUT THEN EXISTS_TAC `us:real` THEN
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC NS_PF_CC_CAMP_WB THEN
    MAP_EVERY EXISTS_TAC [`Cp:real`; `c1:real`; `U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`] THEN
    ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Fragment c3: the slow factors of ns_covmat_ok.  U = {det <> 0, strict     *)
(* cone} inside the shell is open and contains the shell part of Kstar (the *)
(* bounds on dom = {lcut <> 0} pass to the closure by continuity); the      *)
(* increment and sqrt(cramer) are smooth there.                              *)
(* ========================================================================= *)

let ns_pf_cc_ucov = new_definition
 `ns_pf_cc_ucov (c:ns69ctx) (Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2)
                (lab:num#(int#int#int)#bool) =
    {p | p IN ns_cshell c /\ ~(ns_det2 (Hm (ns_lband lab) (ns_lbox lab) p) = &0) /\
         &0 < ns_cramer (Hm (ns_lband lab) (ns_lbox lab) p) (ns_T0star c (fstcart p))$1 /\
         &0 < ns_cramer (Hm (ns_lband lab) (ns_lbox lab) p) (ns_T0star c (fstcart p))$2}`;;

let NS_PF_CC_UCOV_OPEN = prove
 (`!(c:ns69ctx) (Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2) lab.
     ns69_fixed c /\ (!n a i j. smooth_map_on (ns_cshell c) (\p. lift(Hm n a p$i$j)))
     ==> open (ns_pf_cc_ucov c Hm lab)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_cc_ucov] THEN
  MATCH_MP_TAC NS_PF_COV_UOPEN THEN ASM_SIMP_TAC[NS_PF_COV_OPEN_CSHELL] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_CSHELL_LDOM; NS_PF_COV_T0STAR_SMOOTH]);;

(* Points of the shell part of Kstar are limits of points with lcut <> 0.   *)
let NS_PF_CC_KSTAR_CLOSURE = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (p:real^(3,2)finite_sum).
     ns69_fixed c /\ p IN ns_cshell c /\ fstcart p IN ns_Kstar c g lab
     ==> p IN closure {q | q IN ns_cshell c /\ ~(ns_lcut c g lab (fstcart q) = &0)}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CLOSURE_APPROACHABLE] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `?e1. &0 < e1 /\ ball(p:real^(3,2)finite_sum,e1) SUBSET ns_cshell c` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[OPEN_CONTAINS_BALL; NS_PF_COV_OPEN_CSHELL]; ALL_TAC] THEN
  UNDISCH_TAC `fstcart(p:real^(3,2)finite_sum) IN ns_Kstar c g lab` THEN
  REWRITE_TAC[ns_Kstar; CLOSURE_APPROACHABLE; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `min e e1`) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x:real^3` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `pastecart (x:real^3) (sndcart(p:real^(3,2)finite_sum))` THEN
  SUBGOAL_THEN `dist(pastecart (x:real^3) (sndcart(p:real^(3,2)finite_sum)),p) = dist(x,fstcart p)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`x:real^3`; `fstcart(p:real^(3,2)finite_sum)`; `sndcart(p:real^(3,2)finite_sum)`]
                  (CONJUNCT1 DIST_PASTECART_CANCEL)) THEN
    REWRITE_TAC[PASTECART_FST_SND];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART] THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN REWRITE_TAC[IN_BALL] THEN
    ONCE_REWRITE_TAC[DIST_SYM] THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

(* A lower bound on a set passes to the closure inside an open set.          *)
let NS_PF_CC_GE_CLOSURE = prove
 (`!(f:real^M->real) s V (x:real^M).
     open V /\ (\y. lift(f y)) continuous_on V /\ x IN V /\ x IN closure s /\
     (!y. y IN s /\ y IN V ==> &0 <= f y)
     ==> &0 <= f x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?e. &0 < e /\ cball(x:real^M,e) SUBSET V` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[OPEN_CONTAINS_CBALL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:real^M->real`; `ball(x:real^M,e) INTER s`; `&0`] CONTINUOUS_GE_ON_CLOSURE) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `V:real^M->bool` THEN
      ASM_REWRITE_TAC[o_DEF] THEN
      MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `cball(x:real^M,e)` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CLOSURE_MINIMAL THEN REWRITE_TAC[CLOSED_CBALL] THEN
      MP_TAC(ISPECL [`x:real^M`; `e:real`] BALL_SUBSET_CBALL) THEN SET_TAC[];
      REWRITE_TAC[IN_INTER] THEN X_GEN_TAC `y:real^M` THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_MESON_TAC[BALL_SUBSET_CBALL; SUBSET]];
    DISCH_THEN MATCH_MP_TAC THEN
    MP_TAC(ISPECL [`ball(x:real^M,e)`; `s:real^M->bool`] OPEN_INTER_CLOSURE_SUBSET) THEN
    REWRITE_TAC[OPEN_BALL; SUBSET; IN_INTER] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[CENTRE_IN_BALL]]);;

let NS_PF_CC_SHELLW_CONT = prove
 (`!c:ns69ctx. ns69_fixed c ==> (\p. lift(ns_shellw c p)) continuous_on ns_cshell c`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
  EXISTS_TAC `\p:real^(3,2)finite_sum. lift(sqrt(ns_shellw c p) pow 2)` THEN CONJ_TAC THENL
   [X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
    MATCH_MP_TAC SQRT_POW_2 THEN
    MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN ASM_SIMP_TAC[NS_PF_CC_SHELL_CONT]]);;

(* The covariance bounds, read at labels.                                    *)
let NS_PF_CC_COVMAT_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2).
     ns69_setup c g us /\ ns_covmat_ok c g Hm
     ==> (!n a i j. smooth_map_on (ns_cshell c) (\p. lift(Hm n a p$i$j))) /\
         ?c1 c2. &0 < c1 /\ &0 < c2 /\
                 !lab p. lab IN ns_labels c g /\ p IN ns_cshell c /\ ~(ns_lcut c g lab (fstcart p) = &0)
                         ==> c1 * sqrt(ns_bS (ns_lband lab)) * ns_shellw c p <=
                             ns_cramer (Hm (ns_lband lab) (ns_lbox lab) p) (ns_T0star c (fstcart p))$1 /\
                             c1 * sqrt(ns_bS (ns_lband lab)) * ns_shellw c p <=
                             ns_cramer (Hm (ns_lband lab) (ns_lbox lab) p) (ns_T0star c (fstcart p))$2 /\
                             c2 / ns_bS (ns_lband lab) <= abs(ns_det2 (Hm (ns_lband lab) (ns_lbox lab) p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CC_SETUP_FACTS) THEN
  UNDISCH_TAC `ns_covmat_ok c g (Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2)` THEN
  REWRITE_TAC[ns_covmat_ok] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `c1:real` (X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC))
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c2:real` STRIP_ASSUME_TAC) (K ALL_TAC))))) THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY EXISTS_TAC [`c1:real`; `c2:real`] THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69g_n0 g <= ns_lband lab /\ p IN ns_cshell c /\
                ~(ns_lcut c g (ns_lband lab,ns_lbox lab,T) (fstcart(p:real^(3,2)finite_sum)) = &0)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[NS_PF_CC_LCUT_LAB]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

(* Smoothness of the Cramer quotients, the increment and sqrt(cramer).       *)
let NS_PF_CC_CRAMER_SMOOTH = prove
 (`!(U:real^M->bool) (H:real^M->real^2^2) (V:real^M->real^2) k.
     open U /\ (!i j. smooth_map_on U (\x. lift(H x$i$j))) /\ smooth_map_on U V /\
     (!x. x IN U ==> ~(ns_det2 (H x) = &0)) /\ (k = 1 \/ k = 2)
     ==> smooth_map_on U (\x. lift(ns_cramer (H x) (V x)$k))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  SUBGOAL_THEN `!k. smooth_map_on U (\x:real^M. lift((V:real^M->real^2) x$k))` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on U (\x:real^M. lift(ns_det2 ((H:real^M->real^2^2) x)))` ASSUME_TAC THENL
   [REWRITE_TAC[ns_det2] THEN MATCH_MP_TAC NS_PF_COV_SM_SUB THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC NS_PF_COV_SM_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN REWRITE_TAC[ns_cramer; VECTOR_2] THEN
  MATCH_MP_TAC NS_PF_COV_SM_DIV THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_COV_SM_SUB THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC NS_PF_COV_SM_MUL THEN ASM_REWRITE_TAC[]);;

let NS_PF_CC_INCR_SQRT_SMOOTH = prove
 (`!(U:real^M->bool) (H:real^M->real^2^2) (Tv:real^M->real^2) (Sv:real^M->real^2).
     open U /\ (!i j. smooth_map_on U (\x. lift(H x$i$j))) /\ smooth_map_on U Tv /\ smooth_map_on U Sv /\
     (!x. x IN U ==> ~(ns_det2 (H x) = &0) /\ &0 < ns_cramer (H x) (Tv x)$1 /\
                     &0 < ns_cramer (H x) (Tv x)$2)
     ==> smooth_map_on U (\x. ns_incr (H x) (Tv x) (Sv x)) /\
         smooth_map_on U (\x. ns_cramer (H x) (Tv x)) /\
         (!k. k = 1 \/ k = 2 ==> smooth_map_on U (\x. lift(sqrt(ns_cramer (H x) (Tv x)$k))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!k. k = 1 \/ k = 2
                    ==> smooth_map_on U (\x:real^M. lift(ns_cramer ((H:real^M->real^2^2) x) ((Tv:real^M->real^2) x)$k)) /\
                        smooth_map_on U (\x. lift(ns_cramer (H x) ((Sv:real^M->real^2) x)$k)) /\
                        smooth_map_on U (\x. lift(sqrt(ns_cramer (H x) (Tv x)$k)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `smooth_map_on U (\x:real^M. lift(ns_cramer ((H:real^M->real^2^2) x) ((Tv:real^M->real^2) x)$k)) /\
                  smooth_map_on U (\x. lift(ns_cramer (H x) ((Sv:real^M->real^2) x)$k))` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC NS_PF_CC_CRAMER_SMOOTH THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_COV_SM_SQRT THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[ns_incr; ns_ampl; VECTOR_2] THEN MATCH_MP_TAC NS_PF_COV_SMOOTH_VECTOR2 THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC NS_PF_COV_SM_DIV THEN ASM_SIMP_TAC[] THEN
    (CONJ_TAC THENL
      [MATCH_MP_TAC NS_PF_COV_SM_MUL THEN ASM_SIMP_TAC[NS_PF_COV_SM_CONST];
       X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
       REWRITE_TAC[REAL_ENTIRE; REAL_OF_NUM_EQ; ARITH_EQ] THEN
       MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC SQRT_POS_LT THEN ASM_SIMP_TAC[]]);
    MP_TAC(ISPECL [`U:real^M->bool`; `\x:real^M. ns_cramer ((H:real^M->real^2^2) x) ((Tv:real^M->real^2) x)`]
                  SMOOTH_MAP_ON_COMPONENTWISE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[DIMINDEX_2; ARITH_RULE `1 <= k /\ k <= 2 <=> k = 1 \/ k = 2`] THEN ASM_SIMP_TAC[]]);;

(* dom points lie in U, and so do the shell points of Kstar.                 *)
let NS_PF_CC_COVMAT_DOM_U = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2) lab p.
     ns69_setup c g us /\ ns_covmat_ok c g Hm /\ lab IN ns_labels c g /\
     p IN ns_cshell c /\ ~(ns_lcut c g lab (fstcart p) = &0)
     ==> p IN ns_pf_cc_ucov c Hm lab`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CC_SETUP_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                `Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2`] NS_PF_CC_COVMAT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `c1:real` (X_CHOOSE_THEN `c2:real` STRIP_ASSUME_TAC))) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                `p:real^(3,2)finite_sum`] NS_PF_CC_SHELL_PT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < c1 * sqrt(ns_bS (ns_lband lab)) * ns_shellw c p /\ &0 < c2 / ns_bS (ns_lband lab)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL; REAL_LT_DIV; SQRT_POS_LT]; ALL_TAC] THEN
  REWRITE_TAC[ns_pf_cc_ucov; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC);;

let NS_PF_CC_COVMAT_U = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2) lab p.
     ns69_setup c g us /\ ns_covmat_ok c g Hm /\ lab IN ns_labels c g /\
     p IN ns_cshell c /\ fstcart p IN ns_Kstar c g lab
     ==> p IN ns_pf_cc_ucov c Hm lab`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CC_SETUP_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                `Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2`] NS_PF_CC_COVMAT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `c1:real` (X_CHOOSE_THEN `c2:real` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bd")))))) THEN
  ABBREV_TAC `L = {q:real^(3,2)finite_sum | q IN ns_cshell c /\ ~(ns_lcut c g lab (fstcart q) = &0)}` THEN
  SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN closure L` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN MATCH_MP_TAC NS_PF_CC_KSTAR_CLOSURE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `H = (Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2) (ns_lband lab) (ns_lbox lab)` THEN
  SUBGOAL_THEN `!i j. smooth_map_on (ns_cshell c) (\q. lift((H:real^(3,2)finite_sum->real^2^2) q$i$j))`
  ASSUME_TAC THENL [EXPAND_TAC "H" THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_cshell c) (\q. lift(ns_det2 ((H:real^(3,2)finite_sum->real^2^2) q)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_det2] THEN MATCH_MP_TAC NS_PF_COV_SM_SUB THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC NS_PF_COV_SM_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                `p:real^(3,2)finite_sum`] NS_PF_CC_SHELL_PT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the determinant *)
  SUBGOAL_THEN `c2 / ns_bS (ns_lband lab) <= abs(ns_det2 ((H:real^(3,2)finite_sum->real^2^2) p))`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM REAL_SUB_LE] THEN
    MP_TAC(ISPECL [`\y:real^(3,2)finite_sum. abs(ns_det2 ((H:real^(3,2)finite_sum->real^2^2) y)) -
                                             c2 / ns_bS (ns_lband lab)`;
                   `L:real^(3,2)finite_sum->bool`; `ns_cshell c`; `p:real^(3,2)finite_sum`]
                  NS_PF_CC_GE_CLOSURE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[LIFT_SUB] THEN MATCH_MP_TAC CONTINUOUS_ON_SUB THEN
      REWRITE_TAC[CONTINUOUS_ON_CONST] THEN MATCH_MP_TAC CONTINUOUS_ON_LIFT_ABS THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `y:real^(3,2)finite_sum` THEN EXPAND_TAC "L" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      STRIP_TAC THEN REWRITE_TAC[REAL_SUB_LE] THEN EXPAND_TAC "H" THEN
      USE_THEN "bd" (MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `y:real^(3,2)finite_sum`]) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ns_det2 ((H:real^(3,2)finite_sum->real^2^2) p) = &0)` ASSUME_TAC THENL
   [UNDISCH_TAC `c2 / ns_bS (ns_lband lab) <= abs(ns_det2 ((H:real^(3,2)finite_sum->real^2^2) p))` THEN
    SUBGOAL_THEN `&0 < c2 / ns_bS (ns_lband lab)` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_DIV]; REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* the open set where the determinant does not vanish *)
  ABBREV_TAC `V0 = {q:real^(3,2)finite_sum | q IN ns_cshell c /\
                     lift(ns_det2 ((H:real^(3,2)finite_sum->real^2^2) q)) IN ((:real^1) DELETE vec 0)}` THEN
  SUBGOAL_THEN `open (V0:real^(3,2)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "V0" THEN MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON; OPEN_DELETE; OPEN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `(V0:real^(3,2)finite_sum->bool) SUBSET ns_cshell c /\ p IN V0 /\
                (!q. q IN V0 ==> ~(ns_det2 ((H:real^(3,2)finite_sum->real^2^2) q) = &0))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "V0" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_DELETE; IN_UNIV; GSYM DROP_EQ; DROP_VEC;
                                       LIFT_DROP] THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. k = 1 \/ k = 2
                    ==> c1 * sqrt(ns_bS (ns_lband lab)) * ns_shellw c p <=
                        ns_cramer ((H:real^(3,2)finite_sum->real^2^2) p) (ns_T0star c (fstcart p))$k`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[GSYM REAL_SUB_LE] THEN
    MP_TAC(ISPECL [`\y:real^(3,2)finite_sum.
                     ns_cramer ((H:real^(3,2)finite_sum->real^2^2) y) (ns_T0star c (fstcart y))$k -
                     c1 * sqrt(ns_bS (ns_lband lab)) * ns_shellw c y`;
                   `L:real^(3,2)finite_sum->bool`; `V0:real^(3,2)finite_sum->bool`; `p:real^(3,2)finite_sum`]
                  NS_PF_CC_GE_CLOSURE) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[LIFT_SUB] THEN MATCH_MP_TAC CONTINUOUS_ON_SUB THEN CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN MATCH_MP_TAC NS_PF_CC_CRAMER_SMOOTH THEN
        ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [GEN_TAC THEN GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
          EXISTS_TAC `ns_cshell c` THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
          ASM_SIMP_TAC[NS_PF_COV_T0STAR_SMOOTH] THEN
          ASM_MESON_TAC[NS_PF_CLASSES_CSHELL_LDOM; SUBSET_TRANS]];
        REWRITE_TAC[LIFT_CMUL] THEN REPEAT(MATCH_MP_TAC CONTINUOUS_ON_CMUL) THEN
        MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `ns_cshell c` THEN
        ASM_SIMP_TAC[NS_PF_CC_SHELLW_CONT; ETA_AX]];
      X_GEN_TAC `y:real^(3,2)finite_sum` THEN EXPAND_TAC "L" THEN REWRITE_TAC[IN_ELIM_THM] THEN
      STRIP_TAC THEN REWRITE_TAC[REAL_SUB_LE] THEN
      USE_THEN "bd" (MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `y:real^(3,2)finite_sum`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN EXPAND_TAC "H" THEN
      UNDISCH_TAC `k = 1 \/ k = 2` THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < c1 * sqrt(ns_bS (ns_lband lab)) * ns_shellw c p` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_MUL; SQRT_POS_LT]; ALL_TAC] THEN
  REWRITE_TAC[ns_pf_cc_ucov; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC REAL_LTE_TRANS THEN
  EXISTS_TAC `c1 * sqrt(ns_bS (ns_lband lab)) * ns_shellw c p` THEN ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* Fragment c4: the two slow factors of ns_covmat_ok as instances of         *)
(* ns_pf_cc_slow: the signed increment (Proposition 7.6 on dom, extended to  *)
(* Kstar by continuity) and sqrt(cramer) (sqrt y = y * y^(-1/2), with the    *)
(* Cramer lower bound).                                                      *)
(* ========================================================================= *)

let NS_PF_CC_SG_YINDEP = prove
 (`!(Sg:num->real^(3,2)finite_sum->real^2) n (p:real^(3,2)finite_sum) q.
     (!n p a. Sg n (ns_tshift a p) = Sg n p) /\ fstcart p = fstcart q ==> Sg n p = Sg n q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `q = ns_tshift (sndcart q - sndcart p) (p:real^(3,2)finite_sum)` SUBST1_TAC THENL
   [REWRITE_TAC[ns_tshift; PASTECART_EQ; FSTCART_PASTECART; SNDCART_PASTECART] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; VECTOR_ARITH_TAC];
    ASM_REWRITE_TAC[]]);;

let NS_PF_CC_RPOW_HALF = prove
 (`!y. &0 < y ==> y * y rpow --(&1 / &2) = sqrt y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`y:real`; `&1`; `--(&1 / &2)`] RPOW_ADD) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[RPOW_POW; REAL_POW_1] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[REAL_ARITH `&1 + --(&1 / &2) = &1 / &2`] THEN
  MATCH_MP_TAC RPOW_SQRT THEN ASM_REAL_ARITH_TAC);;

(* Common facts for both slow factors.                                       *)
let NS_PF_CC_UCOV_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2) lab.
     ns69_setup c g us /\ ns_covmat_ok c g Hm /\ lab IN ns_labels c g
     ==> open (ns_pf_cc_ucov c Hm lab) /\ ns_pf_cc_ucov c Hm lab SUBSET ns_cshell c /\
         (!i j. smooth_map_on (ns_pf_cc_ucov c Hm lab)
                  (\p. lift(Hm (ns_lband lab) (ns_lbox lab) p$i$j))) /\
         smooth_map_on (ns_pf_cc_ucov c Hm lab) (\p. ns_T0star c (fstcart p)) /\
         (!p. p IN ns_pf_cc_ucov c Hm lab
              ==> ~(ns_det2 (Hm (ns_lband lab) (ns_lbox lab) p) = &0) /\
                  &0 < ns_cramer (Hm (ns_lband lab) (ns_lbox lab) p) (ns_T0star c (fstcart p))$1 /\
                  &0 < ns_cramer (Hm (ns_lband lab) (ns_lbox lab) p) (ns_T0star c (fstcart p))$2) /\
         (!p. p IN ns_cshell c /\ fstcart p IN ns_Kstar c g lab ==> p IN ns_pf_cc_ucov c Hm lab) /\
         (!p. p IN ns_cshell c /\ ~(ns_lcut c g lab (fstcart p) = &0) ==> p IN ns_pf_cc_ucov c Hm lab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CC_SETUP_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                `Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2`] NS_PF_CC_COVMAT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `ns_pf_cc_ucov c Hm lab SUBSET ns_cshell c` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pf_cc_ucov; SUBSET; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_CC_UCOV_OPEN] THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_cshell c` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
    ASM_SIMP_TAC[NS_PF_COV_T0STAR_SMOOTH] THEN ASM_MESON_TAC[NS_PF_CLASSES_CSHELL_LDOM; SUBSET_TRANS];
    REWRITE_TAC[ns_pf_cc_ucov; IN_ELIM_THM] THEN MESON_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CC_COVMAT_U THEN
    MAP_EVERY EXISTS_TAC [`g:ns69geo`; `us:real`] THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CC_COVMAT_DOM_U THEN
    MAP_EVERY EXISTS_TAC [`g:ns69geo`; `us:real`] THEN ASM_REWRITE_TAC[]]);;

(* The signed increment.                                                     *)
let NS_PF_CC_INCR_SLOW = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2) alpha
    (Sg:num->real^(3,2)finite_sum->real^2).
     ns69_setup c g us /\ ns_covmat_ok c g Hm /\
     (!n a p q. fstcart p = fstcart q ==> Hm n a p = Hm n a q) /\
     ns_mcls c (ns69g_n0 g) alpha Sg /\ (!n p a. Sg n (ns_tshift a p) = Sg n p)
     ==> ns_pf_cc_slow c g
           (\lab p. ns_incr (Hm (ns_lband lab) (ns_lbox lab) p) (ns_T0star c (fstcart p))
                            (inv(ns_beps (ns69_h c) (ns_lband lab)) % Sg (ns_lband lab) p)$
                            (if SND(SND lab) then 1 else 2))
           (ns_pf_cc_ucov c Hm) (alpha - &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CC_SETUP_FACTS) THEN
  SUBGOAL_THEN `!n. ns69g_n0 g <= n ==> smooth_map_on (ns_ldom (ns69_h c)) ((Sg:num->real^(3,2)finite_sum->real^2) n)`
  (LABEL_TAC "Sgsm") THENL
   [UNDISCH_TAC `ns_mcls c (ns69g_n0 g) alpha (Sg:num->real^(3,2)finite_sum->real^2)` THEN
    REWRITE_TAC[ns_mcls] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!lab. lab IN ns_labels c g
          ==> smooth_map_on (ns_pf_cc_ucov c Hm lab)
                (\p. ns_incr ((Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2) (ns_lband lab) (ns_lbox lab) p)
                             (ns_T0star c (fstcart p))
                             (inv(ns_beps (ns69_h c) (ns_lband lab)) % Sg (ns_lband lab) p))`
  (LABEL_TAC "ism") THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                  `Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2`;
                  `lab:num#(int#int#int)#bool`] NS_PF_CC_UCOV_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ns_pf_cc_ucov c Hm lab`;
                   `(Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2) (ns_lband lab) (ns_lbox lab)`;
                   `\p:real^(3,2)finite_sum. ns_T0star c (fstcart p)`;
                   `\p:real^(3,2)finite_sum. inv(ns_beps (ns69_h c) (ns_lband lab)) %
                                            (Sg:num->real^(3,2)finite_sum->real^2) (ns_lband lab) p`]
           NS_PF_CC_INCR_SQRT_SMOOTH) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN CONJ_TAC THENL
     [ASM_MESON_TAC[NS_PF_CLASSES_CSHELL_LDOM; SUBSET_TRANS];
      REWRITE_TAC[ETA_AX] THEN USE_THEN "Sgsm" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pf_cc_slow] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`; `q:real^(3,2)finite_sum`] THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2) (ns_lband lab) (ns_lbox lab) p =
                  Hm (ns_lband lab) (ns_lbox lab) q /\
                  (Sg:num->real^(3,2)finite_sum->real^2) (ns_lband lab) p = Sg (ns_lband lab) q`
      (fun th -> ASM_REWRITE_TAC[th]) THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; MATCH_MP_TAC NS_PF_CC_SG_YINDEP THEN ASM_REWRITE_TAC[]];
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                  `Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2`;
                  `lab:num#(int#int#int)#bool`] NS_PF_CC_UCOV_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the bound: Proposition 7.6 on dom, at labels *)
  ABBREV_TAC `s1 = \lab. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_cshell c /\
                                                  ~(ns_lcut c g lab (fstcart p) = &0)}` THEN
  ABBREV_TAC `U1 = \lab. if lab IN ns_labels c g then ns_pf_cc_ucov c Hm lab else {}` THEN
  SUBGOAL_THEN `!lab (x:real^(3,2)finite_sum). x IN (s1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab
                ==> lab IN ns_labels c g /\ x IN ns_cshell c /\ ~(ns_lcut c g lab (fstcart x) = &0) /\
                    x IN (U1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`
  (LABEL_TAC "s1") THENL
   [REPEAT GEN_TAC THEN MAP_EVERY EXPAND_TAC ["s1"; "U1"] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_CC_COVMAT_DOM_U THEN
    MAP_EVERY EXISTS_TAC [`g:ns69geo`; `us:real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!lab. open ((U1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab) /\ U1 lab SUBSET ns_cshell c /\
          smooth_map_on (U1 lab)
            (\p. ns_incr ((Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2) (ns_lband lab) (ns_lbox lab) p)
                         (ns_T0star c (fstcart p))
                         (inv(ns_beps (ns69_h c) (ns_lband lab)) % Sg (ns_lband lab) p))`
  (LABEL_TAC "U1") THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN EXPAND_TAC "U1" THEN BETA_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[OPEN_EMPTY; EMPTY_SUBSET; NS_PF_CLASSES_SMOOTH_EMPTY] THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                  `Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2`;
                  `lab:num#(int#int#int)#bool`] NS_PF_CC_UCOV_FACTS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_wbound (s1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool)
      (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
      (\lab p. sqrt(ns_shellw c p)) (alpha - &1)
      (\lab p. ns_incr ((Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2) (ns_lband lab) (ns_lbox lab) p)
                       (ns_T0star c (fstcart p))
                       (inv(ns_beps (ns69_h c) (ns_lband lab)) % Sg (ns_lband lab) p))`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `alpha:real`;
                  `Sg:num->real^(3,2)finite_sum->real^2`;
                  `Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2`] NS_PROP_7_6) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o ISPECL [`s1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                                `\lab:num#(int#int#int)#bool. (ns_lband lab,ns_lbox lab)`] o
               MATCH_MP (REWRITE_RULE[IMP_CONJ] NS_PF_CLASSES_WB_REINDEX)) THEN
    REWRITE_TAC[FST; SND] THEN DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
    USE_THEN "s1" (fun th -> MP_TAC(MATCH_MP th (ASSUME
      `(x:real^(3,2)finite_sum) IN (s1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
    REWRITE_TAC[IN_ELIM_THM; NS_PF_CC_LCUT_LAB] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_wbound (s1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool)
      (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
      (\lab p. sqrt(ns_shellw c p)) (alpha - &1)
      (\lab p. lift(ns_incr ((Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2) (ns_lband lab) (ns_lbox lab) p)
                            (ns_T0star c (fstcart p))
                            (inv(ns_beps (ns69_h c) (ns_lband lab)) % Sg (ns_lband lab) p)$
                            (if SND(SND lab) then 1 else 2)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                   `U1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                   `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`;
                   `\lab:num#(int#int#int)#bool. ns_shelld c`;
                   `\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. sqrt(ns_shellw c p)`;
                   `alpha - &1`;
                   `\lab p. ns_incr ((Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2) (ns_lband lab) (ns_lbox lab) p)
                                    (ns_T0star c (fstcart p))
                                    (inv(ns_beps (ns69_h c) (ns_lband lab)) % Sg (ns_lband lab) p)`;
                   `\lab:num#(int#int#int)#bool. if SND(SND lab) then 1 else 2`] NS_PF_CC_WB_COMPONENT_J) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN ASM_REWRITE_TAC[ETA_AX] THEN
    REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_wbound (\lab. closure((s1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab) INTER
                     (U1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab)
      (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
      (\lab p. sqrt(ns_shellw c p)) (alpha - &1)
      (\lab p. lift(ns_incr ((Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2) (ns_lband lab) (ns_lbox lab) p)
                            (ns_T0star c (fstcart p))
                            (inv(ns_beps (ns69_h c) (ns_lband lab)) % Sg (ns_lband lab) p)$
                            (if SND(SND lab) then 1 else 2)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CC_WB_CLOSURE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
    USE_THEN "U1" (STRIP_ASSUME_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `c:ns69ctx` NS_PF_CC_SHELL_CONT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `ns_cshell c` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `ns_cshell c` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_COV_WB_SUBSET THEN
  EXISTS_TAC `\lab. closure((s1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab) INTER
                    (U1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab` THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_INTER] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                `Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2`;
                `lab:num#(int#int#int)#bool`] NS_PF_CC_UCOV_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXPAND_TAC ["s1"; "U1"] THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC NS_PF_CC_KSTAR_CLOSURE THEN ASM_REWRITE_TAC[]);;

let NS_PF_CC_ARITH2 = prove
 (`!c1 s w y. &0 < c1 /\ &1 <= s /\ &0 <= w /\ c1 * s * w <= y ==> c1 * w <= y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `c1 * s * w` THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_CC_COVMAT_CRAMER_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) (Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2).
     ns_covmat_ok c g Hm
     ==> ns_wbound (\na:num#(int#int#int). {p | ns69g_n0 g <= FST na /\ p IN ns_cshell c /\
                                               ~(ns_lcut c g (FST na,SND na,T) (fstcart p) = &0)})
                   (\na. ns_beps (ns69_h c) (FST na)) (\na. ns_bS (FST na)) (\na. ns_shelld c)
                   (\na. ns_shellw c) (&0)
                   (\na p. ns_cramer (Hm (FST na) (SND na) p) (ns_T0star c (fstcart p)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_covmat_ok] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SIMP_TAC[]);;

(* sqrt(cramer).                                                             *)
let NS_PF_CC_SQRT_SLOW = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2).
     ns69_setup c g us /\ ns_covmat_ok c g Hm /\
     (!n a p q. fstcart p = fstcart q ==> Hm n a p = Hm n a q)
     ==> ns_pf_cc_slow c g
           (\lab p. sqrt(ns_cramer (Hm (ns_lband lab) (ns_lbox lab) p) (ns_T0star c (fstcart p))$
                         (if SND(SND lab) then 1 else 2)))
           (ns_pf_cc_ucov c Hm) (&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CC_SETUP_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                `Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2`] NS_PF_CC_COVMAT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `c1:real` (X_CHOOSE_THEN `c2:real` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bd")))))) THEN
  SUBGOAL_THEN `!lab. (if SND(SND lab) then 1 else 2) = 1 \/ (if SND(SND (lab:num#(int#int#int)#bool)) then 1 else 2) = 2`
  (LABEL_TAC "k12") THENL [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!lab. lab IN ns_labels c g
          ==> smooth_map_on (ns_pf_cc_ucov c Hm lab)
                (\p. ns_cramer ((Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2) (ns_lband lab) (ns_lbox lab) p)
                               (ns_T0star c (fstcart p))) /\
              (!k. k = 1 \/ k = 2
                   ==> smooth_map_on (ns_pf_cc_ucov c Hm lab)
                         (\p. lift(sqrt(ns_cramer (Hm (ns_lband lab) (ns_lbox lab) p) (ns_T0star c (fstcart p))$k))))`
  (LABEL_TAC "sm") THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                  `Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2`;
                  `lab:num#(int#int#int)#bool`] NS_PF_CC_UCOV_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ns_pf_cc_ucov c Hm lab`;
                   `(Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2) (ns_lband lab) (ns_lbox lab)`;
                   `\p:real^(3,2)finite_sum. ns_T0star c (fstcart p)`;
                   `\p:real^(3,2)finite_sum. ns_T0star c (fstcart p)`]
           NS_PF_CC_INCR_SQRT_SMOOTH) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pf_cc_slow] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`; `q:real^(3,2)finite_sum`] THEN
    DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2) (ns_lband lab) (ns_lbox lab) p =
                  Hm (ns_lband lab) (ns_lbox lab) q` (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_MESON_TAC[];
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                  `Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2`;
                  `lab:num#(int#int#int)#bool`] NS_PF_CC_UCOV_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `s1 = \lab. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_cshell c /\
                                                  ~(ns_lcut c g lab (fstcart p) = &0)}` THEN
  ABBREV_TAC `U1 = \lab. if lab IN ns_labels c g then ns_pf_cc_ucov c Hm lab else {}` THEN
  SUBGOAL_THEN `!lab (x:real^(3,2)finite_sum). x IN (s1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab
                ==> lab IN ns_labels c g /\ x IN ns_cshell c /\ ~(ns_lcut c g lab (fstcart x) = &0) /\
                    x IN (U1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`
  (LABEL_TAC "s1") THENL
   [REPEAT GEN_TAC THEN MAP_EVERY EXPAND_TAC ["s1"; "U1"] THEN REWRITE_TAC[IN_ELIM_THM] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_CC_COVMAT_DOM_U THEN
    MAP_EVERY EXISTS_TAC [`g:ns69geo`; `us:real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!lab. open ((U1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab) /\ U1 lab SUBSET ns_cshell c /\
          smooth_map_on (U1 lab)
            (\p. ns_cramer ((Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2) (ns_lband lab) (ns_lbox lab) p)
                           (ns_T0star c (fstcart p))) /\
          smooth_map_on (U1 lab)
            (\p. lift(sqrt(ns_cramer (Hm (ns_lband lab) (ns_lbox lab) p) (ns_T0star c (fstcart p))$
                               (if SND(SND lab) then 1 else 2)))) /\
          (!p. p IN U1 lab
               ==> &0 < ns_cramer (Hm (ns_lband lab) (ns_lbox lab) p) (ns_T0star c (fstcart p))$
                          (if SND(SND lab) then 1 else 2))`
  (LABEL_TAC "U1") THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN EXPAND_TAC "U1" THEN BETA_TAC THEN
    ASM_CASES_TAC `lab IN ns_labels c g` THEN
    ASM_REWRITE_TAC[OPEN_EMPTY; EMPTY_SUBSET; NS_PF_CLASSES_SMOOTH_EMPTY; NOT_IN_EMPTY] THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                  `Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2`;
                  `lab:num#(int#int#int)#bool`] NS_PF_CC_UCOV_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "sm" (fun th -> MP_TAC(MATCH_MP th (ASSUME `lab IN ns_labels c g`))) THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN USE_THEN "k12" (fun th -> REWRITE_TAC[th]);
      X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `p:real^(3,2)finite_sum` o
        check (fun th -> is_forall(concl th) && can (find_term (fun t -> t = `ns_det2`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN SIMP_TAC[]];
    ALL_TAC] THEN
  (* the Cramer weights at labels *)
  SUBGOAL_THEN
   `ns_wbound (s1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool)
      (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
      (\lab p. ns_shellw c p) (&0)
      (\lab p. lift(ns_cramer ((Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2) (ns_lband lab) (ns_lbox lab) p)
                              (ns_T0star c (fstcart p))$(if SND(SND lab) then 1 else 2)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                   `U1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                   `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`;
                   `\lab:num#(int#int#int)#bool. ns_shelld c`;
                   `\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. ns_shellw c p`; `&0`;
                   `\lab p. ns_cramer ((Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2) (ns_lband lab) (ns_lbox lab) p)
                                      (ns_T0star c (fstcart p))`;
                   `\lab:num#(int#int#int)#bool. if SND(SND lab) then 1 else 2`] NS_PF_CC_WB_COMPONENT_J) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN ASM_REWRITE_TAC[ETA_AX] THEN
      REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[];
      ALL_TAC] THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2`]
                 NS_PF_CC_COVMAT_CRAMER_WB) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o ISPECL [`s1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                                `\lab:num#(int#int#int)#bool. (ns_lband lab,ns_lbox lab)`] o
               MATCH_MP (REWRITE_RULE[IMP_CONJ] NS_PF_CLASSES_WB_REINDEX)) THEN
    REWRITE_TAC[FST; SND; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
    USE_THEN "s1" (fun th -> MP_TAC(MATCH_MP th (ASSUME
      `(x:real^(3,2)finite_sum) IN (s1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
    REWRITE_TAC[IN_ELIM_THM; NS_PF_CC_LCUT_LAB] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* their inverse square roots, and the product *)
  SUBGOAL_THEN
   `ns_wbound (s1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool)
      (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
      (\lab p. ns_shellw c p rpow --(&1 / &2)) (&0)
      (\lab p. lift(ns_cramer ((Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2) (ns_lband lab) (ns_lbox lab) p)
                              (ns_T0star c (fstcart p))$(if SND(SND lab) then 1 else 2) rpow --(&1 / &2)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                   `U1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                   `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`;
                   `\lab:num#(int#int#int)#bool. ns_shelld c`;
                   `\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. ns_shellw c p`; `--(&1 / &2)`;
                   `\lab p. lift(ns_cramer ((Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2) (ns_lband lab) (ns_lbox lab) p)
                                           (ns_T0star c (fstcart p))$(if SND(SND lab) then 1 else 2))`;
                   `c1:real`; `0`] NS_PF_COV_WB_RPOW) THEN
    REWRITE_TAC[LIFT_DROP; real_pow; REAL_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REAL_ARITH_TAC;
      REAL_ARITH_TAC;
      X_GEN_TAC `lab:num#(int#int#int)#bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[];
        MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
      USE_THEN "s1" (fun th -> MP_TAC(MATCH_MP th (ASSUME
        `(x:real^(3,2)finite_sum) IN (s1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
      STRIP_TAC THEN
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                    `x:real^(3,2)finite_sum`] NS_PF_CC_SHELL_PT) THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
      MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_BEPS) THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
      USE_THEN "s1" (fun th -> MP_TAC(MATCH_MP th (ASSUME
        `(x:real^(3,2)finite_sum) IN (s1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
      STRIP_TAC THEN
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                    `x:real^(3,2)finite_sum`] NS_PF_CC_SHELL_PT) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      USE_THEN "bd" (MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN STRIP_TAC THEN
      MATCH_MP_TAC NS_PF_CC_ARITH2 THEN EXISTS_TAC `sqrt(ns_bS (ns_lband lab))` THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RSQRT THEN REWRITE_TAC[REAL_POW_ONE; ns_bS] THEN
        REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE] THEN
        SUBGOAL_THEN `1 <= ns_lband lab` MP_TAC THENL
         [FIRST_X_ASSUM(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o
            check (fun th -> is_forall(concl th) && can (find_term (fun t -> t = `ns_lband`)) (concl th) &&
                             can (find_term (fun t -> t = `ns69g_n0`)) (concl th))) THEN
          ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
          ALL_TAC] THEN
        SPEC_TAC(`ns_lband lab`,`m:num`) THEN INDUCT_TAC THEN REWRITE_TAC[EXP; ARITH] THEN
        REWRITE_TAC[EXP_2] THEN ARITH_TAC;
        COND_CASES_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_wbound (s1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool)
      (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
      (\lab p. sqrt(ns_shellw c p)) (&0)
      (\lab p. lift(sqrt(ns_cramer ((Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2) (ns_lband lab) (ns_lbox lab) p)
                                   (ns_T0star c (fstcart p))$(if SND(SND lab) then 1 else 2))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_WB_LOCAL THEN EXISTS_TAC `U1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool` THEN
    EXISTS_TAC
     `\lab p. drop(lift(ns_cramer ((Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2) (ns_lband lab) (ns_lbox lab) p)
                                  (ns_T0star c (fstcart p))$(if SND(SND lab) then 1 else 2))) %
              lift(ns_cramer (Hm (ns_lband lab) (ns_lbox lab) p)
                             (ns_T0star c (fstcart p))$(if SND(SND lab) then 1 else 2) rpow --(&1 / &2))` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `x:real^(3,2)finite_sum` THEN DISCH_TAC THEN
      REWRITE_TAC[LIFT_DROP; GSYM LIFT_CMUL] THEN AP_TERM_TAC THEN
      MATCH_MP_TAC NS_PF_CC_RPOW_HALF THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_COV_WB_WEIGHT_EQ THEN
    EXISTS_TAC `\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. ns_shellw c p * ns_shellw c p rpow --(&1 / &2)` THEN
    CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_CC_RPOW_HALF THEN
      USE_THEN "s1" (fun th -> MP_TAC(MATCH_MP th (ASSUME
        `(x:real^(3,2)finite_sum) IN (s1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
      STRIP_TAC THEN
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                    `x:real^(3,2)finite_sum`] NS_PF_CC_SHELL_PT) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`s1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                   `U1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                   `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`;
                   `\lab:num#(int#int#int)#bool. ns_shelld c`;
                   `\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. ns_shellw c p`;
                   `\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. ns_shellw c p rpow --(&1 / &2)`;
                   `&0`; `&0`;
                   `\lab p. lift(ns_cramer ((Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2) (ns_lband lab) (ns_lbox lab) p)
                                           (ns_T0star c (fstcart p))$(if SND(SND lab) then 1 else 2))`;
                   `\lab p. lift(ns_cramer ((Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2) (ns_lband lab) (ns_lbox lab) p)
                                           (ns_T0star c (fstcart p))$(if SND(SND lab) then 1 else 2) rpow --(&1 / &2))`]
           NS_PF_CLASSES_WB_DROPMUL) THEN
    REWRITE_TAC[REAL_ADD_RID] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[SUBSET] THEN ASM_MESON_TAC[];
        MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC NS_PF_COV_SM_RPOW THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[]];
      MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
      USE_THEN "s1" (fun th -> MP_TAC(MATCH_MP th (ASSUME
        `(x:real^(3,2)finite_sum) IN (s1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab`))) THEN
      STRIP_TAC THEN
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                    `x:real^(3,2)finite_sum`] NS_PF_CC_SHELL_PT) THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; RPOW_POS_LE];
      X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
      MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_BEPS) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* closure and the Kstar part *)
  SUBGOAL_THEN
   `ns_wbound (\lab. closure((s1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab) INTER
                     (U1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab)
      (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
      (\lab p. sqrt(ns_shellw c p)) (&0)
      (\lab p. lift(sqrt(ns_cramer ((Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2) (ns_lband lab) (ns_lbox lab) p)
                                   (ns_T0star c (fstcart p))$(if SND(SND lab) then 1 else 2))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CC_WB_CLOSURE THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
    USE_THEN "U1" (STRIP_ASSUME_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `c:ns69ctx` NS_PF_CC_SHELL_CONT) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    CONJ_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `ns_cshell c` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_COV_WB_SUBSET THEN
  EXISTS_TAC `\lab. closure((s1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab) INTER
                    (U1:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab` THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN
  REWRITE_TAC[IN_ELIM_THM; IN_INTER] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                `Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2`;
                `lab:num#(int#int#int)#bool`] NS_PF_CC_UCOV_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MAP_EVERY EXPAND_TAC ["s1"; "U1"] THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC NS_PF_CC_KSTAR_CLOSURE THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Fragment c5: the resulting class lemmas.  The fixed-geometry forms from   *)
(* ns_covmat_ok (for Step 2 and the primary pulse), and the forms from       *)
(* ns_pf_cov_sbox2_ok (which implies ns_covmat_ok).                          *)
(* ========================================================================= *)

let NS_PF_CC_H_YINDEP = prove
 (`!(c:ns69ctx) (g:ns69geo) th n a (p:real^(3,2)finite_sum) q.
     fstcart p = fstcart q ==> ns_pf_cov_H c g th n a p = ns_pf_cov_H c g th n a q`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ns_pf_cov_H]);;

let NS_PF_COV_CAMP_INCR_FIX = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) alpha
    (Sg:num->real^(3,2)finite_sum->real^2) i.
     ns69_setup c g us /\ 8 <= ns69g_n0 g /\ &0 < c1 /\ ns_pf_cov_hpulse c g us Cp c1 th /\
     ns_covmat_ok c g (ns_pf_cov_H c g th) /\
     ns_mcls c (ns69g_n0 g) alpha Sg /\ (!n p a. Sg n (ns_tshift a p) = Sg n p) /\ 1 <= i /\ i <= 3
     ==> ns_wcls_cut c g (ns_lenv c g us) (alpha - &1 / &2)
           (\lab. ns_pf_pp_camp c g th
                    (\lab p. ns_incr (ns_pf_cov_H c g th (ns_lband lab) (ns_lbox lab) p) (ns_T0star c (fstcart p))
                                     (inv(ns_beps (ns69_h c) (ns_lband lab)) % Sg (ns_lband lab) p)$
                                     (if SND(SND lab) then 1 else 2))
                    lab i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `alpha - &1 / &2 = (alpha - &1) + &1 / &2` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CC_CORE THEN
  MAP_EVERY EXISTS_TAC [`Cp:real`; `c1:real`; `ns_pf_cc_ucov c (ns_pf_cov_H c g th)`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_CC_INCR_SLOW THEN EXISTS_TAC `us:real` THEN
  ASM_REWRITE_TAC[NS_PF_CC_H_YINDEP]);;

let NS_PF_COV_CAMP_SQRT_FIX = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) i.
     ns69_setup c g us /\ 8 <= ns69g_n0 g /\ &0 < c1 /\ ns_pf_cov_hpulse c g us Cp c1 th /\
     ns_covmat_ok c g (ns_pf_cov_H c g th) /\ 1 <= i /\ i <= 3
     ==> ns_wcls_cut c g (ns_lenv c g us) (&1 / &2)
           (\lab. ns_pf_pp_camp c g th
                    (\lab p. sqrt(ns_cramer (ns_pf_cov_H c g th (ns_lband lab) (ns_lbox lab) p)
                                            (ns_T0star c (fstcart p))$(if SND(SND lab) then 1 else 2)))
                    lab i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 / &2 = &0 + &1 / &2` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CC_CORE THEN
  MAP_EVERY EXISTS_TAC [`Cp:real`; `c1:real`; `ns_pf_cc_ucov c (ns_pf_cov_H c g th)`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_CC_SQRT_SLOW THEN EXISTS_TAC `us:real` THEN
  ASM_REWRITE_TAC[NS_PF_CC_H_YINDEP]);;

(* Points where the slow cutoff of a box is nonzero in the shell make the     *)
(* box (with either sign) a label, and lie in its doubled box.               *)
let NS_PF_CC_LCUT_LABEL = prove
 (`!(c:ns69ctx) (g:ns69geo) us n a s (p:real^(3,2)finite_sum).
     ns69_setup c g us /\ ns69g_n0 g <= n /\ p IN ns_cshell c /\
     ~(ns_lcut c g (n,a,T) (fstcart p) = &0)
     ==> (n,a,s) IN ns_labels c g /\ fstcart p IN ns_sbox (&2) n a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CC_SETUP_FACTS) THEN
  SUBGOAL_THEN `ns_slow_partition (ns69g_sm g) /\ ns_dyadic_profile (ns69g_chi g)` MP_TAC THENL
   [UNDISCH_TAC `ns69_setup c g us` THEN SIMP_TAC[ns69_setup; ns_geo_base]; ALL_TAC] THEN
  REWRITE_TAC[ns_slow_partition; ns_dyadic_profile] THEN STRIP_TAC THEN
  UNDISCH_TAC `~(ns_lcut c g (n,a,T) (fstcart(p:real^(3,2)finite_sum)) = &0)` THEN
  REWRITE_TAC[ns_lcut; ns_lband; ns_lbox; FST; SND; REAL_ENTIRE; DE_MORGAN_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `fstcart(p:real^(3,2)finite_sum) IN ns_sbox (&2) n a` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_labels; IN_ELIM_THM; ns_lband; ns_lbox; FST; SND] THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTER] THEN EXISTS_TAC `fstcart(p:real^(3,2)finite_sum)` THEN
  ASM_REWRITE_TAC[ns_active; IN_ELIM_THM] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
  REWRITE_TAC[ns_ldom; ns_cdom; IN_ELIM_THM] THEN SIMP_TAC[] THEN DISCH_TAC THEN
  ASM_MESON_TAC[]);;

let NS_PF_CC_SBOX2_COVMAT = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2).
     ns69_setup c g us /\ ns_pf_cov_sbox2_ok c g Hm ==> ns_covmat_ok c g Hm`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!na (p:real^(3,2)finite_sum).
      p IN (\na. {p | ns69g_n0 g <= FST na /\ p IN ns_cshell c /\
                      ~(ns_lcut c g (FST na,SND na,T) (fstcart p) = &0)}) na
      ==> p IN (\na. {p | (FST na,SND na,T) IN ns_labels c g /\ p IN ns_cshell c /\
                          fstcart p IN ns_sbox (&2) (FST na) (SND na)}) na`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_PAIR_THM; IN_ELIM_THM; FST; SND] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_CC_LCUT_LABEL THEN EXISTS_TAC `us:real` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `ns_pf_cov_sbox2_ok c g (Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2)` THEN
  REWRITE_TAC[ns_pf_cov_sbox2_ok; ns_covmat_ok] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `U:num->int#int#int->real^(3,2)finite_sum->bool` (LABEL_TAC "U"))
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c2:real` (X_CHOOSE_THEN `C2:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "bd"))))
    (CONJUNCTS_THEN2 (LABEL_TAC "wy") (CONJUNCTS_THEN2 (LABEL_TAC "wH") (K ALL_TAC)))))) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`c2:real`; `C2:real`] THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `a:int#int#int`; `p:real^(3,2)finite_sum`] THEN
    REWRITE_TAC[IN_ELIM_THM; FST; SND] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `n:num`; `a:int#int#int`; `T`;
                  `p:real^(3,2)finite_sum`] NS_PF_CC_LCUT_LABEL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "bd" (MP_TAC o SPECL [`n:num`; `a:int#int#int`; `p:real^(3,2)finite_sum`]) THEN
    REWRITE_TAC[IN_ELIM_THM; FST; SND] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    USE_THEN "U" (MP_TAC o SPECL [`n:num`; `a:int#int#int`]) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; FST; SND] THEN STRIP_TAC THEN ASM_MESON_TAC[];
    MATCH_MP_TAC NS_PF_COV_WB_SUBSET THEN
    EXISTS_TAC `\na:num#(int#int#int). {p:real^(3,2)finite_sum | (FST na,SND na,T) IN ns_labels c g /\
                    p IN ns_cshell c /\ fstcart p IN ns_sbox (&2) (FST na) (SND na)}` THEN
    ASM_REWRITE_TAC[];
    EXISTS_TAC `c2:real` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `a:int#int#int`; `p:real^(3,2)finite_sum`] THEN
    REWRITE_TAC[IN_ELIM_THM; FST; SND] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `n:num`; `a:int#int#int`; `T`;
                  `p:real^(3,2)finite_sum`] NS_PF_CC_LCUT_LABEL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "bd" (MP_TAC o SPECL [`n:num`; `a:int#int#int`; `p:real^(3,2)finite_sum`]) THEN
    REWRITE_TAC[IN_ELIM_THM; FST; SND] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    MATCH_MP_TAC NS_PF_COV_WB_SUBSET THEN
    EXISTS_TAC `\na:num#(int#int#int). {p:real^(3,2)finite_sum | (FST na,SND na,T) IN ns_labels c g /\
                    p IN ns_cshell c /\ fstcart p IN ns_sbox (&2) (FST na) (SND na)}` THEN
    ASM_REWRITE_TAC[]]);;

let NS_PF_COV_CAMP_INCR = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) alpha
    (Sg:num->real^(3,2)finite_sum->real^2) i.
     ns69_setup c g us /\ 8 <= ns69g_n0 g /\ &0 < c1 /\ ns_pf_cov_hpulse c g us Cp c1 th /\
     ns_pf_cov_sbox2_ok c g (ns_pf_cov_H c g th) /\
     ns_mcls c (ns69g_n0 g) alpha Sg /\ (!n p a. Sg n (ns_tshift a p) = Sg n p) /\ 1 <= i /\ i <= 3
     ==> ns_wcls_cut c g (ns_lenv c g us) (alpha - &1 / &2)
           (\lab. ns_pf_pp_camp c g th
                    (\lab p. ns_incr (ns_pf_cov_H c g th (ns_lband lab) (ns_lbox lab) p) (ns_T0star c (fstcart p))
                                     (inv(ns_beps (ns69_h c) (ns_lband lab)) % Sg (ns_lband lab) p)$
                                     (if SND(SND lab) then 1 else 2))
                    lab i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_PF_COV_CAMP_INCR_FIX THEN
  MAP_EVERY EXISTS_TAC [`Cp:real`; `c1:real`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_CC_SBOX2_COVMAT THEN EXISTS_TAC `us:real` THEN ASM_REWRITE_TAC[]);;

let NS_PF_COV_CAMP_SQRT = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) i.
     ns69_setup c g us /\ 8 <= ns69g_n0 g /\ &0 < c1 /\ ns_pf_cov_hpulse c g us Cp c1 th /\
     ns_pf_cov_sbox2_ok c g (ns_pf_cov_H c g th) /\ 1 <= i /\ i <= 3
     ==> ns_wcls_cut c g (ns_lenv c g us) (&1 / &2)
           (\lab. ns_pf_pp_camp c g th
                    (\lab p. sqrt(ns_cramer (ns_pf_cov_H c g th (ns_lband lab) (ns_lbox lab) p)
                                            (ns_T0star c (fstcart p))$(if SND(SND lab) then 1 else 2)))
                    lab i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_PF_COV_CAMP_SQRT_FIX THEN
  MAP_EVERY EXISTS_TAC [`Cp:real`; `c1:real`] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_CC_SBOX2_COVMAT THEN EXISTS_TAC `us:real` THEN ASM_REWRITE_TAC[]);;

print_string "NS_PF_COV_CAMP_LOADED\n";;

