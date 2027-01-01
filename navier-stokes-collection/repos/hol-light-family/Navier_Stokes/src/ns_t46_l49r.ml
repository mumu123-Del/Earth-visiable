(* ========================================================================= *)
(* Unit ns_t46_l49r: the assembly of NS_T46L49_A4 (Prop A.4 with             *)
(* Lemma A.5) from five sub-units.                                           *)
(*   h0: header: the stage definitions ns_t46_l49r_base.ml (fragment r0)     *)
(*       and the five sub-units (statements r1, proved in the sub-units):    *)
(*       ns_t46_a4a (SCHEDULE, MF_ODE), ns_t46_a4b (MOMENTS, PRESSURE),      *)
(*       ns_t46_a4c (CONE_A), ns_t46_a4d (CONE_B), ns_t46_a4e (CONE_C);      *)
(*   r2: the assembly (EV_AND, EV_PICK, CONE_UNION, NS_T46L49_A4).           *)
(* ========================================================================= *)

needs "src/ns_t46_l49r_base.ml";;
needs "src/ns_t46_a4a.ml";;
needs "src/ns_t46_a4b.ml";;
needs "src/ns_t46_a4c.ml";;
needs "src/ns_t46_a4d.ml";;
needs "src/ns_t46_a4e.ml";;

prioritize_real();;

type_invention_error := true;;

(* ========================================================================= *)
(* Fragment r2: the assembly of NS_T46L49_A4 from the sub-units of r1.       *)
(* ========================================================================= *)

(* Two regime statements give the regime statement of the conjunction.     *)
let NS_T46L49R_EV_AND = prove
 (`!P Q. ns_l49r_ev P /\ ns_l49r_ev Q
         ==> ns_l49r_ev (\Md Pstar lam h. P Md Pstar lam h /\ Q Md Pstar lam h)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_l49r_ev] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `M1:real`) (X_CHOOSE_TAC `M2:real`)) THEN
  EXISTS_TAC `max M1 M2` THEN X_GEN_TAC `Md:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Md:real`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Md:real`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(X_CHOOSE_TAC `P1:real`)] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(X_CHOOSE_TAC `P2:real`)] THEN
  EXISTS_TAC `max P1 P2` THEN X_GEN_TAC `Pstar:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Pstar:real`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Pstar:real`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC;
                  DISCH_THEN(X_CHOOSE_THEN `l1:real` STRIP_ASSUME_TAC)] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC;
                  DISCH_THEN(X_CHOOSE_THEN `l2:real` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `min l1 l2` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `lam:real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `lam:real`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `lam:real`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC;
                  DISCH_THEN(X_CHOOSE_THEN `h1:real` STRIP_ASSUME_TAC)] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC;
                  DISCH_THEN(X_CHOOSE_THEN `h2:real` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `min h1 h2` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `h:real` THEN STRIP_TAC THEN CONJ_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC);;

(* A regime statement yields parameters with the order (A.6) of ns_l49_ref  *)
(* and the side conditions of the schedule.                                 *)
let NS_T46L49R_EV_PICK = prove
 (`!P. ns_l49r_ev P
       ==> ?Md Pstar lam h.
             &0 < Md /\ exp(exp Md + &10) < Pstar /\ &0 < lam /\ lam < &1 / &1000 /\
             &0 < h /\ &2 * h < lam /\ h < &1 / &100 /\ h < exp(--(exp Md + &10)) /\
             P Md Pstar lam h`,
  GEN_TAC THEN REWRITE_TAC[ns_l49r_ev] THEN
  DISCH_THEN(X_CHOOSE_TAC `M0:real`) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `max M0 (&1)`) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; DISCH_THEN(X_CHOOSE_TAC `P0:real`)] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `max P0 (exp(exp(max M0 (&1)) + &10) + &1)`) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC;
                  DISCH_THEN(X_CHOOSE_THEN `l0:real` STRIP_ASSUME_TAC)] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `min (l0 / &2) (&1 / &2000)`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC;
                  DISCH_THEN(X_CHOOSE_THEN `h0:real` STRIP_ASSUME_TAC)] THEN
  ABBREV_TAC `Md = max M0 (&1)` THEN
  ABBREV_TAC `lam = min (l0 / &2) (&1 / &2000)` THEN
  SUBGOAL_THEN `&0 < exp(--(exp Md + &10))` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC
    `min (h0 / &2) (min (lam / &4) (exp(--(exp Md + &10)) / &2))`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`Md:real`; `max P0 (exp(exp Md + &10) + &1)`; `lam:real`;
    `min (h0 / &2) (min (lam / &4) (exp(--(exp Md + &10)) / &2))`] THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* The normalized cone on two adjacent intervals gives it on their union.   *)
let NS_T46L49R_CONE_ARITH = prove
 (`!c0 Bd c B p1 a ab abs_ w q r v g.
     (c0 <= p1 /\ c0 <= a /\ ab <= Bd /\ abs_ <= Bd /\ w <= Bd /\
      c0 <= q /\ c0 <= r /\ (g ==> c0 <= v)) /\ c <= c0 /\ Bd <= B
     ==> (c <= p1 /\ c <= a /\ ab <= B /\ abs_ <= B /\ w <= B /\
          c <= q /\ c <= r /\ (g ==> c <= v))`,
  MESON_TAC[REAL_LE_TRANS]);;

let NS_T46L49R_CONE_UNION = prove
 (`!h (Pi0:real->real) (Fn:real^2->real^1) (Un:real^2->real^1) xg xa xb xc.
     ns_l49r_cone h Pi0 Fn Un xg xa xb /\ ns_l49r_cone h Pi0 Fn Un xg xb xc
     ==> ns_l49r_cone h Pi0 Fn Un xg xa xc`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_l49r_cone] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `c1:real` (X_CHOOSE_THEN `B1:real` STRIP_ASSUME_TAC))
    (X_CHOOSE_THEN `c2:real` (X_CHOOSE_THEN `B2:real` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`min c1 c2`; `max B1 B2`] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real`; `eta:real`] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_T46L49R_CONE_ARITH THEN
  ASM_CASES_TAC `x <= xb` THENL
   [MAP_EVERY EXISTS_TAC [`c1:real`; `B1:real`] THEN
    CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    MAP_EVERY EXISTS_TAC [`c2:real`; `B2:real`] THEN
    CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]]);;

(* The specific maps are the template maps at the specific amplitudes.     *)
let NS_T46L49R_FN_EQ = prove
 (`!Md Pstar lam h.
     ns_l49r_Fn Md Pstar lam h =
     ns_l49r_FT Md Pstar lam h (ns_l49r_a1 Md Pstar lam h) (ns_l49r_a2 Md Pstar lam h)`,
  REWRITE_TAC[ns_l49r_Fn; ns_l49r_FT; ns_l49r_E]);;

let NS_T46L49R_UN_EQ = prove
 (`!Md Pstar lam h.
     ns_l49r_Un Md Pstar lam h =
     ns_l49r_UT Md Pstar lam h (ns_l49r_Amp Md Pstar lam h) (ns_l49r_c1 Md Pstar lam h)
       (ns_l49r_c2 Md Pstar lam h) (ns_l49r_a1 Md Pstar lam h) (ns_l49r_a2 Md Pstar lam h)`,
  REWRITE_TAC[ns_l49r_Un; ns_l49r_UT; ns_l49r_U]);;

(* ------------------------------------------------------------------------- *)
(* Prop A.4 with Lemma A.5: the explicit profile at parameters in the      *)
(* regime is a normalized reference profile.                                 *)
(* ------------------------------------------------------------------------- *)

let NS_T46L49_A4 = prove
 (`?h lam Pstar Md (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    c1 cex rho xc (Fn:real^2->real^1) (Un:real^2->real^1).
     ns_l49_ref h lam Pstar Md Pi0 xgood xv xtail al be c1 cex rho xc Fn Un`,
  MP_TAC(MATCH_MP NS_T46L49R_EV_PICK
    (MATCH_MP NS_T46L49R_EV_AND (CONJ NS_T46L49R_MOMENTS
      (MATCH_MP NS_T46L49R_EV_AND (CONJ NS_T46L49R_PRESSURE
        (MATCH_MP NS_T46L49R_EV_AND (CONJ NS_T46L49R_CONE_A
          (MATCH_MP NS_T46L49R_EV_AND (CONJ NS_T46L49R_CONE_B NS_T46L49R_CONE_C))))))))) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] THEN
  REWRITE_TAC[] THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `?e. ns_l49r_ampreg e (ns_l49r_Amp Md Pstar lam h) (ns_l49r_c1 Md Pstar lam h)
                         (ns_l49r_c2 Md Pstar lam h) (ns_l49r_a1 Md Pstar lam h)
                         (ns_l49r_a2 Md Pstar lam h)` (X_CHOOSE_TAC `e:real`) THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`;
                `ns_l49r_Amp Md Pstar lam h`; `ns_l49r_c1 Md Pstar lam h`;
                `ns_l49r_c2 Md Pstar lam h`; `ns_l49r_a1 Md Pstar lam h`;
                `ns_l49r_a2 Md Pstar lam h`; `e:real`] NS_T46L49R_SCHEDULE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `exp Md + &10` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM NS_T46L49R_FN_EQ; GSYM NS_T46L49R_UN_EQ; ns_l49r_integ] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `ns_l49r_cone h (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h)
      (ns_l49r_Un Md Pstar lam h) (ns_l49r_xgood Md) (exp(--(&5))) (ns_l49r_xc Md lam h)`
  MP_TAC THENL
   [MATCH_MP_TAC NS_T46L49R_CONE_UNION THEN EXISTS_TAC `ns_l49r_xv Md lam` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46L49R_CONE_UNION THEN EXISTS_TAC `exp(ns_l49r_yps Md lam)` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[ns_l49r_cone] THEN DISCH_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`h:real`; `lam:real`; `Pstar:real`; `Md:real`; `ns_l49r_Pi0 Md Pstar lam h`;
    `ns_l49r_xgood Md`; `ns_l49r_xv Md lam`; `ns_l49r_xtail Md lam h`;
    `ns_l49r_al Md lam`; `ns_l49r_be Md lam`; `ns_l49r_cpatch Md Pstar lam h`;
    `ns_l49r_cex Md Pstar lam h`; `ns_l49r_rho h`; `ns_l49r_xc Md lam h`;
    `ns_l49r_Fn Md Pstar lam h`; `ns_l49r_Un Md Pstar lam h`] THEN
  REWRITE_TAC[ns_l49_ref] THEN REPEAT CONJ_TAC THEN
  TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  TRY(UNDISCH_TAC `&2 * h < lam` THEN UNDISCH_TAC `&0 < h` THEN REAL_ARITH_TAC) THEN
  EXISTS_TAC `e:real` THEN CONJ_TAC THENL
   [UNDISCH_TAC `ns_l49r_ampreg e (ns_l49r_Amp Md Pstar lam h) (ns_l49r_c1 Md Pstar lam h)
                         (ns_l49r_c2 Md Pstar lam h) (ns_l49r_a1 Md Pstar lam h)
                         (ns_l49r_a2 Md Pstar lam h)` THEN
    SIMP_TAC[ns_l49r_ampreg];
    CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC]);;

