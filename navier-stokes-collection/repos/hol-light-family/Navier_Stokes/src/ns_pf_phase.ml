(* ========================================================================= *)
(* Unit ns_pf_phase: Lemma 7.1 of the paper (phase normals, damping and      *)
(* moving frames of the labels), on top of ns_sec69_base.ml.                 *)
(*                                                                           *)
(* The first parts are in separate files: ns_pf_phase_l71.ml (NS_LEMMA_7_1   *)
(* with its conjuncts NS_PF_PHASE_L71_C1 and _C2, the frame constants        *)
(* ns_pf_phase_Bf, _Bl, _E, the base chart jets NS_PF_PHASE_BASE_JETS and    *)
(* the helpers of fragments f1 to f17), ns_pf_phase_jr.ml (the radial base   *)
(* jets NS_PF_PHASE_BASE_JETS_R_EPS and _R of fragment f18) and              *)
(* ns_pf_phase_lcb.ml (the mirror symmetry and                               *)
(* NS_PF_PHASE_LABEL_CONST_BOUNDS of fragment f19).  This file needs all     *)
(* three and continues with NS_PF_PHASE_LEMMA_7_1_STRONG (fragments f20 to   *)
(* f25), using the all-band base jets of ns_pf_sb_basejets.ml.               *)
(*                                                                           *)
(* Statement note: ns_active uses the strict inequality 0 < x$3, which       *)
(* avoids the T = 0 representative problem.                                  *)
(*                                                                           *)
(* Fragment f0: header.                                                      *)
(* ========================================================================= *)

needs "src/ns_sec69_base.ml";;
needs "src/ns_pf_phase_l71.ml";;
needs "src/ns_pf_phase_jr.ml";;
needs "src/ns_pf_phase_lcb.ml";;
needs "src/ns_pf_sb_basejets.ml";;

prioritize_real();;

type_invention_error := true;;

(* ========================================================================= *)
(* Fragment f20: polynomially bounded jets of label families (towards       *)
(* NS_PF_PHASE_LEMMA_7_1_STRONG (C)).  The class ns_pf_phase_pj (jets of     *)
(* order <= m bounded by C * S^b on open sets U a, uniformly over a label    *)
(* set L) with closure under +, -, *, constants and real powers on an       *)
(* interval; the bounded level difference ilev - clev <= 2; the pulse       *)
(* coordinate v (locally affine, jets O(S)); pullbacks of the all-band base  *)
(* jets of ns_pf_sb_basejets.ml to label domains; the label family           *)
(* (ns_pf_phase_fam) and its open sets ns_pf_phase_U5.                       *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Polynomially bounded jets, uniformly over a set of labels L: real label   *)
(* functions f a, smooth on open sets U a, whose jets of order <= m are      *)
(* bounded by C * S a pow b (S a >= 1), with C and b depending only on m.    *)
(* ------------------------------------------------------------------------- *)

let ns_pf_phase_pj = new_definition
 `ns_pf_phase_pj (L:num#(int#int#int)#bool->bool)
                 (U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool)
                 (S:num#(int#int#int)#bool->real)
                 (f:num#(int#int#int)#bool->real^(3,2)finite_sum->real) <=>
    (!a. a IN L ==> &1 <= S a /\ open(U a) /\ smooth_map_on (U a) (\x. lift(f a x))) /\
    (!m. ?C b. !a. a IN L ==> ns_jet_bound m (U a) (\x. lift(f a x)) (C * S a pow b))`;;

let NS_PF_PHASE_PJ_POW_ARITH = prove
 (`!m S C1 C2 b1 b2.
     &1 <= S
     ==> C1 * S pow b1 + C2 * S pow b2 <= (abs C1 + abs C2) * S pow (b1 + b2) /\
         &2 pow m * (C1 * S pow b1) * (C2 * S pow b2) <=
         (&2 pow m * abs C1 * abs C2) * S pow (b1 + b2) /\
         C1 * S pow b1 <= abs C1 * S pow (b1 + b2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= S pow b1 /\ &1 <= S pow b2 /\ S pow b1 <= S pow (b1 + b2) /\
                S pow b2 <= S pow (b1 + b2)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `C1 * S pow b1 <= abs C1 * S pow (b1 + b2) /\
                C2 * S pow b2 <= abs C2 * S pow (b1 + b2)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THENL
     [EXISTS_TAC `abs C1 * S pow b1`; EXISTS_TAC `abs C2 * S pow b2`] THEN
    (CONJ_TAC THENL
      [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
       MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]]);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_ADD] THEN
  SUBGOAL_THEN `&2 pow m * (C1 * S pow b1) * (C2 * S pow b2) =
                &2 pow m * (C1 * C2) * (S pow b1 * S pow b2) /\
                (&2 pow m * abs C1 * abs C2) * S pow b1 * S pow b2 =
                &2 pow m * (abs C1 * abs C2) * (S pow b1 * S pow b2)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
  CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_ABS_MUL] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC]);;

let NS_PF_PHASE_PJ_ADD = prove
 (`!L U S f g. ns_pf_phase_pj L U S f /\ ns_pf_phase_pj L U S g
               ==> ns_pf_phase_pj L U S (\a x. f a x + g a x)`,
  REWRITE_TAC[ns_pf_phase_pj] THEN BETA_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "F1") (LABEL_TAC "F2"))
                             (CONJUNCTS_THEN2 (LABEL_TAC "G1") (LABEL_TAC "G2"))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `a:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    USE_THEN "F1" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `a IN (L:num#(int#int#int)#bool->bool)`))) THEN
    USE_THEN "G1" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `a IN (L:num#(int#int#int)#bool->bool)`))) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_PHASE_SM_ADD THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `m:num` THEN
  USE_THEN "F2" (X_CHOOSE_THEN `C1:real` (X_CHOOSE_TAC `b1:num`) o SPEC `m:num`) THEN
  USE_THEN "G2" (X_CHOOSE_THEN `C2:real` (X_CHOOSE_TAC `b2:num`) o SPEC `m:num`) THEN
  EXISTS_TAC `abs C1 + abs C2` THEN EXISTS_TAC `b1 + b2:num` THEN
  X_GEN_TAC `a:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  USE_THEN "F1" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `a IN (L:num#(int#int#int)#bool->bool)`))) THEN
  USE_THEN "G1" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `a IN (L:num#(int#int#int)#bool->bool)`))) THEN
  MATCH_MP_TAC NS_JET_BOUND_LE THEN
  EXISTS_TAC `C1 * S(a:num#(int#int#int)#bool) pow b1 + C2 * S a pow b2` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[LIFT_ADD] THEN MATCH_MP_TAC NS_JET_BOUND_ADD THEN ASM_SIMP_TAC[];
    MP_TAC(SPECL [`m:num`; `S(a:num#(int#int#int)#bool):real`; `C1:real`; `C2:real`; `b1:num`; `b2:num`]
           NS_PF_PHASE_PJ_POW_ARITH) THEN ASM_SIMP_TAC[]]);;

let NS_PF_PHASE_PJ_MUL = prove
 (`!L U S f g. ns_pf_phase_pj L U S f /\ ns_pf_phase_pj L U S g
               ==> ns_pf_phase_pj L U S (\a x. f a x * g a x)`,
  REWRITE_TAC[ns_pf_phase_pj] THEN BETA_TAC THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "F1") (LABEL_TAC "F2"))
                             (CONJUNCTS_THEN2 (LABEL_TAC "G1") (LABEL_TAC "G2"))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `a:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    USE_THEN "F1" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `a IN (L:num#(int#int#int)#bool->bool)`))) THEN
    USE_THEN "G1" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `a IN (L:num#(int#int#int)#bool->bool)`))) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_PHASE_SM_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `m:num` THEN
  USE_THEN "F2" (X_CHOOSE_THEN `C1:real` (X_CHOOSE_TAC `b1:num`) o SPEC `m:num`) THEN
  USE_THEN "G2" (X_CHOOSE_THEN `C2:real` (X_CHOOSE_TAC `b2:num`) o SPEC `m:num`) THEN
  EXISTS_TAC `&2 pow m * abs C1 * abs C2` THEN EXISTS_TAC `b1 + b2:num` THEN
  X_GEN_TAC `a:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  USE_THEN "F1" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `a IN (L:num#(int#int#int)#bool->bool)`))) THEN
  USE_THEN "G1" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `a IN (L:num#(int#int#int)#bool->bool)`))) THEN
  MATCH_MP_TAC NS_JET_BOUND_LE THEN
  EXISTS_TAC `&2 pow m * (C1 * S(a:num#(int#int#int)#bool) pow b1) * (C2 * S a pow b2)` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `(\x. lift((f:num#(int#int#int)#bool->real^(3,2)finite_sum->real) a x *
                           (g:num#(int#int#int)#bool->real^(3,2)finite_sum->real) a x)) =
                  (\x. drop(lift(f a x)) % lift(g a x))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; LIFT_DROP; LIFT_CMUL]; ALL_TAC] THEN
    MATCH_MP_TAC NS_JET_BOUND_MUL THEN ASM_SIMP_TAC[];
    MP_TAC(SPECL [`m:num`; `S(a:num#(int#int#int)#bool):real`; `C1:real`; `C2:real`; `b1:num`; `b2:num`]
           NS_PF_PHASE_PJ_POW_ARITH) THEN ASM_SIMP_TAC[]]);;

(* Constants: label constants bounded uniformly over L.                      *)
let NS_PF_PHASE_PJ_CONST = prove
 (`!L U S (c:num#(int#int#int)#bool->real) B.
     (!a. a IN L ==> &1 <= S a /\ open(U a)) /\ (!a. a IN L ==> abs(c a) <= B)
     ==> ns_pf_phase_pj L U S (\a x. c a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_pf_phase_pj] THEN BETA_TAC THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_CONST] THEN X_GEN_TAC `m:num` THEN
  MAP_EVERY EXISTS_TAC [`abs B`; `0`] THEN
  X_GEN_TAC `a:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  REWRITE_TAC[ns_jet_bound; real_pow; REAL_MUL_RID; NS_PF_CLASSES_ITERATED_PARTIAL_CONST] THEN
  REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[NORM_0; NORM_LIFT; REAL_ABS_POS] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `B:real` THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC);;

let NS_PF_PHASE_PJ_NEG = prove
 (`!L U S f. ns_pf_phase_pj L U S f ==> ns_pf_phase_pj L U S (\a x. --(f a x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\a x. --((f:num#(int#int#int)#bool->real^(3,2)finite_sum->real) a x)) =
                (\a x. (\a x. --(&1)) a x * f a x)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_PHASE_PJ_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_PHASE_PJ_CONST THEN EXISTS_TAC `&1` THEN
  UNDISCH_TAC `ns_pf_phase_pj L U S (f:num#(int#int#int)#bool->real^(3,2)finite_sum->real)` THEN
  REWRITE_TAC[ns_pf_phase_pj] THEN SIMP_TAC[] THEN REAL_ARITH_TAC);;

let NS_PF_PHASE_PJ_SUB = prove
 (`!L U S f g. ns_pf_phase_pj L U S f /\ ns_pf_phase_pj L U S g
               ==> ns_pf_phase_pj L U S (\a x. f a x - g a x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_sub] THEN
  MP_TAC(ISPECL [`L:num#(int#int#int)#bool->bool`;
                 `U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                 `S:num#(int#int#int)#bool->real`;
                 `f:num#(int#int#int)#bool->real^(3,2)finite_sum->real`;
                 `\a x. --((g:num#(int#int#int)#bool->real^(3,2)finite_sum->real) a x)`]
         NS_PF_PHASE_PJ_ADD) THEN
  ASM_SIMP_TAC[NS_PF_PHASE_PJ_NEG]);;

(* Equal functions on the sets U a.                                          *)
let NS_PF_PHASE_PJ_EQ = prove
 (`!L U S f g. ns_pf_phase_pj L U S f /\
               (!a x. a IN L /\ x IN U a ==> f a x = g a x)
               ==> ns_pf_phase_pj L U S g`,
  REWRITE_TAC[ns_pf_phase_pj] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "F1") (LABEL_TAC "F2"))
                             (LABEL_TAC "E")) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `a:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    USE_THEN "F1" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `a IN (L:num#(int#int#int)#bool->bool)`))) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `\x. lift((f:num#(int#int#int)#bool->real^(3,2)finite_sum->real) a x)` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `m:num` THEN
  USE_THEN "F2" (X_CHOOSE_THEN `C:real` (X_CHOOSE_TAC `b:num`) o SPEC `m:num`) THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `b:num`] THEN
  X_GEN_TAC `a:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_JET_BOUND_EQ_OPEN THEN
  EXISTS_TAC `\x. lift((f:num#(int#int#int)#bool->real^(3,2)finite_sum->real) a x)` THEN
  USE_THEN "F1" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `a IN (L:num#(int#int#int)#bool->bool)`))) THEN
  ASM_SIMP_TAC[]);;

(* Composition with a real power on an interval (lo, hi), lo > 0.          *)
let NS_PF_PHASE_PJ_RPOW = prove
 (`!L U S g e lo hi.
     ns_pf_phase_pj L U S g /\ &0 < lo /\ lo < hi /\
     (!a x. a IN L /\ x IN U a ==> lo < g a x /\ g a x < hi)
     ==> ns_pf_phase_pj L U S (\a x. g a x rpow e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_phase_pj] THEN BETA_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "G1") (LABEL_TAC "G2"))
             (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "R")))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `a:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    USE_THEN "G1" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `a IN (L:num#(int#int#int)#bool->bool)`))) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_PHASE_SM_RPOW THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `lo:real` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `m:num` THEN
  MP_TAC(ISPEC `m:num` (INST_TYPE [`:(3,2)finite_sum`,`:M`] NS_JET_BOUND_COMPOSE_REAL)) THEN
  DISCH_THEN(X_CHOOSE_THEN `K0:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "COMP"))) THEN
  USE_THEN "G2" (X_CHOOSE_THEN `C1:real` (X_CHOOSE_TAC `b1:num`) o SPEC `m:num`) THEN
  ABBREV_TAC `B = sum(0..m) (\k. abs(product(1..k) (\j. e - &j + &1)) *
                                 (lo rpow (e - &k) + hi rpow (e - &k)))` THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[FINITE_NUMSEG] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN MATCH_MP_TAC RPOW_POS_LE THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `K0 * B * (&1 + abs C1) pow m` THEN EXISTS_TAC `b1 * m:num` THEN
  X_GEN_TAC `a:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  USE_THEN "G1" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
    (ASSUME `a IN (L:num#(int#int#int)#bool->bool)`))) THEN
  SUBGOAL_THEN `ns_jet_bound m ((U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) a)
                  (\x. lift((g:num#(int#int#int)#bool->real^(3,2)finite_sum->real) a x))
                  (abs C1 * (S:num#(int#int#int)#bool->real) a pow b1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_JET_BOUND_LE THEN EXISTS_TAC `C1 * (S:num#(int#int#int)#bool->real) a pow b1` THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [REAL_ARITH_TAC; MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  USE_THEN "COMP" (MP_TAC o SPECL
   [`(U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) a`; `real_interval(lo,hi)`;
    `\x. lift((g:num#(int#int#int)#bool->real^(3,2)finite_sum->real) a x)`;
    `\k x. product(1..k) (\j. e - &j + &1) * x rpow (e - &k)`;
    `abs C1 * (S:num#(int#int#int)#bool->real) a pow b1`; `B:real`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_OPEN_REAL_INTERVAL; LIFT_DROP; IN_REAL_INTERVAL] THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[];
      REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_PF_CLASSES_RPOW_SEQ THEN ASM_REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN EXPAND_TAC "B" THEN MATCH_MP_TAC NS_PF_CLASSES_SEQ_BOUND THEN
      ASM_REWRITE_TAC[IN_REAL_INTERVAL];
      REPEAT STRIP_TAC THEN UNDISCH_TAC
       `ns_jet_bound m ((U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) a)
          (\x. lift((g:num#(int#int#int)#bool->real^(3,2)finite_sum->real) a x))
          (abs C1 * (S:num#(int#int#int)#bool->real) a pow b1)` THEN
      REWRITE_TAC[ns_jet_bound] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[PRODUCT_CLAUSES_NUMSEG; ARITH_EQ; REAL_SUB_RZERO; REAL_MUL_LID; LIFT_DROP] THEN
  DISCH_TAC THEN MATCH_MP_TAC NS_JET_BOUND_LE THEN
  EXISTS_TAC `K0 * B * (&1 + abs C1 * (S:num#(int#int#int)#bool->real) a pow b1) pow m` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(&1 + abs C1 * (S:num#(int#int#int)#bool->real) a pow b1) pow m <=
                (&1 + abs C1) pow m * S a pow (b1 * m)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_POW; GSYM REAL_POW_MUL] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      REWRITE_TAC[REAL_ABS_POS] THEN MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&1 <= (S:num#(int#int#int)#bool->real) a pow b1` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[REAL_ADD_RDISTRIB; REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_ADD2 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_REFL] THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]);;

(* The chart level of a band exceeds its common level by at most 2.         *)
let NS_PF_PHASE_XN_RATIO = prove
 (`!h k. &0 <= h /\ h <= &1 /\ 4 <= k
         ==> ns_bQ (k + 2) rpow (--(&1 + h)) / ns_bS (k + 2) <=
             &16 * (ns_bQ k rpow (--(&1 + h)) / ns_bS k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[NS_PF_PHASE_BQ_RPOW; ns_bS; REAL_POW_ADD; GSYM REAL_OF_NUM_ADD] THEN
  MP_TAC(SPEC `h:real` NS_PF_PHASE_GAMMA_BOUNDS) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`&2 rpow (&1 + h)`, `ga:real`) THEN GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&4 <= &k` MP_TAC THENL [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  SPEC_TAC(`&k`, `x:real`) THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < ga pow k` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `&16 * a / b = (&16 * a) / b`] THEN
  MATCH_MP_TAC NS_PF_PHASE_DIV_LE THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ga pow 2 <= &16 /\ x pow 2 <= (x + &2) pow 2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `ga pow 2 <= &4 pow 2` MP_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ga pow k * ga pow 2) * x pow 2 = ga pow k * (ga pow 2 * x pow 2) /\
                (&16 * ga pow k) * (x + &2) pow 2 = ga pow k * (&16 * (x + &2) pow 2)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_LE_POW_2] THEN
  MP_TAC(SPEC `ga:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC);;

let NS_PF_PHASE_ILEV_DIFF = prove
 (`!h n. &0 <= h /\ h <= &1 /\ 6 <= n ==> ns_ilev h n - ns_clev h n <= 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_clev] THEN
  SUBGOAL_THEN `4 <= n - 2 /\ 4 <= n /\ n - 2 + 2 = n` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `n - 2`] NS_PF_PHASE_ILEV) THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_PHASE_ILEV) THEN
  MP_TAC(SPECL [`h:real`; `n - 2`] NS_PF_PHASE_XN_RATIO) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `i1 = ns_ilev h n` THEN ABBREV_TAC `i0 = ns_ilev h (n - 2)` THEN
  ABBREV_TAC `X1 = ns_bQ n rpow (--(&1 + h)) / ns_bS n` THEN
  ABBREV_TAC `X0 = ns_bQ (n - 2) rpow (--(&1 + h)) / ns_bS (n - 2)` THEN
  REPEAT STRIP_TAC THEN
  MP_TAC NS_PF_PHASE_TG THEN STRIP_TAC THEN
  SUBGOAL_THEN `&16 <= ns_Tg pow 2 /\ &0 < ns_Tg pow SUC i0` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `&4 pow 2 <= ns_Tg pow 2` MP_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_Tg pow i1 < ns_Tg pow (i0 + 3)` ASSUME_TAC THENL
   [SUBGOAL_THEN `ns_Tg pow (i0 + 3) = ns_Tg pow 2 * ns_Tg pow SUC i0` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_POW_ADD] THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `&16 * X0` THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&16 * ns_Tg pow SUC i0` THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `i1 < i0 + 3` MP_TAC THENL
   [REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ns_Tg pow (i0 + 3) <= ns_Tg pow i1` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ARITH_TAC]);;

(* The pulse coordinate v is locally affine on E+: all its derivatives of   *)
(* positive order are O(S).                                                  *)
let NS_PF_PHASE_VLIN_LINEAR = prove
 (`!d k. linear(\w:real^(3,2)finite_sum. lift(ns_pf_phase_cb(ns_Jpow d (sndcart w)) / k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[linear; SNDCART_ADD; SNDCART_CMUL] THEN
  REWRITE_TAC[NS_PF_PHASE_JPOW_ADD; NS_PF_PHASE_JPOW_CMUL; NS_PF_PHASE_CACB_LINEAR] THEN
  REWRITE_TAC[GSYM LIFT_ADD; GSYM LIFT_CMUL; LIFT_EQ] THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let NS_PF_PHASE_VLIN_NORM = prove
 (`!d k (w:real^(3,2)finite_sum).
     &0 < k
     ==> norm(lift(ns_pf_phase_cb(ns_Jpow d (sndcart w)) / k)) <= (&2 * &6 pow d / k) * norm w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NORM_LIFT] THEN
  ABBREV_TAC `y = ns_Jpow d (sndcart(w:real^(3,2)finite_sum))` THEN
  MP_TAC(SPECL [`d:num`; `sndcart(w:real^(3,2)finite_sum)`; `norm(sndcart(w:real^(3,2)finite_sum))`]
         NS_PF_PHASE_JPOW_BOUND) THEN
  ANTS_TAC THENL [SIMP_TAC[COMPONENT_LE_NORM; DIMINDEX_2; ARITH]; ASM_REWRITE_TAC[]] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `y:real^2` NS_PF_PHASE_CACB_BOUND) THEN STRIP_TAC THEN
  SUBGOAL_THEN `norm(sndcart(w:real^(3,2)finite_sum)) <= norm w` ASSUME_TAC THENL
   [REWRITE_TAC[NORM_SNDCART]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &6 pow d` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_DIV] THEN ASM_SIMP_TAC[REAL_ARITH `&0 < k ==> abs k = k`] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  SUBGOAL_THEN `((&2 * &6 pow d / k) * norm(w:real^(3,2)finite_sum)) * k =
                &2 * &6 pow d * norm w` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < k` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&6 pow d * norm(sndcart(w:real^(3,2)finite_sum)) <= &6 pow d * norm w` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC]);;

let NS_PF_PHASE_VC_JETS = prove
 (`!(c:ns69ctx) (g:ns69geo) lab q l.
     ns69_fixed c /\ ns_slot_system c g /\ 6 <= ns_lband lab /\
     q IN ns_Edom c g lab /\ ~(l = [])
     ==> norm(iterated_partial l (\p:real^(3,2)finite_sum. lift(ns_vcoord c g lab (sndcart p))) q)
           <= &72 * ns_Tg * ns_bS (ns_lband lab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  SUBGOAL_THEN `ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab) <= 2`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PHASE_ILEV_DIFF THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_PHASE_CBAND) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  ABBREV_TAC `d = ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)` THEN
  ABBREV_TAC `k = ns_cband (ns69_h c) (ns_lband lab)` THEN
  SUBGOAL_THEN `sndcart (q:real^(3,2)finite_sum) IN ns_orect c g (&2 * ns69g_r0 g) lab`
  ASSUME_TAC THENL
   [UNDISCH_TAC `q IN ns_Edom c g lab` THEN SIMP_TAC[ns_Edom; IN_ELIM_THM]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_PHASE_ORECT_LOCAL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `Lin = \w:real^(3,2)finite_sum. lift(ns_pf_phase_cb(ns_Jpow d (sndcart w)) / k)` THEN
  SUBGOAL_THEN `linear (Lin:real^(3,2)finite_sum->real^1) /\
                !w. norm((Lin:real^(3,2)finite_sum->real^1) w) <= (&2 * &6 pow d / k) * norm w`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Lin" THEN REWRITE_TAC[NS_PF_PHASE_VLIN_LINEAR] THEN
    GEN_TAC THEN MATCH_MP_TAC NS_PF_PHASE_VLIN_NORM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `iterated_partial l (\p:real^(3,2)finite_sum. lift(ns_vcoord c g lab (sndcart p))) q =
    iterated_partial l (\p. (Lin:real^(3,2)finite_sum->real^1) p +
                            (lift(ns_vcoord c g lab (sndcart q)) - Lin q)) q`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN
    EXISTS_TAC `ball(q:real^(3,2)finite_sum,e)` THEN
    ASM_REWRITE_TAC[OPEN_BALL; IN_BALL; DIST_REFL] THEN
    X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `sndcart(p:real^(3,2)finite_sum)`) THEN ANTS_TAC THENL
     [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `norm(p - q:real^(3,2)finite_sum)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[GSYM SNDCART_SUB; NORM_SNDCART];
        ONCE_REWRITE_TAC[NORM_SUB] THEN ASM_REWRITE_TAC[GSYM dist]];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    EXPAND_TAC "Lin" THEN REWRITE_TAC[] THEN
    REWRITE_TAC[VECTOR_ARITH `(a:real^2) - b = a + --(&1) % b`; NS_PF_PHASE_JPOW_ADD;
                NS_PF_PHASE_JPOW_CMUL; NS_PF_PHASE_CACB_LINEAR] THEN
    REWRITE_TAC[GSYM LIFT_ADD; GSYM LIFT_SUB; LIFT_EQ] THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 * &6 pow d / k` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_AFFINE_JETS THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&6 pow d <= &36` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&6 pow 2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC NS_PF_PHASE_TG THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_bS (ns_lband lab)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LT THEN
    REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `inv k <= ns_Tg * ns_bS (ns_lband lab)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_IMP_LE THEN
    SUBGOAL_THEN `ns_Tg * ns_bS (ns_lband lab) = inv(inv(ns_Tg * ns_bS (ns_lband lab)))`
    SUBST1_TAC THENL [REWRITE_TAC[REAL_INV_INV]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_INV2 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_INV THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 * &6 pow d / k = (&2 * &6 pow d) * inv k` SUBST1_TAC THENL
   [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[]]);;

(* The range of v on E+: |v| < 3 r0 / c_i.                                  *)
let NS_PF_PHASE_VC_RANGE = prove
 (`!(c:ns69ctx) (g:ns69geo) lab H.
     ns_slot_system c g /\ &0 < ns_cband (ns69_h c) (ns_lband lab) /\
     H IN ns_orect c g (&2 * ns69g_r0 g) lab
     ==> abs(ns_vcoord c g lab H) <= &3 * ns69g_r0 g / ns_cband (ns69_h c) (ns_lband lab)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_orect; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `xi:real` (X_CHOOSE_THEN `et:real`
    (X_CHOOSE_THEN `k:real^2` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `H:real^2`;
                `xi:real`; `et:real`; `k:real^2`] NS_PF_PHASE_RPAIR_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[ns_vcoord] THEN
  REWRITE_TAC[REAL_ABS_DIV] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
  REWRITE_TAC[REAL_ARITH `&3 * r / c = (&3 * r) / c`] THEN
  ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN ASM_REAL_ARITH_TAC);;

(* The pulse coordinate as a polynomially bounded family (b = 1).           *)
let NS_PF_PHASE_PJ_V = prove
 (`!(c:ns69ctx) (g:ns69geo) L U.
     ns69_fixed c /\ ns_slot_system c g /\
     (!a. a IN L ==> 6 <= ns_lband a /\ open(U a) /\ U a SUBSET ns_Edom c g a)
     ==> ns_pf_phase_pj L U (\a. ns_bS (ns_lband a)) (\a q. ns_vcoord c g a (sndcart q))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "LU"))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  MP_TAC NS_PF_PHASE_TG THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!a. a IN L
        ==> &1 <= ns_bS (ns_lband a) /\ &0 < ns_cband (ns69_h c) (ns_lband a) /\
            inv(ns_cband (ns69_h c) (ns_lband a)) <= ns_Tg * ns_bS (ns_lband a)`
  (LABEL_TAC "CB") THENL
   [X_GEN_TAC `a:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `6 <= ns_lband a` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`ns69_h c`; `ns_lband a`] NS_PF_PHASE_CBAND) THEN
    ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN ASM_ARITH_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN `&0 < ns_bS (ns_lband a)` ASSUME_TAC THENL
     [REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LT THEN
      REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LE_1 THEN
      REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_IMP_LE THEN
    SUBGOAL_THEN `ns_Tg * ns_bS (ns_lband a) = inv(inv(ns_Tg * ns_bS (ns_lband a)))`
    SUBST1_TAC THENL [REWRITE_TAC[REAL_INV_INV]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_INV2 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_INV THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_pf_phase_pj] THEN CONJ_TAC THENL
   [X_GEN_TAC `a:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    USE_THEN "LU" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `a IN (L:num#(int#int#int)#bool->bool)`))) THEN
    USE_THEN "CB" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `a IN (L:num#(int#int#int)#bool->bool)`))) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) a}` THEN
    ASM_SIMP_TAC[NS_PF_PHASE_VCOORD_SMOOTH] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `ns_Edom c g a` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; ns_Edom; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `m:num` THEN
  MAP_EVERY EXISTS_TAC [`&3 * ns69g_r0 g * ns_Tg + &72 * ns_Tg`; `1`] THEN
  X_GEN_TAC `a:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  USE_THEN "LU" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
    (ASSUME `a IN (L:num#(int#int#int)#bool->bool)`))) THEN
  USE_THEN "CB" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
    (ASSUME `a IN (L:num#(int#int#int)#bool->bool)`))) THEN
  REWRITE_TAC[ns_jet_bound; REAL_POW_1; REAL_ADD_RDISTRIB] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `q:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `q IN ns_Edom c g a` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (&3 * ns69g_r0 g * ns_Tg) * ns_bS (ns_lband a) /\
                &0 <= (&72 * ns_Tg) * ns_bS (ns_lband a)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `l:num list = []` THENL
   [ASM_REWRITE_TAC[iterated_partial; NORM_LIFT] THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `a:num#(int#int#int)#bool`;
                  `sndcart(q:real^(3,2)finite_sum)`] NS_PF_PHASE_VC_RANGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `q IN ns_Edom c g a` THEN
      SIMP_TAC[ns_Edom; IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `&3 * ns69g_r0 g / ns_cband (ns69_h c) (ns_lband a) <=
                  (&3 * ns69g_r0 g * ns_Tg) * ns_bS (ns_lband a)` MP_TAC THENL
     [REWRITE_TAC[real_div; GSYM REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `a:num#(int#int#int)#bool`;
                `q:real^(3,2)finite_sum`; `l:num list`] NS_PF_PHASE_VC_JETS) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= w /\ y = z ==> x <= y ==> x <= w + z`) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* Pullbacks along fstcart of real functions with jets bounded uniformly in *)
(* the band on an open set W of chart points (b = 0).                       *)
let NS_PF_PHASE_PJ_FST = prove
 (`!L U (Fn:num->real^3->real) W.
     open W /\
     (!a. a IN L ==> &1 <= ns_bS (ns_lband a) /\ open(U a) /\ (!q. q IN U a ==> fstcart q IN W)) /\
     (!n. smooth_map_on W (\x. lift(Fn n x))) /\
     (!m. ?A. !n. ns_jet_bound m W (\x. lift(Fn n x)) A)
     ==> ns_pf_phase_pj L U (\a. ns_bS (ns_lband a)) (\a q. Fn (ns_lband a) (fstcart q))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "LU")
             (CONJUNCTS_THEN2 (LABEL_TAC "SM") (LABEL_TAC "J")))) THEN
  SUBGOAL_THEN `!a n. a IN L
                  ==> smooth_map_on ((U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) a)
                        (\q. lift((Fn:num->real^3->real) n (fstcart q)))`
  (LABEL_TAC "S5") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "LU" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `a IN (L:num#(int#int#int)#bool->bool)`))) THEN
    SUBGOAL_THEN `(\q. lift((Fn:num->real^3->real) n (fstcart q))) =
                  (\x. lift(Fn n x)) o (fstcart:real^(3,2)finite_sum->real^3)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `W:real^3->bool` THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE] THEN
    MATCH_MP_TAC NS_PF_PHASE_SMOOTH_LINEAR THEN ASM_REWRITE_TAC[LINEAR_FSTCART];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pf_phase_pj] THEN CONJ_TAC THENL
   [X_GEN_TAC `a:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    USE_THEN "LU" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `a IN (L:num#(int#int#int)#bool->bool)`))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `m:num` THEN
  USE_THEN "J" (X_CHOOSE_TAC `A:real` o SPEC `m:num`) THEN
  MP_TAC(SPEC `m:num` (INST_TYPE [`:(3,2)finite_sum`,`:M`; `:3`,`:K`; `:1`,`:N`]
         NS_PF_PHASE_JET_COMPOSE)) THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "COMP"))) THEN
  MAP_EVERY EXISTS_TAC [`C0 * abs A * (&1 + &1) pow m`; `0`] THEN
  X_GEN_TAC `a:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  USE_THEN "LU" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
    (ASSUME `a IN (L:num#(int#int#int)#bool->bool)`))) THEN
  REWRITE_TAC[real_pow; REAL_MUL_RID] THEN
  SUBGOAL_THEN `(\q. lift((Fn:num->real^3->real) (ns_lband a) (fstcart q))) =
                (\x. lift(Fn (ns_lband a) x)) o (fstcart:real^(3,2)finite_sum->real^3)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  USE_THEN "COMP" MATCH_MP_TAC THEN EXISTS_TAC `W:real^3->bool` THEN
  ASM_REWRITE_TAC[REAL_ABS_POS; REAL_POS] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_PHASE_SMOOTH_LINEAR THEN ASM_REWRITE_TAC[LINEAR_FSTCART];
    REPEAT STRIP_TAC THEN
    UNDISCH_TAC `!n. ns_jet_bound m W (\x. lift((Fn:num->real^3->real) n x)) A` THEN
    DISCH_THEN(MP_TAC o SPEC `ns_lband a`) THEN REWRITE_TAC[ns_jet_bound] THEN
    DISCH_THEN(MP_TAC o SPECL [`l:num list`; `fstcart(x:real^(3,2)finite_sum)`]) THEN
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_SB_LINEAR_JETS THEN
    ASM_REWRITE_TAC[LINEAR_FSTCART; REAL_POS; REAL_MUL_LID; NORM_FSTCART]]);;

(* Smoothness and jets of F_n, G_n and of their slow partials on the region  *)
(* W, uniformly in ALL bands (from NS_PF_SB_FG_ALL_JETS of                   *)
(* ns_pf_sb_basejets.ml).                                                    *)
let NS_PF_PHASE_W_FG = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> (!n. smooth_map_on (ns_pf_phase_W c) (\x. lift(ns_bF c n x)) /\
              smooth_map_on (ns_pf_phase_W c) (\x. lift(ns_bG c n x)) /\
              (!i. smooth_map_on (ns_pf_phase_W c) (\x. lift(ns_d1 i (ns_bF c n) x))) /\
              (!i. smooth_map_on (ns_pf_phase_W c) (\x. lift(ns_d1 i (ns_bG c n) x)))) /\
         (!m. ?A. !n. ns_jet_bound m (ns_pf_phase_W c) (\x. lift(ns_bF c n x)) A /\
                      ns_jet_bound m (ns_pf_phase_W c) (\x. lift(ns_bG c n x)) A /\
                      (!i. 1 <= i /\ i <= 3
                           ==> ns_jet_bound m (ns_pf_phase_W c) (\x. lift(ns_d1 i (ns_bF c n) x)) A /\
                               ns_jet_bound m (ns_pf_phase_W c) (\x. lift(ns_d1 i (ns_bG c n) x)) A))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_W_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  SUBGOAL_THEN `!n i. (\x. lift(ns_d1 i (ns_bF c n) x)) = partial_derivative i (lift o ns_bF c n) /\
                      (\x. lift(ns_d1 i (ns_bG c n) x)) = partial_derivative i (lift o ns_bG c n) /\
                      (\x. lift(ns_bF c n x)) = lift o ns_bF c n /\
                      (\x. lift(ns_bG c n x)) = lift o ns_bG c n`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_d1; LIFT_DROP; o_THM; ETA_AX]; ALL_TAC] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]; ALL_TAC] THEN
  X_GEN_TAC `m:num` THEN
  MP_TAC(SPECL [`c:ns69ctx`; `sqrt(ns69_Xa c) / &2`; `&2 * sqrt(ns69_Xb c) + &1`; `&3`; `&3`;
                `&1 / &128`; `&64`; `SUC m`] NS_PF_SB_FG_ALL_JETS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < sqrt(ns69_Xa c) /\ sqrt(ns69_Xa c) <= sqrt(ns69_Xb c)` MP_TAC THENL
     [CONJ_TAC THENL [MATCH_MP_TAC SQRT_POS_LT; MATCH_MP_TAC SQRT_MONO_LE] THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM ns_pf_phase_W] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `A:real` THEN STRIP_TAC THEN
  X_GEN_TAC `n:num` THEN FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPEC `n:num`) THEN
  ASM_SIMP_TAC[NS_JET_BOUND_SUC_IMP] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NS_JET_BOUND_SUC; DIMINDEX_3]) THEN ASM_SIMP_TAC[]);;

(* The radial coordinate on W: smooth with bounded jets.                     *)
let NS_PF_PHASE_W_COORD1 = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> smooth_map_on (ns_pf_phase_W c) (\x:real^3. lift(x$1)) /\
         (!m. ?A. ns_jet_bound m (ns_pf_phase_W c) (\x:real^3. lift(x$1)) A)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_W_BASICS) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_PHASE_SMOOTH_LINEAR THEN ASM_REWRITE_TAC[LINEAR_LIFT_COMPONENT];
    ALL_TAC] THEN
  GEN_TAC THEN EXISTS_TAC `&2 * sqrt(ns69_Xb c) + &2` THEN
  REWRITE_TAC[ns_jet_bound] THEN MAP_EVERY X_GEN_TAC [`l:num list`; `x:real^3`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= sqrt(ns69_Xa c) /\ &0 <= sqrt(ns69_Xb c)` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
    CONJ_TAC THEN MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `l:num list = []` THENL
   [ASM_REWRITE_TAC[iterated_partial; NORM_LIFT] THEN
    UNDISCH_TAC `x IN ns_pf_phase_W c` THEN REWRITE_TAC[ns_pf_phase_W; NS_PF_PHASE_WREG] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_LINEAR_JETS THEN
    ASM_REWRITE_TAC[LINEAR_LIFT_COMPONENT; REAL_POS; REAL_MUL_LID] THEN
    GEN_TAC THEN BETA_TAC THEN REWRITE_TAC[NORM_LIFT; COMPONENT_LE_NORM];
    ASM_REAL_ARITH_TAC]);;

(* The building blocks of Lemma 7.1 as polynomially bounded label families. *)
let NS_PF_PHASE_PJ_ATOMS = prove
 (`!(c:ns69ctx) (g:ns69geo) L U.
     ns69_fixed c /\ ns_slot_system c g /\
     (!a. a IN L ==> 6 <= ns_lband a /\ open(U a) /\ U a SUBSET ns_Edom c g a /\
                     (!q. q IN U a ==> fstcart q IN ns_pf_phase_W c))
     ==> ns_pf_phase_pj L U (\a. ns_bS (ns_lband a)) (\a q. ns_vcoord c g a (sndcart q)) /\
         ns_pf_phase_pj L U (\a. ns_bS (ns_lband a)) (\a q. (fstcart q)$1) /\
         ns_pf_phase_pj L U (\a. ns_bS (ns_lband a)) (\a q. ns_bF c (ns_lband a) (fstcart q)) /\
         ns_pf_phase_pj L U (\a. ns_bS (ns_lband a)) (\a q. ns_bG c (ns_lband a) (fstcart q)) /\
         (!i. 1 <= i /\ i <= 3
              ==> ns_pf_phase_pj L U (\a. ns_bS (ns_lband a))
                    (\a q. ns_d1 i (ns_bF c (ns_lband a)) (fstcart q)) /\
                  ns_pf_phase_pj L U (\a. ns_bS (ns_lband a))
                    (\a q. ns_d1 i (ns_bG c (ns_lband a)) (fstcart q)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "LU"))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_W_BASICS) THEN
  FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP NS_PF_PHASE_W_FG th)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "FGS") (LABEL_TAC "FGJ")) THEN
  FIRST_ASSUM(fun th -> MP_TAC(MATCH_MP NS_PF_PHASE_W_COORD1 th)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "X1S") (LABEL_TAC "X1J")) THEN
  SUBGOAL_THEN `!a. a IN L ==> &1 <= ns_bS (ns_lband a)` (LABEL_TAC "S1") THENL
   [X_GEN_TAC `a:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `6 <= ns_lband a` MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_TAC THEN REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LE_1 THEN
    REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!Fn:num->real^3->real.
      (!n. smooth_map_on (ns_pf_phase_W c) (\x. lift(Fn n x))) /\
      (!m. ?A. !n. ns_jet_bound m (ns_pf_phase_W c) (\x. lift(Fn n x)) A)
      ==> ns_pf_phase_pj L U (\a. ns_bS (ns_lband a)) (\a q. Fn (ns_lband a) (fstcart q))`
  (LABEL_TAC "PB") THENL
   [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_PF_PHASE_PJ_FST THEN
    EXISTS_TAC `ns_pf_phase_W c` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `a:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    USE_THEN "LU" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `a IN (L:num#(int#int#int)#bool->bool)`))) THEN
    USE_THEN "S1" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `a IN (L:num#(int#int#int)#bool->bool)`))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_PHASE_PJ_V THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `a:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    USE_THEN "LU" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `a IN (L:num#(int#int#int)#bool->bool)`))) THEN
    ASM_REWRITE_TAC[];
    USE_THEN "PB" (fun th -> MATCH_MP_TAC(BETA_RULE(SPEC `\n:num x:real^3. x$1` th))) THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `m:num` THEN USE_THEN "X1J" (X_CHOOSE_TAC `A:real` o SPEC `m:num`) THEN
    EXISTS_TAC `A:real` THEN ASM_REWRITE_TAC[];
    USE_THEN "PB" (fun th -> MATCH_MP_TAC(BETA_RULE(SPEC `ns_bF c` th))) THEN
    CONJ_TAC THENL [USE_THEN "FGS" (fun th -> SIMP_TAC[th]); ALL_TAC] THEN
    X_GEN_TAC `m:num` THEN USE_THEN "FGJ" (X_CHOOSE_TAC `A:real` o SPEC `m:num`) THEN
    EXISTS_TAC `A:real` THEN ASM_SIMP_TAC[];
    USE_THEN "PB" (fun th -> MATCH_MP_TAC(BETA_RULE(SPEC `ns_bG c` th))) THEN
    CONJ_TAC THENL [USE_THEN "FGS" (fun th -> SIMP_TAC[th]); ALL_TAC] THEN
    X_GEN_TAC `m:num` THEN USE_THEN "FGJ" (X_CHOOSE_TAC `A:real` o SPEC `m:num`) THEN
    EXISTS_TAC `A:real` THEN ASM_SIMP_TAC[];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN CONJ_TAC THENL
     [USE_THEN "PB" (fun th -> MATCH_MP_TAC(BETA_RULE
        (SPEC `\n:num x:real^3. ns_d1 i (ns_bF c n) x` th)));
      USE_THEN "PB" (fun th -> MATCH_MP_TAC(BETA_RULE
        (SPEC `\n:num x:real^3. ns_d1 i (ns_bG c n) x` th)))] THEN
    (CONJ_TAC THENL [USE_THEN "FGS" (fun th -> SIMP_TAC[th]); ALL_TAC] THEN
     X_GEN_TAC `m:num` THEN USE_THEN "FGJ" (X_CHOOSE_TAC `A:real` o SPEC `m:num`) THEN
     EXISTS_TAC `A:real` THEN ASM_SIMP_TAC[])]);;

(* ------------------------------------------------------------------------- *)
(* The label family of the jet estimates: the labels of g with their         *)
(* constants bounded, and the open sets U5 (E+, chart points in W, tau and   *)
(* |n|^2 in (d, R)) on which the frame quantities are smooth.                *)
(* ------------------------------------------------------------------------- *)

let ns_pf_phase_fam = new_definition
 `ns_pf_phase_fam (c:ns69ctx) (g:ns69geo) us d R Cc <=>
    ns69_fixed c /\ ns_slot_system c g /\ &0 < us /\ &0 < d /\ d < R /\
    (!a. a IN ns_labels c g
         ==> 6 <= ns_lband a /\
             abs(ns_lp c g us a) <= Cc /\ abs(ns_lpz c g us a) <= Cc /\
             abs(ns_lx0 c g us a) <= Cc /\ abs(ns_lBs c g us a) <= Cc /\
             abs(ns_lc0 c g a) <= Cc /\ abs(ns_llam0 c g a) <= Cc /\
             ~(ns_lBs c g us a * ns_lc0 c g a = &0) /\
             abs(inv(ns_lBs c g us a * ns_lc0 c g a)) <= Cc)`;;

let ns_pf_phase_U5 = new_definition
 `ns_pf_phase_U5 (c:ns69ctx) (g:ns69geo) us d R lab =
    {q:real^(3,2)finite_sum | q IN ns_Edom c g lab /\ fstcart q IN ns_pf_phase_W c /\
                              d < ns_pf_phase_tau(ns_lnorm c g us lab q) /\
                              ns_lnorm c g us lab q dot ns_lnorm c g us lab q < R}`;;

let NS_PF_PHASE_TAU_LE_DOT = prove
 (`!n:real^3. ns_pf_phase_tau n <= n dot n`,
  GEN_TAC THEN REWRITE_TAC[ns_pf_phase_tau; DOT_3] THEN
  MP_TAC(SPEC `(n:real^3)$1` REAL_LE_SQUARE) THEN REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC);;

let NS_PF_PHASE_U5_BASICS = prove
 (`!(c:ns69ctx) (g:ns69geo) us d R lab.
     ns69_fixed c /\ ns_slot_system c g
     ==> open(ns_pf_phase_U5 c g us d R lab) /\
         ns_pf_phase_U5 c g us d R lab SUBSET ns_Edom c g lab /\
         (!q. q IN ns_pf_phase_U5 c g us d R lab
              ==> fstcart q IN ns_pf_phase_W c /\
                  d < ns_pf_phase_tau(ns_lnorm c g us lab q) /\
                  ns_pf_phase_tau(ns_lnorm c g us lab q) < R /\
                  d < ns_lnorm c g us lab q dot ns_lnorm c g us lab q /\
                  ns_lnorm c g us lab q dot ns_lnorm c g us lab q < R)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[ns_pf_phase_U5; SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
    REWRITE_TAC[ns_pf_phase_U5; IN_ELIM_THM] THEN GEN_TAC THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `ns_lnorm c g us lab q` NS_PF_PHASE_TAU_LE_DOT) THEN ASM_REAL_ARITH_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_W_BASICS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`]
         NS_PF_PHASE_LNORM_SMOOTH) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_Edom c g lab)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_PHASE_EDOM_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_Edom c g lab) (\q. lift(ns_lnorm c g us lab q$1)) /\
                smooth_map_on (ns_Edom c g lab) (\q. lift(ns_lnorm c g us lab q$2)) /\
                smooth_map_on (ns_Edom c g lab) (\q. lift(ns_lnorm c g us lab q$3))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN ASM_SIMP_TAC[ARITH]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_pf_phase_U5 c g us d R lab =
    {q | q IN ns_Edom c g lab /\
         (\q. pastecart (fstcart q)
                (pastecart (lift(ns_pf_phase_tau(ns_lnorm c g us lab q)))
                           (lift(ns_lnorm c g us lab q dot ns_lnorm c g us lab q)))) q IN
         (ns_pf_phase_W c PCROSS ({y:real^1 | y$1 > d} PCROSS {y:real^1 | y$1 < R}))}`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_pf_phase_U5; EXTENSION; IN_ELIM_THM; PASTECART_IN_PCROSS] THEN
    REWRITE_TAC[GSYM drop; LIFT_DROP; real_gt];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ALL_TAC;
    REPEAT(MATCH_MP_TAC OPEN_PCROSS THEN CONJ_TAC) THEN
    ASM_REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT]] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
  REPEAT(MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC) THENL
   [MATCH_MP_TAC NS_PF_PHASE_SMOOTH_LINEAR THEN ASM_REWRITE_TAC[LINEAR_FSTCART];
    REWRITE_TAC[ns_pf_phase_tau];
    REWRITE_TAC[DOT_3]] THEN
  NS_PF_PHASE_SMOOTH_ASM_TAC);;

print_string "NS_PF_PHASE_F20_LOADED\n";;

(* ========================================================================= *)
(* Fragment f21: the jet families of the frame quantities.  Global           *)
(* constants and powers in the pj class, the recursive tactic                *)
(* NS_PF_PHASE_PJ_TAC, the families ns_pf_phase_pjf on U5; the atoms         *)
(* (label constants, v, x1, F, G and their slow partials), pointwise facts  *)
(* on U5, and the derived families: 1/x1, the components of n and n', tau,  *)
(* |n|^2 and their inverses, the slope, sqrt(1 + s^2) and its inverse, mu,  *)
(* 1/mu and mu1.                                                             *)
(* ========================================================================= *)

(* More closure: global constants, powers; the family form.                *)
let NS_PF_PHASE_PJ_CONST1 = prove
 (`!L U S f (k:real). ns_pf_phase_pj L U S f ==> ns_pf_phase_pj L U S (\a x. k)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`L:num#(int#int#int)#bool->bool`;
                 `U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                 `S:num#(int#int#int)#bool->real`; `\a:num#(int#int#int)#bool. (k:real)`;
                 `abs k`] NS_PF_PHASE_PJ_CONST) THEN
  REWRITE_TAC[REAL_LE_REFL] THEN DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `ns_pf_phase_pj L U S (f:num#(int#int#int)#bool->real^(3,2)finite_sum->real)` THEN
  REWRITE_TAC[ns_pf_phase_pj] THEN SIMP_TAC[]);;

let NS_PF_PHASE_PJ_POW = prove
 (`!L U S f n. ns_pf_phase_pj L U S f ==> ns_pf_phase_pj L U S (\a x. f a x pow n)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN DISCH_TAC THENL
   [REWRITE_TAC[real_pow] THEN MATCH_MP_TAC NS_PF_PHASE_PJ_CONST1 THEN
    EXISTS_TAC `f:num#(int#int#int)#bool->real^(3,2)finite_sum->real` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[real_pow] THEN
    MP_TAC(ISPECL [`L:num#(int#int#int)#bool->bool`;
                   `U:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                   `S:num#(int#int#int)#bool->real`;
                   `f:num#(int#int#int)#bool->real^(3,2)finite_sum->real`;
                   `\a x. (f:num#(int#int#int)#bool->real^(3,2)finite_sum->real) a x pow n`]
           NS_PF_PHASE_PJ_MUL) THEN
    ASM_SIMP_TAC[]]);;

(* The jet families on U5 for the labels of g.                              *)
let ns_pf_phase_pjf = new_definition
 `ns_pf_phase_pjf (c:ns69ctx) (g:ns69geo) us d R f <=>
    ns_pf_phase_pj (ns_labels c g) (ns_pf_phase_U5 c g us d R) (\a. ns_bS (ns_lband a)) f`;;

(* A recursive tactic for pj goals built from + - * neg pow and atoms.       *)
let NS_PF_PHASE_PJ_TAC ths =
  let base = FIRST (map MATCH_ACCEPT_TAC ths) in
  let rec tac g =
    (base ORELSE
     (MATCH_MP_TAC NS_PF_PHASE_PJ_ADD THEN CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_PHASE_PJ_SUB THEN CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_PHASE_PJ_MUL THEN CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_PHASE_PJ_NEG THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_PHASE_PJ_POW THEN tac)) g in
  tac;;

(* The atoms of the label family: constants and base fields.                 *)
let NS_PF_PHASE_PJF_ATOMS = prove
 (`!(c:ns69ctx) (g:ns69geo) us d R Cc.
     ns_pf_phase_fam c g us d R Cc
     ==> (!k. ns_pf_phase_pjf c g us d R (\a q. k)) /\
         ns_pf_phase_pjf c g us d R (\a q. ns_lp c g us a) /\
         ns_pf_phase_pjf c g us d R (\a q. ns_lpz c g us a) /\
         ns_pf_phase_pjf c g us d R (\a q. ns_lx0 c g us a) /\
         ns_pf_phase_pjf c g us d R (\a q. ns_lBs c g us a) /\
         ns_pf_phase_pjf c g us d R (\a q. ns_lc0 c g a) /\
         ns_pf_phase_pjf c g us d R (\a q. ns_llam0 c g a) /\
         ns_pf_phase_pjf c g us d R (\a q. inv(ns_lBs c g us a * ns_lc0 c g a)) /\
         ns_pf_phase_pjf c g us d R (\a q. ns_beps (ns69_h c) (ns_lband a)) /\
         ns_pf_phase_pjf c g us d R (\a q. ns_lsign a) /\
         ns_pf_phase_pjf c g us d R (\a q. inv(ns_Ls c g a)) /\
         ns_pf_phase_pjf c g us d R (\a q. ns_vcoord c g a (sndcart q)) /\
         ns_pf_phase_pjf c g us d R (\a q. (fstcart q)$1) /\
         ns_pf_phase_pjf c g us d R (\a q. ns_bF c (ns_lband a) (fstcart q)) /\
         ns_pf_phase_pjf c g us d R (\a q. ns_bG c (ns_lband a) (fstcart q)) /\
         (!i. 1 <= i /\ i <= 3
              ==> ns_pf_phase_pjf c g us d R (\a q. ns_d1 i (ns_bF c (ns_lband a)) (fstcart q)) /\
                  ns_pf_phase_pjf c g us d R (\a q. ns_d1 i (ns_bG c (ns_lband a)) (fstcart q)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_phase_fam; ns_pf_phase_pjf] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "LAB")))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!a. a IN ns_labels c g
        ==> 6 <= ns_lband a /\ &1 <= ns_bS (ns_lband a) /\
            open(ns_pf_phase_U5 c g us d R a) /\ ns_pf_phase_U5 c g us d R a SUBSET ns_Edom c g a /\
            (!q. q IN ns_pf_phase_U5 c g us d R a ==> fstcart q IN ns_pf_phase_W c) /\
            abs(inv(ns_Ls c g a)) <= inv(&2 * ns69g_r0 g)`
  (LABEL_TAC "UA") THENL
   [X_GEN_TAC `a:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    USE_THEN "LAB" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `a IN ns_labels c (g:ns69geo)`))) THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `d:real`; `R:real`;
                  `a:num#(int#int#int)#bool`] NS_PF_PHASE_U5_BASICS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `&1 <= ns_bS (ns_lband a)` ASSUME_TAC THENL
     [REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LE_1 THEN
      REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `a:num#(int#int#int)#bool`] NS_PF_PHASE_LS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
                    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_ARITH_TAC]; STRIP_TAC] THEN
    SUBGOAL_THEN `&2 * ns69g_r0 g <= ns_Ls c g a` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 * ns69g_r0 g * ns_bS (ns_lband a)` THEN
      ASM_REWRITE_TAC[] THEN GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < ns_Ls c g a` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ABS_INV; REAL_ARITH `&0 < x ==> abs x = x`] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `ns_labels c g`; `ns_pf_phase_U5 c g us d R`]
         NS_PF_PHASE_PJ_ATOMS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `a:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    USE_THEN "UA" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `a IN ns_labels c (g:ns69geo)`))) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!a. a IN ns_labels c g
                    ==> &1 <= ns_bS (ns_lband a) /\ open(ns_pf_phase_U5 c g us d R a)`
  ASSUME_TAC THENL
   [X_GEN_TAC `a:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    USE_THEN "UA" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `a IN ns_labels c (g:ns69geo)`))) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_PHASE_PJ_CONST1 THEN
    EXISTS_TAC `\a:num#(int#int#int)#bool q:real^(3,2)finite_sum. (fstcart q)$1` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_PHASE_PJ_CONST THEN EXISTS_TAC `Cc:real` THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_PHASE_PJ_CONST THEN EXISTS_TAC `Cc:real` THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_PHASE_PJ_CONST THEN EXISTS_TAC `Cc:real` THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_PHASE_PJ_CONST THEN EXISTS_TAC `Cc:real` THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_PHASE_PJ_CONST THEN EXISTS_TAC `Cc:real` THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_PHASE_PJ_CONST THEN EXISTS_TAC `Cc:real` THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_PHASE_PJ_CONST THEN EXISTS_TAC `Cc:real` THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_PHASE_PJ_CONST THEN EXISTS_TAC `&1` THEN ASM_SIMP_TAC[] THEN
    X_GEN_TAC `a:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`ns69_h c`; `ns_lband a`] NS_PF_PHASE_BEPS) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC NS_PF_PHASE_PJ_CONST THEN EXISTS_TAC `&1` THEN
    ASM_SIMP_TAC[NS_PF_PHASE_LSIGN; REAL_LE_REFL];
    MATCH_MP_TAC NS_PF_PHASE_PJ_CONST THEN EXISTS_TAC `inv(&2 * ns69g_r0 g)` THEN
    ASM_SIMP_TAC[]]);;

(* Pointwise facts on U5.                                                     *)
let NS_PF_PHASE_U5_POINT = prove
 (`!(c:ns69ctx) (g:ns69geo) us d R Cc a q.
     ns_pf_phase_fam c g us d R Cc /\ a IN ns_labels c g /\ q IN ns_pf_phase_U5 c g us d R a
     ==> sqrt(ns69_Xa c) / &2 < (fstcart q)$1 /\ (fstcart q)$1 < &2 * sqrt(ns69_Xb c) + &1 /\
         d < ns_pf_phase_tau(ns_lnorm c g us a q) /\ ns_pf_phase_tau(ns_lnorm c g us a q) < R /\
         d < ns_lnorm c g us a q dot ns_lnorm c g us a q /\
         ns_lnorm c g us a q dot ns_lnorm c g us a q < R /\
         &1 / &2 < &1 + ns_lslope c g us a (ns_vcoord c g a (sndcart q)) pow 2 /\
         &1 + ns_lslope c g us a (ns_vcoord c g a (sndcart q)) pow 2 < &2 + &4 * us pow 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_phase_fam] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "LAB")))))) STRIP_ASSUME_TAC) THEN
  USE_THEN "LAB" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
    (ASSUME `a IN ns_labels c (g:ns69geo)`))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `d:real`; `R:real`;
                `a:num#(int#int#int)#bool`] NS_PF_PHASE_U5_BASICS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `q:real^(3,2)finite_sum`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `sqrt(ns69_Xa c) / &2 < (fstcart (q:real^(3,2)finite_sum))$1 /\
                (fstcart q)$1 < &2 * sqrt(ns69_Xb c) + &1`
  (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `fstcart (q:real^(3,2)finite_sum) IN ns_pf_phase_W c` THEN
    REWRITE_TAC[ns_pf_phase_W; NS_PF_PHASE_WREG] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `q IN ns_Edom c g a` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband a`] NS_PF_PHASE_CBAND) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `a:num#(int#int#int)#bool`;
                `sndcart(q:real^(3,2)finite_sum)`] NS_PF_PHASE_VC_RANGE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `q IN ns_Edom c g a` THEN SIMP_TAC[ns_Edom; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC `v = ns_vcoord c g a (sndcart(q:real^(3,2)finite_sum))` THEN
  ABBREV_TAC `cb = ns_cband (ns69_h c) (ns_lband a)` THEN DISCH_TAC THEN
  SUBGOAL_THEN `abs(v / ns_Ls c g a) <= &3 / &2` ASSUME_TAC THENL
   [REWRITE_TAC[ns_Ls] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < &2 * ns69g_r0 g / cb` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`; REAL_LE_LDIV_EQ] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&3 * ns69g_r0 g / cb` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_lslope c g us a v) <= &2 * us` ASSUME_TAC THENL
   [REWRITE_TAC[ns_lslope; REAL_ABS_MUL; NS_PF_PHASE_LSIGN; REAL_MUL_LID] THEN
    SUBGOAL_THEN `us * v / ns_Ls c g a = us * (v / ns_Ls c g a)` SUBST1_TAC THENL
     [REWRITE_TAC[real_div; REAL_MUL_ASSOC]; ALL_TAC] THEN
    SUBGOAL_THEN `abs(us * (v / ns_Ls c g a)) <= us * (&3 / &2)` MP_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL] THEN ASM_SIMP_TAC[REAL_ARITH `&0 < u ==> abs u = u`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_lslope c g us a v pow 2 <= (&2 * us) pow 2` MP_TAC THENL
   [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `ns_lslope c g us a v` REAL_LE_POW_2) THEN
  REWRITE_TAC[REAL_POW_MUL] THEN CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN
  REAL_ARITH_TAC);;

let NS_PF_PHASE_PJ_ASM_TAC = W(fun (asl,w) -> NS_PF_PHASE_PJ_TAC (map snd asl));;

(* The atoms, unpacked into the assumptions in pj form.                       *)
let NS_PF_PHASE_PJF_ATOMS_TAC =
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_PHASE_PJF_ATOMS) THEN
  REWRITE_TAC[ns_pf_phase_pjf] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let ii = last ths in
    let ex = [MP (SPEC `1` ii) (ARITH_RULE `1 <= 1 /\ 1 <= 3`);
              MP (SPEC `2` ii) (ARITH_RULE `1 <= 2 /\ 2 <= 3`)] in
    MAP_EVERY STRIP_ASSUME_TAC (butlast ths @ ex));;

(* x1^(-1), the components of n and n', and |n|^2, tau.                      *)
let NS_PF_PHASE_PJF_N = prove
 (`!(c:ns69ctx) (g:ns69geo) us d R Cc.
     ns_pf_phase_fam c g us d R Cc
     ==> ns_pf_phase_pjf c g us d R (\a q. inv((fstcart q)$1)) /\
         (!k. 1 <= k /\ k <= 3
              ==> ns_pf_phase_pjf c g us d R (\a q. ns_lnorm c g us a q$k) /\
                  ns_pf_phase_pjf c g us d R (\a q. ns_lnormd c g us a q$k)) /\
         ns_pf_phase_pjf c g us d R (\a q. ns_pf_phase_tau(ns_lnorm c g us a q)) /\
         ns_pf_phase_pjf c g us d R (\a q. ns_lnorm c g us a q dot ns_lnorm c g us a q) /\
         ns_pf_phase_pjf c g us d R (\a q. inv(ns_pf_phase_tau(ns_lnorm c g us a q))) /\
         ns_pf_phase_pjf c g us d R (\a q. inv(ns_lnorm c g us a q dot ns_lnorm c g us a q))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ns_pf_phase_fam]) THEN
  NS_PF_PHASE_PJF_ATOMS_TAC THEN REWRITE_TAC[ns_pf_phase_pjf] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  SUBGOAL_THEN `!a q. a IN ns_labels c g /\ q IN ns_pf_phase_U5 c g us d R a
                      ==> sqrt(ns69_Xa c) / &2 < (fstcart q)$1 /\
                          (fstcart q)$1 < &2 * sqrt(ns69_Xb c) + &1 /\
                          d < ns_pf_phase_tau(ns_lnorm c g us a q) /\
                          ns_pf_phase_tau(ns_lnorm c g us a q) < R /\
                          d < ns_lnorm c g us a q dot ns_lnorm c g us a q /\
                          ns_lnorm c g us a q dot ns_lnorm c g us a q < R`
  (LABEL_TAC "PT") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `d:real`; `R:real`; `Cc:real`;
                  `a:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`] NS_PF_PHASE_U5_POINT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(ns69_Xa c) / &2 /\ sqrt(ns69_Xa c) / &2 < &2 * sqrt(ns69_Xb c) + &1`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < sqrt(ns69_Xa c) /\ sqrt(ns69_Xa c) <= sqrt(ns69_Xb c)` MP_TAC THENL
     [CONJ_TAC THENL [MATCH_MP_TAC SQRT_POS_LT; MATCH_MP_TAC SQRT_MONO_LE] THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* inv x1 *)
  SUBGOAL_THEN `ns_pf_phase_pj (ns_labels c g) (ns_pf_phase_U5 c g us d R)
                  (\a. ns_bS (ns_lband a)) (\a q. inv((fstcart q)$1))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PHASE_PJ_EQ THEN
    EXISTS_TAC `\a:num#(int#int#int)#bool q:real^(3,2)finite_sum. (fstcart q)$1 rpow (--(&1))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_PHASE_PJ_RPOW THEN
      MAP_EVERY EXISTS_TAC [`sqrt(ns69_Xa c) / &2`; `&2 * sqrt(ns69_Xb c) + &1`] THEN
      ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`a:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
      USE_THEN "PT" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
        (CONJ (ASSUME `(a:num#(int#int#int)#bool) IN ns_labels c g`)
              (ASSUME `(x:real^(3,2)finite_sum) IN ns_pf_phase_U5 c g us d R a`)))) THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN BETA_TAC THEN
      SUBGOAL_THEN `&0 < (fstcart (x:real^(3,2)finite_sum))$1` ASSUME_TAC THENL
       [USE_THEN "PT" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
          (CONJ (ASSUME `(a:num#(int#int#int)#bool) IN ns_labels c g`)
                (ASSUME `(x:real^(3,2)finite_sum) IN ns_pf_phase_U5 c g us d R a`)))) THEN
        ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[RPOW_NEG; RPOW_POW; REAL_POW_1]]];
    ALL_TAC] THEN
  (* the components of n and n' *)
  SUBGOAL_THEN
   `ns_pf_phase_pj (ns_labels c g) (ns_pf_phase_U5 c g us d R) (\a. ns_bS (ns_lband a))
      (\a q. ns_lnorm c g us a q$1) /\
    ns_pf_phase_pj (ns_labels c g) (ns_pf_phase_U5 c g us d R) (\a. ns_bS (ns_lband a))
      (\a q. ns_lnorm c g us a q$2) /\
    ns_pf_phase_pj (ns_labels c g) (ns_pf_phase_U5 c g us d R) (\a. ns_bS (ns_lband a))
      (\a q. ns_lnorm c g us a q$3) /\
    ns_pf_phase_pj (ns_labels c g) (ns_pf_phase_U5 c g us d R) (\a. ns_bS (ns_lband a))
      (\a q. ns_lnormd c g us a q$1) /\
    ns_pf_phase_pj (ns_labels c g) (ns_pf_phase_U5 c g us d R) (\a. ns_bS (ns_lband a))
      (\a q. ns_lnormd c g us a q$2) /\
    ns_pf_phase_pj (ns_labels c g) (ns_pf_phase_U5 c g us d R) (\a. ns_bS (ns_lband a))
      (\a q. ns_lnormd c g us a q$3)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_PF_PHASE_LNORM_COMPS; real_div] THEN REPEAT CONJ_TAC THEN
    NS_PF_PHASE_PJ_ASM_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_pf_phase_pj (ns_labels c g) (ns_pf_phase_U5 c g us d R) (\a. ns_bS (ns_lband a))
      (\a q. ns_pf_phase_tau(ns_lnorm c g us a q)) /\
    ns_pf_phase_pj (ns_labels c g) (ns_pf_phase_U5 c g us d R) (\a. ns_bS (ns_lband a))
      (\a q. ns_lnorm c g us a q dot ns_lnorm c g us a q)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_pf_phase_tau; DOT_3] THEN CONJ_TAC THEN NS_PF_PHASE_PJ_ASM_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `k = 1 \/ k = 2 \/ k = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_PHASE_PJ_EQ THEN
    EXISTS_TAC `\a:num#(int#int#int)#bool q:real^(3,2)finite_sum.
                  ns_pf_phase_tau(ns_lnorm c g us a q) rpow (--(&1))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_PHASE_PJ_RPOW THEN MAP_EVERY EXISTS_TAC [`d:real`; `R:real`] THEN
      ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`a:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
      USE_THEN "PT" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
        (CONJ (ASSUME `(a:num#(int#int#int)#bool) IN ns_labels c g`)
              (ASSUME `(x:real^(3,2)finite_sum) IN ns_pf_phase_U5 c g us d R a`)))) THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN BETA_TAC THEN
      SUBGOAL_THEN `&0 < ns_pf_phase_tau(ns_lnorm c g us a x)` ASSUME_TAC THENL
       [USE_THEN "PT" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
          (CONJ (ASSUME `(a:num#(int#int#int)#bool) IN ns_labels c g`)
                (ASSUME `(x:real^(3,2)finite_sum) IN ns_pf_phase_U5 c g us d R a`)))) THEN
        ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[RPOW_NEG; RPOW_POW; REAL_POW_1]]];
    MATCH_MP_TAC NS_PF_PHASE_PJ_EQ THEN
    EXISTS_TAC `\a:num#(int#int#int)#bool q:real^(3,2)finite_sum.
                  (ns_lnorm c g us a q dot ns_lnorm c g us a q) rpow (--(&1))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_PHASE_PJ_RPOW THEN MAP_EVERY EXISTS_TAC [`d:real`; `R:real`] THEN
      ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`a:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
      USE_THEN "PT" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
        (CONJ (ASSUME `(a:num#(int#int#int)#bool) IN ns_labels c g`)
              (ASSUME `(x:real^(3,2)finite_sum) IN ns_pf_phase_U5 c g us d R a`)))) THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN BETA_TAC THEN
      SUBGOAL_THEN `&0 < ns_lnorm c g us a x dot ns_lnorm c g us a x` ASSUME_TAC THENL
       [USE_THEN "PT" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
          (CONJ (ASSUME `(a:num#(int#int#int)#bool) IN ns_labels c g`)
                (ASSUME `(x:real^(3,2)finite_sum) IN ns_pf_phase_U5 c g us d R a`)))) THEN
        ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[RPOW_NEG; RPOW_POW; REAL_POW_1]]]]);;

(* The slope s(v), sqrt(1 + s^2) and its inverse, mu, 1/mu and mu1.           *)
let NS_PF_PHASE_PJF_MU = prove
 (`!(c:ns69ctx) (g:ns69geo) us d R Cc.
     ns_pf_phase_fam c g us d R Cc
     ==> ns_pf_phase_pjf c g us d R (\a q. ns_lslope c g us a (ns_vcoord c g a (sndcart q))) /\
         ns_pf_phase_pjf c g us d R
           (\a q. sqrt(&1 + ns_lslope c g us a (ns_vcoord c g a (sndcart q)) pow 2)) /\
         ns_pf_phase_pjf c g us d R
           (\a q. inv(sqrt(&1 + ns_lslope c g us a (ns_vcoord c g a (sndcart q)) pow 2))) /\
         ns_pf_phase_pjf c g us d R (\a q. ns_pf_phase_mu c g us a q) /\
         ns_pf_phase_pjf c g us d R (\a q. inv(ns_pf_phase_mu c g us a q)) /\
         ns_pf_phase_pjf c g us d R (\a q. ns_pf_phase_mu1 c g us a q)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ns_pf_phase_fam]) THEN
  NS_PF_PHASE_PJF_ATOMS_TAC THEN REWRITE_TAC[ns_pf_phase_pjf] THEN
  SUBGOAL_THEN `!a q. a IN ns_labels c g /\ q IN ns_pf_phase_U5 c g us d R a
                      ==> &1 / &2 < &1 + ns_lslope c g us a (ns_vcoord c g a (sndcart q)) pow 2 /\
                          &1 + ns_lslope c g us a (ns_vcoord c g a (sndcart q)) pow 2 <
                          &2 + &4 * us pow 2`
  (LABEL_TAC "PT") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `d:real`; `R:real`; `Cc:real`;
                  `a:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`] NS_PF_PHASE_U5_POINT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 / &2 < &2 + &4 * us pow 2` ASSUME_TAC THENL
   [MP_TAC(SPEC `us:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  (* the slope and 1 + s^2 *)
  SUBGOAL_THEN
   `ns_pf_phase_pj (ns_labels c g) (ns_pf_phase_U5 c g us d R) (\a. ns_bS (ns_lband a))
      (\a q. ns_lslope c g us a (ns_vcoord c g a (sndcart q)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_lslope; real_div] THEN NS_PF_PHASE_PJ_ASM_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_pf_phase_pj (ns_labels c g) (ns_pf_phase_U5 c g us d R) (\a. ns_bS (ns_lband a))
      (\a q. &1 + ns_lslope c g us a (ns_vcoord c g a (sndcart q)) pow 2)`
  ASSUME_TAC THENL [NS_PF_PHASE_PJ_ASM_TAC; ALL_TAC] THEN
  (* sqrt and inverse sqrt *)
  SUBGOAL_THEN
   `!e. ns_pf_phase_pj (ns_labels c g) (ns_pf_phase_U5 c g us d R) (\a. ns_bS (ns_lband a))
          (\a q. (&1 + ns_lslope c g us a (ns_vcoord c g a (sndcart q)) pow 2) rpow e)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_PHASE_PJ_RPOW THEN
    MAP_EVERY EXISTS_TAC [`&1 / &2`; `&2 + &4 * us pow 2`] THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN
    MAP_EVERY X_GEN_TAC [`a:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
    USE_THEN "PT" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (CONJ (ASSUME `(a:num#(int#int#int)#bool) IN ns_labels c g`)
            (ASSUME `(x:real^(3,2)finite_sum) IN ns_pf_phase_U5 c g us d R a`)))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_pf_phase_pj (ns_labels c g) (ns_pf_phase_U5 c g us d R) (\a. ns_bS (ns_lband a))
      (\a q. sqrt(&1 + ns_lslope c g us a (ns_vcoord c g a (sndcart q)) pow 2)) /\
    ns_pf_phase_pj (ns_labels c g) (ns_pf_phase_U5 c g us d R) (\a. ns_bS (ns_lband a))
      (\a q. inv(sqrt(&1 + ns_lslope c g us a (ns_vcoord c g a (sndcart q)) pow 2)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_PF_PHASE_PJ_EQ THENL
     [EXISTS_TAC `\a:num#(int#int#int)#bool q:real^(3,2)finite_sum.
                    (&1 + ns_lslope c g us a (ns_vcoord c g a (sndcart q)) pow 2) rpow (&1 / &2)`;
      EXISTS_TAC `\a:num#(int#int#int)#bool q:real^(3,2)finite_sum.
                    (&1 + ns_lslope c g us a (ns_vcoord c g a (sndcart q)) pow 2) rpow (--(&1 / &2))`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    (SUBGOAL_THEN `&0 <= &1 + ns_lslope c g us a (ns_vcoord c g a (sndcart(x:real^(3,2)finite_sum))) pow 2`
     ASSUME_TAC THENL
      [MP_TAC(SPEC `ns_lslope c g us a (ns_vcoord c g a (sndcart(x:real^(3,2)finite_sum)))`
              REAL_LE_POW_2) THEN REAL_ARITH_TAC;
       ASM_SIMP_TAC[RPOW_NEG; RPOW_SQRT]]);
    ALL_TAC] THEN
  (* mu, 1/mu, mu1 *)
  SUBGOAL_THEN
   `ns_pf_phase_pj (ns_labels c g) (ns_pf_phase_U5 c g us d R) (\a. ns_bS (ns_lband a))
      (\a q. ns_pf_phase_mu c g us a q) /\
    ns_pf_phase_pj (ns_labels c g) (ns_pf_phase_U5 c g us d R) (\a. ns_bS (ns_lband a))
      (\a q. ns_pf_phase_mu1 c g us a q)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_pf_phase_mu; ns_pf_phase_mu1; real_div] THEN CONJ_TAC THEN
    NS_PF_PHASE_PJ_ASM_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_PHASE_PJ_EQ THEN
  EXISTS_TAC `\a:num#(int#int#int)#bool q:real^(3,2)finite_sum.
                inv(ns_lBs c g us a * ns_lc0 c g a) *
                inv(sqrt(&1 + ns_lslope c g us a (ns_vcoord c g a (sndcart q)) pow 2))` THEN
  CONJ_TAC THENL [NS_PF_PHASE_PJ_ASM_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN BETA_TAC THEN REWRITE_TAC[ns_pf_phase_mu; REAL_INV_MUL; REAL_MUL_ASSOC]);;

print_string "NS_PF_PHASE_F21_LOADED\n";;

(* ========================================================================= *)
(* Fragment f22: the frame entries.  The closed form ns_pf_phase_ER of the   *)
(* frame error matrix on E+ (NS_PF_PHASE_E_RMAT), the entries of Bf, Bl, E   *)
(* as polynomially bounded families on U5 (NS_PF_PHASE_PJF_FRAME), the       *)
(* smoothness of all entries on E+ (NS_PF_PHASE_FRAME_SMOOTH_EDOM), and the   *)
(* reduction of matrix-entry statements to in-range indices.                  *)
(* ========================================================================= *)

(* The closed form of the frame error matrix.                               *)
let ns_pf_phase_ER = new_definition
 `ns_pf_phase_ER (c:ns69ctx) (g:ns69geo) us lab (q:real^(3,2)finite_sum) =
    ns_pf_phase_rmat (ns_pf_phase_core (ns_lnorm c g us lab q) (ns_lnormd c g us lab q)
                        (ns_bF c (ns_lband lab) (fstcart q))
                        (&2 * ns_bF c (ns_lband lab) (fstcart q) +
                         (fstcart q)$1 * ns_d1 1 (ns_bF c (ns_lband lab)) (fstcart q))
                        (ns_d1 1 (ns_bG c (ns_lband lab)) (fstcart q)))
                     (ns_pf_phase_mu c g us lab q) (ns_pf_phase_mu1 c g us lab q) -
    (lambda i j. if i = j
                 then (if i = 1 then &1 else --(&1)) * ns_llam0 c g lab /
                      sqrt(&1 + ns_lslope c g us lab (ns_vcoord c g lab (sndcart q)) pow 2)
                 else &0):real^2^2`;;

(* The frame error matrix on E+ in closed form (where tau, |n|^2, mu != 0). *)
let NS_PF_PHASE_E_RMAT = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab q.
     ns69_fixed c /\ ns_slot_system c g /\ 6 <= ns_lband lab /\ q IN ns_Edom c g lab /\
     ~(ns_pf_phase_tau (ns_lnorm c g us lab q) = &0) /\
     ~(ns_lnorm c g us lab q dot ns_lnorm c g us lab q = &0) /\
     ~(ns_pf_phase_mu c g us lab q = &0)
     ==> ns_pf_phase_E c g us lab q =
         ns_pf_phase_rmat (ns_pf_phase_core (ns_lnorm c g us lab q) (ns_lnormd c g us lab q)
                             (ns_bF c (ns_lband lab) (fstcart q))
                             (&2 * ns_bF c (ns_lband lab) (fstcart q) +
                              (fstcart q)$1 * ns_d1 1 (ns_bF c (ns_lband lab)) (fstcart q))
                             (ns_d1 1 (ns_bG c (ns_lband lab)) (fstcart q)))
                          (ns_pf_phase_mu c g us lab q) (ns_pf_phase_mu1 c g us lab q) -
         (lambda i j. if i = j
                      then (if i = 1 then &1 else --(&1)) * ns_llam0 c g lab /
                           sqrt(&1 + ns_lslope c g us lab (ns_vcoord c g lab (sndcart q)) pow 2)
                      else &0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_phase_E] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                `q:real^(3,2)finite_sum`] NS_PF_PHASE_BFD_LAMBDA) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_PHASE_CLEV_LE THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[NS_PF_PHASE_KMAT_EQ; ns_pf_phase_Bf; ns_pf_phase_Bl] THEN
  ASM_SIMP_TAC[NS_PF_PHASE_RMAT_EQ]);;

(* mu does not vanish on E+ for the labels of a family.                      *)
let NS_PF_PHASE_MU_NZ = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab q.
     ~(ns_lBs c g us lab * ns_lc0 c g lab = &0) ==> ~(ns_pf_phase_mu c g us lab q = &0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_phase_mu; REAL_MUL_ASSOC; REAL_ENTIRE; DE_MORGAN_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC SQRT_POS_LT THEN
  MP_TAC(SPEC `ns_lslope c g us lab (ns_vcoord c g lab (sndcart(q:real^(3,2)finite_sum)))`
         REAL_LE_POW_2) THEN REAL_ARITH_TAC);;

(* The frame entries as polynomially bounded families.                       *)
let NS_PF_PHASE_PJF_FRAME = prove
 (`!(c:ns69ctx) (g:ns69geo) us d R Cc.
     ns_pf_phase_fam c g us d R Cc
     ==> (!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 2
                ==> ns_pf_phase_pjf c g us d R (\a q. ns_pf_phase_Bf c g us a q$i$j)) /\
         (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 3
                ==> ns_pf_phase_pjf c g us d R (\a q. ns_pf_phase_Bl c g us a q$i$j)) /\
         (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                ==> ns_pf_phase_pjf c g us d R (\a q. ns_pf_phase_E c g us a q$i$j))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ns_pf_phase_fam]) THEN
  NS_PF_PHASE_PJF_ATOMS_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_PHASE_PJF_N) THEN REWRITE_TAC[ns_pf_phase_pjf] THEN
  DISCH_THEN(fun th ->
    let ths = CONJUNCTS th in
    let kk = el 1 ths in
    let ex = map (fun k -> MP (SPEC (mk_small_numeral k) kk)
                              (ARITH_RULE (subst [mk_small_numeral k,`k:num`] `1 <= k /\ k <= 3`)))
                 [1;2;3] in
    MAP_EVERY STRIP_ASSUME_TAC ((hd ths) :: (tl(tl ths)) @ ex)) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_PHASE_PJF_MU) THEN REWRITE_TAC[ns_pf_phase_pjf] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `!a x. a IN ns_labels c g /\ x IN ns_pf_phase_U5 c g us d R a
          ==> ns_pf_phase_E c g us a x = ns_pf_phase_ER c g us a x`
  (LABEL_TAC "ER") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_pf_phase_ER] THEN
    MATCH_MP_TAC NS_PF_PHASE_E_RMAT THEN
    MP_TAC(ASSUME `ns_pf_phase_fam c g us d R Cc`) THEN REWRITE_TAC[ns_pf_phase_fam] THEN
    DISCH_THEN(fun th -> STRIP_ASSUME_TAC(MATCH_MP (SPEC `a:num#(int#int#int)#bool`
      (last(CONJUNCTS th))) (ASSUME `(a:num#(int#int#int)#bool) IN ns_labels c g`))) THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `d:real`; `R:real`; `Cc:real`;
                  `a:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] NS_PF_PHASE_U5_POINT) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `d:real`; `R:real`;
                  `a:num#(int#int#int)#bool`] NS_PF_PHASE_U5_BASICS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `(x:real^(3,2)finite_sum) IN ns_pf_phase_U5 c g us d R a` THEN
      REWRITE_TAC[ns_pf_phase_U5; IN_ELIM_THM] THEN SIMP_TAC[];
      MATCH_MP_TAC REAL_LT_IMP_NZ THEN
      MP_TAC(ASSUME `d < ns_pf_phase_tau (ns_lnorm c g us a x)`) THEN
      MP_TAC(ASSUME `&0 < d`) THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_IMP_NZ THEN
      MP_TAC(ASSUME `d < ns_lnorm c g us a x dot ns_lnorm c g us a x`) THEN
      MP_TAC(ASSUME `&0 < d`) THEN REAL_ARITH_TAC;
      MATCH_MP_TAC NS_PF_PHASE_MU_NZ THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pf_phase_pjf; NS_PF_PHASE_FORALL_IJ] THEN
  REPEAT CONJ_TAC THEN
  FIRST
   [REWRITE_TAC[ns_pf_phase_Bf; ns_pf_phase_bf; VECTOR_2; VECTOR_3] THEN
    NS_PF_PHASE_PJ_ASM_TAC THEN NO_TAC;
    REWRITE_TAC[ns_pf_phase_Bl; ns_pf_phase_bl; VECTOR_2; VECTOR_3; real_div; REAL_INV_MUL] THEN
    NS_PF_PHASE_PJ_ASM_TAC THEN NO_TAC;
    W(fun (asl,w) -> MATCH_MP_TAC NS_PF_PHASE_PJ_EQ THEN
                     EXISTS_TAC (subst [`ns_pf_phase_ER`,`ns_pf_phase_E`] (rand w))) THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ns_pf_phase_ER; ns_pf_phase_rmat; ns_pf_phase_core; MATRIX_SUB_COMPONENT] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; VECTOR_2] THEN
      REWRITE_TAC[real_div; REAL_INV_MUL] THEN NS_PF_PHASE_PJ_ASM_TAC;
      REPEAT STRIP_TAC THEN BETA_TAC THEN
      USE_THEN "ER" (fun th -> REWRITE_TAC[MATCH_MP th
        (CONJ (ASSUME `(a:num#(int#int#int)#bool) IN ns_labels c g`)
              (ASSUME `(x:real^(3,2)finite_sum) IN ns_pf_phase_U5 c g us d R a`))])]]);;

(* ------------------------------------------------------------------------- *)
(* Smoothness of the frame entries on E+, for all indices.                   *)
(* ------------------------------------------------------------------------- *)

let NS_PF_PHASE_SM_INV = prove
 (`!s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> ~(f x = &0))
     ==> smooth_map_on s (\x. lift(inv(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. &1`; `f:real^M->real`] NS_PF_PHASE_SM_DIV) THEN
  ASM_REWRITE_TAC[NS_PF_PHASE_SM_CONST; real_div; REAL_MUL_LID]);;

let NS_PF_PHASE_SMOOTH2_TAC ths =
  let base = FIRST (map MATCH_ACCEPT_TAC (ths @ [NS_PF_PHASE_SM_CONST])) in
  let rec tac g =
    (base ORELSE
     (MATCH_MP_TAC NS_PF_PHASE_SM_ADD THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_PHASE_SM_SUB THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_PHASE_SM_MUL THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_PHASE_SM_NEG THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_PHASE_SM_POW THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_PHASE_SM_INV THEN REPEAT CONJ_TAC THEN tac)) g in
  tac;;

let NS_PF_PHASE_SMOOTH2_ASM_TAC = W(fun (asl,w) -> NS_PF_PHASE_SMOOTH2_TAC (map snd asl));;

(* tau and |n|^2 are positive on E+.                                         *)
let NS_PF_PHASE_EDOM_NZ = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab q.
     ns69_fixed c /\ q IN ns_Edom c g lab
     ==> &0 < ns_pf_phase_tau (ns_lnorm c g us lab q) /\
         &0 < ns_lnorm c g us lab q dot ns_lnorm c g us lab q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  SUBGOAL_THEN `&0 < (fstcart (q:real^(3,2)finite_sum))$1` ASSUME_TAC THENL
   [UNDISCH_TAC `q IN ns_Edom c g lab` THEN
    REWRITE_TAC[ns_Edom; ns_ldom; ns_cdom; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`]
         NS_PF_PHASE_LP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_pf_phase_tau (ns_lnorm c g us lab q)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pf_phase_tau; NS_PF_PHASE_LNORM_COMPS] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < a /\ &0 <= b ==> &0 < a + b`) THEN
    REWRITE_TAC[REAL_POW_2; REAL_LE_SQUARE; REAL_LT_SQUARE; REAL_DIV_EQ_0; DE_MORGAN_THM] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `ns_lnorm c g us lab q` NS_PF_PHASE_TAU_LE_DOT) THEN ASM_REAL_ARITH_TAC);;

(* Statements about matrix-entry functions extend from in-range indices to  *)
(* all indices.                                                              *)
let NS_PF_PHASE_INDEX_RED = prove
 (`!(Q:(X->real^1)->bool) (f:X->real^M^N).
     (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:M)
            ==> Q (\p. lift(f p$i$j)))
     ==> !i j. Q (\p. lift(f p$i$j))`,
  REPEAT STRIP_TAC THEN
  X_CHOOSE_THEN `i':num` STRIP_ASSUME_TAC
    (ISPEC `i:num` (INST_TYPE [`:real^M`,`:A`] FINITE_INDEX_INRANGE)) THEN
  X_CHOOSE_THEN `j':num` STRIP_ASSUME_TAC
    (ISPEC `j:num` (INST_TYPE [`:real`,`:A`; `:M`,`:N`] FINITE_INDEX_INRANGE)) THEN
  SUBGOAL_THEN `(\p. lift((f:X->real^M^N) p$i$j)) = (\p. lift(f p$i'$j'))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_REWRITE_TAC[]; ASM_SIMP_TAC[]]);;

(* All entries of Bf, Bl and E are smooth on E+.                              *)
let NS_PF_PHASE_FRAME_SMOOTH_EDOM = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab.
     ns69_fixed c /\ ns_slot_system c g /\ 6 <= ns_lband lab /\
     ~(ns_lBs c g us lab * ns_lc0 c g lab = &0)
     ==> !i j. smooth_map_on (ns_Edom c g lab) (\p. lift(ns_pf_phase_Bf c g us lab p$i$j)) /\
               smooth_map_on (ns_Edom c g lab) (\p. lift(ns_pf_phase_Bl c g us lab p$i$j)) /\
               smooth_map_on (ns_Edom c g lab) (\p. lift(ns_pf_phase_E c g us lab p$i$j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PHASE_EDOM_LEAVES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`]
         NS_PF_PHASE_LNORM_SMOOTH) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`]
         NS_PF_PHASE_BF_SMOOTH_EDOM) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(!k. smooth_map_on (ns_Edom c g lab) (\q. lift(ns_lnorm c g us lab q$k))) /\
                (!k. smooth_map_on (ns_Edom c g lab) (\q. lift(ns_lnormd c g us lab q$k)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_Edom c g lab) (\q. lift(ns_bF c (ns_lband lab) (fstcart q)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(\q. lift(ns_bF c (ns_lband lab) (fstcart q))) =
                  (lift o ns_bF c (ns_lband lab)) o (fstcart:real^(3,2)finite_sum->real^3)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
    EXISTS_TAC `{x:real^3 | &0 < x$1 /\ &0 < x$3}` THEN
    ASM_SIMP_TAC[NS_PF_PHASE_OPEN_TPOS2; NS_PF_PHASE_BF_SMOOTH] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_PF_PHASE_SMOOTH_LINEAR THEN ASM_REWRITE_TAC[LINEAR_FSTCART]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. x IN ns_Edom c g lab ==> ~(ns_pf_phase_tau (ns_lnorm c g us lab x) = &0)) /\
    (!x. x IN ns_Edom c g lab ==> ~(ns_lnorm c g us lab x dot ns_lnorm c g us lab x = &0)) /\
    (!x. x IN ns_Edom c g lab ==> ~(ns_pf_phase_mu c g us lab x = &0)) /\
    (!x. x IN ns_Edom c g lab
         ==> &0 < &1 + ns_lslope c g us lab (ns_vcoord c g lab (sndcart x)) pow 2) /\
    (!x. x IN ns_Edom c g lab
         ==> ~(sqrt(&1 + ns_lslope c g us lab (ns_vcoord c g lab (sndcart x)) pow 2) = &0))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN X_GEN_TAC `x:real^(3,2)finite_sum` THEN DISCH_TAC THENL
     [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                    `x:real^(3,2)finite_sum`] NS_PF_PHASE_EDOM_NZ) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                    `x:real^(3,2)finite_sum`] NS_PF_PHASE_EDOM_NZ) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC NS_PF_PHASE_MU_NZ THEN ASM_REWRITE_TAC[];
      MP_TAC(SPEC `ns_lslope c g us lab (ns_vcoord c g lab (sndcart(x:real^(3,2)finite_sum)))`
             REAL_LE_POW_2) THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC SQRT_POS_LT THEN
      MP_TAC(SPEC `ns_lslope c g us lab (ns_vcoord c g lab (sndcart(x:real^(3,2)finite_sum)))`
             REAL_LE_POW_2) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (ns_Edom c g lab) (\x. lift(ns_pf_phase_tau(ns_lnorm c g us lab x))) /\
    smooth_map_on (ns_Edom c g lab) (\x. lift(ns_lnorm c g us lab x dot ns_lnorm c g us lab x)) /\
    smooth_map_on (ns_Edom c g lab) (\x. lift(ns_lslope c g us lab (ns_vcoord c g lab (sndcart x))))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_pf_phase_tau; DOT_3; ns_lslope; real_div] THEN REPEAT CONJ_TAC THEN
    NS_PF_PHASE_SMOOTH2_ASM_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (ns_Edom c g lab)
      (\x. lift(sqrt(&1 + ns_lslope c g us lab (ns_vcoord c g lab (sndcart x)) pow 2)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PHASE_SM_SQRT THEN ASM_REWRITE_TAC[] THEN NS_PF_PHASE_SMOOTH2_ASM_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_Edom c g lab) (\x. lift(ns_pf_phase_mu1 c g us lab x))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_pf_phase_mu1; real_div] THEN NS_PF_PHASE_SMOOTH2_ASM_TAC; ALL_TAC] THEN
  REWRITE_TAC[FORALL_AND_THM] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(ISPECL [`smooth_map_on (ns_Edom c g lab):(real^(3,2)finite_sum->real^1)->bool`; `ns_pf_phase_Bf c g us lab`]
                        NS_PF_PHASE_INDEX_RED) THEN
    REWRITE_TAC[DIMINDEX_2; DIMINDEX_3] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC(ISPECL [`smooth_map_on (ns_Edom c g lab):(real^(3,2)finite_sum->real^1)->bool`; `ns_pf_phase_Bl c g us lab`]
                        NS_PF_PHASE_INDEX_RED) THEN
    REWRITE_TAC[DIMINDEX_2; DIMINDEX_3; NS_PF_PHASE_FORALL_IJ] THEN
    REWRITE_TAC[ns_pf_phase_Bl; ns_pf_phase_bl; VECTOR_2; VECTOR_3; real_div; REAL_INV_MUL] THEN
    REPEAT CONJ_TAC THEN NS_PF_PHASE_SMOOTH2_ASM_TAC;
    MATCH_MP_TAC(ISPECL [`smooth_map_on (ns_Edom c g lab):(real^(3,2)finite_sum->real^1)->bool`; `ns_pf_phase_E c g us lab`]
                        NS_PF_PHASE_INDEX_RED) THEN
    REWRITE_TAC[DIMINDEX_2; NS_PF_PHASE_FORALL_IJ] THEN REPEAT CONJ_TAC THEN
    (W(fun (asl,w) -> MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
                      EXISTS_TAC (subst [`ns_pf_phase_ER`,`ns_pf_phase_E`] (rand w))) THEN
     ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `x:real^(3,2)finite_sum` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                    `x:real^(3,2)finite_sum`] NS_PF_PHASE_E_RMAT) THEN
      ASM_SIMP_TAC[GSYM ns_pf_phase_ER];
      REWRITE_TAC[ns_pf_phase_ER; ns_pf_phase_rmat; ns_pf_phase_core; MATRIX_SUB_COMPONENT] THEN
      SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; VECTOR_2] THEN
      REWRITE_TAC[real_div; REAL_INV_MUL] THEN NS_PF_PHASE_SMOOTH2_ASM_TAC])]);;

print_string "NS_PF_PHASE_F22_LOADED\n";;

(* ========================================================================= *)
(* Fragment f23: the jet clause (C) of STRONG on the sets U5 of a label      *)
(* family (NS_PF_PHASE_STRONG_C), via a common bound for the 22 entry        *)
(* families (finite uniformity) and index reduction.                         *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* The jet clause of STRONG on the sets U5 of a family.                      *)
(* ------------------------------------------------------------------------- *)

(* Iterated partials of a vector field are bounded by those of its           *)
(* components.                                                               *)
let NS_PF_PHASE_ITER_NORM3 = prove
 (`!l s (f:real^(3,2)finite_sum->real^3) x B.
     open s /\ smooth_map_on s f /\ x IN s /\
     (!k. 1 <= k /\ k <= 3 ==> norm(iterated_partial l (\y. lift(f y$k)) x) <= B)
     ==> norm(iterated_partial l f x) <= &3 * B`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum(1..3) (\k. abs(iterated_partial l (f:real^(3,2)finite_sum->real^3) x$k))` THEN
  CONJ_TAC THENL [MP_TAC(ISPEC `iterated_partial l (f:real^(3,2)finite_sum->real^3) x` NORM_LE_L1) THEN
                  REWRITE_TAC[DIMINDEX_3]; ALL_TAC] THEN
  REWRITE_TAC[SUM_3] THEN
  SUBGOAL_THEN `!k. 1 <= k /\ k <= 3
                    ==> abs(iterated_partial l (f:real^(3,2)finite_sum->real^3) x$k) <= B`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:num list`; `s:real^(3,2)finite_sum->bool`; `f:real^(3,2)finite_sum->real^3`;
                   `k:num`; `x:real^(3,2)finite_sum`] NS_PF_PHASE_ITERATED_PARTIAL_COMPONENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:num` o
      check (fun th -> try fst(dest_var(fst(dest_forall(concl th)))) = "k" with _ -> false)) THEN
    ASM_REWRITE_TAC[NORM_LIFT];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(MATCH_MP th (ARITH_RULE `1 <= 1 /\ 1 <= 3`)) THEN
                       MP_TAC(MATCH_MP th (ARITH_RULE `1 <= 2 /\ 2 <= 3`)) THEN
                       MP_TAC(MATCH_MP th (ARITH_RULE `1 <= 3 /\ 3 <= 3`))) THEN
  REAL_ARITH_TAC);;

let NS_PF_PHASE_PJF_BOUND = prove
 (`!(c:ns69ctx) (g:ns69geo) us d R f m.
     ns_pf_phase_pjf c g us d R f
     ==> ?C b. !a. a IN ns_labels c g
                   ==> ns_jet_bound m (ns_pf_phase_U5 c g us d R a) (\x. lift(f a x))
                         (max C (&0) * ns_bS (ns_lband a) pow b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_phase_pjf; ns_pf_phase_pj] THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (X_CHOOSE_TAC `b0:num`) o SPEC `m:num` o CONJUNCT2) THEN
  MAP_EVERY EXISTS_TAC [`C0:real`; `b0:num`] THEN
  X_GEN_TAC `a:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_JET_BOUND_LE THEN EXISTS_TAC `C0 * ns_bS (ns_lband a) pow b0` THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; MATCH_MP_TAC REAL_POW_LE THEN
                  REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC]);;

(* Use the uniform bound "FB" for the entry function read off the goal.      *)
let NS_PF_PHASE_FB_TAC : tactic = fun (asl,w) ->
  let ip = rand(lhand w) in
  let fn = rand(rator ip) in
  let y, body = dest_abs fn in
  let e = rand body in
  let a = `a:num#(int#int#int)#bool` and q = `q:real^(3,2)finite_sum` in
  let e' = subst [a, `lab:num#(int#int#int)#bool`; q, y] e in
  let f = mk_abs(a, mk_abs(q, e')) in
  (USE_THEN "FB" (fun th -> MP_TAC(SPEC f th)) THEN
   REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN BETA_TAC THEN
   DISCH_THEN MATCH_ACCEPT_TAC) (asl,w);;

let NS_PF_PHASE_INDEX_RED1 = prove
 (`!(Q:(X->real^1)->bool) (f:X->real^M^N) i j.
     (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:M)
            ==> Q (\p. lift(f p$i$j)))
     ==> Q (\p. lift(f p$i$j))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`Q:(X->real^1)->bool`; `f:X->real^M^N`] NS_PF_PHASE_INDEX_RED) THEN
  ASM_SIMP_TAC[]);;

let NS_PF_PHASE_STRONG_C = prove
 (`!(c:ns69ctx) (g:ns69geo) us d R Cc.
     ns_pf_phase_fam c g us d R Cc
     ==> !l. ALL (\i. 1 <= i /\ i <= 5) l
             ==> ?C' b. !lab p i j.
                   lab IN ns_labels c g /\ p IN ns_pf_phase_U5 c g us d R lab
                   ==> norm(iterated_partial l (ns_lnorm c g us lab) p)
                         <= C' * ns_bS (ns_lband lab) pow b /\
                       norm(iterated_partial l (ns_lnormd c g us lab) p)
                         <= C' * ns_bS (ns_lband lab) pow b /\
                       norm(iterated_partial l (\q. lift(ns_pf_phase_Bf c g us lab q$i$j)) p)
                         <= C' * ns_bS (ns_lband lab) pow b /\
                       norm(iterated_partial l (\q. lift(ns_pf_phase_Bl c g us lab q$i$j)) p)
                         <= C' * ns_bS (ns_lband lab) pow b /\
                       norm(iterated_partial l (\q. lift(ns_pf_phase_E c g us lab q$i$j)) p)
                         <= C' * ns_bS (ns_lband lab) pow b`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[ns_pf_phase_fam]) THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!a. a IN ns_labels c g ==> &1 <= ns_bS (ns_lband a)` (LABEL_TAC "S1") THENL
   [X_GEN_TAC `a:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    MP_TAC(ASSUME `ns_pf_phase_fam c g us d R Cc`) THEN REWRITE_TAC[ns_pf_phase_fam] THEN
    DISCH_THEN(fun th -> STRIP_ASSUME_TAC(MATCH_MP (SPEC `a:num#(int#int#int)#bool`
      (last(CONJUNCTS th))) (ASSUME `(a:num#(int#int#int)#bool) IN ns_labels c g`))) THEN
    REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LE_1 THEN
    REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_PHASE_PJF_N) THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_PHASE_PJF_FRAME) THEN
  REWRITE_TAC[NS_PF_PHASE_FORALL_IJ] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\(f:num#(int#int#int)#bool->real^(3,2)finite_sum->real) C (b:num).
       !a. a IN ns_labels c g
           ==> ns_jet_bound (LENGTH(l:num list)) (ns_pf_phase_U5 c g us d R a) (\x. lift(f a x))
                 (max C (&0) * ns_bS (ns_lband a) pow b)`;
    `{(\a q. ns_lnorm c g us a q$1),
                   (\a q. ns_lnorm c g us a q$2),
                   (\a q. ns_lnorm c g us a q$3),
                   (\a q. ns_lnormd c g us a q$1),
                   (\a q. ns_lnormd c g us a q$2),
                   (\a q. ns_lnormd c g us a q$3),
                   (\a q. ns_pf_phase_Bf c g us a q$1$1),
                   (\a q. ns_pf_phase_Bf c g us a q$1$2),
                   (\a q. ns_pf_phase_Bf c g us a q$2$1),
                   (\a q. ns_pf_phase_Bf c g us a q$2$2),
                   (\a q. ns_pf_phase_Bf c g us a q$3$1),
                   (\a q. ns_pf_phase_Bf c g us a q$3$2),
                   (\a q. ns_pf_phase_Bl c g us a q$1$1),
                   (\a q. ns_pf_phase_Bl c g us a q$1$2),
                   (\a q. ns_pf_phase_Bl c g us a q$1$3),
                   (\a q. ns_pf_phase_Bl c g us a q$2$1),
                   (\a q. ns_pf_phase_Bl c g us a q$2$2),
                   (\a q. ns_pf_phase_Bl c g us a q$2$3),
                   (\a q. ns_pf_phase_E c g us a q$1$1),
                   (\a q. ns_pf_phase_E c g us a q$1$2),
                   (\a q. ns_pf_phase_E c g us a q$2$1),
                   (\a q. ns_pf_phase_E c g us a q$2$2)}`] NS_PF_PHASE_FINITE_UNIFORM2) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY] THEN CONJ_TAC THENL
     [REPEAT GEN_TAC THEN REWRITE_TAC[] THEN STRIP_TAC THEN
      X_GEN_TAC `a:num#(int#int#int)#bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC NS_JET_BOUND_LE THEN
      EXISTS_TAC `max C (&0) * ns_bS (ns_lband a) pow N` THEN ASM_SIMP_TAC[] THEN
      USE_THEN "S1" (fun th -> ASSUME_TAC(MATCH_MP th
        (ASSUME `(a:num#(int#int#int)#bool) IN ns_labels c g`))) THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
       [REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN GEN_TAC THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN BETA_TAC THEN
    MATCH_MP_TAC NS_PF_PHASE_PJF_BOUND THEN ASM_SIMP_TAC[ARITH];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `b:num` (LABEL_TAC "UNI"))) THEN
  MAP_EVERY EXISTS_TAC [`&3 * (max C (&0) + &1)`; `b:num`] THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`; `i:num`; `j:num`] THEN
  STRIP_TAC THEN
  USE_THEN "S1" (fun th -> ASSUME_TAC(MATCH_MP th
    (ASSUME `(lab:num#(int#int#int)#bool) IN ns_labels c g`))) THEN
  ABBREV_TAC `mC = max C (&0)` THEN
  ABBREV_TAC `Sb = ns_bS (ns_lband lab) pow b` THEN
  ABBREV_TAC `B = mC * Sb` THEN
  SUBGOAL_THEN `&0 <= mC /\ &1 <= Sb` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["mC"; "Sb"] THEN CONJ_TAC THENL
     [REAL_ARITH_TAC; MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= B /\ B <= (&3 * (mC + &1)) * Sb /\ &3 * B <= (&3 * (mC + &1)) * Sb`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN
    SUBGOAL_THEN `&0 <= mC * Sb` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(&3 * (mC + &1)) * Sb = &3 * (mC * Sb) + &3 * Sb` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!f. f IN {(\a q. ns_lnorm c g us a q$1),
                   (\a q. ns_lnorm c g us a q$2),
                   (\a q. ns_lnorm c g us a q$3),
                   (\a q. ns_lnormd c g us a q$1),
                   (\a q. ns_lnormd c g us a q$2),
                   (\a q. ns_lnormd c g us a q$3),
                   (\a q. ns_pf_phase_Bf c g us a q$1$1),
                   (\a q. ns_pf_phase_Bf c g us a q$1$2),
                   (\a q. ns_pf_phase_Bf c g us a q$2$1),
                   (\a q. ns_pf_phase_Bf c g us a q$2$2),
                   (\a q. ns_pf_phase_Bf c g us a q$3$1),
                   (\a q. ns_pf_phase_Bf c g us a q$3$2),
                   (\a q. ns_pf_phase_Bl c g us a q$1$1),
                   (\a q. ns_pf_phase_Bl c g us a q$1$2),
                   (\a q. ns_pf_phase_Bl c g us a q$1$3),
                   (\a q. ns_pf_phase_Bl c g us a q$2$1),
                   (\a q. ns_pf_phase_Bl c g us a q$2$2),
                   (\a q. ns_pf_phase_Bl c g us a q$2$3),
                   (\a q. ns_pf_phase_E c g us a q$1$1),
                   (\a q. ns_pf_phase_E c g us a q$1$2),
                   (\a q. ns_pf_phase_E c g us a q$2$1),
                   (\a q. ns_pf_phase_E c g us a q$2$2)}
        ==> norm(iterated_partial l (\x. lift(f lab x)) p) <= B`
  (LABEL_TAC "FB") THENL
   [X_GEN_TAC `f:num#(int#int#int)#bool->real^(3,2)finite_sum->real` THEN DISCH_TAC THEN
    REMOVE_THEN "UNI" (MP_TAC o SPEC `f:num#(int#int#int)#bool->real^(3,2)finite_sum->real`) THEN
    ASM_REWRITE_TAC[] THEN BETA_TAC THEN
    DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN ASM_REWRITE_TAC[ns_jet_bound] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[LE_REFL] THEN
    REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2; ARITH] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `open(ns_pf_phase_U5 c g us d R lab) /\
                ns_pf_phase_U5 c g us d R lab SUBSET ns_Edom c g lab` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `d:real`; `R:real`;
                  `lab:num#(int#int#int)#bool`] NS_PF_PHASE_U5_BASICS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`]
         NS_PF_PHASE_LNORM_SMOOTH) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&3 * B` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_PHASE_ITER_NORM3 THEN EXISTS_TAC `ns_pf_phase_U5 c g us d R lab` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_Edom c g lab` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `k = 1 \/ k = 2 \/ k = 3` MP_TAC THENL
     [ASM_ARITH_TAC; DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)] THEN
    NS_PF_PHASE_FB_TAC;
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&3 * B` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_PHASE_ITER_NORM3 THEN EXISTS_TAC `ns_pf_phase_U5 c g us d R lab` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_Edom c g lab` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `k = 1 \/ k = 2 \/ k = 3` MP_TAC THENL
     [ASM_ARITH_TAC; DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC)] THEN
    NS_PF_PHASE_FB_TAC;
    MP_TAC(ISPECL [`\f:real^(3,2)finite_sum->real^1.
                      norm(iterated_partial l f p) <= (&3 * (mC + &1)) * Sb`;
                   `ns_pf_phase_Bf c g us lab`; `i:num`; `j:num`] NS_PF_PHASE_INDEX_RED1) THEN
    BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[DIMINDEX_2; DIMINDEX_3; NS_PF_PHASE_FORALL_IJ] THEN BETA_TAC THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `B:real` THEN
    ASM_REWRITE_TAC[] THEN NS_PF_PHASE_FB_TAC;
    MP_TAC(ISPECL [`\f:real^(3,2)finite_sum->real^1.
                      norm(iterated_partial l f p) <= (&3 * (mC + &1)) * Sb`;
                   `ns_pf_phase_Bl c g us lab`; `i:num`; `j:num`] NS_PF_PHASE_INDEX_RED1) THEN
    BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[DIMINDEX_2; DIMINDEX_3; NS_PF_PHASE_FORALL_IJ] THEN BETA_TAC THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `B:real` THEN
    ASM_REWRITE_TAC[] THEN NS_PF_PHASE_FB_TAC;
    MP_TAC(ISPECL [`\f:real^(3,2)finite_sum->real^1.
                      norm(iterated_partial l f p) <= (&3 * (mC + &1)) * Sb`;
                   `ns_pf_phase_E c g us lab`; `i:num`; `j:num`] NS_PF_PHASE_INDEX_RED1) THEN
    BETA_TAC THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[DIMINDEX_2; NS_PF_PHASE_FORALL_IJ] THEN BETA_TAC THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `B:real` THEN
    ASM_REWRITE_TAC[] THEN NS_PF_PHASE_FB_TAC]);;

print_string "NS_PF_PHASE_F23_LOADED\n";;

(* ========================================================================= *)
(* Fragment f24: the closed label regions lie in U5 for large bands          *)
(* (NS_PF_PHASE_CL_IN_U5) and the base jets clause (D) of STRONG             *)
(* (NS_PF_PHASE_STRONG_D).                                                   *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* For large bands the closed label regions lie in the sets U5.              *)
(* ------------------------------------------------------------------------- *)

(* The pulse coordinate on [0, L_s] keeps the slope below 2 us.               *)
let NS_PF_PHASE_SLOPE_CL = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab v.
     &0 < us /\ &0 < ns_Ls c g lab /\ &0 <= v /\ v <= ns_Ls c g lab
     ==> abs(ns_lslope c g us lab v) <= &2 * us`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_lslope; REAL_ABS_MUL; NS_PF_PHASE_LSIGN; REAL_MUL_LID] THEN
  SUBGOAL_THEN `&0 <= v / ns_Ls c g lab /\ v / ns_Ls c g lab <= &1` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_LE_LDIV_EQ; REAL_MUL_LID]; ALL_TAC] THEN
  SUBGOAL_THEN `us * v / ns_Ls c g lab = us * (v / ns_Ls c g lab)` SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_MUL_ASSOC]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= us * (v / ns_Ls c g lab) /\ us * (v / ns_Ls c g lab) <= us` MP_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC]);;

let NS_PF_PHASE_CL_IN_U5 = prove
 (`!c:ns69ctx us r0.
     ns69_fixed c /\ &0 < us /\ &0 < r0
     ==> ?d R N. &0 < d /\ d < R /\
           !(g:ns69geo) lab p.
             ns69g_r0 g = r0 /\ ns_slot_system c g /\ N <= ns_lband lab /\
             ns69g_x0 g lab IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) INTER ns_active c /\
             p IN ns_Ecl c g lab /\ fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
             &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab
             ==> p IN ns_pf_phase_U5 c g us d R lab`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_E0) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `us:real`; `r0:real`] NS_PF_PHASE_PART1A) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `N1:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "A")))) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `us:real`] NS_PF_PHASE_LABEL_BS_ALL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B1:real` (X_CHOOSE_THEN `B2:real` (X_CHOOSE_THEN `NB:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "B")))))) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `L1:real` (X_CHOOSE_THEN `L2:real` (X_CHOOSE_THEN `NL:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "L"))))) o
    MATCH_MP NS_PF_PHASE_LABEL_LAM_ALL) THEN
  ABBREV_TAC `eps0 = min (&1) (B1 / &4) / (C1 + &1)` THEN
  SUBGOAL_THEN `&0 < eps0 /\ C1 * eps0 <= min (&1) (B1 / &4)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "eps0" THEN ABBREV_TAC `mm = min (&1) (B1 / &4)` THEN
    SUBGOAL_THEN `&0 < mm` ASSUME_TAC THENL [EXPAND_TAC "mm" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < C1 + &1` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(C1 + &1) * (mm / (C1 + &1)) = mm` ASSUME_TAC THENL
     [UNDISCH_TAC `&0 < C1 + &1` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= mm / (C1 + &1)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(C1 + &1) * (mm / (C1 + &1))` THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `min (ns_pf_phase_e0 c) eps0`] NS_PF_PHASE_SCALES_EV) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(X_CHOOSE_THEN `Ns:num` (LABEL_TAC "SC"))] THEN
  MAP_EVERY EXISTS_TAC [`B1 pow 2 / &8`; `(B2 * (&2 * us + &2) + &1) pow 2 + &1`;
                        `N1 + NB + NL + Ns:num`] THEN
  SUBGOAL_THEN `&0 < B1 pow 2 / &8 /\ B1 pow 2 / &8 < B1 pow 2 / &4 /\
                B1 pow 2 / &4 <= (B2 * (&2 * us + &2) + &1) pow 2` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < B1 pow 2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `B1 pow 2` THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `B2 * &1 <= B2 * (&2 * us + &2)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
  MAP_EVERY X_GEN_TAC [`g:ns69geo`; `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `N1 <= ns_lband lab /\ NB <= ns_lband lab /\ NL <= ns_lband lab /\
                Ns <= ns_lband lab` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "SC" (MP_TAC o SPEC `ns_lband lab`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69g_x0 g lab IN ns_active c` ASSUME_TAC THENL
   [UNDISCH_TAC `ns69g_x0 g lab IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) INTER ns_active c` THEN
    SIMP_TAC[IN_INTER];
    ALL_TAC] THEN
  REMOVE_THEN "A" (MP_TAC o SPECL [`g:ns69geo`; `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REMOVE_THEN "B" (MP_TAC o SPECL [`g:ns69geo`; `lab:num#(int#int#int)#bool`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "L" (MP_TAC o SPECL [`g:ns69geo`; `lab:num#(int#int#int)#bool`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PHASE_LS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN ASM_ARITH_TAC;
    STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < ns_Ls c g lab` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&2 * ns69g_r0 g * ns_bS (ns_lband lab)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`]
         NS_PF_PHASE_PTIL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  ABBREV_TAC `s = ns_lslope c g us lab (ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum)))` THEN
  SUBGOAL_THEN `abs s <= &2 * us` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN MATCH_MP_TAC NS_PF_PHASE_SLOPE_CL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `r = ns_lBs c g us lab % vector[s; ns_lK c g lab$1; ns_lK c g lab$2]:real^3` THEN
  ABBREV_TAC `n = ns_lnorm c g us lab p` THEN
  ABBREV_TAC `S = ns_bS (ns_lband lab)` THEN
  SUBGOAL_THEN `C1 / S <= min (&1) (B1 / &4)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `C1 * eps0` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(n - r:real^3) <= C1 / S` ASSUME_TAC THENL
   [MP_TAC(ISPEC `ns_lnormd c g us lab p` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= C1 / S` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs((n:real^3)$2 - (r:real^3)$2) <= C1 / S /\ abs((n:real^3)$3 - (r:real^3)$3) <= C1 / S`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM VECTOR_SUB_COMPONENT] THEN CONJ_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `norm(n - r:real^3)` THEN
    ASM_REWRITE_TAC[COMPONENT_LE_NORM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(r:real^3)$2 = ns_lBs c g us lab * ns_lK c g lab$1 /\
                (r:real^3)$3 = ns_lBs c g us lab * ns_lK c g lab$2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN REWRITE_TAC[VECTOR_MUL_COMPONENT; VECTOR_3]; ALL_TAC] THEN
  SUBGOAL_THEN `B1 pow 2 / &4 <= ns_pf_phase_tau n` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pf_phase_tau] THEN MATCH_MP_TAC NS_PF_PHASE_TAU_LOWER THEN
    MAP_EVERY EXISTS_TAC [`ns_lBs c g us lab * ns_lK c g lab$1`; `ns_lBs c g us lab * ns_lK c g lab$2`;
                          `C1 / S`; `ns_lBs c g us lab`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
    MP_TAC(ASSUME `ns_lK c g lab$1 pow 2 + ns_lK c g lab$2 pow 2 = &1`) THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(r:real^3) <= B2 * (&2 * us + &2)` ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN REWRITE_TAC[NORM_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs s + abs(ns_lK c g lab$1) + abs(ns_lK c g lab$2)` THEN CONJ_TAC THENL
     [MP_TAC(ISPEC `vector[s; ns_lK c g lab$1; ns_lK c g lab$2]:real^3` NS_PF_PHASE_NORM3_LE) THEN
      REWRITE_TAC[VECTOR_3];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(n:real^3) <= B2 * (&2 * us + &2) + &1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`n:real^3`; `r:real^3`] NORM_TRIANGLE_SUB) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_pf_phase_U5; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(SET_RULE `!s t (x:real^(3,2)finite_sum). s SUBSET t /\ x IN s ==> x IN t`) THEN
    EXISTS_TAC `ns_Ecl c g lab` THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_PHASE_ECL_EDOM THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`c:ns69ctx`; `ns69g_x0 g lab`; `fstcart(p:real^(3,2)finite_sum)`; `ns_lband lab`;
                  `ns_lbox lab`] NS_PF_PHASE_BOX_GEOM) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [UNDISCH_TAC `p IN ns_Ecl c g lab` THEN SIMP_TAC[ns_Ecl; ns_ldom; IN_ELIM_THM];
        ASM_REAL_ARITH_TAC];
      SIMP_TAC[]];
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[DOT_SQUARE_NORM] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `(B2 * (&2 * us + &2) + &1) pow 2` THEN
    CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[NORM_POS_LE]]);;

(* The base jets clause (D) of STRONG: uniform jets of F, G on cdom inter box.   *)
let NS_PF_PHASE_STRONG_D = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> ?N. !l. ALL (\i. 1 <= i /\ i <= 3) l
             ==> ?C'. !(g:ns69geo) lab x.
                   N <= ns_lband lab /\
                   ns69g_x0 g lab IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) INTER ns_active c /\
                   x IN ns_cdom (ns69_h c) /\ x IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab)
                   ==> norm(iterated_partial l (lift o ns_bF c (ns_lband lab)) x) <= C' /\
                       norm(iterated_partial l (lift o ns_bG c (ns_lband lab)) x) <= C'`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_E0) THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_pf_phase_e0 c`] NS_PF_PHASE_SCALES_EV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `N:num` (LABEL_TAC "SC")) THEN
  EXISTS_TAC `N:num` THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_PHASE_W_FG) THEN
  DISCH_THEN(MP_TAC o SPEC `LENGTH(l:num list)` o CONJUNCT2) THEN
  DISCH_THEN(X_CHOOSE_THEN `A:real` (LABEL_TAC "J")) THEN
  EXISTS_TAC `A:real` THEN
  MAP_EVERY X_GEN_TAC [`g:ns69geo`; `lab:num#(int#int#int)#bool`; `x:real^3`] THEN STRIP_TAC THEN
  USE_THEN "SC" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `N <= ns_lband lab`))) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `ns69g_x0 g lab`; `x:real^3`; `ns_lband lab`; `ns_lbox lab`]
         NS_PF_PHASE_BOX_GEOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "J" (MP_TAC o SPEC `ns_lband lab`) THEN REWRITE_TAC[ns_jet_bound] THEN
  REWRITE_TAC[o_DEF] THEN STRIP_TAC THEN CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[LE_REFL; DIMINDEX_3]);;

print_string "NS_PF_PHASE_F24_LOADED\n";;

(* ========================================================================= *)
(* Fragment f25: NS_PF_PHASE_LEMMA_7_1_STRONG: uniform constants C, c1 > 0   *)
(* before the eventual threshold; witnesses ns_pf_phase_Bf, _Bl, _E; clause  *)
(* (A) from LP, LABEL_LAM_ALL, LABEL_BS_ALL, LNORM_SMOOTH, FRAME_SMOOTH_EDOM, *)
(* BF_ORTH, BL_BF; (B) from PART1A, PART1B, PART2; (C) from STRONG_C and    *)
(* CL_IN_U5 with the family of LABEL_CONST_BOUNDS; (D) from STRONG_D.       *)
(* ========================================================================= *)

let NS_PF_PHASE_LEMMA_7_1_STRONG = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
    ns69_setup c g us
    ==> ?C c1. &0 < c1 /\
        ns_eventually_g g
          (\g'. ?(Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3)
                 (Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2)
                 (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2).
             (!lab. lab IN ns_labels c g'
                ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g' us lab) /\
                    ~(ns_lp c g' us lab = &0) /\
                    c1 <= ns_llam0 c g' lab /\ ns_llam0 c g' lab <= C /\
                    c1 <= ns_lBs c g' us lab /\ ns_lBs c g' us lab <= C /\
                    smooth_map_on (ns_cdom (ns69_h c)) (lift o ns_bF c (ns_lband lab)) /\
                    smooth_map_on (ns_cdom (ns69_h c)) (lift o ns_bG c (ns_lband lab)) /\
                    smooth_map_on (ns_Edom c g' lab) (ns_lnorm c g' us lab) /\
                    smooth_map_on (ns_Edom c g' lab) (ns_lnormd c g' us lab) /\
                    (!i j. smooth_map_on (ns_Edom c g' lab) (\p. lift(Bf lab p$i$j)) /\
                           smooth_map_on (ns_Edom c g' lab) (\p. lift(Bl lab p$i$j)) /\
                           smooth_map_on (ns_Edom c g' lab) (\p. lift(E lab p$i$j))) /\
                    (!p. p IN ns_Edom c g' lab
                         ==> Bf lab p =
                             (let n = ns_lnorm c g' us lab p
                              and mu = ns_lBs c g' us lab * ns_lc0 c g' lab *
                                       sqrt(&1 + ns_lslope c g' us lab
                                                   (ns_vcoord c g' lab (sndcart p)) pow 2) in
                              vector[vector[n$2 pow 2 + n$3 pow 2; n$2 pow 2 + n$3 pow 2];
                                     vector[--(n$1 * n$2) + mu * n$3; --(n$1 * n$2) - mu * n$3];
                                     vector[--(n$1 * n$3) - mu * n$2; --(n$1 * n$3) + mu * n$2]]:real^2^3) /\
                             transp(Bf lab p) ** ns_lnorm c g' us lab p = vec 0 /\
                             Bl lab p ** Bf lab p = mat 1 /\
                             Bl lab p **
                               (ns_Amat (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab))
                                                 (fstcart p))
                                        (ns_lnorm c g' us lab p) (ns_lnormd c g' us lab p) ** Bf lab p -
                                (lambda i j. ns_cfac (ns69_h c) (ns_lband lab) *
                                             ns_tdir ns_vt (\q. lift(Bf lab q$i$j)) p$1)) =
                             (lambda i j. if i = j
                                          then (if i = 1 then &1 else --(&1)) *
                                               ns_llam0 c g' lab /
                                               sqrt(&1 + ns_lslope c g' us lab
                                                           (ns_vcoord c g' lab (sndcart p)) pow 2)
                                          else &0) + E lab p)) /\
             (!lab p. lab IN ns_labels c g' /\ p IN ns_Ecl c g' lab /\
                      fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
                      &0 <= ns_vcoord c g' lab (sndcart p) /\
                      ns_vcoord c g' lab (sndcart p) <= ns_Ls c g' lab
                      ==> norm(ns_lnorm c g' us lab p -
                               ns_lBs c g' us lab %
                               vector[ns_lslope c g' us lab (ns_vcoord c g' lab (sndcart p));
                                      ns_lK c g' lab$1; ns_lK c g' lab$2]) +
                          norm(ns_lnormd c g' us lab p)
                          <= C / ns_bS (ns_lband lab) /\
                          abs(ns_ldamp c g' us lab p -
                              ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2 *
                              ns_lBs c g' us lab pow 2 *
                              (&1 + ns_lslope c g' us lab (ns_vcoord c g' lab (sndcart p)) pow 2))
                          <= C / ns_bS (ns_lband lab) /\
                          onorm(\v. Bf lab p ** v) <= C /\ onorm(\v. Bl lab p ** v) <= C /\
                          onorm(\v. E lab p ** v) <= C / ns_bS (ns_lband lab)) /\
             (!l. ALL (\i. 1 <= i /\ i <= 5) l
                  ==> ?C' b. !lab p i j.
                        lab IN ns_labels c g' /\ p IN ns_Ecl c g' lab /\
                        fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
                        &0 <= ns_vcoord c g' lab (sndcart p) /\
                        ns_vcoord c g' lab (sndcart p) <= ns_Ls c g' lab
                        ==> norm(iterated_partial l (ns_lnorm c g' us lab) p)
                              <= C' * ns_bS (ns_lband lab) pow b /\
                            norm(iterated_partial l (ns_lnormd c g' us lab) p)
                              <= C' * ns_bS (ns_lband lab) pow b /\
                            norm(iterated_partial l (\q. lift(Bf lab q$i$j)) p)
                              <= C' * ns_bS (ns_lband lab) pow b /\
                            norm(iterated_partial l (\q. lift(Bl lab q$i$j)) p)
                              <= C' * ns_bS (ns_lband lab) pow b /\
                            norm(iterated_partial l (\q. lift(E lab q$i$j)) p)
                              <= C' * ns_bS (ns_lband lab) pow b) /\
             (!l. ALL (\i. 1 <= i /\ i <= 3) l
                  ==> ?C'. !lab x. lab IN ns_labels c g' /\ x IN ns_cdom (ns69_h c) /\
                                   x IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab)
                                   ==> norm(iterated_partial l (lift o ns_bF c (ns_lband lab)) x) <= C' /\
                                       norm(iterated_partial l (lift o ns_bG c (ns_lband lab)) x) <= C'))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  SUBGOAL_THEN `4 <= ns69g_n0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base]; ALL_TAC] THEN
  FIRST_ASSUM(X_CHOOSE_THEN `L1:real` (X_CHOOSE_THEN `L2:real` (X_CHOOSE_THEN `NL:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "LAM"))))) o
    MATCH_MP NS_PF_PHASE_LABEL_LAM_ALL) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `us:real`] NS_PF_PHASE_LABEL_BS_ALL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B1:real` (X_CHOOSE_THEN `B2:real` (X_CHOOSE_THEN `NB:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "BS")))))) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `us:real`; `ns69g_r0 g`] NS_PF_PHASE_PART1A) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `CA:real` (X_CHOOSE_THEN `NA:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "P1A")))) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `us:real`; `ns69g_r0 g`] NS_PF_PHASE_PART1B) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `CB:real` (X_CHOOSE_THEN `NBB:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "P1B")))) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `us:real`; `ns69g_r0 g`] NS_PF_PHASE_PART2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `CF:real` (X_CHOOSE_THEN `NF:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "P2")))) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `us:real`; `ns69g_r0 g`] NS_PF_PHASE_CL_IN_U5) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` (X_CHOOSE_THEN `R:real` (X_CHOOSE_THEN `NU:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "U5")))))) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `ND:num` (LABEL_TAC "D") o MATCH_MP NS_PF_PHASE_STRONG_D) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_PHASE_LABEL_CONST_BOUNDS) THEN
  ASM_REWRITE_TAC[ns69_setup; ns_eventually_g] THEN
  DISCH_THEN(X_CHOOSE_THEN `NC:num` (LABEL_TAC "LCB")) THEN
  MAP_EVERY EXISTS_TAC [`CA + CB + CF + L2 + B2`; `min L1 B1`] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_eventually_g] THEN
  EXISTS_TAC `NL + NB + NA + NBB + NF + NU + ND + NC + ns69g_n0 g + 6` THEN
  X_GEN_TAC `n1:num` THEN DISCH_TAC THEN BETA_TAC THEN
  REMOVE_THEN "LCB" (MP_TAC o SPEC `n1:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; BETA_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cl:real` (LABEL_TAC "LCB")) THEN
  ABBREV_TAC `gg = ns69g_with_n0 g n1` THEN
  SUBGOAL_THEN `ns69g_x0 gg = ns69g_x0 g /\ ns69g_r0 gg = ns69g_r0 g /\ ns_slot_system c gg`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "gg" THEN REWRITE_TAC[NS_PF_PHASE_WITH_N0] THEN
    MATCH_MP_TAC NS_PF_PHASE_SLOT_WITH_N0 THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!lab. lab IN ns_labels c gg
          ==> n1 <= ns_lband lab /\
              ns69g_x0 gg lab IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) INTER ns_active c`
  (LABEL_TAC "LABF") THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN EXPAND_TAC "gg" THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `n1:num`; `lab:num#(int#int#int)#bool`]
           NS_PF_PHASE_LABELS_WITH_N0) THEN
    ASM_REWRITE_TAC[NS_PF_PHASE_WITH_N0] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `lab IN ns_labels c g` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `ns_geo_base c g` THEN REWRITE_TAC[ns_geo_base] THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 th))))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!lab. lab IN ns_labels c gg
          ==> 6 <= ns_lband lab /\
              L1 <= ns_llam0 c gg lab /\ ns_llam0 c gg lab <= L2 /\
              L1 <= abs(ns_lc0 c gg lab) /\ abs(ns_lc0 c gg lab) <= L2 /\
              B1 <= ns_lBs c gg us lab /\ ns_lBs c gg us lab <= B2`
  (LABEL_TAC "CONST") THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    USE_THEN "LABF" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(lab:num#(int#int#int)#bool) IN ns_labels c gg`))) THEN
    SUBGOAL_THEN `ns69g_x0 gg lab IN ns_active c` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    USE_THEN "LAM" (MP_TAC o SPECL [`gg:ns69geo`; `lab:num#(int#int#int)#bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
    USE_THEN "BS" (MP_TAC o SPECL [`gg:ns69geo`; `lab:num#(int#int#int)#bool`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`ns_pf_phase_Bf c gg us`; `ns_pf_phase_Bl c gg us`; `ns_pf_phase_E c gg us`] THEN
  SUBGOAL_THEN `&0 <= CA /\ &0 <= CB /\ &0 <= CF /\ &0 < L1 /\ L1 <= L2 /\ &0 < B1 /\ B1 <= B2`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* (A) per-label facts *)
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    USE_THEN "CONST" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(lab:num#(int#int#int)#bool) IN ns_labels c gg`))) THEN
    MP_TAC(SPECL [`c:ns69ctx`; `gg:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`]
           NS_PF_PHASE_LP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `~(ns_lBs c gg us lab * ns_lc0 c gg lab = &0)` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_ENTIRE; DE_MORGAN_THM] THEN CONJ_TAC THENL
       [MP_TAC(ASSUME `B1 <= ns_lBs c gg us lab`) THEN MP_TAC(ASSUME `&0 < B1`) THEN REAL_ARITH_TAC;
        MP_TAC(ASSUME `L1 <= abs(ns_lc0 c gg lab)`) THEN MP_TAC(ASSUME `&0 < L1`) THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    MP_TAC(SPECL [`c:ns69ctx`; `gg:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`]
           NS_PF_PHASE_LNORM_SMOOTH) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `gg:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`]
           NS_PF_PHASE_FRAME_SMOOTH_EDOM) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN `min L1 B1 <= ns_llam0 c gg lab /\ ns_llam0 c gg lab <= CA + CB + CF + L2 + B2 /\
                  min L1 B1 <= ns_lBs c gg us lab /\ ns_lBs c gg us lab <= CA + CB + CF + L2 + B2`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(ASSUME `L1 <= ns_llam0 c gg lab`) THEN MP_TAC(ASSUME `ns_llam0 c gg lab <= L2`) THEN
      MP_TAC(ASSUME `B1 <= ns_lBs c gg us lab`) THEN MP_TAC(ASSUME `ns_lBs c gg us lab <= B2`) THEN
      MP_TAC(ASSUME `&0 <= CA`) THEN MP_TAC(ASSUME `&0 <= CB`) THEN MP_TAC(ASSUME `&0 <= CF`) THEN
      MP_TAC(ASSUME `L1 <= L2`) THEN MP_TAC(ASSUME `B1 <= B2`) THEN
      MP_TAC(ASSUME `&0 < L1`) THEN MP_TAC(ASSUME `&0 < B1`) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{x:real^3 | &0 < x$1 /\ &0 < x$3}` THEN
      ASM_SIMP_TAC[NS_PF_PHASE_BF_SMOOTH] THEN REWRITE_TAC[SUBSET; ns_cdom; IN_ELIM_THM] THEN SIMP_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{x:real^3 | &0 < x$3}` THEN
      ASM_SIMP_TAC[NS_PF_PHASE_BG_SMOOTH] THEN REWRITE_TAC[SUBSET; ns_cdom; IN_ELIM_THM] THEN SIMP_TAC[];
      X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`c:ns69ctx`; `gg:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                    `p:real^(3,2)finite_sum`] NS_PF_PHASE_EDOM_NZ) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
       [REWRITE_TAC[ns_pf_phase_Bf; ns_pf_phase_bf; ns_pf_phase_tau; ns_pf_phase_mu] THEN
        CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[];
        REWRITE_TAC[ns_pf_phase_Bf; NS_PF_PHASE_BF_ORTH];
        REWRITE_TAC[ns_pf_phase_Bf; ns_pf_phase_Bl] THEN MATCH_MP_TAC NS_PF_PHASE_BL_BF THEN
        CONJ_TAC THENL
         [MP_TAC(ASSUME `&0 < ns_pf_phase_tau (ns_lnorm c gg us lab p)`) THEN REAL_ARITH_TAC;
          MATCH_MP_TAC NS_PF_PHASE_MU_NZ THEN ASM_REWRITE_TAC[]];
        REWRITE_TAC[ns_pf_phase_E; MATRIX_SUB_ADD2]]];
    (* (B) the bounds on the closed regions *)
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
    USE_THEN "LABF" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(lab:num#(int#int#int)#bool) IN ns_labels c gg`))) THEN
    REMOVE_THEN "P1A" (MP_TAC o SPECL [`gg:ns69geo`; `lab:num#(int#int#int)#bool`;
                                       `p:real^(3,2)finite_sum`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
    REMOVE_THEN "P1B" (MP_TAC o SPECL [`gg:ns69geo`; `lab:num#(int#int#int)#bool`;
                                       `p:real^(3,2)finite_sum`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
    REMOVE_THEN "P2" (MP_TAC o SPECL [`gg:ns69geo`; `lab:num#(int#int#int)#bool`;
                                      `p:real^(3,2)finite_sum`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
    SUBGOAL_THEN `&0 < ns_bS (ns_lband lab)` ASSUME_TAC THENL
     [REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
      ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `CA / ns_bS (ns_lband lab) <= (CA + CB + CF + L2 + B2) / ns_bS (ns_lband lab) /\
                  CB / ns_bS (ns_lband lab) <= (CA + CB + CF + L2 + B2) / ns_bS (ns_lband lab) /\
                  CF / ns_bS (ns_lband lab) <= (CA + CB + CF + L2 + B2) / ns_bS (ns_lband lab) /\
                  CF <= CA + CB + CF + L2 + B2`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN
      MP_TAC(ASSUME `&0 <= CA`) THEN MP_TAC(ASSUME `&0 <= CB`) THEN MP_TAC(ASSUME `&0 <= CF`) THEN
      MP_TAC(ASSUME `L1 <= L2`) THEN MP_TAC(ASSUME `B1 <= B2`) THEN
      MP_TAC(ASSUME `&0 < L1`) THEN MP_TAC(ASSUME `&0 < B1`) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN FIRST
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `CA / ns_bS (ns_lband lab)` THEN
      ASM_REWRITE_TAC[] THEN NO_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `CB / ns_bS (ns_lband lab)` THEN
      ASM_REWRITE_TAC[] THEN NO_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `CF / ns_bS (ns_lband lab)` THEN
      ASM_REWRITE_TAC[] THEN NO_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `CF:real` THEN
      ASM_REWRITE_TAC[] THEN NO_TAC];
    (* (C) polynomial jets *)
    X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `gg:ns69geo`; `us:real`; `d:real`; `R:real`;
                  `abs Cl + L2 + inv(B1 * L1)`] NS_PF_PHASE_STRONG_C) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[ns_pf_phase_fam] THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `a:num#(int#int#int)#bool` THEN DISCH_TAC THEN
      USE_THEN "CONST" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
        (ASSUME `(a:num#(int#int#int)#bool) IN ns_labels c gg`))) THEN
      USE_THEN "LCB" (fun th -> ASSUME_TAC(MATCH_MP th
        (ASSUME `(a:num#(int#int#int)#bool) IN ns_labels c gg`))) THEN
      SUBGOAL_THEN `&0 <= inv(B1 * L1) /\ abs(inv(ns_lBs c gg us a * ns_lc0 c gg a)) <= inv(B1 * L1)`
      STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[REAL_ABS_INV; REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY(ASM_ARITH_TAC THEN NO_TAC) THEN
      REWRITE_TAC[REAL_ENTIRE; DE_MORGAN_THM] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C':real` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:num` THEN
    DISCH_THEN(LABEL_TAC "SC") THEN
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`;
                         `i:num`; `j:num`] THEN STRIP_TAC THEN
    USE_THEN "LABF" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(lab:num#(int#int#int)#bool) IN ns_labels c gg`))) THEN
    USE_THEN "SC" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REMOVE_THEN "U5" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    (* (D) base jets *)
    X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
    REMOVE_THEN "D" (MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C':real` THEN DISCH_THEN(LABEL_TAC "DD") THEN
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^3`] THEN STRIP_TAC THEN
    USE_THEN "LABF" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(lab:num#(int#int#int)#bool) IN ns_labels c gg`))) THEN
    REMOVE_THEN "DD" MATCH_MP_TAC THEN EXISTS_TAC `gg:ns69geo` THEN ASM_REWRITE_TAC[] THEN
    ASM_ARITH_TAC]);;

print_string "NS_PF_PHASE_F25_LOADED\n";;

