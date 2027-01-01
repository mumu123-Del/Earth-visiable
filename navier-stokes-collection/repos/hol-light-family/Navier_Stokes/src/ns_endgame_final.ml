(* ========================================================================= *)
(* Unit ns_endgame_final: the top of the whole development.  The Theorem    *)
(* 4.6 statement NS_THEOREM_4_6X_STATEMENT (Theorem 4.6 together with the   *)
(* explicit flat weight (6.23), U(0,0) <> 0, the terminal collar (A.12) and  *)
(* the uniform analytic collar, properties that the subsequent sections use  *)
(* but that the paper's statement of Theorem 4.6 leaves implicit) implies    *)
(* Theorem 3.1, Theorem 1.1 and both Clay alternatives (C) and (D).          *)
(*                                                                           *)
(* The proofs rest on the component theorems of the Proposition 5.5 layer    *)
(* (ns_p55_asm), the Sections 6-9 layer (ns_sec69_asm) and the comparison    *)
(* lemma (nsr_closure).  The only hypothesis of the theorems proved here is  *)
(* NS_THEOREM_4_6X_STATEMENT.                                                *)
(* ========================================================================= *)

needs "src/ns_sec69_asm.ml";;
needs "src/ns_p55_asm.ml";;
needs "src/ns_endgame_m3.ml";;
needs "src/ns_endgame_c.ml";;
needs "src/ns_endgame_thm11.ml";;
needs "src/nsr_closure.ml";;
needs "src/ns_iface46x.ml";;

prioritize_real();;

type_invention_error := true;;

let NS_FIXED_FROM_THEOREM_4_6X = prove
 (`NS_THEOREM_4_6X_STATEMENT ==> ?c:ns69ctx. ns69_fixed c /\ ns_base_ext_gauge c`,
  REWRITE_TAC[NS_THEOREM_4_6X_STATEMENT; LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`h:real`; `lam:real`; `Xa:real`; `Xb:real`; `Xan:real`; `Xv:real`; `cinf:real`; `cpatch:real`;
    `p1:real`; `p2:real`; `m1:real`; `m2:real`; `Fp:real^2->real^1`; `U:real^2->real^1`;
    `Pi:real^2->real^1`; `aa:real`; `ab:real`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `lam:real`; `Xa:real`; `Xb:real`; `Xan:real`; `Xv:real`; `cinf:real`;
                 `cpatch:real`; `p1:real`; `p2:real`; `m1:real`; `m2:real`; `Fp:real^2->real^1`;
                 `U:real^2->real^1`; `Pi:real^2->real^1`] NS_P55_BASE_FIELD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Xplus:real` (X_CHOOSE_THEN `j0:real`
   (X_CHOOSE_THEN `AB:real^(3,1)finite_sum->real^3` (X_CHOOSE_THEN `BB:real^(3,1)finite_sum->real^3`
   (X_CHOOSE_THEN `pB:real^(3,1)finite_sum->real^1` (X_CHOOSE_THEN `Tth:real^(3,1)finite_sum->real^1`
   (X_CHOOSE_THEN `Tz:real^(3,1)finite_sum->real^1` (X_CHOOSE_THEN `EB:real^(3,1)finite_sum->real^3`
   STRIP_ASSUME_TAC)))))))) THEN
  EXISTS_TAC
   `(h,lam,Xa,Xb,Xan,Xv,cinf,cpatch,p1,p2,m1,m2,Fp,U,Pi,aa,ab,
     Xplus,j0,AB,BB,pB,Tth,Tz,EB):ns69ctx` THEN
  REWRITE_TAC[ns69_fixed; ns_base_ext_gauge] THEN REWRITE_TAC ns69ctx_accessors THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
  TRY(EXISTS_TAC `c0:real` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  TRY(EXISTS_TAC `Xe:real` THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  ASM_REWRITE_TAC[]);;

let NS_THEOREM_3_1_FROM_THEOREM_4_6X = prove
 (`NS_THEOREM_4_6X_STATEMENT ==> NS_THEOREM_3_1_STATEMENT`,
  DISCH_THEN(MP_TAC o MATCH_MP NS_FIXED_FROM_THEOREM_4_6X) THEN
  MATCH_ACCEPT_TAC NS_SEC69_THEOREM_3_1);;

let NS_FINAL_THEOREM_1_1 = prove
 (`NS_THEOREM_4_6X_STATEMENT ==> NS_THEOREM_1_1_STATEMENT`,
  MESON_TAC[NS_THEOREM_3_1_FROM_THEOREM_4_6X; NS_THEOREM_1_1_FROM_THEOREM_3_1]);;

let NS_FINAL_PERIODIC = prove
 (`NS_THEOREM_4_6X_STATEMENT ==> NS_BREAKDOWN_PERIODIC_STATEMENT`,
  MESON_TAC[NS_THEOREM_3_1_FROM_THEOREM_4_6X; NS_PERIODIC_BREAKDOWN_FROM_THEOREM_3_1]);;

let NS_FINAL_R3 = prove
 (`NS_THEOREM_4_6X_STATEMENT ==> NS_BREAKDOWN_R3_STATEMENT`,
  MESON_TAC[NS_THEOREM_3_1_FROM_THEOREM_4_6X; NS_R3_BREAKDOWN_FROM_THEOREM_3_1; NS_R3_COMPARISON]);;

