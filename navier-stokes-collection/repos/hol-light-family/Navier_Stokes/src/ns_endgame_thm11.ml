(* ========================================================================= *)
(* The paper's Theorem 1.1 (with its energy bound) from Theorem 3.1: the    *)
(* blowup candidates built from Theorem 3.1 in ns_endgame_m3.ml have         *)
(* uniformly bounded energy before time one (Lemma 10.4, ns_energy.ml).      *)
(* ========================================================================= *)

needs "src/ns_endgame_m3.ml";;
needs "src/ns_energy.ml";;

prioritize_real();;

type_invention_error := true;;

let NS_THEOREM_1_1_FROM_THEOREM_3_1 = prove
 (`NS_THEOREM_3_1_STATEMENT ==> NS_THEOREM_1_1_STATEMENT`,
  DISCH_THEN(MP_TAC o MATCH_MP NS_CANDIDATE_EXISTENCE_FROM_THEOREM_3_1) THEN
  REWRITE_TAC[NS_CANDIDATE_EXISTENCE_STATEMENT; NS_THEOREM_1_1_STATEMENT] THEN
  DISCH_TAC THEN X_GEN_TAC `nu:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `nu:real`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:real^(3,1)finite_sum->real^3`; `p:real^(3,1)finite_sum->real^1`;
                       `f:real^(3,1)finite_sum->real^3`; `K:real^3->bool`] THEN
  DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`u:real^(3,1)finite_sum->real^3`; `p:real^(3,1)finite_sum->real^1`;
                        `f:real^(3,1)finite_sum->real^3`; `K:real^3->bool`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_CANDIDATE_ENERGY_BOUND THEN
  MAP_EVERY EXISTS_TAC [`nu:real`; `p:real^(3,1)finite_sum->real^1`;
                        `f:real^(3,1)finite_sum->real^3`; `K:real^3->bool`] THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

