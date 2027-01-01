(* ========================================================================= *)
(* Unit ns_grand_final: the top of the development.  The Clay alternatives   *)
(* (D) (torus) and (C) (R^3), and Theorems 1.1 and 3.1 of the paper (see     *)
(* ns_thm11_full.ml and ns_thm31_heat.ml for their complete forms):          *)
(*   NS_BREAKDOWN_PERIODIC : |- NS_BREAKDOWN_PERIODIC_STATEMENT              *)
(*   NS_BREAKDOWN_R3       : |- NS_BREAKDOWN_R3_STATEMENT                    *)
(*   NS_THEOREM_1_1        : |- NS_THEOREM_1_1_STATEMENT                     *)
(*   NS_THEOREM_3_1        : |- NS_THEOREM_3_1_STATEMENT                     *)
(* from NS_BP46_THEOREM_4_6X (Theorem 4.6, ns_t46_asm.ml) and the            *)
(* implications of ns_endgame_final.ml.                                      *)
(* ========================================================================= *)

needs "src/ns_t46_asm.ml";;
needs "src/ns_endgame_final.ml";;

prioritize_real();;

type_invention_error := true;;

let NS_BREAKDOWN_PERIODIC = prove
 (`NS_BREAKDOWN_PERIODIC_STATEMENT`,
  MATCH_MP_TAC NS_FINAL_PERIODIC THEN ACCEPT_TAC NS_BP46_THEOREM_4_6X);;

let NS_BREAKDOWN_R3 = prove
 (`NS_BREAKDOWN_R3_STATEMENT`,
  MATCH_MP_TAC NS_FINAL_R3 THEN ACCEPT_TAC NS_BP46_THEOREM_4_6X);;

let NS_THEOREM_1_1 = prove
 (`NS_THEOREM_1_1_STATEMENT`,
  MATCH_MP_TAC NS_FINAL_THEOREM_1_1 THEN ACCEPT_TAC NS_BP46_THEOREM_4_6X);;

let NS_THEOREM_3_1 = prove
 (`NS_THEOREM_3_1_STATEMENT`,
  MATCH_MP_TAC NS_THEOREM_3_1_FROM_THEOREM_4_6X THEN ACCEPT_TAC NS_BP46_THEOREM_4_6X);;
