(* ========================================================================= *)
(* Unit ns_thm11_full: the paper's Theorem 1.1 in full, including its last   *)
(* sentence:                                                                 *)
(*   NS_THEOREM_1_1_FULL : |- NS_THEOREM_1_1_FULL_STATEMENT                  *)
(* from NS_THEOREM_1_1 (ns_grand_final.ml), the comparison lemma             *)
(* NS_R3_COMPARISON (paper Lemma 10.5, nsr_closure.ml) and                   *)
(* NS_THEOREM_1_1_FULL_FROM_PARTS (ns_thm11_full_impl.ml).                   *)
(* ========================================================================= *)

needs "src/ns_grand_final.ml";;
needs "src/ns_thm11_full_impl.ml";;

prioritize_real();;

type_invention_error := true;;

let NS_THEOREM_1_1_FULL = prove
 (`NS_THEOREM_1_1_FULL_STATEMENT`,
  MATCH_MP_TAC NS_THEOREM_1_1_FULL_FROM_PARTS THEN
  REWRITE_TAC[NS_THEOREM_1_1; NS_R3_COMPARISON]);;

