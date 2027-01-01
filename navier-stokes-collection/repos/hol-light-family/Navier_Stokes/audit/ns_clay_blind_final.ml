(* ========================================================================= *)
(* Unit ns_clay_blind_final: the blind formalization of the                 *)
(* Clay alternatives (C) and (D), clay_blind.ml, written independently from *)
(* Fefferman's text, as plain theorems:                                     *)
(*   CLAY_BLIND_C_PROVED : |- CLAY_BLIND_C                                   *)
(*   CLAY_BLIND_D_PROVED : |- CLAY_BLIND_D                                   *)
(* from the project's NS_BREAKDOWN_R3 and NS_BREAKDOWN_PERIODIC             *)
(* (ns_grand_final.ml) and the implications of ns_clay_equiv.ml.            *)
(* ========================================================================= *)

needs "src/ns_grand_final.ml";;
needs "audit/ns_clay_equiv.ml";;

prioritize_real();;

type_invention_error := true;;

let CLAY_BLIND_C_PROVED = prove
 (`CLAY_BLIND_C`,
  MATCH_MP_TAC NS_CLAY_C_IMPLIES_BLIND THEN ACCEPT_TAC NS_BREAKDOWN_R3);;

let CLAY_BLIND_D_PROVED = prove
 (`CLAY_BLIND_D`,
  MATCH_MP_TAC NS_CLAY_D_IMPLIES_BLIND THEN ACCEPT_TAC NS_BREAKDOWN_PERIODIC);;

