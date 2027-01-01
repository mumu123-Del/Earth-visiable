(* ========================================================================= *)
(* The statement audit: sanity theorems about the statement definitions, an  *)
(* independent formalization of the Clay statements and the proof that it is *)
(* equivalent to the one in src/ns_statement.ml.  Loads make.ml first.       *)
(* ========================================================================= *)

needs "make.ml";;
needs "audit/ns_statement_sanity.ml";;
needs "audit/clay_blind.ml";;
needs "audit/ns_clay_equiv.ml";;
needs "audit/ns_clay_blind_final.ml";;
