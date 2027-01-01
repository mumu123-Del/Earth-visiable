(* ========================================================================= *)
(* Load the development and print its main results.  Each headline theorem  *)
(* must have no hypotheses and conclude exactly its statement constant, and *)
(* the only axioms must be HOL Light's three standard ones (ETA_AX,         *)
(* SELECT_AX, INFINITY_AX).                                                  *)
(* ========================================================================= *)

loadt "make.ml";;

NS_BREAKDOWN_PERIODIC;;
NS_BREAKDOWN_R3;;
NS_THEOREM_1_1_FULL;;
NS_THEOREM_1_1;;
NS_THEOREM_3_1_HEAT;;
NS_THEOREM_3_1;;
NS_HEAT_SWIRL_PDE;;

let ns_check (name,th,stmt) =
  Printf.printf "%-22s hypotheses %d  conclusion is %s: %b\n"
    name (List.length (hyp th)) stmt (concl th = mk_const(stmt,[]));;

List.iter ns_check
  ["NS_BREAKDOWN_PERIODIC", NS_BREAKDOWN_PERIODIC, "NS_BREAKDOWN_PERIODIC_STATEMENT";
   "NS_BREAKDOWN_R3", NS_BREAKDOWN_R3, "NS_BREAKDOWN_R3_STATEMENT";
   "NS_THEOREM_1_1_FULL", NS_THEOREM_1_1_FULL, "NS_THEOREM_1_1_FULL_STATEMENT";
   "NS_THEOREM_1_1", NS_THEOREM_1_1, "NS_THEOREM_1_1_STATEMENT";
   "NS_THEOREM_3_1_HEAT", NS_THEOREM_3_1_HEAT, "NS_THEOREM_3_1_HEAT_STATEMENT";
   "NS_THEOREM_3_1", NS_THEOREM_3_1, "NS_THEOREM_3_1_STATEMENT"];;

Printf.printf "NS_HEAT_SWIRL_PDE      hypotheses %d\n" (List.length (hyp NS_HEAT_SWIRL_PDE));;
Printf.printf "AXIOMS_COUNT %d\n" (List.length (axioms()));;
List.iter (fun th -> print_string ("AXIOM " ^ string_of_term (concl th) ^ "\n")) (axioms());;
print_string "NAVIER_STOKES_CHECK_DONE\n";;
