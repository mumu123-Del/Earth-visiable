(* ========================================================================= *)
(* Load the development and the statement audit, and print the audit        *)
(* results: the independent formalization of Clay (C) and (D) is proved and *)
(* equivalent to src/ns_statement.ml, and the 24 sanity theorems hold, all   *)
(* without hypotheses and from HOL Light's three standard axioms only.       *)
(* ========================================================================= *)

loadt "audit/make.ml";;

CLAY_BLIND_C_PROVED;;
CLAY_BLIND_D_PROVED;;
NS_CLAY_C_EQUIV_BLIND;;
NS_CLAY_D_EQUIV_BLIND;;

Printf.printf "CLAY_BLIND_C_PROVED    hypotheses %d  conclusion is CLAY_BLIND_C: %b\n"
  (List.length (hyp CLAY_BLIND_C_PROVED)) (concl CLAY_BLIND_C_PROVED = `CLAY_BLIND_C`);;
Printf.printf "CLAY_BLIND_D_PROVED    hypotheses %d  conclusion is CLAY_BLIND_D: %b\n"
  (List.length (hyp CLAY_BLIND_D_PROVED)) (concl CLAY_BLIND_D_PROVED = `CLAY_BLIND_D`);;
Printf.printf "NS_CLAY_C_EQUIV_BLIND  hypotheses %d  conclusion: %b\n"
  (List.length (hyp NS_CLAY_C_EQUIV_BLIND))
  (concl NS_CLAY_C_EQUIV_BLIND = `NS_BREAKDOWN_R3_STATEMENT <=> CLAY_BLIND_C`);;
Printf.printf "NS_CLAY_D_EQUIV_BLIND  hypotheses %d  conclusion: %b\n"
  (List.length (hyp NS_CLAY_D_EQUIV_BLIND))
  (concl NS_CLAY_D_EQUIV_BLIND = `NS_BREAKDOWN_PERIODIC_STATEMENT <=> CLAY_BLIND_D`);;

let ns_sanity =
  ["NS_SANITY_ZERO_SOLVES_R3", NS_SANITY_ZERO_SOLVES_R3;
   "NS_SANITY_ZERO_SOLVES_PERIODIC", NS_SANITY_ZERO_SOLVES_PERIODIC;
   "NS_SANITY_TAYLOR_GREEN", NS_SANITY_TAYLOR_GREEN;
   "NS_SANITY_TG_WRONG_PRESSURE", NS_SANITY_TG_WRONG_PRESSURE;
   "NS_SANITY_TG_ANTIVISCOUS", NS_SANITY_TG_ANTIVISCOUS;
   "NS_SANITY_ENERGY_TEETH", NS_SANITY_ENERGY_TEETH;
   "NS_SANITY_DECAY_TEETH", NS_SANITY_DECAY_TEETH;
   "NS_SANITY_SMOOTH_TEETH", NS_SANITY_SMOOTH_TEETH;
   "NS_SANITY_EQUATIONS_TEETH", NS_SANITY_EQUATIONS_TEETH;
   "NS_SANITY_BLOWUP_MEANING", NS_SANITY_BLOWUP_MEANING;
   "NS_SANITY_FORCE_SUPPORT", NS_SANITY_FORCE_SUPPORT;
   "NS_SANITY_FULL_NOT_VACUOUS", NS_SANITY_FULL_NOT_VACUOUS;
   "NS_SANITY_ERRATUM_BITES", NS_SANITY_ERRATUM_BITES;
   "NS_SANITY_FORCED_R3", NS_SANITY_FORCED_R3;
   "NS_SANITY_FORCED_R3_CLASS", NS_SANITY_FORCED_R3_CLASS;
   "NS_SANITY_FORCE_MUST_ACT", NS_SANITY_FORCE_MUST_ACT;
   "NS_SANITY_NEGATIVE_TIMES_IRRELEVANT", NS_SANITY_NEGATIVE_TIMES_IRRELEVANT;
   "NS_SANITY_STEP_SMOOTH", NS_SANITY_STEP_SMOOTH;
   "NS_SANITY_INDICES", NS_SANITY_INDICES;
   "NS_SANITY_ENERGY_MORE", NS_SANITY_ENERGY_MORE;
   "NS_SANITY_SMOOTH_MORE", NS_SANITY_SMOOTH_MORE;
   "NS_SANITY_DECAY_MORE", NS_SANITY_DECAY_MORE;
   "NS_SANITY_INDEX_BRIDGE", NS_SANITY_INDEX_BRIDGE;
   "NS_SANITY_PRESSURE_SHIFT", NS_SANITY_PRESSURE_SHIFT];;

List.iter (fun (n,th) -> Printf.printf "%-38s hypotheses %d\n" n (List.length (hyp th))) ns_sanity;;
Printf.printf "SANITY_THEOREMS %d\n" (List.length ns_sanity);;
Printf.printf "AXIOMS_COUNT %d\n" (List.length (axioms()));;
List.iter (fun th -> print_string ("AXIOM " ^ string_of_term (concl th) ^ "\n")) (axioms());;
print_string "NAVIER_STOKES_AUDIT_CHECK_DONE\n";;
