(* ========================================================================= *)
(* Trace the whole development with HOLTrace (holtrace-save mode).  Run in  *)
(* the repository root, in a HOL Light session started from a HOLTrace-     *)
(* patched HOL Light with HOLTRACE_SAVE set to the output file; see         *)
(* holtrace/README.md or holtrace/run_holtrace.sh.                          *)
(* ========================================================================= *)

needs "100/green.ml";;
Printf.printf "LIBRARY_DONE cpu=%.0f\n%!" (Sys.time());;
loadt "make.ml";;
Printf.printf "DEVELOPMENT_DONE cpu=%.0f\n%!" (Sys.time());;

(* Name every theorem bound in the session, then the headline theorems.     *)
needs "update_database.ml";;
update_database();;
Printf.printf "THEOREMS_LISTED %d\n" (List.length !theorems);;
let ns_name_fail = ref 0;;
List.iter (fun p -> try holtrace_nameonethm p with Failure _ -> incr ns_name_fail) (List.rev !theorems);;
Printf.printf "NAMES_FAILED %d\n" !ns_name_fail;;
holtrace_nameonethm ("NS_BREAKDOWN_PERIODIC", NS_BREAKDOWN_PERIODIC);;
holtrace_nameonethm ("NS_BREAKDOWN_R3", NS_BREAKDOWN_R3);;
holtrace_nameonethm ("NS_THEOREM_1_1", NS_THEOREM_1_1);;
holtrace_nameonethm ("NS_THEOREM_1_1_FULL", NS_THEOREM_1_1_FULL);;
holtrace_nameonethm ("NS_THEOREM_3_1", NS_THEOREM_3_1);;
holtrace_nameonethm ("NS_THEOREM_3_1_HEAT", NS_THEOREM_3_1_HEAT);;
holtrace_stop();;
Printf.printf "AXIOMS_COUNT %d\n" (List.length (axioms()));;
Printf.printf "TRACE_DONE cpu=%.0f\n%!" (Sys.time());;
