(* ========================================================================= *)
(* Replay a trace of the development through HOL Light's kernel, checking   *)
(* the headline theorems against the human-readable statement files.  Run   *)
(* in the repository root in a session of the HOLTrace-patched HOL Light,   *)
(* WITHOUT HOLTRACE_SAVE; the trace file is $NS_TRACE.                       *)
(*                                                                           *)
(* The statement files are loaded normally first.  The replay then MATCHES  *)
(* every constant of the trace that already exists in the session: the      *)
(* kernel checks that the definition in the trace is alpha-equivalent to the *)
(* session's.  So the restored headline theorems are about exactly the      *)
(* constants defined in src/ns_statement.ml, src/ns_spacetime.ml,           *)
(* src/ns_thm11_full_statement.ml, src/ns_local_iface.ml and                *)
(* src/ns_thm31_heat_statement.ml.                                          *)
(* ========================================================================= *)

needs "100/green.ml";;
loadt "src/ns_thm11_full_statement.ml";;
loadt "src/ns_thm31_heat_statement.ml";;
Printf.printf "PRE_RESTORE cpu=%.0f axioms=%d\n%!" (Sys.time()) (List.length (axioms()));;

(* previousthms = []: HOL Light binds a few names twice (dist and the DIST_  *)
(* lemmas in realax.ml and Multivariate/vectors.ml, REAL_ABS_SIGN in real.ml *)
(* and Library/permutations.ml), so the names are compared separately below. *)
let ns_trace_file = try Sys.getenv "NS_TRACE" with Not_found -> "navier_stokes.50";;
holtrace_restore_allownew [] ns_trace_file;;
Printf.printf "RESTORED cpu=%.0f axioms=%d\n%!" (Sys.time()) (List.length (axioms()));;

let ns_chk (name,stmt) =
  let th = holtrace_restore_name2thm name in
  Printf.printf "RESTORED_CHECK %s hyps=%d concl_is_%s=%b\n%!" name (List.length (hyp th)) stmt
    (concl th = mk_const(stmt,[]));;
List.iter ns_chk ["NS_BREAKDOWN_PERIODIC","NS_BREAKDOWN_PERIODIC_STATEMENT";
                  "NS_BREAKDOWN_R3","NS_BREAKDOWN_R3_STATEMENT";
                  "NS_THEOREM_1_1","NS_THEOREM_1_1_STATEMENT";
                  "NS_THEOREM_1_1_FULL","NS_THEOREM_1_1_FULL_STATEMENT";
                  "NS_THEOREM_3_1","NS_THEOREM_3_1_STATEMENT";
                  "NS_THEOREM_3_1_HEAT","NS_THEOREM_3_1_HEAT_STATEMENT"];;

let ns_same = ref 0 and ns_diff = ref [] and ns_absent = ref 0;;
List.iter (fun (n,th) ->
    match (try Some (holtrace_restore_name2thm n) with _ -> None) with
    | None -> incr ns_absent
    | Some th' -> if equals_thm th th' then incr ns_same else ns_diff := n :: !ns_diff) !theorems;;
Printf.printf "NAME_COMPARE same=%d different=%d absent=%d\n%!" !ns_same (List.length !ns_diff) !ns_absent;;
List.iter (fun n -> Printf.printf "NAME_DIFFERENT %s\n" n) !ns_diff;;
List.iter (fun th -> print_string ("AXIOM " ^ string_of_term (concl th) ^ "\n")) (axioms());;
print_string "REPLAY_DONE\n";;
