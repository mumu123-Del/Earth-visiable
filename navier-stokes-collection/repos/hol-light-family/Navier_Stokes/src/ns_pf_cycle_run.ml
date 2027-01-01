(* ========================================================================= *)
(* Unit ns_pf_cycle_run: the core of the correction cycle (Props 9.5-9.6),   *)
(* NS_PF_CYCLE_CORE, assembled from the five step theorems                   *)
(* NS_PF_STEP_INIT and NS_PF_STEP_1 ... NS_PF_STEP_4, and NS_PROP_9_5_RUN.   *)
(* ========================================================================= *)

needs "src/ns_pf_step_init.ml";;
needs "src/ns_pf_step1.ml";;
needs "src/ns_pf_step2.ml";;
needs "src/ns_pf_step3.ml";;
needs "src/ns_pf_step4.ml";;

prioritize_real();;

type_invention_error := true;;

let NS_PF_CYCLE_CORE =
  MP NS_PF_CORE_FROM_FIVE
     (CONJ NS_PF_STEP_INIT (CONJ NS_PF_STEP_1 (CONJ NS_PF_STEP_2 (CONJ NS_PF_STEP_3 NS_PF_STEP_4))));;

let NS_PROP_9_5_RUN = MP NS_PF_CYCLE_RUN_FROM_CORE NS_PF_CYCLE_CORE;;
