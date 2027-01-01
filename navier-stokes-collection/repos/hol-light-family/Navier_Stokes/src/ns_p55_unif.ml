(* ========================================================================= *)
(* Unit ns_p55_unif: the uniformity predicate of the inner profiles,         *)
(* identical to the definition in ns_p55_l52, so that Lemma 5.1 can export   *)
(* it: Lemma 5.2 needs this parameter regularity of the profiles of Lemma    *)
(* 5.1, so the interface of Prop 5.5 carries it.  Loading both this unit and *)
(* ns_p55_l52 is a benign redefinition.                                      *)
(* ========================================================================= *)

needs "src/ns_p55_base.ml";;

prioritize_real();;

type_invention_error := true;;

let ns_p55l52_unif = new_definition
 `ns_p55l52_unif a (Fi:num->real^2->real^1) (Ui:num->real^2->real^1) <=>
    !n. 1 <= n
        ==> (?d. &0 < d /\
                 smooth_map_on {w:real^2 | --d < w$1 /\ w$1 < a pow 2 /\ abs(w$2) < &1} (Fi n) /\
                 smooth_map_on {w:real^2 | --d < w$1 /\ w$1 < a pow 2 /\ abs(w$2) < &1} (Ui n)) /\
            (!l. ALL (\i. 1 <= i /\ i <= 2) l
                 ==> ?M. !w. &0 <= w$1 /\ w$1 < a pow 2 /\ abs(w$2) < &1
                             ==> norm(iterated_partial l (Fi n) w) <= M /\
                                 norm(iterated_partial l (Ui n) w) <= M)`;;

