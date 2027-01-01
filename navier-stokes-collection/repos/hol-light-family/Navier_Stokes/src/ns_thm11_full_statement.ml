(* ========================================================================= *)
(* The statement of the paper's Theorem 1.1 in full (including its last      *)
(* sentence, "Consequently, there is no smooth solution ... whose kinetic    *)
(* energy is uniformly bounded"), in the notions of ns_statement.ml and      *)
(* ns_spacetime.ml.  Proved as NS_THEOREM_1_1_FULL in ns_thm11_full.ml.      *)
(* ========================================================================= *)

needs "src/ns_spacetime.ml";;

prioritize_real();;

type_invention_error := true;;

let NS_THEOREM_1_1_FULL_STATEMENT = new_definition
 `NS_THEOREM_1_1_FULL_STATEMENT <=>
  !nu. &0 < nu
       ==> ?(u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1)
            (f:real^(3,1)finite_sum->real^3) (K:real^3->bool).
             ns_blowup_candidate nu u p f K /\
             (?C. !t. &0 <= t /\ t < &1
                      ==> (\x. lift(norm(u(pastecart x (lift t))) pow 2))
                            integrable_on (:real^3) /\
                          drop(integral (:real^3)
                                 (\x. lift(norm(u(pastecart x (lift t))) pow 2)))
                          <= C) /\
             ~(?(v:real^3->real->real^3) (q:real^3->real->real).
                  ns_smooth_field v /\ ns_smooth q /\
                  ns_equations nu (ns_curry f) v q /\ (!x. v x (&0) = vec 0) /\
                  ns_bounded_energy v)`;;
