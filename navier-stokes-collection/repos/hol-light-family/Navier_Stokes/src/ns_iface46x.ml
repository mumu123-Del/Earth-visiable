(* ========================================================================= *)
(* Unit ns_iface46x: the extended statement of Theorem 4.6.                  *)
(* NS_THEOREM_4_6X_STATEMENT is the statement ns_leading_profiles            *)
(* (ns_profiles.ml) of Theorem 4.6 together with four properties of the      *)
(* leading profiles that Sections 5 to 9 use but that the printed            *)
(* Theorem 4.6 does not list: U(0,0) <> 0, the terminal collar (A.12)        *)
(* (ns_p55_terminal), the uniform analytic collar (ns_p55_uniform_collar)    *)
(* and the explicit flat weight (6.23). The paper's own proofs of            *)
(* Theorem 4.6 supply all four. ns_delta and ns_flatw are verbatim copies    *)
(* of the definitions in ns_sec69_base.ml (identical redefinitions are       *)
(* accepted by HOL). NS_THEOREM_4_6X_IMP_4_6: the extended statement implies *)
(* the statement of Theorem 4.6.                                             *)
(* ========================================================================= *)

needs "src/ns_profiles.ml";;
needs "src/ns_p55_base.ml";;

prioritize_real();;

type_invention_error := true;;

let ns_delta = new_definition
 `ns_delta Xa Xb X = min (&1) (min (log(X / Xa)) (log(Xb / X)))`;;

let ns_flatw = new_definition
 `ns_flatw aa ab Xa Xb X =
    if Xa < X /\ X < Xb then exp(--(aa / log(X / Xa) pow 2) - ab / log(Xb / X) pow 2) else &0`;;

let NS_THEOREM_4_6X_STATEMENT = new_definition
 `NS_THEOREM_4_6X_STATEMENT <=>
  ?h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
   (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1) aa ab.
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\
     ~(ns_pv U (&0) (&0) = &0) /\
     ns_p55_terminal h Xa Xb cinf Fp U Pi /\
     ns_p55_uniform_collar h Xan Fp U Pi /\
     &0 < aa /\ &0 < ab /\
     (?c0. &0 < c0 /\
           !X eta. Xa < X /\ X < Xb /\ abs eta < &1
                   ==> c0 * ns_flatw aa ab Xa Xb X <=
                       sqrt(ns_profT0th h Fp U X eta pow 2 +
                            ns_profT0z h Fp U Pi X eta pow 2)) /\
     (!l. ALL (\i. 1 <= i /\ i <= 2) l
          ==> ?C m. !X eta. Xa < X /\ X < Xb /\ abs eta < &1
                    ==> norm(iterated_partial l
                               (\w:real^2. vector[ns_profT0th h Fp U (w$1) (w$2);
                                                  ns_profT0z h Fp U Pi (w$1) (w$2)]:real^2)
                               (vector[X; eta]))
                        <= C * ns_flatw aa ab Xa Xb X * inv(ns_delta Xa Xb X) pow m)`;;


let NS_THEOREM_4_6X_IMP_4_6 = prove
 (`NS_THEOREM_4_6X_STATEMENT ==> NS_THEOREM_4_6_STATEMENT`,
  REWRITE_TAC[NS_THEOREM_4_6X_STATEMENT; NS_THEOREM_4_6_STATEMENT] THEN MESON_TAC[]);;

