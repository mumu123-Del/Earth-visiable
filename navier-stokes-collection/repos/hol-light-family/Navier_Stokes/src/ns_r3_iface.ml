(* ========================================================================= *)
(* The statement of the comparison lemma on R^3 with unrestricted            *)
(* pressure (paper Lemma 10.5; Lean NavierStokesR3.WholeSpaceUniqueness.    *)
(* classical_uniqueness_on_Icc).  Stated in the classical notions of        *)
(* ns_statement / ns_spacetime, at any positive viscosity.                  *)
(*                                                                           *)
(* (u1,p1) is the reference solution: C-infinity up to the closed slab      *)
(* R^3 x [0,tmax] and vanishing outside a fixed compact set K.  (u2,p2) is  *)
(* any C-infinity solution with the same force and initial value whose      *)
(* spatial L2 norm is bounded on [0,tmax]; nothing is assumed about the     *)
(* growth of p2 or of the derivatives of u2 at spatial infinity.            *)
(* ========================================================================= *)

needs "src/ns_spacetime.ml";;

prioritize_real();;

type_invention_error := true;;

let NS_R3_COMPARISON_STATEMENT = new_definition
 `NS_R3_COMPARISON_STATEMENT <=>
  !nu tmax (f:real^3->real->real^3) (u1:real^3->real->real^3) (p1:real^3->real->real)
         (u2:real^3->real->real^3) (p2:real^3->real->real) (K:real^3->bool) M.
     &0 < nu /\ &0 <= tmax /\ compact K /\
     (!m i. 1 <= i /\ i <= 3
            ==> ns_regular_upto m tmax (\x t. u1 x t$i) /\
                ns_regular_upto m tmax (\x t. u2 x t$i)) /\
     (!m. ns_regular_upto m tmax p1 /\ ns_regular_upto m tmax p2) /\
     ns_equations_upto nu tmax f u1 p1 /\ ns_equations_upto nu tmax f u2 p2 /\
     (!x t. &0 <= t /\ t <= tmax /\ ~(x IN K) ==> u1 x t = vec 0 /\ p1 x t = &0) /\
     (!t. &0 <= t /\ t <= tmax
          ==> (\x. lift(norm(u2 x t) pow 2)) integrable_on (:real^3) /\
              drop(integral (:real^3) (\x. lift(norm(u2 x t) pow 2))) <= M) /\
     (!x. u1 x (&0) = u2 x (&0))
     ==> !x t. &0 <= t /\ t <= tmax ==> u1 x t = u2 x t`;;

