(* ========================================================================= *)
(* Unit ns_thm11_full_impl: the last sentence of the paper's Theorem 1.1     *)
(* ("Consequently, there is no smooth solution (u, P) on R^3 x [0, oo) with  *)
(* the same force and initial datum whose kinetic energy is uniformly        *)
(* bounded"), derived for EVERY blowup candidate from the comparison lemma   *)
(* (paper Lemma 10.5, NS_R3_COMPARISON_STATEMENT).  The statement            *)
(* NS_THEOREM_1_1_FULL_STATEMENT is in ns_thm11_full_statement.ml.           *)
(* ========================================================================= *)

needs "src/ns_endgame_c.ml";;

needs "src/ns_thm11_full_statement.ml";;

prioritize_real();;

type_invention_error := true;;



let NS_THM11F_NO_GLOBAL = prove
 (`NS_R3_COMPARISON_STATEMENT
   ==> !nu (u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1)
          (f:real^(3,1)finite_sum->real^3) (K:real^3->bool).
          &0 < nu /\ ns_blowup_candidate nu u p f K
          ==> ~(?(v:real^3->real->real^3) (q:real^3->real->real).
                   ns_smooth_field v /\ ns_smooth q /\
                   ns_equations nu (ns_curry f) v q /\ (!x. v x (&0) = vec 0) /\
                   ns_bounded_energy v)`,
  DISCH_THEN(LABEL_TAC "cmp") THEN
  MAP_EVERY X_GEN_TAC [`nu:real`; `u:real^(3,1)finite_sum->real^3`; `p:real^(3,1)finite_sum->real^1`;
                       `f:real^(3,1)finite_sum->real^3`; `K:real^3->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `compact(K:real^3->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_blowup_candidate]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_R3_CANDIDATE_FACTS) THEN
  ABBREV_TAC `U = ns_curry (u:real^(3,1)finite_sum->real^3)` THEN
  ABBREV_TAC `P = ns_curry_scalar (p:real^(3,1)finite_sum->real^1)` THEN
  ABBREV_TAC `G = ns_curry (f:real^(3,1)finite_sum->real^3)` THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`v:real^3->real->real^3`; `q:real^3->real->real`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `C:real` o REWRITE_RULE[ns_bounded_energy]) THEN
  SUBGOAL_THEN `!x t. &0 <= t /\ t < &1 ==> (v:real^3->real->real^3) x t = U x t`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:real^3`; `t:real`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:real` o
      check (fun th -> can (find_term ((=) `tmax:real`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    RULE_ASSUM_TAC(REWRITE_RULE[ns_smooth_field]) THEN
    USE_THEN "cmp" (MP_TAC o SPECL
      [`nu:real`; `t:real`; `G:real^3->real->real^3`;
       `U:real^3->real->real^3`; `P:real^3->real->real`;
       `v:real^3->real->real^3`; `q:real^3->real->real`; `K:real^3->bool`; `C:real`] o
      REWRITE_RULE[NS_R3_COMPARISON_STATEMENT]) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        REPEAT STRIP_TAC THENL
         [ASM_SIMP_TAC[];
          MATCH_MP_TAC NS_SMOOTH_IMP_REGULAR_UPTO THEN ASM_SIMP_TAC[]];
        GEN_TAC THEN CONJ_TAC THENL
         [ASM_REWRITE_TAC[];
          MATCH_MP_TAC NS_SMOOTH_IMP_REGULAR_UPTO THEN ASM_REWRITE_TAC[]];
        ASM_REWRITE_TAC[];
        ASM_MESON_TAC[NS_EQUATIONS_UPTO];
        REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
        X_GEN_TAC `s:real` THEN STRIP_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `s:real` o
          check (fun th -> can (find_term ((=) `C:real`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN MESON_TAC[REAL_LT_IMP_LE];
        ASM_REWRITE_TAC[]];
      DISCH_THEN(MP_TAC o SPECL [`x:real^3`; `t:real`]) THEN
      ASM_REWRITE_TAC[REAL_LE_REFL] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z:real^(3,1)finite_sum. (v:real^3->real->real^3) (fstcart z) (drop(sndcart z)))
    continuous_on {z | &0 <= drop(sndcart z)}`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[CONTINUOUS_ON_COMPONENTWISE_LIFT] THEN
    REWRITE_TAC[DIMINDEX_3] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    UNDISCH_TAC `ns_smooth_field (v:real^3->real->real^3)` THEN
    REWRITE_TAC[ns_smooth_field; ns_smooth] THEN
    DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `[]:num list`) THEN
    REWRITE_TAC[ALL; ns_iter_partial; o_DEF] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `bounded (IMAGE (\z:real^(3,1)finite_sum. (v:real^3->real->real^3) (fstcart z) (drop(sndcart z)))
                   ((K:real^3->bool) PCROSS interval[vec 0:real^1,vec 1]))`
  MP_TAC THENL
   [MATCH_MP_TAC COMPACT_IMP_BOUNDED THEN MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
    ASM_SIMP_TAC[COMPACT_PCROSS; COMPACT_INTERVAL] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] CONTINUOUS_ON_SUBSET)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_PCROSS; IN_ELIM_THM; SNDCART_PASTECART] THEN
    SIMP_TAC[IN_INTERVAL_1; DROP_VEC];
    ALL_TAC] THEN
  UNDISCH_TAC `~bounded {(U:real^3->real->real^3) x t | x IN K /\ &0 <= t /\ t < &1}` THEN
  REWRITE_TAC[CONTRAPOS_THM] THEN MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] BOUNDED_SUBSET) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `w:real^3` THEN
  DISCH_THEN(X_CHOOSE_THEN `y:real^3` (X_CHOOSE_THEN `s:real` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `pastecart (y:real^3) (lift s)` THEN
  ASM_SIMP_TAC[PASTECART_IN_PCROSS; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP;
               IN_INTERVAL_1; DROP_VEC; REAL_LT_IMP_LE]);;

let NS_THEOREM_1_1_FULL_FROM_PARTS = prove
 (`NS_THEOREM_1_1_STATEMENT /\ NS_R3_COMPARISON_STATEMENT ==> NS_THEOREM_1_1_FULL_STATEMENT`,
  REWRITE_TAC[NS_THEOREM_1_1_STATEMENT; NS_THEOREM_1_1_FULL_STATEMENT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "t11") (LABEL_TAC "cmp")) THEN
  X_GEN_TAC `nu:real` THEN DISCH_TAC THEN
  REMOVE_THEN "t11" (MP_TAC o SPEC `nu:real`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:real^(3,1)finite_sum->real^3`; `p:real^(3,1)finite_sum->real^1`;
                       `f:real^(3,1)finite_sum->real^3`; `K:real^3->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_TAC `C:real`)) THEN
  MAP_EVERY EXISTS_TAC [`u:real^(3,1)finite_sum->real^3`; `p:real^(3,1)finite_sum->real^1`;
                        `f:real^(3,1)finite_sum->real^3`; `K:real^3->bool`] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    EXISTS_TAC `C:real` THEN ASM_REWRITE_TAC[];
    USE_THEN "cmp" (MP_TAC o MATCH_MP NS_THM11F_NO_GLOBAL) THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`u:real^(3,1)finite_sum->real^3`; `p:real^(3,1)finite_sum->real^1`;
                          `K:real^3->bool`] THEN
    ASM_REWRITE_TAC[]]);;

print_string "NS_THM11_FULL_IMPL_LOADED\n";;

