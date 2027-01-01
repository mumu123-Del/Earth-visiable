(* ========================================================================= *)
(* Clay alternative (C) from blowup candidates and the comparison lemma     *)
(* (NS_R3_COMPARISON_STATEMENT of ns_r3_iface.ml, paper Lemma 10.5):         *)
(* a global smooth solution of bounded energy with the candidate's data     *)
(* agrees with the candidate before time one (comparison on [0,t] for each  *)
(* t < 1), so it would be bounded on the compact set K x [0,1], while the   *)
(* candidate is unbounded there.                                            *)
(* ========================================================================= *)

needs "src/ns_r3_iface.ml";;
needs "src/ns_endgame_d.ml";;
needs "src/ns_endgame_m3.ml";;

prioritize_real();;

type_invention_error := true;;

let NS_ZERO_INITIAL_DECAY = prove
 (`ns_initial_decay (\x:real^3. vec 0)`,
  REWRITE_TAC[ns_initial_decay; VEC_COMPONENT] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `&0` THEN
  SIMP_TAC[NS_ITER_PARTIAL_ZERO; REAL_LE_REFL; REAL_ABS_0; real_div; REAL_MUL_LZERO]);;

let NS_R3_CANDIDATE_FACTS = prove
 (`!nu (u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1)
       (f:real^(3,1)finite_sum->real^3) K.
     ns_blowup_candidate nu u p f K
     ==> ns_smooth_field (ns_curry f) /\ ns_force_decay (ns_curry f) /\
         (!tmax. &0 <= tmax /\ tmax < &1
                 ==> (!m i. 1 <= i /\ i <= 3
                            ==> ns_regular_upto m tmax (\x t. ns_curry u x t$i)) /\
                     (!m. ns_regular_upto m tmax (ns_curry_scalar p)) /\
                     ns_equations_upto nu tmax (ns_curry f) (ns_curry u) (ns_curry_scalar p)) /\
         (!x t. &0 <= t /\ t < &1 /\ ~(x IN K)
                ==> ns_curry u x t = vec 0 /\ ns_curry_scalar p x t = &0) /\
         (!x. ns_curry u x (&0) = vec 0) /\
         ~bounded {ns_curry u x t | x IN K /\ &0 <= t /\ t < &1}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_blowup_candidate] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_BRIDGE_SMOOTH_FIELD THEN
    EXISTS_TAC `(:real^(3,1)finite_sum)` THEN ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV];
    MATCH_MP_TAC NS_FORCE_DECAY_FROM_SMOOTH_COMPACT THEN
    EXISTS_TAC `K:real^3->bool` THEN ASM_MESON_TAC[];
    X_GEN_TAC `tmax:real` THEN STRIP_TAC THEN
    MP_TAC(SPEC `tmax:real` NS_SLAB_SUBSET_BEFORE_ONE) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`m:num`; `i:num`] THEN STRIP_TAC THEN
      REWRITE_TAC[NS_BRIDGE_COMPONENT] THEN
      MATCH_MP_TAC NS_BRIDGE_REGULAR_UPTO THEN
      EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
      ASM_SIMP_TAC[NS_OPEN_BEFORE_ONE; SMOOTH_MAP_ON_LIFT_COMPONENT];
      GEN_TAC THEN MATCH_MP_TAC NS_BRIDGE_REGULAR_UPTO THEN
      EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
      ASM_SIMP_TAC[NS_OPEN_BEFORE_ONE];
      MATCH_MP_TAC NS_BRIDGE_EQUATIONS THEN
      EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
      ASM_SIMP_TAC[NS_OPEN_BEFORE_ONE; IN_ELIM_THM]];
    MAP_EVERY X_GEN_TAC [`x:real^3`; `t:real`] THEN STRIP_TAC THEN
    REWRITE_TAC[ns_curry; ns_curry_scalar] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `pastecart (x:real^3) (lift t)` o
      check (fun th -> can (find_term ((=) `t0:real`)) (concl th)) o
      check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP] THEN
    SIMP_TAC[DROP_VEC];
    X_GEN_TAC `x:real^3` THEN REWRITE_TAC[ns_curry] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `pastecart (x:real^3) (lift(&0))` o
      check (fun th -> can (find_term ((=) `t0:real`)) (concl th)) o
      check (is_forall o concl)) THEN
    REWRITE_TAC[SNDCART_PASTECART; LIFT_DROP] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [REAL_ARITH_TAC; DISJ1_TAC THEN ASM_REAL_ARITH_TAC];
      SIMP_TAC[]];
    DISCH_TAC THEN
    UNDISCH_TAC `~bounded (IMAGE (u:real^(3,1)finite_sum->real^3)
                                 {z | drop(sndcart z) < &1})` THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC BOUNDED_SUBSET THEN
    EXISTS_TAC `(vec 0:real^3) INSERT
                {ns_curry (u:real^(3,1)finite_sum->real^3) x t |
                 x IN K /\ &0 <= t /\ t < &1}` THEN
    ASM_REWRITE_TAC[BOUNDED_INSERT] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_INSERT] THEN
    X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    ASM_CASES_TAC `drop(sndcart(z:real^(3,1)finite_sum)) <= t0 \/
                   ~(fstcart(z:real^(3,1)finite_sum) IN K)` THENL
     [DISJ1_TAC THEN ASM_MESON_TAC[];
      DISJ2_TAC THEN
      MAP_EVERY EXISTS_TAC [`fstcart(z:real^(3,1)finite_sum)`;
                            `drop(sndcart(z:real^(3,1)finite_sum))`] THEN
      REWRITE_TAC[ns_curry; LIFT_DROP; PASTECART_FST_SND] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[DE_MORGAN_THM; REAL_NOT_LE]) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]]);;

let NS_R3_BREAKDOWN_FROM_CANDIDATES = prove
 (`(!nu. &0 < nu
         ==> ?(u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1)
              (f:real^(3,1)finite_sum->real^3) (K:real^3->bool).
               ns_blowup_candidate nu u p f K) /\
   NS_R3_COMPARISON_STATEMENT
   ==> NS_BREAKDOWN_R3_STATEMENT`,
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cmp")) THEN
  REWRITE_TAC[NS_BREAKDOWN_R3_STATEMENT] THEN
  X_GEN_TAC `nu:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `nu:real`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:real^(3,1)finite_sum->real^3`; `p:real^(3,1)finite_sum->real^1`;
                       `f:real^(3,1)finite_sum->real^3`; `K:real^3->bool`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `compact(K:real^3->bool)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_blowup_candidate]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_R3_CANDIDATE_FACTS) THEN
  ABBREV_TAC `U = ns_curry (u:real^(3,1)finite_sum->real^3)` THEN
  ABBREV_TAC `P = ns_curry_scalar (p:real^(3,1)finite_sum->real^1)` THEN
  ABBREV_TAC `G = ns_curry (f:real^(3,1)finite_sum->real^3)` THEN
  MAP_EVERY EXISTS_TAC [`\x:real^3. vec 0:real^3`; `G:real^3->real->real^3`] THEN
  ASM_REWRITE_TAC[NS_ZERO_SOLUTION; NS_ZERO_INITIAL_DECAY; NOT_EXISTS_THM] THEN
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

let NS_R3_BREAKDOWN_FROM_THEOREM_3_1 = prove
 (`NS_THEOREM_3_1_STATEMENT /\ NS_R3_COMPARISON_STATEMENT ==> NS_BREAKDOWN_R3_STATEMENT`,
  STRIP_TAC THEN MATCH_MP_TAC NS_R3_BREAKDOWN_FROM_CANDIDATES THEN
  ASM_REWRITE_TAC[GSYM NS_CANDIDATE_EXISTENCE_STATEMENT] THEN
  MATCH_MP_TAC NS_CANDIDATE_EXISTENCE_FROM_THEOREM_3_1 THEN ASM_REWRITE_TAC[]);;

