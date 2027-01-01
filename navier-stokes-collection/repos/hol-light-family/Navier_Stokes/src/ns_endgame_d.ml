(* ========================================================================= *)
(* Theorem 1.1 ==> Clay alternative (D): rescale a blowup candidate into     *)
(* the unit cube, periodize it, and compare any periodic classical solution *)
(* with it by energy uniqueness (paper, Corollary 10.6).                     *)
(* ========================================================================= *)

needs "src/ns_spacetime.ml";;
needs "src/ns_smooth_elem.ml";;
needs "src/ns_bridge.ml";;
needs "src/ns_scaling.ml";;
needs "src/ns_periodic_uniq.ml";;

prioritize_real();;

type_invention_error := true;;

let NS_CANDIDATE_IN_CUBE = prove
 (`!nu (u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1)
       (f:real^(3,1)finite_sum->real^3) K.
     ns_blowup_candidate nu u p f K
     ==> ?(u':real^(3,1)finite_sum->real^3) (p':real^(3,1)finite_sum->real^1)
          (f':real^(3,1)finite_sum->real^3) K'.
           ns_blowup_candidate nu u' p' f' K' /\
           (!x. x IN K' ==> !i. 1 <= i /\ i <= 3 ==> abs(x$i) < &1 / &2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?B. &0 < B /\ !x:real^3. x IN K ==> norm x <= B` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM BOUNDED_POS] THEN MATCH_MP_TAC COMPACT_IMP_BOUNDED THEN
    ASM_MESON_TAC[ns_blowup_candidate];
    ALL_TAC] THEN
  ABBREV_TAC `lam = &2 * B + &2` THEN
  SUBGOAL_THEN `&1 <= lam` ASSUME_TAC THENL [EXPAND_TAC "lam" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`nu:real`; `u:real^(3,1)finite_sum->real^3`; `p:real^(3,1)finite_sum->real^1`;
                 `f:real^(3,1)finite_sum->real^3`; `K:real^3->bool`; `lam:real`; `lam pow 2`]
         NS_CANDIDATE_AFFINE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `lam:real` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_POW_2] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `nu * lam pow 2 / lam pow 2 = nu` SUBST1_TAC THENL
   [MATCH_MP_TAC(REAL_FIELD `~(l = &0) ==> nu * l / l = nu`) THEN
    REWRITE_TAC[REAL_POW_EQ_0] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`\z. (lam pow 2 / lam) % (u:real^(3,1)finite_sum->real^3)(ns_affine_map lam (lam pow 2) (&1 - lam pow 2) z)`;
    `\z. (lam pow 2 pow 2 / lam pow 2) % (p:real^(3,1)finite_sum->real^1)(ns_affine_map lam (lam pow 2) (&1 - lam pow 2) z)`;
    `\z. (lam pow 2 pow 2 / lam) % (f:real^(3,1)finite_sum->real^3)(ns_affine_map lam (lam pow 2) (&1 - lam pow 2) z)`;
    `IMAGE (\x:real^3. inv lam % x) K`] THEN
  ASM_REWRITE_TAC[FORALL_IN_IMAGE] THEN
  X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `norm(inv lam % y:real^3)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[COMPONENT_LE_NORM];
    REWRITE_TAC[NORM_MUL; REAL_ABS_INV] THEN
    SUBGOAL_THEN `abs lam = lam` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `inv lam * B` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC;
      ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
      SUBGOAL_THEN `&0 < lam` (fun th -> SIMP_TAC[REAL_LT_LDIV_EQ; th]) THENL
       [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]]]);;

let NS_OPEN_BEFORE_ONE = prove
 (`open {z:real^(3,1)finite_sum | drop(sndcart z) < &1}`,
  MP_TAC(ISPECL [`pastecart (vec 0:real^3) (lift(&1))`; `&1`] OPEN_HALFSPACE_LT) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN
  ONCE_REWRITE_TAC[GSYM PASTECART_FST_SND] THEN
  REWRITE_TAC[DOT_PASTECART; FSTCART_PASTECART; SNDCART_PASTECART; DOT_LZERO;
              REAL_ADD_LID; DOT_1; LIFT_DROP; DROP_VEC] THEN
  REWRITE_TAC[GSYM drop; LIFT_DROP; REAL_MUL_LID]);;

let NS_SLAB_SUBSET_BEFORE_ONE = prove
 (`!tmax. tmax < &1
          ==> {z:real^(3,1)finite_sum | &0 <= drop(sndcart z) /\ drop(sndcart z) <= tmax}
              SUBSET {z | drop(sndcart z) < &1}`,
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REAL_ARITH_TAC);;

let NS_PERIODIZED_FORCE_FACTS = prove
 (`!nu (u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1)
       (f:real^(3,1)finite_sum->real^3) K.
     ns_blowup_candidate nu u p f K /\
     (!x. x IN K ==> !i. 1 <= i /\ i <= 3 ==> abs(x$i) < &1 / &2)
     ==> ns_smooth_field (ns_curry (ns_periodize f)) /\
         (!x t j. 1 <= j /\ j <= 3 /\ &0 <= t
                  ==> ns_curry (ns_periodize f) (x + basis j) t =
                      ns_curry (ns_periodize f) x t) /\
         ns_force_decay_periodic (ns_curry (ns_periodize f))`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP NS_CANDIDATE_PERIODIZE) THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_BRIDGE_SMOOTH_FIELD THEN
    EXISTS_TAC `(:real^(3,1)finite_sum)` THEN ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV];
    REPEAT STRIP_TAC THEN REWRITE_TAC[ns_curry] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`pastecart (x:real^3) (lift t)`; `j:num`]) THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN MESON_TAC[];
    MATCH_MP_TAC NS_FORCE_DECAY_PERIODIC_FROM_SMOOTH THEN ASM_SIMP_TAC[]]);;

let NS_PERIODIZED_VELOCITY_FACTS = prove
 (`!nu (u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1)
       (f:real^(3,1)finite_sum->real^3) K.
     ns_blowup_candidate nu u p f K /\
     (!x. x IN K ==> !i. 1 <= i /\ i <= 3 ==> abs(x$i) < &1 / &2)
     ==> (!tmax. &0 <= tmax /\ tmax < &1
                 ==> (!i. 1 <= i /\ i <= 3
                          ==> ns_regular_upto 2 tmax (\x t. ns_curry (ns_periodize u) x t$i)) /\
                     ns_regular_upto 1 tmax (ns_curry_scalar (ns_periodize p)) /\
                     ns_equations_upto nu tmax (ns_curry (ns_periodize f))
                        (ns_curry (ns_periodize u)) (ns_curry_scalar (ns_periodize p))) /\
         (!x t j. 1 <= j /\ j <= 3 /\ &0 <= t
                  ==> ns_curry (ns_periodize u) (x + basis j) t = ns_curry (ns_periodize u) x t /\
                      ns_curry_scalar (ns_periodize p) (x + basis j) t =
                      ns_curry_scalar (ns_periodize p) x t) /\
         (!x. ns_curry (ns_periodize u) x (&0) = vec 0) /\
         ~bounded {ns_curry (ns_periodize u) x t | x IN interval[--vec 1:real^3,vec 1] /\
                                                  &0 <= t /\ t < &1}`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP NS_CANDIDATE_PERIODIZE) THEN
  ABBREV_TAC `U = ns_periodize (u:real^(3,1)finite_sum->real^3)` THEN
  ABBREV_TAC `P = ns_periodize (p:real^(3,1)finite_sum->real^1)` THEN
  ABBREV_TAC `G = ns_periodize (f:real^(3,1)finite_sum->real^3)` THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `tmax:real` THEN STRIP_TAC THEN
    MP_TAC(SPEC `tmax:real` NS_SLAB_SUBSET_BEFORE_ONE) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[NS_BRIDGE_COMPONENT] THEN
      MATCH_MP_TAC NS_BRIDGE_REGULAR_UPTO THEN
      EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
      ASM_SIMP_TAC[NS_OPEN_BEFORE_ONE; SMOOTH_MAP_ON_LIFT_COMPONENT];
      MATCH_MP_TAC NS_BRIDGE_REGULAR_UPTO THEN
      EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
      ASM_SIMP_TAC[NS_OPEN_BEFORE_ONE];
      MATCH_MP_TAC NS_BRIDGE_EQUATIONS THEN
      EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
      ASM_SIMP_TAC[NS_OPEN_BEFORE_ONE; IN_ELIM_THM]];
    REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_curry; ns_curry_scalar] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`pastecart (x:real^3) (lift t)`; `j:num`]) THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN MESON_TAC[];
    X_GEN_TAC `x:real^3` THEN REWRITE_TAC[ns_curry] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[SNDCART_PASTECART; LIFT_DROP] THEN ASM_REAL_ARITH_TAC;
    DISCH_TAC THEN
    UNDISCH_TAC `~bounded (IMAGE (U:real^(3,1)finite_sum->real^3)
                  {z | drop(sndcart z) < &1 /\ fstcart z IN interval[--vec 1:real^3, vec 1]})` THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC BOUNDED_SUBSET THEN
    EXISTS_TAC `(vec 0:real^3) INSERT
                {ns_curry (U:real^(3,1)finite_sum->real^3) x t |
                 x IN interval[--vec 1:real^3,vec 1] /\ &0 <= t /\ t < &1}` THEN
    ASM_REWRITE_TAC[BOUNDED_INSERT] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; IN_INSERT] THEN
    X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN
    ASM_CASES_TAC `drop(sndcart(z:real^(3,1)finite_sum)) <= t0` THENL
     [DISJ1_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISJ2_TAC THEN
      MAP_EVERY EXISTS_TAC [`fstcart(z:real^(3,1)finite_sum)`; `drop(sndcart(z:real^(3,1)finite_sum))`] THEN
      ASM_REWRITE_TAC[ns_curry; LIFT_DROP; PASTECART_FST_SND] THEN ASM_REAL_ARITH_TAC]]);;

let NS_PERIODIC_BREAKDOWN_FROM_CANDIDATES = prove
 (`(!nu. &0 < nu
         ==> ?(u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1)
              (f:real^(3,1)finite_sum->real^3) (K:real^3->bool).
               ns_blowup_candidate nu u p f K)
   ==> NS_BREAKDOWN_PERIODIC_STATEMENT`,
  DISCH_TAC THEN REWRITE_TAC[NS_BREAKDOWN_PERIODIC_STATEMENT] THEN
  X_GEN_TAC `nu:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `nu:real`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u0:real^(3,1)finite_sum->real^3`; `p0:real^(3,1)finite_sum->real^1`;
                       `f0:real^(3,1)finite_sum->real^3`; `K0:real^3->bool`] THEN
  DISCH_THEN(MP_TAC o MATCH_MP NS_CANDIDATE_IN_CUBE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:real^(3,1)finite_sum->real^3`; `p:real^(3,1)finite_sum->real^1`;
                       `f:real^(3,1)finite_sum->real^3`; `K:real^3->bool`] THEN
  DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PERIODIZED_FORCE_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PERIODIZED_VELOCITY_FACTS) THEN
  ABBREV_TAC `U = ns_curry (ns_periodize (u:real^(3,1)finite_sum->real^3))` THEN
  ABBREV_TAC `P = ns_curry_scalar (ns_periodize (p:real^(3,1)finite_sum->real^1))` THEN
  ABBREV_TAC `G = ns_curry (ns_periodize (f:real^(3,1)finite_sum->real^3))` THEN
  MAP_EVERY EXISTS_TAC [`\x:real^3. vec 0:real^3`; `G:real^3->real->real^3`] THEN
  ASM_REWRITE_TAC[NS_ZERO_SOLUTION; NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`v:real^3->real->real^3`; `q:real^3->real->real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x t. &0 <= t /\ t < &1 ==> (v:real^3->real->real^3) x t = U x t`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`x:real^3`; `t:real`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`nu:real`; `t:real`; `G:real^3->real->real^3`;
                   `v:real^3->real->real^3`; `q:real^3->real->real`;
                   `U:real^3->real->real^3`; `P:real^3->real->real`] NS_PERIODIC_UNIQUENESS) THEN
    ANTS_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ns_smooth_field]) THEN
      ASM_SIMP_TAC[NS_SMOOTH_IMP_REGULAR_UPTO] THEN
      ASM_MESON_TAC[NS_EQUATIONS_UPTO];
      DISCH_THEN(MP_TAC o SPECL [`x:real^3`; `t:real`]) THEN
      ASM_REWRITE_TAC[REAL_LE_REFL]];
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
                   (interval[--vec 1:real^3,vec 1] PCROSS interval[vec 0:real^1,vec 1]))`
  MP_TAC THENL
   [MATCH_MP_TAC COMPACT_IMP_BOUNDED THEN MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
    SIMP_TAC[COMPACT_PCROSS; COMPACT_INTERVAL] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] CONTINUOUS_ON_SUBSET)) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_PCROSS; IN_ELIM_THM; SNDCART_PASTECART] THEN
    SIMP_TAC[IN_INTERVAL_1; DROP_VEC];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN
  UNDISCH_TAC `~bounded {(U:real^3->real->real^3) x t |
                         x IN interval[--vec 1:real^3,vec 1] /\ &0 <= t /\ t < &1}` THEN
  REWRITE_TAC[CONTRAPOS_THM] THEN MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] BOUNDED_SUBSET) THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_IMAGE] THEN
  X_GEN_TAC `w:real^3` THEN
  DISCH_THEN(X_CHOOSE_THEN `y:real^3` (X_CHOOSE_THEN `s:real` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `pastecart (y:real^3) (lift s)` THEN
  ASM_SIMP_TAC[PASTECART_IN_PCROSS; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP;
               IN_INTERVAL_1; DROP_VEC; REAL_LT_IMP_LE]);;

let NS_PERIODIC_BREAKDOWN_FROM_THEOREM_1_1 = prove
 (`NS_THEOREM_1_1_STATEMENT ==> NS_BREAKDOWN_PERIODIC_STATEMENT`,
  REWRITE_TAC[NS_THEOREM_1_1_STATEMENT] THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_PERIODIC_BREAKDOWN_FROM_CANDIDATES THEN ASM_MESON_TAC[]);;

