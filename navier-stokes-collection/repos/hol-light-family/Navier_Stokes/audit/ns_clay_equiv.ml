(* ========================================================================= *)
(* Unit ns_clay_equiv: a machine-checked comparison of the                  *)
(* project statement of the Clay alternatives (C) and (D), ns_statement.ml, *)
(* with the independent blind formalization clay_blind.ml:                  *)
(*   NS_CLAY_C_IMPLIES_BLIND : |- NS_BREAKDOWN_R3_STATEMENT ==> CLAY_BLIND_C *)
(*   NS_CLAY_D_IMPLIES_BLIND : |- NS_BREAKDOWN_PERIODIC_STATEMENT            *)
(*                                ==> CLAY_BLIND_D                           *)
(* Each needs (a) our data class inside the blind data class and (b) the     *)
(* blind solution class inside ours.                                        *)
(*                                                                           *)
(* Fragment f0: the partial derivative notions coincide (clay_blind_pd is   *)
(* ns_partial, ITLIST clay_blind_pd is ns_iter_partial), so the two          *)
(* smoothness notions on R^3 x [0,oo) are the same; the spatial partials of *)
(* a time-independent field are the blind partials on R^3.                  *)
(* ========================================================================= *)

needs "src/ns_statement.ml";;
needs "audit/clay_blind.ml";;

prioritize_real();;

type_invention_error := true;;

let NS_CLAYEQ_HAS_PD = prove
 (`!k (h:real^3->real->real) d x t.
     clay_blind_has_pd k h d x t <=> ns_has_partial k h x t d`,
  REWRITE_TAC[clay_blind_has_pd; ns_has_partial; clay_blind_has_pd3]);;

let NS_CLAYEQ_PD = prove
 (`clay_blind_pd = ns_partial`,
  REWRITE_TAC[FUN_EQ_THM; clay_blind_pd; ns_partial; NS_CLAYEQ_HAS_PD]);;

let NS_CLAYEQ_ITLIST_PD = prove
 (`!w (h:real^3->real->real). ITLIST clay_blind_pd w h = ns_iter_partial w h`,
  REWRITE_TAC[NS_CLAYEQ_PD] THEN MATCH_MP_TAC list_INDUCT THEN
  SIMP_TAC[ITLIST; ns_iter_partial]);;

let NS_CLAYEQ_HALFSPACE = prove
 (`(:real^3) PCROSS {lift t | &0 <= t} =
   {z:real^(3,1)finite_sum | &0 <= drop(sndcart z)}`,
  REWRITE_TAC[EXTENSION; FORALL_PASTECART; PASTECART_IN_PCROSS; IN_UNIV;
              IN_ELIM_THM; SNDCART_PASTECART] THEN
  MESON_TAC[LIFT_DROP]);;

let NS_CLAYEQ_SMOOTH = prove
 (`!h:real^3->real->real. clay_blind_smooth h <=> ns_smooth h`,
  REWRITE_TAC[clay_blind_smooth; ns_smooth; NS_CLAYEQ_ITLIST_PD; NS_CLAYEQ_HAS_PD;
              NS_CLAYEQ_HALFSPACE; o_DEF]);;

let NS_CLAYEQ_SMOOTH_FIELD = prove
 (`!u:real^3->real->real^3. clay_blind_smooth_field u <=> ns_smooth_field u`,
  REWRITE_TAC[clay_blind_smooth_field; ns_smooth_field; NS_CLAYEQ_SMOOTH]);;

(* Spatial partials of a time-independent field are the blind partials.    *)
let NS_CLAYEQ_PARTIAL_STATIC = prove
 (`!k (g:real^3->real).
     ~(k = 0) ==> ns_partial k (\x:real^3 t:real. g x) = (\x t. clay_blind_pd3 k g x)`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[FUN_EQ_THM; ns_partial; ns_has_partial; clay_blind_pd3;
                  clay_blind_has_pd3]);;

let NS_CLAYEQ_ALL_SPACE = prove
 (`!l. ALL (\k. 1 <= k /\ k <= 3) l ==> ALL (\k. k <= 3) l`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ALL] THEN ASM_MESON_TAC[]);;

let NS_CLAYEQ_ITER_STATIC = prove
 (`!w (g:real^3->real).
     ALL (\k. 1 <= k /\ k <= 3) w
     ==> ns_iter_partial w (\x:real^3 t:real. g x) = (\x t. ITLIST clay_blind_pd3 w g x)`,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[ns_iter_partial; ITLIST; ALL] THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `w:num list`] THEN DISCH_TAC THEN
  X_GEN_TAC `g:real^3->real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:real^3->real`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC NS_CLAYEQ_PARTIAL_STATIC THEN ASM_ARITH_TAC);;

let NS_CLAYEQ_ITER_STATIC_COMP = prove
 (`!w (u0:real^3->real^3) i x t.
     ALL (\k. 1 <= k /\ k <= 3) w
     ==> ns_iter_partial w (\x t. u0 x$i) x t = ITLIST clay_blind_pd3 w (\y. u0 y$i) x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`w:num list`; `\y:real^3. (u0:real^3->real^3) y$i`]
    NS_CLAYEQ_ITER_STATIC)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]);;

let NS_CLAYEQ_DIV_STATIC = prove
 (`!(u0:real^3->real^3) x.
     sum(1..3) (\i. ns_partial i (\x t. u0 x$i) x (&0)) =
     sum(1..3) (\i. clay_blind_pd3 i (\y. u0 y$i) x)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN BETA_TAC THEN
  MP_TAC(SPECL [`[i:num]`; `u0:real^3->real^3`; `i:num`; `x:real^3`; `&0`]
    NS_CLAYEQ_ITER_STATIC_COMP) THEN
  ASM_REWRITE_TAC[ALL; ns_iter_partial; ITLIST]);;

(* Smoothness of a time-independent field gives blind smoothness on R^3.   *)
let NS_CLAYEQ_SMOOTH3_FWD = prove
 (`!g:real^3->real. ns_smooth (\x:real^3 t:real. g x) ==> clay_blind_smooth3 g`,
  GEN_TAC THEN REWRITE_TAC[ns_smooth; clay_blind_smooth3] THEN DISCH_TAC THEN
  X_GEN_TAC `w:num list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:num list`) THEN
  ASM_SIMP_TAC[NS_CLAYEQ_ALL_SPACE; NS_CLAYEQ_ITER_STATIC] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN `lift o ITLIST clay_blind_pd3 w (g:real^3->real) =
                  (lift o (\z:real^(3,1)finite_sum. ITLIST clay_blind_pd3 w g (fstcart z))) o
                  (\x:real^3. pastecart x (vec 0:real^1))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
      REWRITE_TAC[CONTINUOUS_ON_ID; CONTINUOUS_ON_CONST];
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] CONTINUOUS_ON_SUBSET)) THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_UNIV; IN_ELIM_THM;
                  SNDCART_PASTECART; DROP_VEC; REAL_LE_REFL]];
    MAP_EVERY X_GEN_TAC [`i:num`; `x:real^3`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `x:real^3`; `&0`]) THEN
    ASM_SIMP_TAC[REAL_LE_REFL; ns_has_partial; clay_blind_has_pd3;
                 ARITH_RULE `1 <= i ==> ~(i = 0)`]]);;

let NS_CLAYEQ_INITIAL_FIELD_FWD = prove
 (`!u0:real^3->real^3.
     ns_initial_field u0 ==> clay_blind_smooth3_field u0 /\ clay_blind_div_free3 u0`,
  GEN_TAC THEN
  REWRITE_TAC[ns_initial_field; ns_smooth_field; clay_blind_smooth3_field;
              clay_blind_div_free3; NS_CLAYEQ_DIV_STATIC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN MATCH_MP_TAC NS_CLAYEQ_SMOOTH3_FWD THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Fragment f1: the data and solution conditions, and the two implications *)
(* NS_CLAY_C_IMPLIES_BLIND and NS_CLAY_D_IMPLIES_BLIND.                      *)
(* Decay: our bounds are per component and for every order of the          *)
(* iterated partials; the blind bounds are for the Euclidean norm of the    *)
(* vector of components and for the orders "time derivatives first".  The   *)
(* blind order is a special case of ours, and the norm is at most the sum   *)
(* of the absolute values of the three components.                         *)
(* ========================================================================= *)

let NS_CLAYEQ_NORM3_LE = prove
 (`!(v:real^3) b1 b2 b3.
     abs(v$1) <= b1 /\ abs(v$2) <= b2 /\ abs(v$3) <= b3 ==> norm v <= b1 + b2 + b3`,
  REPEAT STRIP_TAC THEN MP_TAC(ISPEC `v:real^3` NORM_LE_L1) THEN
  REWRITE_TAC[DIMINDEX_3; SUM_3] THEN ASM_REAL_ARITH_TAC);;

let NS_CLAYEQ_VPD3_COMPONENT = prove
 (`!w (u0:real^3->real^3) x i.
     1 <= i /\ i <= 3
     ==> clay_blind_vpd3 w u0 x$i = ITLIST clay_blind_pd3 w (\y. u0 y$i) x`,
  SIMP_TAC[clay_blind_vpd3; LAMBDA_BETA; DIMINDEX_3]);;

let NS_CLAYEQ_VPD_COMPONENT = prove
 (`!w (u:real^3->real->real^3) x t i.
     1 <= i /\ i <= 3
     ==> clay_blind_vpd w u x t$i = ns_iter_partial w (\x t. u x t$i) x t`,
  SIMP_TAC[clay_blind_vpd; LAMBDA_BETA; DIMINDEX_3; NS_CLAYEQ_ITLIST_PD]);;

let NS_CLAYEQ_ALL_REPLICATE0 = prove
 (`!m. ALL (\k. k <= 3) (REPLICATE m 0)`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[REPLICATE; ALL] THEN ARITH_TAC);;

let NS_CLAYEQ_ALL_SORTED = prove
 (`!a m. ALL (\i. 1 <= i /\ i <= 3) a ==> ALL (\k. k <= 3) (APPEND a (REPLICATE m 0))`,
  SIMP_TAC[ALL_APPEND; NS_CLAYEQ_ALL_REPLICATE0; NS_CLAYEQ_ALL_SPACE]);;

let NS_CLAYEQ_INITIAL_DECAY_FWD = prove
 (`!u0:real^3->real^3. ns_initial_decay u0 ==> clay_blind_initial_decay u0`,
  GEN_TAC THEN REWRITE_TAC[ns_initial_decay; clay_blind_initial_decay] THEN
  DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`a:num list`; `kk:num`] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= 3
        ==> ?C. !x. abs(clay_blind_vpd3 a (u0:real^3->real^3) x$i)
                    <= C / (&1 + norm x) pow kk`
  MP_TAC THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `a:num list`; `kk:num`]) THEN
    ASM_SIMP_TAC[NS_CLAYEQ_VPD3_COMPONENT; NS_CLAYEQ_ITER_STATIC_COMP];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th) THEN MP_TAC(SPEC `3` th)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `C3:real`) THEN DISCH_THEN(X_CHOOSE_TAC `C2:real`) THEN
  DISCH_THEN(X_CHOOSE_TAC `C1:real`) THEN
  EXISTS_TAC `C1 + C2 + C3` THEN X_GEN_TAC `x:real^3` THEN
  REWRITE_TAC[real_div; REAL_ADD_RDISTRIB] THEN
  MATCH_MP_TAC NS_CLAYEQ_NORM3_LE THEN ASM_REWRITE_TAC[GSYM real_div]);;

let NS_CLAYEQ_FORCE_DECAY_FWD = prove
 (`!f:real^3->real->real^3. ns_force_decay f ==> clay_blind_force_decay f`,
  GEN_TAC THEN REWRITE_TAC[ns_force_decay; clay_blind_force_decay] THEN
  DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`a:num list`; `m:num`; `kk:num`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= 3
        ==> ?C. !x t. &0 <= t
                ==> abs(clay_blind_vpd (APPEND a (REPLICATE m 0))
                          (f:real^3->real->real^3) x t$i)
                    <= C / (&1 + norm x + t) pow kk`
  MP_TAC THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `APPEND a (REPLICATE m 0)`; `kk:num`]) THEN
    ASM_SIMP_TAC[NS_CLAYEQ_VPD_COMPONENT; NS_CLAYEQ_ALL_SORTED];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th) THEN MP_TAC(SPEC `3` th)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `C3:real`) THEN DISCH_THEN(X_CHOOSE_TAC `C2:real`) THEN
  DISCH_THEN(X_CHOOSE_TAC `C1:real`) THEN
  EXISTS_TAC `C1 + C2 + C3` THEN MAP_EVERY X_GEN_TAC [`x:real^3`; `t:real`] THEN
  DISCH_TAC THEN REWRITE_TAC[real_div; REAL_ADD_RDISTRIB] THEN
  MATCH_MP_TAC NS_CLAYEQ_NORM3_LE THEN ASM_SIMP_TAC[GSYM real_div]);;

let NS_CLAYEQ_FORCE_TIME_DECAY_FWD = prove
 (`!f:real^3->real->real^3.
     ns_force_decay_periodic f ==> clay_blind_force_time_decay f`,
  GEN_TAC THEN REWRITE_TAC[ns_force_decay_periodic; clay_blind_force_time_decay] THEN
  DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`a:num list`; `m:num`; `kk:num`] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= 3
        ==> ?C. !x t. &0 <= t
                ==> abs(clay_blind_vpd (APPEND a (REPLICATE m 0))
                          (f:real^3->real->real^3) x t$i)
                    <= C / (&1 + abs t) pow kk`
  MP_TAC THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `APPEND a (REPLICATE m 0)`; `kk:num`]) THEN
    ASM_SIMP_TAC[NS_CLAYEQ_VPD_COMPONENT; NS_CLAYEQ_ALL_SORTED];
    ALL_TAC] THEN
  DISCH_THEN(fun th ->
    MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th) THEN MP_TAC(SPEC `3` th)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `C3:real`) THEN DISCH_THEN(X_CHOOSE_TAC `C2:real`) THEN
  DISCH_THEN(X_CHOOSE_TAC `C1:real`) THEN
  EXISTS_TAC `C1 + C2 + C3` THEN MAP_EVERY X_GEN_TAC [`x:real^3`; `t:real`] THEN
  DISCH_TAC THEN REWRITE_TAC[real_div; REAL_ADD_RDISTRIB] THEN
  MATCH_MP_TAC NS_CLAYEQ_NORM3_LE THEN ASM_SIMP_TAC[GSYM real_div]);;

(* The equations (1), (2): the same clauses, regrouped.                     *)
let NS_CLAYEQ_EQUATIONS = prove
 (`!nu (f:real^3->real->real^3) (u:real^3->real->real^3) (p:real^3->real->real).
     clay_blind_momentum nu f p u /\ clay_blind_incompressible u <=>
     ns_equations nu f u p`,
  REWRITE_TAC[clay_blind_momentum; clay_blind_incompressible; ns_equations;
              NS_CLAYEQ_PD] THEN
  REWRITE_TAC[TAUT `(a ==> b /\ c) <=> (a ==> b) /\ (a ==> c)`;
              FORALL_AND_THM; RIGHT_IMP_FORALL_THM; IMP_IMP]);;

(* The energy (7): absolutely integrable implies integrable.                *)
let NS_CLAYEQ_ENERGY_BWD = prove
 (`!u:real^3->real->real^3. clay_blind_bounded_energy u ==> ns_bounded_energy u`,
  GEN_TAC THEN REWRITE_TAC[clay_blind_bounded_energy; ns_bounded_energy] THEN
  DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN EXISTS_TAC `C:real` THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN
  ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]);;

(* Periodicity: the same clauses, with the equation of (10) reversed.       *)
let NS_CLAYEQ_PERIODIC_DATA = prove
 (`!(u0:real^3->real^3) (f:real^3->real->real^3).
     clay_blind_periodic_data u0 f <=>
     (!x j. 1 <= j /\ j <= 3 ==> u0(x + basis j) = u0 x) /\
     (!x t j. 1 <= j /\ j <= 3 /\ &0 <= t ==> f (x + basis j) t = f x t)`,
  REWRITE_TAC[clay_blind_periodic_data] THEN MESON_TAC[]);;

let NS_CLAYEQ_PERIODIC_SOLUTION = prove
 (`!(p:real^3->real->real) (u:real^3->real->real^3).
     clay_blind_periodic_solution p u <=>
     (!x t j. 1 <= j /\ j <= 3 /\ &0 <= t
              ==> u (x + basis j) t = u x t /\ p (x + basis j) t = p x t)`,
  REWRITE_TAC[clay_blind_periodic_solution] THEN MESON_TAC[]);;

(* (a) for (C): our data are blind data.                                    *)
let NS_CLAYEQ_C_DATA_FWD = prove
 (`!(u0:real^3->real^3) (f:real^3->real->real^3).
     ns_initial_field u0 /\ ns_initial_decay u0 /\
     ns_smooth_field f /\ ns_force_decay f
     ==> clay_blind_smooth3_field u0 /\ clay_blind_div_free3 u0 /\
         clay_blind_smooth_field f /\ clay_blind_initial_decay u0 /\
         clay_blind_force_decay f`,
  SIMP_TAC[NS_CLAYEQ_INITIAL_FIELD_FWD; NS_CLAYEQ_SMOOTH_FIELD;
           NS_CLAYEQ_INITIAL_DECAY_FWD; NS_CLAYEQ_FORCE_DECAY_FWD]);;

(* (b) for (C): blind solutions are our solutions.                          *)
let NS_CLAYEQ_C_SOLUTION_BWD = prove
 (`!nu (u0:real^3->real^3) (f:real^3->real->real^3)
       (p:real^3->real->real) (u:real^3->real->real^3).
     clay_blind_momentum nu f p u /\ clay_blind_incompressible u /\
     clay_blind_initial_condition u0 u /\ clay_blind_smooth p /\
     clay_blind_smooth_field u /\ clay_blind_bounded_energy u
     ==> ns_smooth_field u /\ ns_smooth p /\ ns_equations nu f u p /\
         (!x. u x (&0) = u0 x) /\ ns_bounded_energy u`,
  REWRITE_TAC[clay_blind_initial_condition; GSYM NS_CLAYEQ_SMOOTH_FIELD;
              GSYM NS_CLAYEQ_SMOOTH; GSYM NS_CLAYEQ_EQUATIONS] THEN
  SIMP_TAC[NS_CLAYEQ_ENERGY_BWD]);;

(* (a) for (D): our data are blind data.                                    *)
let NS_CLAYEQ_D_DATA_FWD = prove
 (`!(u0:real^3->real^3) (f:real^3->real->real^3).
     ns_initial_field u0 /\
     (!x j. 1 <= j /\ j <= 3 ==> u0(x + basis j) = u0 x) /\
     ns_smooth_field f /\
     (!x t j. 1 <= j /\ j <= 3 /\ &0 <= t ==> f (x + basis j) t = f x t) /\
     ns_force_decay_periodic f
     ==> clay_blind_smooth3_field u0 /\ clay_blind_div_free3 u0 /\
         clay_blind_smooth_field f /\ clay_blind_periodic_data u0 f /\
         clay_blind_force_time_decay f`,
  SIMP_TAC[NS_CLAYEQ_INITIAL_FIELD_FWD; NS_CLAYEQ_SMOOTH_FIELD;
           NS_CLAYEQ_PERIODIC_DATA; NS_CLAYEQ_FORCE_TIME_DECAY_FWD]);;

(* (b) for (D): blind solutions are our solutions.                          *)
let NS_CLAYEQ_D_SOLUTION_BWD = prove
 (`!nu (u0:real^3->real^3) (f:real^3->real->real^3)
       (p:real^3->real->real) (u:real^3->real->real^3).
     clay_blind_momentum nu f p u /\ clay_blind_incompressible u /\
     clay_blind_initial_condition u0 u /\ clay_blind_periodic_solution p u /\
     clay_blind_smooth p /\ clay_blind_smooth_field u
     ==> ns_smooth_field u /\ ns_smooth p /\ ns_equations nu f u p /\
         (!x. u x (&0) = u0 x) /\
         (!x t j. 1 <= j /\ j <= 3 /\ &0 <= t
                  ==> u (x + basis j) t = u x t /\ p (x + basis j) t = p x t)`,
  REWRITE_TAC[clay_blind_initial_condition; GSYM NS_CLAYEQ_SMOOTH_FIELD;
              GSYM NS_CLAYEQ_SMOOTH; GSYM NS_CLAYEQ_EQUATIONS;
              NS_CLAYEQ_PERIODIC_SOLUTION] THEN
  SIMP_TAC[]);;

let NS_CLAY_C_IMPLIES_BLIND = prove
 (`NS_BREAKDOWN_R3_STATEMENT ==> CLAY_BLIND_C`,
  REWRITE_TAC[NS_BREAKDOWN_R3_STATEMENT; CLAY_BLIND_C] THEN
  DISCH_TAC THEN X_GEN_TAC `nu:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `nu:real`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u0:real^3->real^3`; `f:real^3->real->real^3`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`u0:real^3->real^3`; `f:real^3->real->real^3`] THEN
  MP_TAC(SPECL [`u0:real^3->real^3`; `f:real^3->real->real^3`]
    NS_CLAYEQ_C_DATA_FWD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:real^3->real->real`; `u:real^3->real->real^3`] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`u:real^3->real->real^3`; `p:real^3->real->real`] o
    REWRITE_RULE[NOT_EXISTS_THM]) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC NS_CLAYEQ_C_SOLUTION_BWD THEN
  ASM_REWRITE_TAC[]);;

let NS_CLAY_D_IMPLIES_BLIND = prove
 (`NS_BREAKDOWN_PERIODIC_STATEMENT ==> CLAY_BLIND_D`,
  REWRITE_TAC[NS_BREAKDOWN_PERIODIC_STATEMENT; CLAY_BLIND_D] THEN
  DISCH_TAC THEN X_GEN_TAC `nu:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `nu:real`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u0:real^3->real^3`; `f:real^3->real->real^3`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`u0:real^3->real^3`; `f:real^3->real->real^3`] THEN
  MP_TAC(SPECL [`u0:real^3->real^3`; `f:real^3->real->real^3`]
    NS_CLAYEQ_D_DATA_FWD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`p:real^3->real->real`; `u:real^3->real->real^3`] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`u:real^3->real->real^3`; `p:real^3->real->real`] o
    REWRITE_RULE[NOT_EXISTS_THM]) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC NS_CLAYEQ_D_SOLUTION_BWD THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Fragment f2 (converse direction, part 1): the class ns_smooth is closed  *)
(* under partial derivatives, its members have their partials, and are      *)
(* continuous; the time derivative commutes with each space derivative on  *)
(* the closed half-space t >= 0 (NS_CLAYEQ_SCHWARZ_TIME).  The proof is the *)
(* classical mean value argument, with one-sided time increments, from     *)
(* the continuity of d_t d_j g on the closed half-space alone.              *)
(* ========================================================================= *)

let NS_CLAYEQ_ITER_APPEND = prove
 (`!l l' (g:real^3->real->real).
     ns_iter_partial l (ns_iter_partial l' g) = ns_iter_partial (APPEND l l') g`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ns_iter_partial; APPEND]);;

let NS_CLAYEQ_SMOOTH_ITER = prove
 (`!l (g:real^3->real->real).
     ns_smooth g /\ ALL (\k. k <= 3) l ==> ns_smooth (ns_iter_partial l g)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_smooth; NS_CLAYEQ_ITER_APPEND] THEN
  STRIP_TAC THEN X_GEN_TAC `l':num list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `APPEND (l':num list) l`) THEN
  ASM_REWRITE_TAC[ALL_APPEND]);;

let NS_CLAYEQ_SMOOTH_PARTIAL = prove
 (`!k (g:real^3->real->real). ns_smooth g /\ k <= 3 ==> ns_smooth (ns_partial k g)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`[k:num]`; `g:real^3->real->real`] NS_CLAYEQ_SMOOTH_ITER) THEN
  ASM_REWRITE_TAC[ALL; ns_iter_partial]);;

let NS_CLAYEQ_SMOOTH_HAS_PARTIAL = prove
 (`!(g:real^3->real->real) k y s.
     ns_smooth g /\ k <= 3 /\ &0 <= s ==> ns_has_partial k g y s (ns_partial k g y s)`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `[]:num list` o REWRITE_RULE[ns_smooth]) THEN
  REWRITE_TAC[ALL; ns_iter_partial] THEN
  DISCH_THEN(MP_TAC o SPECL [`k:num`; `y:real^3`; `s:real`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `d:real`) THEN
  MP_TAC(SPECL [`k:num`; `g:real^3->real->real`; `y:real^3`; `s:real`; `d:real`]
    NS_PARTIAL_UNIQUE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]);;

let NS_CLAYEQ_SMOOTH_CONT = prove
 (`!(g:real^3->real->real) x t e.
     ns_smooth g /\ &0 <= t /\ &0 < e
     ==> ?d. &0 < d /\
             !y s. &0 <= s /\ norm(y - x) < d /\ abs(s - t) < d
                   ==> abs(g y s - g x t) < e`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `[]:num list` o REWRITE_RULE[ns_smooth]) THEN
  REWRITE_TAC[ALL; ns_iter_partial; continuous_on; IN_ELIM_THM] THEN
  DISCH_THEN(MP_TAC o SPEC `pastecart (x:real^3) (lift t)` o CONJUNCT1) THEN
  REWRITE_TAC[SNDCART_PASTECART; LIFT_DROP; FSTCART_PASTECART] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d / &2` THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  MAP_EVERY X_GEN_TAC [`y:real^3`; `s:real`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `pastecart (y:real^3) (lift s)`) THEN
  ASM_REWRITE_TAC[SNDCART_PASTECART; FSTCART_PASTECART; LIFT_DROP; o_THM; DIST_LIFT] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[dist; PASTECART_SUB; GSYM LIFT_SUB] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `norm(y - x:real^3) + norm(lift(s - t))` THEN
  REWRITE_TAC[NORM_PASTECART_LE; NORM_LIFT] THEN ASM_REAL_ARITH_TAC);;

let NS_CLAYEQ_LINE_SHIFT = prove
 (`!(g:real^3->real) e y s D.
     ((\r. g((y + s % e) + r % e)) has_real_derivative D) (atreal (&0))
     ==> ((\r. g(y + r % e)) has_real_derivative D) (atreal s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\r:real. r - s`; `\r. (g:real^3->real)((y + s % e) + r % e)`;
                 `&1`; `D:real`; `s:real`] REAL_DIFF_CHAIN_ATREAL) THEN
  REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_RID] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REAL_DIFF_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `r:real` THEN AP_TERM_TAC THEN
  VECTOR_ARITH_TAC);;

(* Mean value theorem between 0 and h, for a function differentiable       *)
(* everywhere.                                                              *)
let NS_CLAYEQ_MVT_BETWEEN = prove
 (`!(f:real->real) f' h.
     (!s. (f has_real_derivative f' s) (atreal s))
     ==> ?s. abs s <= abs h /\ f h - f (&0) = f' s * h`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `&0 <= h` THENL
   [MP_TAC(ISPECL [`f:real->real`; `f':real->real`; `&0`; `h:real`]
      REAL_MVT_VERY_SIMPLE) THEN
    ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_ATREAL_WITHIN; IN_REAL_INTERVAL; REAL_SUB_RZERO] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:real` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MP_TAC(ISPECL [`f:real->real`; `f':real->real`; `h:real`; `&0`]
      REAL_MVT_VERY_SIMPLE) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_ATREAL_WITHIN] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[IN_REAL_INTERVAL; REAL_SUB_LZERO; REAL_MUL_RNEG] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `s:real` THEN STRIP_TAC THEN
    ASM_REAL_ARITH_TAC]);;

(* A one-sided derivative at t is bounded by a one-sided Lipschitz         *)
(* constant at t.                                                           *)
let NS_CLAYEQ_DERIV_LIP_BOUND = prove
 (`!(f:real->real) L t c d.
     &0 <= t /\ &0 < d /\
     (f has_real_derivative L) (atreal t within {r | &0 <= r}) /\
     (!r. t < r /\ r < t + d ==> abs(f r - f t) <= c * (r - t))
     ==> abs L <= c`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[HAS_REAL_DERIVATIVE_WITHINREAL; REALLIM_WITHINREAL; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "lim") (LABEL_TAC "lip")))) THEN
  MATCH_MP_TAC(REAL_ARITH `~(c < abs L) ==> abs L <= c`) THEN DISCH_TAC THEN
  REMOVE_THEN "lim" (MP_TAC o SPEC `abs L - c`) THEN ASM_REWRITE_TAC[REAL_SUB_LT] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "lim2"))) THEN
  SUBGOAL_THEN `?k. &0 < k /\ k < d /\ k < e` STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `min d e / &2` THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "lim2"
    (MP_TAC o REWRITE_RULE[REAL_ARITH `(t + k) - t = k`] o SPEC `t + k`) THEN
  REMOVE_THEN "lip"
    (MP_TAC o REWRITE_RULE[REAL_ARITH `(t + k) - t = k`] o SPEC `t + k`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `abs((f(t + k) - f t) / k) <= c` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < k ==> abs k = k`; REAL_LE_LDIV_EQ];
    ASM_REAL_ARITH_TAC]);;

let NS_CLAYEQ_MIXED_ALG = prove
 (`!P1 P2 P3 P4 D m M0 h r t.
     P1 - P2 - (P3 - P4) = D * h /\ D = m * (r - t)
     ==> (P1 - P3 - (M0 * h) * r) - (P2 - P4 - (M0 * h) * t) =
         (m - M0) * (h * (r - t))`,
  REPEAT GEN_TAC THEN CONV_TAC REAL_RING);;

(* The mixed partial lemma in two real variables (s, tau), tau >= 0.        *)
let NS_CLAYEQ_MIXED_2D = prove
 (`!(phi:real->real->real) (A:real->real->real) (M:real->real->real)
    (B:real->real) t.
     &0 <= t /\
     (!s tau. &0 <= tau ==> ((\r. phi r tau) has_real_derivative A s tau) (atreal s)) /\
     (!s tau. &0 <= tau
              ==> ((\r. A s r) has_real_derivative M s tau)
                  (atreal tau within {r | &0 <= r})) /\
     (!s. ((\r. phi s r) has_real_derivative B s) (atreal t within {r | &0 <= r})) /\
     (!e. &0 < e
          ==> ?d. &0 < d /\
                  !s tau. abs s < d /\ t <= tau /\ tau < t + d
                          ==> abs(M s tau - M (&0) t) < e)
     ==> (B has_real_derivative M (&0) t) (atreal (&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[HAS_REAL_DERIVATIVE_ATREAL; REALLIM_ATREAL; REAL_SUB_RZERO] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `h:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs((B:real->real) h - B (&0) - (M:real->real->real) (&0) t * h)
                <= e / &2 * abs h` MP_TAC THENL
   [MATCH_MP_TAC NS_CLAYEQ_DERIV_LIP_BOUND THEN
    MAP_EVERY EXISTS_TAC
     [`\r. (phi:real->real->real) h r - phi (&0) r -
            ((M:real->real->real) (&0) t * h) * r`;
      `t:real`; `d:real`] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN CONJ_TAC THENL
       [MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`\r:real. r`; `&1`; `(M:real->real->real) (&0) t * h`;
                       `t:real`; `{r:real | &0 <= r}`]
          HAS_REAL_DERIVATIVE_LMUL_WITHIN) THEN
        REWRITE_TAC[HAS_REAL_DERIVATIVE_ID; REAL_MUL_RID]];
      ALL_TAC] THEN
    X_GEN_TAC `r:real` THEN STRIP_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN `&0 <= r` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`\s:real. (phi:real->real->real) s r - phi s t`;
                   `\s:real. (A:real->real->real) s r - A s t`; `h:real`]
      NS_CLAYEQ_MVT_BETWEEN) THEN
    ANTS_TAC THENL
     [X_GEN_TAC `s:real` THEN BETA_TAC THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `sg:real` STRIP_ASSUME_TAC o BETA_RULE) THEN
    MP_TAC(ISPECL [`\tau:real. (A:real->real->real) sg tau`;
                   `\tau:real. (M:real->real->real) sg tau`; `t:real`; `r:real`]
      REAL_MVT_SIMPLE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN X_GEN_TAC `y:real` THEN STRIP_TAC THEN
      BETA_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_WITHIN_SUBSET THEN
      EXISTS_TAC `{r:real | &0 <= r}` THEN CONJ_TAC THENL
       [SUBGOAL_THEN `&0 <= y` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[]];
        REWRITE_TAC[SUBSET; IN_REAL_INTERVAL; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `tg:real` STRIP_ASSUME_TAC o
               REWRITE_RULE[IN_REAL_INTERVAL] o BETA_RULE) THEN
    SUBGOAL_THEN `abs((M:real->real->real) sg tg - M (&0) t) < e / &2` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `((phi:real->real->real) h r - phi (&0) r - ((M:real->real->real) (&0) t * h) * r) -
      (phi h t - phi (&0) t - (M (&0) t * h) * t) =
      (M sg tg - M (&0) t) * (h * (r - t))`
    SUBST1_TAC THENL
     [MATCH_MP_TAC NS_CLAYEQ_MIXED_ALG THEN
      EXISTS_TAC `(A:real->real->real) sg r - A sg t` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ABS_MUL; GSYM REAL_MUL_ASSOC] THEN
    ASM_SIMP_TAC[REAL_ARITH `t < r ==> abs(r - t) = r - t`] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `~(h = &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(B h - B(&0)) / h - (M:real->real->real) (&0) t =
                (B h - B (&0) - M (&0) t * h) / h` SUBST1_TAC THENL
   [UNDISCH_TAC `~(h = &0)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_LT_LDIV_EQ] THEN
  SUBGOAL_THEN `&0 < e * abs h` MP_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f3 (converse direction, part 2): for g in ns_smooth,            *)
(*   d_j d_t g = d_t d_j g on t >= 0 (NS_CLAYEQ_SCHWARZ_TIME),             *)
(* partial derivatives at t >= 0 only see values at times >= 0             *)
(* (NS_CLAYEQ_PARTIAL_LOCAL, NS_CLAYEQ_ITER_LOCAL), and hence every         *)
(* iterated partial agrees on t >= 0 with one taken in the blind order,     *)
(* time derivatives first (NS_CLAYEQ_SORT_TIME_FIRST).                      *)
(* ========================================================================= *)

let NS_CLAYEQ_SCHWARZ_TIME = prove
 (`!(g:real^3->real->real) j x t.
     ns_smooth g /\ 1 <= j /\ j <= 3 /\ &0 <= t
     ==> ns_partial j (ns_partial 0 g) x t = ns_partial 0 (ns_partial j g) x t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(j = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_smooth (ns_partial j (g:real^3->real->real)) /\
                ns_smooth (ns_partial 0 (ns_partial j g))` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_CLAYEQ_SMOOTH_PARTIAL; LE_0]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PARTIAL_UNIQUE THEN ASM_REWRITE_TAC[ns_has_partial] THEN
  MP_TAC(ISPECL [`\s tau. (g:real^3->real->real) (x + s % basis j) tau`;
                 `\s tau. ns_partial j (g:real^3->real->real) (x + s % basis j) tau`;
                 `\s tau. ns_partial 0 (ns_partial j (g:real^3->real->real))
                            (x + s % basis j) tau`;
                 `\s. ns_partial 0 (g:real^3->real->real) (x + s % basis j) t`;
                 `t:real`] NS_CLAYEQ_MIXED_2D) THEN
  REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`s:real`; `tau:real`] THEN DISCH_TAC THEN
    MATCH_MP_TAC(BETA_RULE(ISPECL [`\y:real^3. (g:real^3->real->real) y tau`]
      NS_CLAYEQ_LINE_SHIFT)) THEN
    MP_TAC(ISPECL [`g:real^3->real->real`; `j:num`; `x + s % basis j:real^3`;
                   `tau:real`] NS_CLAYEQ_SMOOTH_HAS_PARTIAL) THEN
    ASM_REWRITE_TAC[ns_has_partial];
    MAP_EVERY X_GEN_TAC [`s:real`; `tau:real`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ns_partial j (g:real^3->real->real)`; `0`;
                   `x + s % basis j:real^3`; `tau:real`]
      NS_CLAYEQ_SMOOTH_HAS_PARTIAL) THEN
    ASM_REWRITE_TAC[ns_has_partial; LE_0];
    X_GEN_TAC `s:real` THEN
    MP_TAC(ISPECL [`g:real^3->real->real`; `0`; `x + s % basis j:real^3`; `t:real`]
      NS_CLAYEQ_SMOOTH_HAS_PARTIAL) THEN
    ASM_REWRITE_TAC[ns_has_partial; LE_0];
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ns_partial 0 (ns_partial j (g:real^3->real->real))`;
                   `x:real^3`; `t:real`; `e:real`] NS_CLAYEQ_SMOOTH_CONT) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`s:real`; `tau:real`] THEN
    STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[VECTOR_ARITH `(x + s % b) - x:real^3 = s % b`; NORM_MUL;
                 NORM_BASIS; DIMINDEX_3; REAL_MUL_RID] THEN
    ASM_REAL_ARITH_TAC]);;

let NS_CLAYEQ_HALFLINE_TRANSFORM = prove
 (`!(f:real->real) g d t.
     (!s. &0 <= s ==> f s = g s) /\ &0 <= t /\
     (f has_real_derivative d) (atreal t within {s | &0 <= s})
     ==> (g has_real_derivative d) (atreal t within {s | &0 <= s})`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_WITHIN THEN
  MAP_EVERY EXISTS_TAC [`f:real->real`; `&1`] THEN
  ASM_SIMP_TAC[IN_ELIM_THM; REAL_LT_01]);;

let NS_CLAYEQ_PARTIAL_LOCAL = prove
 (`!k (g:real^3->real->real) h x t.
     &0 <= t /\ (!y s. &0 <= s ==> g y s = h y s)
     ==> ns_partial k g x t = ns_partial k h x t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_partial] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; ns_has_partial] THEN X_GEN_TAC `d:real` THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THENL
   [EQ_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NS_CLAYEQ_HALFLINE_TRANSFORM THENL
     [EXISTS_TAC `\s:real. (g:real^3->real->real) x s`;
      EXISTS_TAC `\s:real. (h:real^3->real->real) x s`] THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[]]);;

let NS_CLAYEQ_ITER_LOCAL = prove
 (`!l (g:real^3->real->real) h x t.
     &0 <= t /\ (!y s. &0 <= s ==> g y s = h y s)
     ==> ns_iter_partial l g x t = ns_iter_partial l h x t`,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[ns_iter_partial] THEN
  CONJ_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `l:num list`] THEN DISCH_TAC THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_CLAYEQ_PARTIAL_LOCAL THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

(* A time derivative moves past spatial derivatives.                        *)
let NS_CLAYEQ_TIME_PAST_SPACE = prove
 (`!a (g:real^3->real->real) x t.
     ns_smooth g /\ ALL (\k. 1 <= k /\ k <= 3) a /\ &0 <= t
     ==> ns_partial 0 (ns_iter_partial a g) x t =
         ns_iter_partial a (ns_partial 0 g) x t`,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[ns_iter_partial; ALL] THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `a:num list`] THEN DISCH_TAC THEN
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ns_partial j (ns_partial 0 (ns_iter_partial a (g:real^3->real->real))) x t` THEN
  CONJ_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_CLAYEQ_SCHWARZ_TIME THEN
    ASM_SIMP_TAC[NS_CLAYEQ_SMOOTH_ITER; NS_CLAYEQ_ALL_SPACE];
    MATCH_MP_TAC NS_CLAYEQ_PARTIAL_LOCAL THEN ASM_SIMP_TAC[]]);;

(* Every iterated partial agrees on t >= 0 with one in the blind order.     *)
let NS_CLAYEQ_SORT_TIME_FIRST = prove
 (`!l (g:real^3->real->real).
     ns_smooth g /\ ALL (\k. k <= 3) l
     ==> ?a m. ALL (\k. 1 <= k /\ k <= 3) a /\
               !x t. &0 <= t
                     ==> ns_iter_partial l g x t =
                         ns_iter_partial (APPEND a (REPLICATE m 0)) g x t`,
  MATCH_MP_TAC list_INDUCT THEN CONJ_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`[]:num list`; `0`] THEN
    REWRITE_TAC[ALL; APPEND; REPLICATE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `l:num list`] THEN DISCH_TAC THEN
  X_GEN_TAC `g:real^3->real->real` THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:real^3->real->real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num list` (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)) THEN
  ASM_CASES_TAC `k = 0` THENL
   [MAP_EVERY EXISTS_TAC [`a:num list`; `SUC m`] THEN
    ASM_REWRITE_TAC[ns_iter_partial] THEN REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS
     `ns_partial 0 (ns_iter_partial (APPEND a (REPLICATE m 0))
                      (g:real^3->real->real)) x t` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_CLAYEQ_PARTIAL_LOCAL THEN ASM_SIMP_TAC[];
      REWRITE_TAC[REPLICATE; GSYM NS_CLAYEQ_ITER_APPEND; ns_iter_partial] THEN
      MATCH_MP_TAC NS_CLAYEQ_TIME_PAST_SPACE THEN
      ASM_SIMP_TAC[NS_CLAYEQ_SMOOTH_ITER; NS_CLAYEQ_ALL_REPLICATE0]];
    MAP_EVERY EXISTS_TAC [`CONS (k:num) a`; `m:num`] THEN
    REWRITE_TAC[ALL; APPEND; ns_iter_partial] THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_CLAYEQ_PARTIAL_LOCAL THEN
    ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* Fragment f4 (converse direction, part 3): blind data are our data, our   *)
(* solutions are blind solutions, and the converse implications            *)
(*   NS_CLAY_C_FROM_BLIND : |- CLAY_BLIND_C ==> NS_BREAKDOWN_R3_STATEMENT    *)
(*   NS_CLAY_D_FROM_BLIND : |- CLAY_BLIND_D ==> NS_BREAKDOWN_PERIODIC_STATEMENT *)
(* For u0: a field smooth on R^3 in the blind sense is smooth as a          *)
(* time-independent space-time field; on t >= 0 its iterated partials are   *)
(* 0 once a time derivative occurs, and blind iterated partials otherwise.  *)
(* ========================================================================= *)

let NS_CLAYEQ_PARTIAL0_STATIC = prove
 (`!(H:real^3->real->real) (h:real^3->real) x t.
     (!y s. &0 <= s ==> H y s = h y) /\ &0 <= t
     ==> ns_has_partial 0 H x t (&0) /\ ns_partial 0 H x t = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_has_partial 0 (H:real^3->real->real) x t (&0)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_has_partial] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_WITHIN THEN
    MAP_EVERY EXISTS_TAC [`\s:real. (h:real^3->real) x`; `&1`] THEN
    ASM_SIMP_TAC[IN_ELIM_THM; REAL_LT_01; HAS_REAL_DERIVATIVE_CONST];
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PARTIAL_UNIQUE THEN ASM_REWRITE_TAC[]]);;

let NS_CLAYEQ_HAS_PARTIALK_STATIC = prove
 (`!(H:real^3->real->real) (h:real^3->real) k x t.
     ~(k = 0) /\ (!y s. &0 <= s ==> H y s = h y) /\ &0 <= t
     ==> !d. ns_has_partial k H x t d <=> clay_blind_has_pd3 k h d x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\s. (H:real^3->real->real) (x + s % basis k) t) =
                (\s. h (x + s % basis k))` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_has_partial; clay_blind_has_pd3]);;

let NS_CLAYEQ_PARTIALK_STATIC = prove
 (`!(H:real^3->real->real) (h:real^3->real) k x t.
     ~(k = 0) /\ (!y s. &0 <= s ==> H y s = h y) /\ &0 <= t
     ==> ns_partial k H x t = clay_blind_pd3 k h x`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ns_partial; clay_blind_pd3] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP NS_CLAYEQ_HAS_PARTIALK_STATIC th]));;

let NS_CLAYEQ_PD3_ZERO = prove
 (`!k x. clay_blind_has_pd3 k (\x:real^3. &0) (&0) x /\
         clay_blind_pd3 k (\x:real^3. &0) x = &0`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[clay_blind_has_pd3; clay_blind_pd3; HAS_REAL_DERIVATIVE_CONST] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `y:real` THEN BETA_TAC THEN
  EQ_TAC THENL
   [MP_TAC(ISPECL [`\s:real. &0`; `&0`; `y:real`; `&0`]
      REAL_DERIVATIVE_UNIQUE_ATREAL) THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN MESON_TAC[];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST]]);;

let NS_CLAYEQ_STATIC_REP = prove
 (`!l (g:real^3->real) y s.
     &0 <= s
     ==> ns_iter_partial l (\x:real^3 t:real. g x) y s =
         ITLIST (\k h. if k = 0 then (\x:real^3. &0) else clay_blind_pd3 k h) l g y`,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[ns_iter_partial; ITLIST] THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `l:num list`] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`g:real^3->real`; `y:real^3`; `s:real`] THEN DISCH_TAC THEN
  ASM_CASES_TAC `k = 0` THEN ASM_REWRITE_TAC[] THENL
   [MP_TAC(ISPECL [`ns_iter_partial l (\x:real^3 t:real. (g:real^3->real) x)`;
                   `ITLIST (\k h. if k = 0 then (\x:real^3. &0) else clay_blind_pd3 k h)
                      l (g:real^3->real)`;
                   `y:real^3`; `s:real`] NS_CLAYEQ_PARTIAL0_STATIC) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`ns_iter_partial l (\x:real^3 t:real. (g:real^3->real) x)`;
                   `ITLIST (\k h. if k = 0 then (\x:real^3. &0) else clay_blind_pd3 k h)
                      l (g:real^3->real)`;
                   `k:num`; `y:real^3`; `s:real`] NS_CLAYEQ_PARTIALK_STATIC) THEN
    ASM_SIMP_TAC[]]);;

let NS_CLAYEQ_STATIC_REP_CASES = prove
 (`!l (g:real^3->real).
     ALL (\k. k <= 3) l
     ==> ITLIST (\k h. if k = 0 then (\x:real^3. &0) else clay_blind_pd3 k h) l g =
         (\x. &0) \/
         ?w. ALL (\k. 1 <= k /\ k <= 3) w /\
             ITLIST (\k h. if k = 0 then (\x:real^3. &0) else clay_blind_pd3 k h) l g =
             ITLIST clay_blind_pd3 w g`,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[ITLIST; ALL] THEN CONJ_TAC THENL
   [GEN_TAC THEN DISJ2_TAC THEN EXISTS_TAC `[]:num list` THEN
    REWRITE_TAC[ALL; ITLIST];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `l:num list`] THEN DISCH_TAC THEN
  X_GEN_TAC `g:real^3->real` THEN STRIP_TAC THEN
  ASM_CASES_TAC `k = 0` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `g:real^3->real`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [DISJ1_TAC THEN REWRITE_TAC[FUN_EQ_THM; NS_CLAYEQ_PD3_ZERO];
    DISJ2_TAC THEN EXISTS_TAC `CONS (k:num) w` THEN
    ASM_REWRITE_TAC[ALL; ITLIST] THEN ASM_ARITH_TAC]);;

(* Blind smoothness on R^3 gives our smoothness of the static field.       *)
let NS_CLAYEQ_SMOOTH3_BWD = prove
 (`!g:real^3->real. clay_blind_smooth3 g ==> ns_smooth (\x:real^3 t:real. g x)`,
  GEN_TAC THEN REWRITE_TAC[clay_blind_smooth3; ns_smooth] THEN DISCH_TAC THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  ABBREV_TAC `hl = ITLIST (\k h. if k = 0 then (\x:real^3. &0) else clay_blind_pd3 k h)
                     l (g:real^3->real)` THEN
  SUBGOAL_THEN `(lift o hl) continuous_on (:real^3) /\
                (!i x. 1 <= i /\ i <= 3 ==> ?d. clay_blind_has_pd3 i hl d x)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:num list`; `g:real^3->real`] NS_CLAYEQ_STATIC_REP_CASES) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
     [REWRITE_TAC[o_DEF; LIFT_NUM; CONTINUOUS_ON_CONST] THEN
      MESON_TAC[NS_CLAYEQ_PD3_ZERO];
      FIRST_X_ASSUM(MP_TAC o SPEC `w:num list`) THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y s. &0 <= s
                      ==> ns_iter_partial l (\x:real^3 t:real. (g:real^3->real) x) y s =
                          hl y`
  ASSUME_TAC THENL
   [EXPAND_TAC "hl" THEN SIMP_TAC[NS_CLAYEQ_STATIC_REP]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
    EXISTS_TAC `(lift o hl) o (fstcart:real^(3,1)finite_sum->real^3)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM; o_THM] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
      SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_FSTCART] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
        (REWRITE_RULE[IMP_CONJ] CONTINUOUS_ON_SUBSET)) THEN
      REWRITE_TAC[SUBSET_UNIV]];
    MAP_EVERY X_GEN_TAC [`k:num`; `x:real^3`; `t:real`] THEN STRIP_TAC THEN
    ASM_CASES_TAC `k = 0` THENL
     [EXISTS_TAC `&0` THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`ns_iter_partial l (\x:real^3 t:real. (g:real^3->real) x)`;
                     `hl:real^3->real`; `x:real^3`; `t:real`]
        NS_CLAYEQ_PARTIAL0_STATIC) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      MP_TAC(ISPECL [`ns_iter_partial l (\x:real^3 t:real. (g:real^3->real) x)`;
                     `hl:real^3->real`; `k:num`; `x:real^3`; `t:real`]
        NS_CLAYEQ_HAS_PARTIALK_STATIC) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> REWRITE_TAC[th])] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC]]);;

let NS_CLAYEQ_INITIAL_FIELD_BWD = prove
 (`!u0:real^3->real^3.
     clay_blind_smooth3_field u0 /\ clay_blind_div_free3 u0 ==> ns_initial_field u0`,
  GEN_TAC THEN
  REWRITE_TAC[ns_initial_field; ns_smooth_field; clay_blind_smooth3_field;
              clay_blind_div_free3; NS_CLAYEQ_DIV_STATIC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MP_TAC(ISPEC `\y:real^3. (u0:real^3->real^3) y$i` NS_CLAYEQ_SMOOTH3_BWD) THEN
  ASM_SIMP_TAC[]);;

let NS_CLAYEQ_INITIAL_DECAY_BWD = prove
 (`!u0:real^3->real^3. clay_blind_initial_decay u0 ==> ns_initial_decay u0`,
  GEN_TAC THEN REWRITE_TAC[clay_blind_initial_decay; ns_initial_decay] THEN
  DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`i:num`; `l:num list`; `kk:num`] THEN
  STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:num list`; `kk:num`]) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN DISCH_TAC THEN
  X_GEN_TAC `x:real^3` THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm(clay_blind_vpd3 l (u0:real^3->real^3) x)` THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`clay_blind_vpd3 l (u0:real^3->real^3) x`; `i:num`]
    COMPONENT_LE_NORM) THEN
  ASM_SIMP_TAC[NS_CLAYEQ_VPD3_COMPONENT; NS_CLAYEQ_ITER_STATIC_COMP]);;

let NS_CLAYEQ_FORCE_DECAY_BWD = prove
 (`!f:real^3->real->real^3.
     ns_smooth_field f /\ clay_blind_force_decay f ==> ns_force_decay f`,
  GEN_TAC THEN REWRITE_TAC[ns_smooth_field; clay_blind_force_decay; ns_force_decay] THEN
  STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`i:num`; `l:num list`; `kk:num`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `\x t. (f:real^3->real->real^3) x t$i`]
    NS_CLAYEQ_SORT_TIME_FIRST) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num list` (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a:num list`; `m:num`; `kk:num`]) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:real^3`; `t:real`] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm(clay_blind_vpd (APPEND a (REPLICATE m 0))
                     (f:real^3->real->real^3) x t)` THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`clay_blind_vpd (APPEND a (REPLICATE m 0))
                    (f:real^3->real->real^3) x t`; `i:num`] COMPONENT_LE_NORM) THEN
  ASM_SIMP_TAC[NS_CLAYEQ_VPD_COMPONENT]);;

let NS_CLAYEQ_FORCE_TIME_DECAY_BWD = prove
 (`!f:real^3->real->real^3.
     ns_smooth_field f /\ clay_blind_force_time_decay f ==> ns_force_decay_periodic f`,
  GEN_TAC THEN
  REWRITE_TAC[ns_smooth_field; clay_blind_force_time_decay; ns_force_decay_periodic] THEN
  STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`i:num`; `l:num list`; `kk:num`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `\x t. (f:real^3->real->real^3) x t$i`]
    NS_CLAYEQ_SORT_TIME_FIRST) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num list` (X_CHOOSE_THEN `m:num` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`a:num list`; `m:num`; `kk:num`]) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:real^3`; `t:real`] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm(clay_blind_vpd (APPEND a (REPLICATE m 0))
                     (f:real^3->real->real^3) x t)` THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`clay_blind_vpd (APPEND a (REPLICATE m 0))
                    (f:real^3->real->real^3) x t`; `i:num`] COMPONENT_LE_NORM) THEN
  ASM_SIMP_TAC[NS_CLAYEQ_VPD_COMPONENT]);;

(* The energy (7): a nonnegative integrable function is absolutely          *)
(* integrable.                                                               *)
let NS_CLAYEQ_ENERGY_FWD = prove
 (`!u:real^3->real->real^3. ns_bounded_energy u ==> clay_blind_bounded_energy u`,
  GEN_TAC THEN REWRITE_TAC[clay_blind_bounded_energy; ns_bounded_energy] THEN
  DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN EXISTS_TAC `C:real` THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_INTEGRABLE THEN
  ASM_REWRITE_TAC[DIMINDEX_1; IN_UNIV] THEN
  MAP_EVERY X_GEN_TAC [`x:real^3`; `i:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `i = 1` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[LIFT_COMPONENT; REAL_LE_POW_2]);;

(* (a') for (C): blind data are our data.                                   *)
let NS_CLAYEQ_C_DATA_BWD = prove
 (`!(u0:real^3->real^3) (f:real^3->real->real^3).
     clay_blind_smooth3_field u0 /\ clay_blind_div_free3 u0 /\
     clay_blind_smooth_field f /\ clay_blind_initial_decay u0 /\
     clay_blind_force_decay f
     ==> ns_initial_field u0 /\ ns_initial_decay u0 /\
         ns_smooth_field f /\ ns_force_decay f`,
  REWRITE_TAC[NS_CLAYEQ_SMOOTH_FIELD] THEN
  SIMP_TAC[NS_CLAYEQ_INITIAL_FIELD_BWD; NS_CLAYEQ_INITIAL_DECAY_BWD;
           NS_CLAYEQ_FORCE_DECAY_BWD]);;

(* (b') for (C): our solutions are blind solutions.                         *)
let NS_CLAYEQ_C_SOLUTION_FWD = prove
 (`!nu (u0:real^3->real^3) (f:real^3->real->real^3)
       (p:real^3->real->real) (u:real^3->real->real^3).
     ns_smooth_field u /\ ns_smooth p /\ ns_equations nu f u p /\
     (!x. u x (&0) = u0 x) /\ ns_bounded_energy u
     ==> clay_blind_momentum nu f p u /\ clay_blind_incompressible u /\
         clay_blind_initial_condition u0 u /\ clay_blind_smooth p /\
         clay_blind_smooth_field u /\ clay_blind_bounded_energy u`,
  REWRITE_TAC[clay_blind_initial_condition; NS_CLAYEQ_SMOOTH_FIELD;
              NS_CLAYEQ_SMOOTH; GSYM NS_CLAYEQ_EQUATIONS] THEN
  SIMP_TAC[NS_CLAYEQ_ENERGY_FWD]);;

(* (a') for (D): blind data are our data.                                   *)
let NS_CLAYEQ_D_DATA_BWD = prove
 (`!(u0:real^3->real^3) (f:real^3->real->real^3).
     clay_blind_smooth3_field u0 /\ clay_blind_div_free3 u0 /\
     clay_blind_smooth_field f /\ clay_blind_periodic_data u0 f /\
     clay_blind_force_time_decay f
     ==> ns_initial_field u0 /\
         (!x j. 1 <= j /\ j <= 3 ==> u0(x + basis j) = u0 x) /\
         ns_smooth_field f /\
         (!x t j. 1 <= j /\ j <= 3 /\ &0 <= t ==> f (x + basis j) t = f x t) /\
         ns_force_decay_periodic f`,
  REWRITE_TAC[NS_CLAYEQ_SMOOTH_FIELD; NS_CLAYEQ_PERIODIC_DATA] THEN
  SIMP_TAC[NS_CLAYEQ_INITIAL_FIELD_BWD; NS_CLAYEQ_FORCE_TIME_DECAY_BWD]);;

(* (b') for (D): our solutions are blind solutions.                         *)
let NS_CLAYEQ_D_SOLUTION_FWD = prove
 (`!nu (u0:real^3->real^3) (f:real^3->real->real^3)
       (p:real^3->real->real) (u:real^3->real->real^3).
     ns_smooth_field u /\ ns_smooth p /\ ns_equations nu f u p /\
     (!x. u x (&0) = u0 x) /\
     (!x t j. 1 <= j /\ j <= 3 /\ &0 <= t
              ==> u (x + basis j) t = u x t /\ p (x + basis j) t = p x t)
     ==> clay_blind_momentum nu f p u /\ clay_blind_incompressible u /\
         clay_blind_initial_condition u0 u /\ clay_blind_periodic_solution p u /\
         clay_blind_smooth p /\ clay_blind_smooth_field u`,
  REWRITE_TAC[clay_blind_initial_condition; NS_CLAYEQ_SMOOTH_FIELD;
              NS_CLAYEQ_SMOOTH; GSYM NS_CLAYEQ_EQUATIONS;
              NS_CLAYEQ_PERIODIC_SOLUTION] THEN
  SIMP_TAC[]);;

let NS_CLAY_C_FROM_BLIND = prove
 (`CLAY_BLIND_C ==> NS_BREAKDOWN_R3_STATEMENT`,
  REWRITE_TAC[NS_BREAKDOWN_R3_STATEMENT; CLAY_BLIND_C] THEN
  DISCH_TAC THEN X_GEN_TAC `nu:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `nu:real`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u0:real^3->real^3`; `f:real^3->real->real^3`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`u0:real^3->real^3`; `f:real^3->real->real^3`] THEN
  MP_TAC(SPECL [`u0:real^3->real^3`; `f:real^3->real->real^3`]
    NS_CLAYEQ_C_DATA_BWD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:real^3->real->real^3`; `p:real^3->real->real`] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p:real^3->real->real`; `u:real^3->real->real^3`] o
    REWRITE_RULE[NOT_EXISTS_THM]) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC NS_CLAYEQ_C_SOLUTION_FWD THEN
  ASM_REWRITE_TAC[]);;

let NS_CLAY_D_FROM_BLIND = prove
 (`CLAY_BLIND_D ==> NS_BREAKDOWN_PERIODIC_STATEMENT`,
  REWRITE_TAC[NS_BREAKDOWN_PERIODIC_STATEMENT; CLAY_BLIND_D] THEN
  DISCH_TAC THEN X_GEN_TAC `nu:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `nu:real`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u0:real^3->real^3`; `f:real^3->real->real^3`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC [`u0:real^3->real^3`; `f:real^3->real->real^3`] THEN
  MP_TAC(SPECL [`u0:real^3->real^3`; `f:real^3->real->real^3`]
    NS_CLAYEQ_D_DATA_BWD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:real^3->real->real^3`; `p:real^3->real->real`] THEN
  DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`p:real^3->real->real`; `u:real^3->real->real^3`] o
    REWRITE_RULE[NOT_EXISTS_THM]) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC NS_CLAYEQ_D_SOLUTION_FWD THEN
  ASM_REWRITE_TAC[]);;

(* The two formalizations are equivalent.                                  *)
let NS_CLAY_C_EQUIV_BLIND = prove
 (`NS_BREAKDOWN_R3_STATEMENT <=> CLAY_BLIND_C`,
  MESON_TAC[NS_CLAY_C_IMPLIES_BLIND; NS_CLAY_C_FROM_BLIND]);;

let NS_CLAY_D_EQUIV_BLIND = prove
 (`NS_BREAKDOWN_PERIODIC_STATEMENT <=> CLAY_BLIND_D`,
  MESON_TAC[NS_CLAY_D_IMPLIES_BLIND; NS_CLAY_D_FROM_BLIND]);;

