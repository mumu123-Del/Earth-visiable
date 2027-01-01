(* ========================================================================= *)
(* Unit ns_p55_l51: Lemma 5.1 of the paper (the uncut inner hierarchy at    *)
(* the axis), proved as NS_LEMMA_5_1 near the end of this file.             *)
(*                                                                           *)
(* Route (X-variable, no xi = sqrt X, no parity, no Whitney descent).       *)
(* Complex families F : real^1 -> complex -> complex on [0,B] x O, jointly  *)
(* continuous, holomorphic in z, smooth in X (derivatives within [0,B]).    *)
(* The order-n system is solved by a Picard series for the singular         *)
(* Volterra operators  famI o famM k  (famM k F X = int_0^1 t^k F(tX) dt),  *)
(* with Cauchy estimates on nested neighbourhoods of [-1,1].  Regularity in *)
(* X follows from the gain lemma d/dX (X famM k F) = F - k famM k F.  The   *)
(* real profiles are slices extended across X = 0 with ns_time_ext.        *)
(*                                                                           *)
(* Fragment f0: definitions and the parameter-integral lemmas.              *)
(* ========================================================================= *)

needs "src/ns_p55_base.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Closed and open r-neighbourhoods of the real segment [-1,1] in C.         *)
(* ------------------------------------------------------------------------- *)

let p51_cdom = new_definition
 `p51_cdom r = {z:complex | ?t. abs t <= &1 /\ norm(z - Cx t) <= r}`;;

let p51_odom = new_definition
 `p51_odom r = {z:complex | ?t. abs t <= &1 /\ norm(z - Cx t) < r}`;;

(* ------------------------------------------------------------------------- *)
(* Families on [0,B] x O: joint continuity and holomorphy in z, the radial  *)
(* derivative within [0,B], the C^j classes and smooth families.            *)
(* ------------------------------------------------------------------------- *)

let p51_fcont = new_definition
 `p51_fcont B O (Fm:real^1->complex->complex) <=>
    (\p:real^(1,2)finite_sum. Fm (fstcart p) (sndcart p)) continuous_on
      (interval[vec 0,lift B] PCROSS O) /\
    (!X. X IN interval[vec 0,lift B] ==> Fm X holomorphic_on O)`;;

let p51_fD = new_definition
 `p51_fD B (Fm:real^1->complex->complex) X z =
    vector_derivative (\x. Fm x z) (at X within interval[vec 0,lift B])`;;

let p51_fC = define
 `(p51_fC 0 B O (Fm:real^1->complex->complex) <=> p51_fcont B O Fm) /\
  (p51_fC (SUC j) B O (Fm:real^1->complex->complex) <=>
     p51_fcont B O Fm /\
     (!X z. X IN interval[vec 0,lift B] /\ z IN O
            ==> ((\x. Fm x z) has_vector_derivative p51_fD B Fm X z)
                (at X within interval[vec 0,lift B])) /\
     p51_fC j B O (p51_fD B Fm))`;;

let p51_fam = new_definition
 `p51_fam B O (Fm:real^1->complex->complex) <=> !j. p51_fC j B O Fm`;;

(* The z-derivative, the weighted means, multiplication by X.               *)
let p51_fZ = new_definition
 `p51_fZ (Fm:real^1->complex->complex) X z = complex_derivative (Fm X) z`;;

let p51_fM = new_definition
 `p51_fM k (Fm:real^1->complex->complex) X z =
    integral (interval[vec 0,vec 1]) (\t. Cx(drop t pow k) * Fm (drop t % X) z)`;;

let p51_fX = new_definition
 `p51_fX (Fm:real^1->complex->complex) (X:real^1) z = Cx(drop X) * Fm X z`;;


(* ------------------------------------------------------------------------- *)
(* Differentiation under the integral sign within an interval.  Copied with *)
(* renamed names from earlier HOL Light work (SLICE_CONTINUOUS_FST ...      *)
(* HAS_VECTOR_DERIVATIVE_PARAMETRIC_INTEGRAL).                              *)
(* ------------------------------------------------------------------------- *)

let NS_P55L51_SLICE_CONT_FST = prove
 (`!(k:real^M->real^P->real^N) a b c d t.
     (\z. k (fstcart z) (sndcart z)) continuous_on
       interval[pastecart a c,pastecart b d] /\
     t IN interval[c,d]
     ==> (\s. k s t) continuous_on interval[a,b]`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\s. (k:real^M->real^P->real^N) s t) =
                (\z. k (fstcart z) (sndcart z)) o (\s. pastecart s t)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
    REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `interval[pastecart (a:real^M) (c:real^P),pastecart b d]` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GSYM PCROSS_INTERVAL;
                    PASTECART_IN_PCROSS] THEN
    ASM_SIMP_TAC[]]);;

let NS_P55L51_ONORM_DROP_CMUL_LE = prove
 (`!v:real^N B. norm v <= B ==> onorm(\h:real^1. drop h % v) <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `\h:real^1. drop h % (v:real^N)` ONORM) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC;
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2)] THEN
  X_GEN_TAC `h:real^1` THEN REWRITE_TAC[NORM_MUL] THEN
  SIMP_TAC[NORM_REAL; GSYM drop] THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_REWRITE_TAC[REAL_ABS_POS]);;

let NS_P55L51_LEIBNIZ_ARITH = prove
 (`!e n C. &0 < e /\ &0 <= n /\ &0 <= C ==> (e / (C + &1) * n) * C <= e * n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(e / (C + &1) * n) * C = e * n - (e * n) / (C + &1)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 <= C` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= y ==> x - y <= x`) THEN
  MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]);;

let NS_P55L51_PARAM_MVT_BOUND = prove
 (`!(g:real^1->real^N) g' v t0 t B.
     (!tau. tau IN segment[t0,t]
            ==> (g has_vector_derivative g' tau) (at tau within segment[t0,t])) /\
     (!tau. tau IN segment[t0,t] ==> norm(g' tau - v) <= B)
     ==> norm(g t - g t0 - drop(t - t0) % v) <= B * norm(t - t0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\tau. (g:real^1->real^N) tau - drop tau % v`;
                 `\tau h. drop h % ((g':real^1->real^N) tau - v)`;
                 `segment[t0:real^1,t]`; `B:real`] DIFFERENTIABLE_BOUND) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[CONVEX_SEGMENT] THEN CONJ_TAC THEN
    X_GEN_TAC `tau:real^1` THEN DISCH_TAC THENL
     [REWRITE_TAC[GSYM has_vector_derivative] THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[has_vector_derivative] THEN
      MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
      REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC;
      MATCH_MP_TAC NS_P55L51_ONORM_DROP_CMUL_LE THEN ASM_SIMP_TAC[]];
    DISCH_THEN(MP_TAC o SPECL [`t:real^1`; `t0:real^1`]) THEN
    REWRITE_TAC[ENDS_IN_SEGMENT; DROP_SUB] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    VECTOR_ARITH_TAC]);;

let NS_P55L51_LEIBNIZ = prove
 (`!(f:real^M->real^1->real^N) ft a b c d t0.
     (!s t. s IN interval[a,b] /\ t IN interval[c,d]
            ==> ((\t. f s t) has_vector_derivative ft s t)
                (at t within interval[c,d])) /\
     (\z. ft (fstcart z) (sndcart z)) continuous_on
        interval[pastecart a c,pastecart b d] /\
     (!t. t IN interval[c,d] ==> (\s. f s t) integrable_on interval[a,b]) /\
     t0 IN interval[c,d]
     ==> ((\t. integral (interval[a,b]) (\s. f s t)) has_vector_derivative
          integral (interval[a,b]) (\s. ft s t0))
         (at t0 within interval[c,d])`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. t IN interval[c,d]
        ==> (\s. (ft:real^M->real^1->real^N) s t) integrable_on interval[a,b]`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC NS_P55L51_SLICE_CONT_FST THEN
    MAP_EVERY EXISTS_TAC [`c:real^1`; `d:real^1`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[has_vector_derivative; HAS_DERIVATIVE_WITHIN_ALT] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ABBREV_TAC `C = content(interval[a:real^M,b])` THEN
  SUBGOAL_THEN `&0 <= C` ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN REWRITE_TAC[CONTENT_POS_LE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\z. (ft:real^M->real^1->real^N) (fstcart z) (sndcart z)`;
                 `interval[pastecart (a:real^M) (c:real^1),pastecart b d]`]
    COMPACT_UNIFORMLY_CONTINUOUS) THEN
  ASM_REWRITE_TAC[COMPACT_INTERVAL; uniformly_continuous_on] THEN
  DISCH_THEN(MP_TAC o SPEC `e / (C + &1)`) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 <= C ==> &0 < C + &1`] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `del:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `t:real^1` THEN STRIP_TAC THEN
  SUBGOAL_THEN `segment[t0:real^1,t] SUBSET interval[c,d]` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:real^1`; `d:real^1`] CONVEX_INTERVAL) THEN
    REWRITE_TAC[CONVEX_CONTAINS_SEGMENT] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s IN interval[a,b]
        ==> norm((f:real^M->real^1->real^N) s t - f s t0 -
                 drop(t - t0) % ft s t0) <= e / (C + &1) * norm(t - t0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:real^M` THEN DISCH_TAC THEN
    MATCH_MP_TAC NS_P55L51_PARAM_MVT_BOUND THEN
    EXISTS_TAC `(ft:real^M->real^1->real^N) s` THEN CONJ_TAC THEN
    X_GEN_TAC `tau:real^1` THEN DISCH_TAC THENL
     [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_WITHIN_SUBSET THEN
      EXISTS_TAC `interval[c:real^1,d]` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term (fun t -> try fst(dest_const t) = "has_vector_derivative"
                                 with Failure _ -> false)) (concl th))) THEN
      ASM SET_TAC[];
      MATCH_MP_TAC REAL_LT_IMP_LE THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`pastecart (s:real^M) (t0:real^1)`;
                                    `pastecart (s:real^M) (tau:real^1)`]) THEN
      REWRITE_TAC[GSYM PCROSS_INTERVAL; PASTECART_IN_PCROSS; FSTCART_PASTECART;
                  SNDCART_PASTECART; DIST_PASTECART_CANCEL] THEN
      REWRITE_TAC[dist] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`t0:real^1`; `t:real^1`; `tau:real^1`]
        DIST_IN_CLOSED_SEGMENT) THEN
      ASM_REWRITE_TAC[dist] THEN
      MP_TAC(ISPECL [`t0:real^1`; `t:real^1`] NORM_SUB) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\s. (f:real^M->real^1->real^N) s t - f s t0 - drop(t - t0) % ft s t0`;
    `a:real^M`; `b:real^M`;
    `integral (interval[a,b]) (\s. (f:real^M->real^1->real^N) s t) -
     integral (interval[a,b]) (\s. f s t0) -
     drop(t - t0) % integral (interval[a,b]) (\s. ft s t0)`;
    `e / (C + &1) * norm(t - t0:real^1)`] HAS_INTEGRAL_BOUND) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC HAS_INTEGRAL_SUB THEN CONJ_TAC THENL
       [MATCH_MP_TAC HAS_INTEGRAL_SUB THEN CONJ_TAC THEN
        MATCH_MP_TAC INTEGRABLE_INTEGRAL THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC HAS_INTEGRAL_CMUL THEN
        MATCH_MP_TAC INTEGRABLE_INTEGRAL THEN ASM_SIMP_TAC[]];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  MATCH_MP_TAC NS_P55L51_LEIBNIZ_ARITH THEN ASM_REWRITE_TAC[NORM_POS_LE]);;

(* ------------------------------------------------------------------------- *)
(* Continuity of parameter integrals.                                        *)
(* ------------------------------------------------------------------------- *)

let NS_P55L51_CONT_ON_LOCAL = prove
 (`!(f:real^M->real^N) s.
     (!x. x IN s ==> ?r k. &0 < r /\ s INTER ball(x,r) SUBSET k /\ x IN k /\
                           f continuous_on k)
     ==> f continuous_on s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[continuous_on] THEN
  X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` (X_CHOOSE_THEN `k:real^M->bool` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [continuous_on]) THEN
  DISCH_THEN(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min d r` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  X_GEN_TAC `y:real^M` THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
  ASM_REWRITE_TAC[IN_INTER; IN_BALL] THEN ASM_MESON_TAC[DIST_SYM]);;

let NS_P55L51_PARAM_CONT_COMPACT = prove
 (`!(g:real^M->real^1->real^N) k a b.
     compact k /\
     (\p. g (fstcart p) (sndcart p)) continuous_on (k PCROSS interval[a,b])
     ==> (\x. integral (interval[a,b]) (\t. g x t)) continuous_on k`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `C = content(interval[a:real^1,b])` THEN
  SUBGOAL_THEN `&0 <= C` ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN REWRITE_TAC[CONTENT_POS_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN k ==> (\t. (g:real^M->real^1->real^N) x t) continuous_on interval[a,b]`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\t. (g:real^M->real^1->real^N) x t) =
                  (\p. g (fstcart p) (sndcart p)) o (\t. pastecart x t)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
      REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `(k:real^M->bool) PCROSS interval[a:real^1,b]` THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; PASTECART_IN_PCROSS]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\p. (g:real^M->real^1->real^N) (fstcart p) (sndcart p)`;
                 `(k:real^M->bool) PCROSS interval[a:real^1,b]`]
    COMPACT_UNIFORMLY_CONTINUOUS) THEN
  ASM_SIMP_TAC[COMPACT_PCROSS; COMPACT_INTERVAL; uniformly_continuous_on] THEN
  DISCH_TAC THEN REWRITE_TAC[continuous_on] THEN
  X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / (C + &1)`) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 <= C ==> &0 < C + &1`] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real^M` THEN STRIP_TAC THEN
  REWRITE_TAC[dist] THEN
  MP_TAC(ISPECL [`\t. (g:real^M->real^1->real^N) y t - g x t`; `a:real^1`; `b:real^1`;
                 `integral (interval[a,b]) (\t. (g:real^M->real^1->real^N) y t) -
                  integral (interval[a,b]) (\t. g x t)`;
                 `e / (C + &1)`] HAS_INTEGRAL_BOUND) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC HAS_INTEGRAL_SUB THEN CONJ_TAC THEN
      MATCH_MP_TAC INTEGRABLE_INTEGRAL THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LT_IMP_LE THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`pastecart (x:real^M) (t:real^1)`;
                                    `pastecart (y:real^M) (t:real^1)`]) THEN
      ASM_REWRITE_TAC[PASTECART_IN_PCROSS; FSTCART_PASTECART; SNDCART_PASTECART;
                      DIST_PASTECART_CANCEL] THEN
      REWRITE_TAC[dist]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `y < z ==> x <= y ==> x < z`) THEN
  SUBGOAL_THEN `e / (C + &1) * C = e - e / (C + &1)` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 <= C` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 < y ==> e - y < e`) THEN
  MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Cauchy estimate for the first derivative; joint continuity of the        *)
(* z-derivative of a jointly continuous family holomorphic in z.            *)
(* ------------------------------------------------------------------------- *)

let NS_P55L51_CAUCHY_D1 = prove
 (`!(f:complex->complex) u z r B.
     open u /\ f holomorphic_on u /\ &0 < r /\ cball(z,r) SUBSET u /\
     (!w. w IN cball(z,r) ==> norm(f w) <= B)
     ==> norm(complex_derivative f z) <= B / r`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:complex->complex`; `z:complex`; `r:real`; `B:real`; `1`]
    CAUCHY_INEQUALITY) THEN
  REWRITE_TAC[num_CONV `1`; higher_complex_derivative; FACT; REAL_POW_1] THEN
  REWRITE_TAC[ARITH; REAL_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON; CONTINUOUS_ON_SUBSET];
    ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET; BALL_SUBSET_CBALL; SUBSET_TRANS];
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IN_CBALL; dist; REAL_LE_REFL]]);;
let NS_P55L51_CDERIV_JOINT_CONT = prove
 (`!(G:real^M->complex->complex) s u.
     compact s /\ open u /\
     (\p. G (fstcart p) (sndcart p)) continuous_on (s PCROSS u) /\
     (!x. x IN s ==> G x holomorphic_on u)
     ==> (\p. complex_derivative (G (fstcart p)) (sndcart p)) continuous_on (s PCROSS u)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[continuous_on; FORALL_IN_PCROSS] THEN
  MAP_EVERY X_GEN_TAC [`x0:real^M`; `z0:complex`] THEN STRIP_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
  SUBGOAL_THEN `?r. &0 < r /\ cball(z0:complex,&2 * r) SUBSET u` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [OPEN_CONTAINS_CBALL]) THEN
    DISCH_THEN(MP_TAC o SPEC `z0:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r0:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `r0 / &2` THEN ASM_REWRITE_TAC[REAL_HALF] THEN
    ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_OF_NUM_EQ; ARITH_EQ] THEN
    ASM_MESON_TAC[REAL_ARITH `&2 * r0 / &2 = r0`];
    ALL_TAC] THEN
  SUBGOAL_THEN `complex_derivative ((G:real^M->complex->complex) x0) continuous at z0`
  MP_TAC THENL
   [SUBGOAL_THEN `complex_derivative ((G:real^M->complex->complex) x0) continuous_on u`
    MP_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_CONTINUOUS_ON THEN
      MATCH_MP_TAC HOLOMORPHIC_COMPLEX_DERIVATIVE THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[continuous_at] THEN DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN
  ASM_REWRITE_TAC[REAL_HALF] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`\p. (G:real^M->complex->complex) (fstcart p) (sndcart p)`;
                 `(s:real^M->bool) PCROSS cball(z0:complex,&2 * r)`]
    COMPACT_UNIFORMLY_CONTINUOUS) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[COMPACT_PCROSS; COMPACT_CBALL] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `(s:real^M->bool) PCROSS (u:complex->bool)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC PCROSS_MONO THEN ASM_REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[uniformly_continuous_on] THEN
  DISCH_THEN(MP_TAC o SPEC `e * r / &4`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min d1 (min r d2)` THEN
  ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  REWRITE_TAC[FORALL_PASTECART; PASTECART_IN_PCROSS] THEN
  MAP_EVERY X_GEN_TAC [`x:real^M`; `z:complex`] THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN STRIP_TAC THEN
  SUBGOAL_THEN `dist(x:real^M,x0) < d2 /\ dist(z:complex,z0) < d1 /\ dist(z,z0) < r`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`pastecart (x:real^M) (z:complex)`;
                   `pastecart (x0:real^M) (z0:complex)`] DIST_FSTCART) THEN
    MP_TAC(ISPECL [`pastecart (x:real^M) (z:complex)`;
                   `pastecart (x0:real^M) (z0:complex)`] DIST_SNDCART) THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `cball(z:complex,r) SUBSET cball(z0,&2 * r)` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_CBALL] THEN X_GEN_TAC `w:complex` THEN
    UNDISCH_TAC `dist(z:complex,z0) < r` THEN
    MP_TAC(ISPECL [`z0:complex`; `z:complex`; `w:complex`] DIST_TRIANGLE) THEN
    REWRITE_TAC[DIST_SYM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:complex) IN u` ASSUME_TAC THENL
   [SUBGOAL_THEN `(z:complex) IN cball(z,r)` MP_TAC THENL
     [REWRITE_TAC[CENTRE_IN_CBALL] THEN ASM_REAL_ARITH_TAC; ASM SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(complex_derivative ((G:real^M->complex->complex) x) z -
         complex_derivative (G x0) z) <= (e * r / &4) / r`
  MP_TAC THENL
   [MP_TAC(ISPECL [`\w. (G:real^M->complex->complex) x w - G x0 w`; `u:complex->bool`;
                   `z:complex`; `r:real`; `e * r / &4`] NS_P55L51_CAUCHY_D1) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN ASM_SIMP_TAC[ETA_AX];
        ASM_MESON_TAC[SUBSET_TRANS];
        X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(w:complex) IN cball(z0,&2 * r)` ASSUME_TAC THENL
         [ASM SET_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LT_IMP_LE THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`pastecart (x0:real^M) (w:complex)`;
                                      `pastecart (x:real^M) (w:complex)`]) THEN
        ASM_REWRITE_TAC[PASTECART_IN_PCROSS; FSTCART_PASTECART; SNDCART_PASTECART;
                        DIST_PASTECART_CANCEL] THEN
        REWRITE_TAC[dist] THEN DISCH_THEN MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[GSYM dist]];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC COMPLEX_DERIVATIVE_SUB THEN
    CONJ_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `u:complex->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e * r / &4) / r = e / &4` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < r` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[dist] THEN CONV_TAC NORM_ARITH);;

(* ------------------------------------------------------------------------- *)
(* Holomorphy of parameter integrals: a quadratic remainder criterion for   *)
(* complex derivatives, COMPLEX_TAYLOR with n = 1 and Cauchy estimates.    *)
(* ------------------------------------------------------------------------- *)

let NS_P55L51_QUAD_DERIV = prove
 (`!(f:complex->complex) c z0 r K.
     &0 < r /\
     (!z. norm(z - z0) < r ==> norm(f z - f z0 - c * (z - z0)) <= K * norm(z - z0) pow 2)
     ==> (f has_complex_derivative c) (at z0)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[has_complex_derivative; HAS_DERIVATIVE_AT_ALT; LINEAR_COMPLEX_MUL] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  EXISTS_TAC `min r (e / (abs K + &1))` THEN
  ASM_SIMP_TAC[REAL_LT_MIN; REAL_LT_DIV; REAL_ARITH `&0 < abs K + &1`] THEN
  X_GEN_TAC `y:complex` THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `K * norm(y - z0:complex) pow 2` THEN
  ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs K * norm(y - z0:complex) pow 2` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_2; REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs K * e / (abs K + &1)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_ABS_POS; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `(k * e) * i = e * (k * i)`] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  REWRITE_TAC[GSYM real_div] THEN
  SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&0 < abs K + &1`] THEN REAL_ARITH_TAC);;

let NS_P55L51_VSUM_01 = prove
 (`!(g:num->complex) w z.
     vsum (0..1) (\i. g i * (z - w) pow i / Cx(&(FACT i))) = g 0 + g 1 * (z - w)`,
  REWRITE_TAC[num_CONV `1`; VSUM_CLAUSES_NUMSEG; LE_0; FACT; complex_pow] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[COMPLEX_MUL_RID; COMPLEX_DIV_1]);;

let NS_P55L51_HOLO_PARAM_DERIV = prove
 (`!(G:real^1->complex->complex) a b u z0.
     open u /\
     (\p. G (fstcart p) (sndcart p)) continuous_on (interval[a,b] PCROSS u) /\
     (!t. t IN interval[a,b] ==> G t holomorphic_on u) /\ z0 IN u
     ==> ((\w. integral (interval[a,b]) (\t. G t w)) has_complex_derivative
          integral (interval[a,b]) (\t. complex_derivative (G t) z0)) (at z0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?r. &0 < r /\ cball(z0:complex,&2 * r) SUBSET u` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [OPEN_CONTAINS_CBALL]) THEN
    DISCH_THEN(MP_TAC o SPEC `z0:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r0:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `r0 / &2` THEN ASM_REWRITE_TAC[REAL_HALF] THEN
    ASM_MESON_TAC[REAL_ARITH `&2 * r0 / &2 = r0`];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?M. &0 < M /\ !t w. t IN interval[a,b] /\ w IN cball(z0,&2 * r)
                       ==> norm((G:real^1->complex->complex) t w) <= M`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `IMAGE (\p. (G:real^1->complex->complex) (fstcart p) (sndcart p))
                        (interval[a:real^1,b] PCROSS cball(z0:complex,&2 * r))`
      COMPACT_IMP_BOUNDED) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
      SIMP_TAC[COMPACT_PCROSS; COMPACT_INTERVAL; COMPACT_CBALL] THEN
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `interval[a:real^1,b] PCROSS (u:complex->bool)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC PCROSS_MONO THEN
      ASM_REWRITE_TAC[SUBSET_REFL];
      ALL_TAC] THEN
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; FORALL_IN_PCROSS] THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN u ==> (\t. (G:real^1->complex->complex) t w) continuous_on interval[a,b]`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\t. (G:real^1->complex->complex) t w) =
                  (\p. G (fstcart p) (sndcart p)) o (\t. pastecart t w)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
      REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `interval[a:real^1,b] PCROSS (u:complex->bool)` THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; PASTECART_IN_PCROSS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\t. complex_derivative ((G:real^1->complex->complex) t) z0) continuous_on interval[a,b]`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`G:real^1->complex->complex`; `interval[a:real^1,b]`; `u:complex->bool`]
      NS_P55L51_CDERIV_JOINT_CONT) THEN
    ASM_REWRITE_TAC[COMPACT_INTERVAL] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(\t. complex_derivative ((G:real^1->complex->complex) t) z0) =
                  (\p. complex_derivative (G (fstcart p)) (sndcart p)) o (\t. pastecart t z0)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
      REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `interval[a:real^1,b] PCROSS (u:complex->bool)` THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; PASTECART_IN_PCROSS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ball(z0:complex,r) SUBSET u` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `cball(z0:complex,&2 * r)` THEN
    ASM_REWRITE_TAC[SUBSET; IN_BALL; IN_CBALL] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t z. t IN interval[a,b] /\ z IN ball(z0,r)
          ==> norm((G:real^1->complex->complex) t z - G t z0 -
                   complex_derivative (G t) z0 * (z - z0))
              <= (&2 * M / r pow 2) * norm(z - z0) pow 2`
  ASSUME_TAC THENL
   [MAP_EVERY X_GEN_TAC [`t:real^1`; `z:complex`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`\i. higher_complex_derivative i ((G:real^1->complex->complex) t)`;
                   `1`; `ball(z0:complex,r)`; `&2 * M / r pow 2`] COMPLEX_TAYLOR) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[CONVEX_BALL] THEN CONJ_TAC THENL
       [MAP_EVERY X_GEN_TAC [`i:num`; `x:complex`] THEN STRIP_TAC THEN
        MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_AT_WITHIN THEN
        REWRITE_TAC[GSYM ADD1; higher_complex_derivative] THEN
        REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
        MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
        EXISTS_TAC `u:complex->bool` THEN ASM_REWRITE_TAC[] THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC HOLOMORPHIC_HIGHER_COMPLEX_DERIVATIVE THEN ASM_SIMP_TAC[];
          ASM SET_TAC[]];
        X_GEN_TAC `x:complex` THEN DISCH_TAC THEN
        MP_TAC(ISPECL [`(G:real^1->complex->complex) t`; `x:complex`; `r:real`; `M:real`;
                       `1 + 1`] CAUCHY_INEQUALITY) THEN
        REWRITE_TAC[ARITH; FACT] THEN CONV_TAC NUM_REDUCE_CONV THEN
        REWRITE_TAC[REAL_ARITH `&2 * M / r = &2 * M / r`] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        SUBGOAL_THEN `cball(x:complex,r) SUBSET cball(z0,&2 * r)` ASSUME_TAC THENL
         [REWRITE_TAC[SUBSET; IN_CBALL] THEN X_GEN_TAC `y:complex` THEN
          UNDISCH_TAC `(x:complex) IN ball(z0,r)` THEN REWRITE_TAC[IN_BALL] THEN
          MP_TAC(ISPECL [`z0:complex`; `x:complex`; `y:complex`] DIST_TRIANGLE) THEN
          REAL_ARITH_TAC;
          ALL_TAC] THEN
        REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `u:complex->bool` THEN
          ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON] THEN ASM_MESON_TAC[SUBSET_TRANS];
          MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `u:complex->bool` THEN
          ASM_SIMP_TAC[] THEN ASM_MESON_TAC[SUBSET_TRANS; BALL_SUBSET_CBALL];
          X_GEN_TAC `y:complex` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[] THEN
          FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
          ASM_REWRITE_TAC[IN_CBALL; dist; REAL_LE_REFL]]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`z0:complex`; `z:complex`]) THEN
    ASM_REWRITE_TAC[CENTRE_IN_BALL; NS_P55L51_VSUM_01] THEN
    REWRITE_TAC[num_CONV `1`; higher_complex_derivative; FACT] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_DIV_1] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC NS_P55L51_QUAD_DERIV THEN
  MAP_EVERY EXISTS_TAC [`r:real`; `(&2 * M / r pow 2) * content(interval[a:real^1,b])`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(z:complex) IN u` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
    ASM_REWRITE_TAC[IN_BALL; dist] THEN ASM_MESON_TAC[NORM_SUB];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\t. (G:real^1->complex->complex) t z - G t z0 - complex_derivative (G t) z0 * (z - z0)`;
    `a:real^1`; `b:real^1`;
    `integral (interval[a,b]) (\t. (G:real^1->complex->complex) t z) -
     integral (interval[a,b]) (\t. G t z0) -
     integral (interval[a,b]) (\t. complex_derivative (G t) z0) * (z - z0)`;
    `(&2 * M / r pow 2) * norm(z - z0:complex) pow 2`] HAS_INTEGRAL_BOUND) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_POW_LE];
      MATCH_MP_TAC HAS_INTEGRAL_SUB THEN CONJ_TAC THENL
       [MATCH_MP_TAC HAS_INTEGRAL_SUB THEN CONJ_TAC THEN
        MATCH_MP_TAC INTEGRABLE_INTEGRAL THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
        ASM_SIMP_TAC[];
        MATCH_MP_TAC HAS_INTEGRAL_COMPLEX_RMUL THEN
        MATCH_MP_TAC INTEGRABLE_INTEGRAL THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
        ASM_SIMP_TAC[]];
      X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_BALL; dist] THEN
      ASM_MESON_TAC[NORM_SUB]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN BINOP_TAC THENL [REWRITE_TAC[]; REAL_ARITH_TAC]);;

let NS_P55L51_HOLO_PARAM = prove
 (`!(G:real^1->complex->complex) a b u.
     open u /\
     (\p. G (fstcart p) (sndcart p)) continuous_on (interval[a,b] PCROSS u) /\
     (!t. t IN interval[a,b] ==> G t holomorphic_on u)
     ==> (\w. integral (interval[a,b]) (\t. G t w)) holomorphic_on u /\
         !z. z IN u
             ==> complex_derivative (\w. integral (interval[a,b]) (\t. G t w)) z =
                 integral (interval[a,b]) (\t. complex_derivative (G t) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z. z IN u ==> ((\w. integral (interval[a,b]) (\t. (G:real^1->complex->complex) t w))
                    has_complex_derivative
                    integral (interval[a,b]) (\t. complex_derivative (G t) z)) (at z)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_HOLO_PARAM_DERIV THEN
    EXISTS_TAC `u:complex->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[HOLOMORPHIC_ON_OPEN] THEN ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
    ASM_SIMP_TAC[]]);;

(* ========================================================================= *)
(* Fragment f1: the calculus of families on [0,B] x O.                      *)
(* ========================================================================= *)

let NS_P55L51_IN_IB = prove
 (`!X B. X IN interval[vec 0,lift B] <=> &0 <= drop X /\ drop X <= B`,
  REWRITE_TAC[IN_INTERVAL_1; DROP_VEC; LIFT_DROP]);;

let NS_P55L51_FD_UNIQUE = prove
 (`!B (Fm:real^1->complex->complex) X z d.
     &0 < B /\ X IN interval[vec 0,lift B] /\
     ((\x. Fm x z) has_vector_derivative d) (at X within interval[vec 0,lift B])
     ==> p51_fD B Fm X z = d`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_fD] THEN
  MATCH_MP_TAC VECTOR_DERIVATIVE_WITHIN_CLOSED_INTERVAL THEN
  ASM_REWRITE_TAC[DROP_VEC; LIFT_DROP]);;

let NS_P55L51_FD_EQ = prove
 (`!B (Fm:real^1->complex->complex) Gm X z.
     X IN interval[vec 0,lift B] /\
     (!x. x IN interval[vec 0,lift B] ==> Fm x z = Gm x z)
     ==> p51_fD B Fm X z = p51_fD B Gm X z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_fD; vector_derivative] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `d:complex` THEN
  EQ_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_WITHIN THENL
   [EXISTS_TAC `\x. (Fm:real^1->complex->complex) x z`;
    EXISTS_TAC `\x. (Gm:real^1->complex->complex) x z`] THEN
  EXISTS_TAC `&1` THEN ASM_SIMP_TAC[REAL_LT_01]);;

let NS_P55L51_FCONT_EQ = prove
 (`!B O (Fm:real^1->complex->complex) Gm.
     p51_fcont B O Fm /\
     (!X z. X IN interval[vec 0,lift B] /\ z IN O ==> Fm X z = Gm X z)
     ==> p51_fcont B O Gm`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p51_fcont] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
    EXISTS_TAC `\p:real^(1,2)finite_sum. (Fm:real^1->complex->complex) (fstcart p) (sndcart p)` THEN
    ASM_SIMP_TAC[FORALL_IN_PCROSS; FSTCART_PASTECART; SNDCART_PASTECART];
    X_GEN_TAC `X:real^1` THEN DISCH_TAC THEN MATCH_MP_TAC HOLOMORPHIC_TRANSFORM THEN
    EXISTS_TAC `(Fm:real^1->complex->complex) X` THEN ASM_SIMP_TAC[]]);;

let NS_P55L51_FC_EQ = prove
 (`!j B O (Fm:real^1->complex->complex) Gm.
     p51_fC j B O Fm /\
     (!X z. X IN interval[vec 0,lift B] /\ z IN O ==> Fm X z = Gm X z)
     ==> p51_fC j B O Gm`,
  INDUCT_TAC THEN REWRITE_TAC[p51_fC] THENL
   [MESON_TAC[NS_P55L51_FCONT_EQ]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[NS_P55L51_FCONT_EQ];
    MAP_EVERY X_GEN_TAC [`X:real^1`; `z:complex`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `p51_fD B (Gm:real^1->complex->complex) X z = p51_fD B Fm X z`
    SUBST1_TAC THENL
     [MATCH_MP_TAC NS_P55L51_FD_EQ THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_WITHIN THEN
    EXISTS_TAC `\x. (Fm:real^1->complex->complex) x z` THEN
    EXISTS_TAC `&1` THEN ASM_SIMP_TAC[REAL_LT_01];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `p51_fD B (Fm:real^1->complex->complex)` THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_FD_EQ THEN ASM_MESON_TAC[]]);;

let NS_P55L51_FC_FCONT = prove
 (`!j B O (Fm:real^1->complex->complex). p51_fC j B O Fm ==> p51_fcont B O Fm`,
  INDUCT_TAC THEN SIMP_TAC[p51_fC]);;

let NS_P55L51_FC_SUC_IMP = prove
 (`!j B O (Fm:real^1->complex->complex). p51_fC (SUC j) B O Fm ==> p51_fC j B O Fm`,
  INDUCT_TAC THENL [SIMP_TAC[p51_fC]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[p51_fC] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[]);;

let NS_P55L51_FC_LE = prove
 (`!i j B O (Fm:real^1->complex->complex).
     p51_fC j B O Fm /\ i <= j ==> p51_fC i B O Fm`,
  GEN_TAC THEN INDUCT_TAC THENL
   [SIMP_TAC[LE] THEN MESON_TAC[]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `i = SUC j` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[NS_P55L51_FC_SUC_IMP]; ASM_ARITH_TAC]);;

let NS_P55L51_FAM_FD = prove
 (`!B O (Fm:real^1->complex->complex).
     p51_fam B O Fm
     ==> p51_fam B O (p51_fD B Fm) /\
         !X z. X IN interval[vec 0,lift B] /\ z IN O
               ==> ((\x. Fm x z) has_vector_derivative p51_fD B Fm X z)
                   (at X within interval[vec 0,lift B])`,
  REWRITE_TAC[p51_fam] THEN REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `SUC j`) THEN SIMP_TAC[p51_fC];
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC 0`) THEN REWRITE_TAC[p51_fC] THEN
    ASM_SIMP_TAC[]]);;

let NS_P55L51_FAM_EQ = prove
 (`!B O (Fm:real^1->complex->complex) Gm.
     p51_fam B O Fm /\
     (!X z. X IN interval[vec 0,lift B] /\ z IN O ==> Fm X z = Gm X z)
     ==> p51_fam B O Gm`,
  REWRITE_TAC[p51_fam] THEN MESON_TAC[NS_P55L51_FC_EQ]);;

let NS_P55L51_FCONT_SLICE_X = prove
 (`!B O (Fm:real^1->complex->complex) z.
     p51_fcont B O Fm /\ z IN O
     ==> (\x. Fm x z) continuous_on interval[vec 0,lift B]`,
  REWRITE_TAC[p51_fcont] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x. (Fm:real^1->complex->complex) x z) =
                (\p. Fm (fstcart p) (sndcart p)) o (\x. pastecart x z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
    REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `interval[vec 0,lift B] PCROSS (O:complex->bool)` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; PASTECART_IN_PCROSS]]);;
let NS_P55L51_FC_SUC_INTRO = prove
 (`!j B O (H:real^1->complex->complex) H'.
     &0 < B /\ p51_fcont B O H /\
     (!X z. X IN interval[vec 0,lift B] /\ z IN O
            ==> ((\x. H x z) has_vector_derivative H' X z)
                (at X within interval[vec 0,lift B])) /\
     p51_fC j B O H'
     ==> p51_fC (SUC j) B O H`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_fC] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!X z. X IN interval[vec 0,lift B] /\ z IN O
                      ==> p51_fD B (H:real^1->complex->complex) X z = H' X z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_FD_UNIQUE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC NS_P55L51_FC_EQ THEN EXISTS_TAC `H':real^1->complex->complex` THEN
  ASM_SIMP_TAC[]);;

let NS_P55L51_FCONT_ADD = prove
 (`!B O (Fm:real^1->complex->complex) Gm.
     p51_fcont B O Fm /\ p51_fcont B O Gm
     ==> p51_fcont B O (\X z. Fm X z + Gm X z)`,
  REWRITE_TAC[p51_fcont] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_ADD THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HOLOMORPHIC_ON_ADD THEN ASM_SIMP_TAC[ETA_AX]]);;

let NS_P55L51_FCONT_MUL = prove
 (`!B O (Fm:real^1->complex->complex) Gm.
     p51_fcont B O Fm /\ p51_fcont B O Gm
     ==> p51_fcont B O (\X z. Fm X z * Gm X z)`,
  REWRITE_TAC[p51_fcont] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_SIMP_TAC[ETA_AX]]);;

let NS_P55L51_FCONT_CONST = prove
 (`!B O (c:complex->complex).
     c holomorphic_on O ==> p51_fcont B O (\X z. c z)`,
  REWRITE_TAC[p51_fcont] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ETA_AX] THEN
  SUBGOAL_THEN `(\p:real^(1,2)finite_sum. (c:complex->complex) (sndcart p)) = c o sndcart`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
  SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_SNDCART] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `O:complex->bool` THEN
  ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_PCROSS; SNDCART_PASTECART] THEN
  SIMP_TAC[]);;

let NS_P55L51_FC_ADD = prove
 (`!j B O (Fm:real^1->complex->complex) Gm.
     &0 < B /\ p51_fC j B O Fm /\ p51_fC j B O Gm
     ==> p51_fC j B O (\X z. Fm X z + Gm X z)`,
  INDUCT_TAC THENL [SIMP_TAC[p51_fC; NS_P55L51_FCONT_ADD]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[p51_fC]) THEN
  MATCH_MP_TAC NS_P55L51_FC_SUC_INTRO THEN
  EXISTS_TAC `\X z. p51_fD B (Fm:real^1->complex->complex) X z + p51_fD B Gm X z` THEN
  ASM_SIMP_TAC[NS_P55L51_FCONT_ADD] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD THEN ASM_SIMP_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX]]);;

let NS_P55L51_FC_MUL = prove
 (`!j B O (Fm:real^1->complex->complex) Gm.
     &0 < B /\ p51_fC j B O Fm /\ p51_fC j B O Gm
     ==> p51_fC j B O (\X z. Fm X z * Gm X z)`,
  INDUCT_TAC THENL [SIMP_TAC[p51_fC; NS_P55L51_FCONT_MUL]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `p51_fC j B O (Fm:real^1->complex->complex) /\ p51_fC j B O Gm`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[NS_P55L51_FC_SUC_IMP]; ALL_TAC] THEN
  UNDISCH_TAC `p51_fC (SUC j) B O (Gm:real^1->complex->complex)` THEN
  UNDISCH_TAC `p51_fC (SUC j) B O (Fm:real^1->complex->complex)` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[p51_fC]) THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[p51_fC]) THEN
  MATCH_MP_TAC NS_P55L51_FC_SUC_INTRO THEN
  EXISTS_TAC `\X z. (Fm:real^1->complex->complex) X z * p51_fD B Gm X z +
                    p51_fD B Fm X z * Gm X z` THEN
  ASM_SIMP_TAC[NS_P55L51_FCONT_MUL] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`( * ):complex->complex->complex`;
                   `\x. (Fm:real^1->complex->complex) x z`;
                   `\x. (Gm:real^1->complex->complex) x z`;
                   `p51_fD B (Fm:real^1->complex->complex) X z`;
                   `p51_fD B (Gm:real^1->complex->complex) X z`;
                   `X:real^1`; `interval[vec 0,lift B]`]
      HAS_VECTOR_DERIVATIVE_BILINEAR_WITHIN) THEN
    ASM_SIMP_TAC[BILINEAR_COMPLEX_MUL];
    MATCH_MP_TAC NS_P55L51_FC_ADD THEN ASM_SIMP_TAC[ETA_AX]]);;
let NS_P55L51_FC_CONST = prove
 (`!j B O (c:complex->complex).
     &0 < B /\ c holomorphic_on O ==> p51_fC j B O (\X z. c z)`,
  INDUCT_TAC THENL [SIMP_TAC[p51_fC; NS_P55L51_FCONT_CONST]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_FC_SUC_INTRO THEN
  EXISTS_TAC `\X:real^1 z:complex. Cx(&0)` THEN
  ASM_SIMP_TAC[NS_P55L51_FCONT_CONST; GSYM COMPLEX_VEC_0; HAS_VECTOR_DERIVATIVE_CONST] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`B:real`; `O:complex->bool`; `\z:complex. Cx(&0)`]) THEN
  ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST; COMPLEX_VEC_0]);;

let NS_P55L51_FC_XID = prove
 (`!j B O. &0 < B ==> p51_fC j B O (\X:real^1 z:complex. Cx(drop X))`,
  INDUCT_TAC THENL
   [REWRITE_TAC[p51_fC; p51_fcont; HOLOMORPHIC_ON_CONST] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(\p:real^(1,2)finite_sum. Cx(drop(fstcart p))) = (Cx o drop) o fstcart`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
    SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_FSTCART] THEN
    MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
    REWRITE_TAC[linear; o_THM; DROP_ADD; DROP_CMUL; CX_ADD; CX_MUL; COMPLEX_CMUL];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_FC_SUC_INTRO THEN
  EXISTS_TAC `\X:real^1 z:complex. Cx(&1)` THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FC_FCONT THEN EXISTS_TAC `j:num` THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN REWRITE_TAC[has_vector_derivative] THEN
    SUBGOAL_THEN `(\x:real^1. drop x % Cx(&1)) = (\x. Cx(drop x))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; COMPLEX_CMUL; COMPLEX_MUL_RID]; ALL_TAC] THEN
    MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
    REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; CX_ADD; CX_MUL; COMPLEX_CMUL];
    MP_TAC(ISPECL [`j:num`; `B:real`; `O:complex->bool`; `\z:complex. Cx(&1)`]
      NS_P55L51_FC_CONST) THEN
    ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST]]);;
let NS_P55L51_FC_CMUL = prove
 (`!j B O c (Fm:real^1->complex->complex).
     &0 < B /\ p51_fC j B O Fm ==> p51_fC j B O (\X z. c * Fm X z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`j:num`; `B:real`; `O:complex->bool`; `\X:real^1 z:complex. c:complex`;
                 `Fm:real^1->complex->complex`] NS_P55L51_FC_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`j:num`; `B:real`; `O:complex->bool`; `\z:complex. c:complex`]
    NS_P55L51_FC_CONST) THEN
  ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST]);;

let NS_P55L51_FC_NEG = prove
 (`!j B O (Fm:real^1->complex->complex).
     &0 < B /\ p51_fC j B O Fm ==> p51_fC j B O (\X z. --(Fm X z))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_FC_EQ THEN
  EXISTS_TAC `\X z. --Cx(&1) * (Fm:real^1->complex->complex) X z` THEN
  ASM_SIMP_TAC[NS_P55L51_FC_CMUL] THEN
  REWRITE_TAC[COMPLEX_MUL_LNEG; COMPLEX_MUL_LID]);;

let NS_P55L51_FC_SUB = prove
 (`!j B O (Fm:real^1->complex->complex) Gm.
     &0 < B /\ p51_fC j B O Fm /\ p51_fC j B O Gm
     ==> p51_fC j B O (\X z. Fm X z - Gm X z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_FC_EQ THEN
  EXISTS_TAC `\X z. (Fm:real^1->complex->complex) X z + --(Gm X z)` THEN
  REWRITE_TAC[complex_sub] THEN
  MP_TAC(ISPECL [`j:num`; `B:real`; `O:complex->bool`; `Fm:real^1->complex->complex`;
                 `\X z. --((Gm:real^1->complex->complex) X z)`] NS_P55L51_FC_ADD) THEN
  ASM_SIMP_TAC[NS_P55L51_FC_NEG]);;

let NS_P55L51_FC_XMUL = prove
 (`!j B O (Fm:real^1->complex->complex).
     &0 < B /\ p51_fC j B O Fm ==> p51_fC j B O (p51_fX Fm)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `p51_fX (Fm:real^1->complex->complex) =
                (\X z. (\X:real^1 z:complex. Cx(drop X)) X z * Fm X z)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; p51_fX]; ALL_TAC] THEN
  MATCH_MP_TAC NS_P55L51_FC_MUL THEN ASM_SIMP_TAC[NS_P55L51_FC_XID]);;

let NS_P55L51_FC_VSUM = prove
 (`!j B O (G:num->real^1->complex->complex) s.
     &0 < B /\ FINITE s /\ (!i. i IN s ==> p51_fC j B O (G i))
     ==> p51_fC j B O (\X z. vsum s (\i. G i X z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `!i. i IN s ==> p51_fC j B O ((G:num->real^1->complex->complex) i)` THEN
  UNDISCH_TAC `FINITE (s:num->bool)` THEN
  SPEC_TAC(`s:num->bool`,`s:num->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN SIMP_TAC[VSUM_CLAUSES] THEN CONJ_TAC THENL
   [REWRITE_TAC[NOT_IN_EMPTY; COMPLEX_VEC_0] THEN
    MP_TAC(ISPECL [`j:num`; `B:real`; `O:complex->bool`; `\z:complex. Cx(&0)`]
      NS_P55L51_FC_CONST) THEN
    ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:num`; `t:num->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`j:num`; `B:real`; `O:complex->bool`;
                 `(G:num->real^1->complex->complex) x`;
                 `\X z. vsum t (\i. (G:num->real^1->complex->complex) i X z)`]
    NS_P55L51_FC_ADD) THEN
  ASM_SIMP_TAC[ETA_AX]);;
let NS_P55L51_INTEGRAL_SCALE01 = prove
 (`!(g:real^1->real^N) x.
     &0 < drop x /\ g continuous_on interval[vec 0,x]
     ==> integral (interval[vec 0,vec 1]) (\t. g(drop t % x)) =
         inv(drop x) % integral (interval[vec 0,x]) g`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRAL_UNIQUE THEN
  MP_TAC(ISPECL [`g:real^1->real^N`; `integral (interval[vec 0,x]) (g:real^1->real^N)`;
                 `interval[vec 0:real^1,x]`; `drop x`; `vec 0:real^1`]
    HAS_INTEGRAL_AFFINITY) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[INTEGRABLE_INTEGRAL; INTEGRABLE_CONTINUOUS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[IMAGE_AFFINITY_INTERVAL; DIMINDEX_1; REAL_POW_1; VECTOR_ADD_RID;
              VECTOR_MUL_RZERO; VECTOR_NEG_0] THEN
  SUBGOAL_THEN `~(interval[vec 0:real^1,x] = {})` (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[INTERVAL_EQ_EMPTY_1; DROP_VEC] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE; REAL_ARITH `&0 < x ==> abs x = x`] THEN
  SUBGOAL_THEN `inv(drop x) % (x:real^1) = vec 1` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL; DROP_VEC] THEN
    MATCH_MP_TAC REAL_MUL_LINV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:real^1` THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL] THEN REAL_ARITH_TAC);;
let NS_P55L51_FZ_ALT = prove
 (`!(Fm:real^1->complex->complex) X. p51_fZ Fm X = complex_derivative (Fm X)`,
  REWRITE_TAC[FUN_EQ_THM; p51_fZ]);;

let NS_P55L51_FCONT_Z = prove
 (`!B O (Fm:real^1->complex->complex).
     open O /\ p51_fcont B O Fm ==> p51_fcont B O (p51_fZ Fm)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p51_fcont; NS_P55L51_FZ_ALT] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L51_CDERIV_JOINT_CONT THEN ASM_REWRITE_TAC[COMPACT_INTERVAL];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_COMPLEX_DERIVATIVE THEN
    ASM_SIMP_TAC[]]);;

let NS_P55L51_SCALE_IN_IB = prove
 (`!B (X:real^1) t.
     X IN interval[vec 0,lift B] /\ t IN interval[vec 0,vec 1]
     ==> drop t % X IN interval[vec 0,lift B]`,
  REWRITE_TAC[IN_INTERVAL_1; DROP_VEC; LIFT_DROP; DROP_CMUL] THEN
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * drop X` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC]]);;

let NS_P55L51_FCONT_SCALE_JOINT = prove
 (`!B O (Fm:real^1->complex->complex) k.
     p51_fcont B O Fm
     ==> (\q:real^((1,2)finite_sum,1)finite_sum.
            Cx(drop(sndcart q) pow k) *
            Fm (drop(sndcart q) % fstcart(fstcart q)) (sndcart(fstcart q)))
         continuous_on ((interval[vec 0,lift B] PCROSS O) PCROSS interval[vec 0,vec 1])`,
  REWRITE_TAC[p51_fcont] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC THENL
   [REWRITE_TAC[CX_POW] THEN MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_POW THEN
    MATCH_MP_TAC CONTINUOUS_ON_CX_DROP THEN
    SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_SNDCART];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\q:real^((1,2)finite_sum,1)finite_sum.
       (Fm:real^1->complex->complex) (drop(sndcart q) % fstcart(fstcart q)) (sndcart(fstcart q))) =
    (\p. Fm (fstcart p) (sndcart p)) o
    (\q. pastecart (drop(sndcart q) % fstcart(fstcart q)) (sndcart(fstcart q)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_MUL THEN
      SIMP_TAC[o_DEF; LIFT_DROP; ETA_AX] THEN CONJ_TAC THEN
      MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
      REWRITE_TAC[LINEAR_SNDCART] THEN
      SUBGOAL_THEN `(\x:real^((1,2)finite_sum,1)finite_sum. fstcart(fstcart x)) =
                    fstcart o fstcart` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC LINEAR_COMPOSE THEN REWRITE_TAC[LINEAR_FSTCART];
      SUBGOAL_THEN `(\x:real^((1,2)finite_sum,1)finite_sum. sndcart(fstcart x)) =
                    sndcart o fstcart` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
      MATCH_MP_TAC LINEAR_COMPOSE THEN REWRITE_TAC[LINEAR_FSTCART; LINEAR_SNDCART]];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `interval[vec 0,lift B] PCROSS (O:complex->bool)` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_PCROSS; PASTECART_IN_PCROSS;
                FSTCART_PASTECART; SNDCART_PASTECART] THEN
    REWRITE_TAC[FORALL_PASTECART; PASTECART_IN_PCROSS; FSTCART_PASTECART;
                SNDCART_PASTECART] THEN
    SIMP_TAC[NS_P55L51_SCALE_IN_IB]]);;
let NS_P55L51_FCONT_M = prove
 (`!B O k (Fm:real^1->complex->complex).
     open O /\ p51_fcont B O Fm ==> p51_fcont B O (p51_fM k Fm)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `k:num` o MATCH_MP NS_P55L51_FCONT_SCALE_JOINT) THEN
  REWRITE_TAC[p51_fcont] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L51_CONT_ON_LOCAL THEN
    REWRITE_TAC[FORALL_IN_PCROSS] THEN
    MAP_EVERY X_GEN_TAC [`X0:real^1`; `z0:complex`] THEN STRIP_TAC THEN
    FIRST_ASSUM(MP_TAC o GEN_REWRITE_RULE I [OPEN_CONTAINS_CBALL]) THEN
    DISCH_THEN(MP_TAC o SPEC `z0:complex`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `r:real` THEN
    EXISTS_TAC `interval[vec 0,lift B] PCROSS cball(z0:complex,r)` THEN
    ASM_REWRITE_TAC[PASTECART_IN_PCROSS; CENTRE_IN_CBALL] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_INTER; FORALL_PASTECART; PASTECART_IN_PCROSS; IN_BALL] THEN
      MAP_EVERY X_GEN_TAC [`X:real^1`; `z:complex`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[IN_CBALL] THEN
      MP_TAC(ISPECL [`pastecart (X0:real^1) (z0:complex)`;
                     `pastecart (X:real^1) (z:complex)`] DIST_SNDCART) THEN
      REWRITE_TAC[SNDCART_PASTECART] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[p51_fM] THEN
    MP_TAC(ISPECL
     [`\(p:real^(1,2)finite_sum) (t:real^1).
         Cx(drop t pow k) * (Fm:real^1->complex->complex) (drop t % fstcart p) (sndcart p)`;
      `interval[vec 0,lift B] PCROSS cball(z0:complex,r)`; `vec 0:real^1`; `vec 1:real^1`]
      NS_P55L51_PARAM_CONT_COMPACT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    SIMP_TAC[COMPACT_PCROSS; COMPACT_INTERVAL; COMPACT_CBALL] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `(interval[vec 0,lift B] PCROSS (O:complex->bool)) PCROSS
                interval[vec 0:real^1,vec 1]` THEN
    ASM_REWRITE_TAC[] THEN
    REPEAT(MATCH_MP_TAC PCROSS_MONO THEN REWRITE_TAC[SUBSET_REFL]) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `X:real^1` THEN DISCH_TAC THEN
  SUBGOAL_THEN `p51_fM k (Fm:real^1->complex->complex) X =
                (\w. integral (interval[vec 0,vec 1])
                       (\t. Cx(drop t pow k) * Fm (drop t % X) w))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; p51_fM]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\(t:real^1) (w:complex). Cx(drop t pow k) * (Fm:real^1->complex->complex) (drop t % X) w`;
    `vec 0:real^1`; `vec 1:real^1`; `O:complex->bool`] NS_P55L51_HOLO_PARAM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\p:real^(1,2)finite_sum.
         Cx(drop(fstcart p) pow k) *
         (Fm:real^1->complex->complex) (drop(fstcart p) % X) (sndcart p)) =
      (\q:real^((1,2)finite_sum,1)finite_sum.
         Cx(drop(sndcart q) pow k) *
         Fm (drop(sndcart q) % fstcart(fstcart q)) (sndcart(fstcart q))) o
      (\p. pastecart (pastecart X (sndcart p)) (fstcart p))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
        SIMP_TAC[CONTINUOUS_ON_CONST; LINEAR_CONTINUOUS_ON; LINEAR_SNDCART];
        SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_FSTCART; ETA_AX]];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `(interval[vec 0,lift B] PCROSS (O:complex->bool)) PCROSS
                  interval[vec 0:real^1,vec 1]` THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_PCROSS; PASTECART_IN_PCROSS;
                  FSTCART_PASTECART; SNDCART_PASTECART] THEN
      ASM_SIMP_TAC[]];
    X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST; ETA_AX] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[p51_fcont]) THEN
    ASM_MESON_TAC[NS_P55L51_SCALE_IN_IB]]);;
let NS_P55L51_FCONT_SCALE_ST = prove
 (`!B O (Fm:real^1->complex->complex) k z.
     p51_fcont B O Fm /\ z IN O
     ==> (\q:real^(1,1)finite_sum.
            Cx(drop(fstcart q) pow k) * Fm (drop(fstcart q) % sndcart q) z)
         continuous_on (interval[vec 0,vec 1] PCROSS interval[vec 0,lift B])`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o SPEC `k:num` o MATCH_MP NS_P55L51_FCONT_SCALE_JOINT) THEN
  SUBGOAL_THEN
   `(\q:real^(1,1)finite_sum.
       Cx(drop(fstcart q) pow k) * (Fm:real^1->complex->complex) (drop(fstcart q) % sndcart q) z) =
    (\q:real^((1,2)finite_sum,1)finite_sum.
       Cx(drop(sndcart q) pow k) *
       Fm (drop(sndcart q) % fstcart(fstcart q)) (sndcart(fstcart q))) o
    (\q. pastecart (pastecart (sndcart q) z) (fstcart q))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
      SIMP_TAC[CONTINUOUS_ON_CONST; LINEAR_CONTINUOUS_ON; LINEAR_SNDCART];
      SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_FSTCART; ETA_AX]];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `(interval[vec 0,lift B] PCROSS (O:complex->bool)) PCROSS
                interval[vec 0:real^1,vec 1]` THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_PCROSS; PASTECART_IN_PCROSS;
                FSTCART_PASTECART; SNDCART_PASTECART] THEN
    ASM_SIMP_TAC[]]);;

let NS_P55L51_HASDER_SCALE = prove
 (`!B O (Fm:real^1->complex->complex) z s t.
     p51_fC (SUC 0) B O Fm /\ z IN O /\ s IN interval[vec 0,vec 1] /\
     t IN interval[vec 0,lift B]
     ==> ((\t. Fm (drop s % t) z) has_vector_derivative
          (drop s % p51_fD B Fm (drop s % t) z)) (at t within interval[vec 0,lift B])`,
  REWRITE_TAC[p51_fC] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `drop s % (t:real^1) IN interval[vec 0,lift B]` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_P55L51_SCALE_IN_IB]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`drop s % (t:real^1)`; `z:complex`]) THEN
  ASM_REWRITE_TAC[has_vector_derivative] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\t:real^1. (Fm:real^1->complex->complex) (drop s % t) z) =
    (\x. Fm x z) o (\t. drop s % t)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\h:real^1. drop h % drop s % p51_fD B (Fm:real^1->complex->complex) (drop s % t) z) =
    (\h. drop h % p51_fD B Fm (drop s % t) z) o (\h. drop s % h)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; DROP_CMUL; VECTOR_MUL_ASSOC] THEN
    REWRITE_TAC[REAL_MUL_SYM];
    ALL_TAC] THEN
  MATCH_MP_TAC DIFF_CHAIN_WITHIN THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN REWRITE_TAC[linear] THEN VECTOR_ARITH_TAC;
    MATCH_MP_TAC HAS_DERIVATIVE_WITHIN_SUBSET THEN
    EXISTS_TAC `interval[vec 0,lift B]` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[NS_P55L51_SCALE_IN_IB]]);;

let NS_P55L51_FM_HASDER = prove
 (`!B O k (Fm:real^1->complex->complex) X z.
     &0 < B /\ open O /\ p51_fC (SUC 0) B O Fm /\
     X IN interval[vec 0,lift B] /\ z IN O
     ==> ((\x. p51_fM k Fm x z) has_vector_derivative
          p51_fM (k + 1) (p51_fD B Fm) X z) (at X within interval[vec 0,lift B])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_fM] THEN
  SUBGOAL_THEN `p51_fcont B O (Fm:real^1->complex->complex) /\
                p51_fcont B O (p51_fD B Fm)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `p51_fC (SUC 0) B O (Fm:real^1->complex->complex)` THEN
    SIMP_TAC[p51_fC]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\(s:real^1) (t:real^1). Cx(drop s pow k) * (Fm:real^1->complex->complex) (drop s % t) z`;
    `\(s:real^1) (t:real^1). Cx(drop s pow (k + 1)) * p51_fD B (Fm:real^1->complex->complex) (drop s % t) z`;
    `vec 0:real^1`; `vec 1:real^1`; `vec 0:real^1`; `lift B`; `X:real^1`]
   NS_P55L51_LEIBNIZ) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`s:real^1`; `t:real^1`] THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM COMPLEX_CMUL] THEN
    SUBGOAL_THEN `drop s pow (k + 1) % p51_fD B (Fm:real^1->complex->complex) (drop s % t) z =
                  drop s pow k % (drop s % p51_fD B Fm (drop s % t) z)`
    SUBST1_TAC THENL
     [REWRITE_TAC[VECTOR_MUL_ASSOC; REAL_POW_ADD; REAL_POW_1]; ALL_TAC] THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_CMUL THEN
    MATCH_MP_TAC NS_P55L51_HASDER_SCALE THEN EXISTS_TAC `O:complex->bool` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[GSYM PCROSS_INTERVAL] THEN
    MATCH_MP_TAC NS_P55L51_FCONT_SCALE_ST THEN EXISTS_TAC `O:complex->bool` THEN
    ASM_REWRITE_TAC[ETA_AX];
    X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `Fm:real^1->complex->complex`; `k:num`;
                   `z:complex`] NS_P55L51_FCONT_SCALE_ST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(\s:real^1. Cx(drop s pow k) * (Fm:real^1->complex->complex) (drop s % t) z) =
      (\q:real^(1,1)finite_sum. Cx(drop(fstcart q) pow k) * Fm (drop(fstcart q) % sndcart q) z) o
      (\s. pastecart s t)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
      REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `interval[vec 0:real^1,vec 1] PCROSS interval[vec 0,lift B]` THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; PASTECART_IN_PCROSS]]]);;
let NS_P55L51_FD_M = prove
 (`!B O k (Fm:real^1->complex->complex) X z.
     &0 < B /\ open O /\ p51_fC (SUC 0) B O Fm /\
     X IN interval[vec 0,lift B] /\ z IN O
     ==> p51_fD B (p51_fM k Fm) X z = p51_fM (k + 1) (p51_fD B Fm) X z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_FD_UNIQUE THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_P55L51_FM_HASDER THEN
  EXISTS_TAC `O:complex->bool` THEN ASM_REWRITE_TAC[]);;

let NS_P55L51_FC_M = prove
 (`!j B O k (Fm:real^1->complex->complex).
     &0 < B /\ open O /\ p51_fC j B O Fm ==> p51_fC j B O (p51_fM k Fm)`,
  INDUCT_TAC THENL [SIMP_TAC[p51_fC; NS_P55L51_FCONT_M]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_FC_SUC_INTRO THEN
  EXISTS_TAC `p51_fM (k + 1) (p51_fD B (Fm:real^1->complex->complex))` THEN
  SUBGOAL_THEN `p51_fC (SUC 0) B O (Fm:real^1->complex->complex)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FC_LE THEN EXISTS_TAC `SUC j` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FCONT_M THEN ASM_MESON_TAC[NS_P55L51_FC_FCONT];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_FM_HASDER THEN
    EXISTS_TAC `O:complex->bool` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `p51_fC (SUC j) B O (Fm:real^1->complex->complex)` THEN
    SIMP_TAC[p51_fC]]);;

let NS_P55L51_FTC_REP = prove
 (`!B O (Fm:real^1->complex->complex) x w.
     p51_fC (SUC 0) B O Fm /\ x IN interval[vec 0,lift B] /\ w IN O
     ==> Fm x w = Fm (vec 0) w + integral (interval[vec 0,x]) (\t. p51_fD B Fm t w)`,
  REWRITE_TAC[p51_fC] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\t. (Fm:real^1->complex->complex) t w`; `\t. p51_fD B (Fm:real^1->complex->complex) t w`;
                 `vec 0:real^1`; `x:real^1`] FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `(x:real^1) IN interval[vec 0,lift B]` THEN
      SIMP_TAC[IN_INTERVAL_1; DROP_VEC];
      ALL_TAC] THEN
    X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_WITHIN_SUBSET THEN
    EXISTS_TAC `interval[vec 0,lift B]` THEN
    SUBGOAL_THEN `interval[vec 0:real^1,x] SUBSET interval[vec 0,lift B]` ASSUME_TAC THENL
     [UNDISCH_TAC `(x:real^1) IN interval[vec 0,lift B]` THEN
      REWRITE_TAC[SUBSET_INTERVAL_1; IN_INTERVAL_1; DROP_VEC; LIFT_DROP] THEN
      REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(t:real^1) IN interval[vec 0,lift B]` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET]; ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC COMPLEX_RING);;
let NS_P55L51_FZ_HASDER = prove
 (`!B O (Fm:real^1->complex->complex) X z.
     &0 < B /\ open O /\ p51_fC (SUC 0) B O Fm /\
     X IN interval[vec 0,lift B] /\ z IN O
     ==> ((\x. p51_fZ Fm x z) has_vector_derivative p51_fZ (p51_fD B Fm) X z)
         (at X within interval[vec 0,lift B])`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `p51_fcont B O (Fm:real^1->complex->complex) /\
                p51_fcont B O (p51_fD B Fm)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `p51_fC (SUC 0) B O (Fm:real^1->complex->complex)` THEN
    SIMP_TAC[p51_fC]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN interval[vec 0,lift B]
        ==> p51_fZ (Fm:real^1->complex->complex) x z =
            p51_fZ Fm (vec 0) z +
            integral (interval[vec 0,x]) (\t. p51_fZ (p51_fD B Fm) t z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN REWRITE_TAC[p51_fZ] THEN
    MATCH_MP_TAC COMPLEX_DERIVATIVE_UNIQUE_AT THEN
    EXISTS_TAC `(Fm:real^1->complex->complex) x` THEN EXISTS_TAC `z:complex` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `O:complex->bool` THEN
      RULE_ASSUM_TAC(REWRITE_RULE[p51_fcont]) THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
    EXISTS_TAC `\w. (Fm:real^1->complex->complex) (vec 0) w +
                    integral (interval[vec 0,x]) (\t. p51_fD B Fm t w)` THEN
    EXISTS_TAC `O:complex->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `w:complex` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_P55L51_FTC_REP THEN
      EXISTS_TAC `O:complex->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_ADD THEN CONJ_TAC THENL
     [REWRITE_TAC[ETA_AX; HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `O:complex->bool` THEN
      RULE_ASSUM_TAC(REWRITE_RULE[p51_fcont]) THEN
      SUBGOAL_THEN `vec 0 IN interval[vec 0:real^1,lift B]` ASSUME_TAC THENL
       [REWRITE_TAC[IN_INTERVAL_1; DROP_VEC; LIFT_DROP] THEN ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_P55L51_HOLO_PARAM_DERIV THEN EXISTS_TAC `O:complex->bool` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `interval[vec 0:real^1,x] SUBSET interval[vec 0,lift B]` ASSUME_TAC THENL
     [UNDISCH_TAC `(x:real^1) IN interval[vec 0,lift B]` THEN
      REWRITE_TAC[SUBSET_INTERVAL_1; IN_INTERVAL_1; DROP_VEC; LIFT_DROP] THEN
      REAL_ARITH_TAC; ALL_TAC] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[p51_fcont]) THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `interval[vec 0,lift B] PCROSS (O:complex->bool)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC PCROSS_MONO THEN
      ASM_REWRITE_TAC[SUBSET_REFL];
      ASM_MESON_TAC[SUBSET]];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_WITHIN THEN
  EXISTS_TAC `\x. p51_fZ (Fm:real^1->complex->complex) (vec 0) z +
                  integral (interval[vec 0,x]) (\t. p51_fZ (p51_fD B Fm) t z)` THEN
  EXISTS_TAC `&1` THEN ASM_SIMP_TAC[REAL_LT_01] THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM COMPLEX_ADD_LID] THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; HAS_VECTOR_DERIVATIVE_CONST] THEN
  MP_TAC(ISPECL [`\t. p51_fZ (p51_fD B (Fm:real^1->complex->complex)) t z`;
                 `vec 0:real^1`; `lift B`] INTEGRAL_HAS_VECTOR_DERIVATIVE) THEN
  ANTS_TAC THENL [ALL_TAC; DISCH_THEN(MP_TAC o SPEC `X:real^1`) THEN ASM_SIMP_TAC[]] THEN
  MATCH_MP_TAC NS_P55L51_FCONT_SLICE_X THEN EXISTS_TAC `O:complex->bool` THEN
  ASM_SIMP_TAC[NS_P55L51_FCONT_Z; ETA_AX]);;
let NS_P55L51_FD_Z = prove
 (`!B O (Fm:real^1->complex->complex) X z.
     &0 < B /\ open O /\ p51_fC (SUC 0) B O Fm /\
     X IN interval[vec 0,lift B] /\ z IN O
     ==> p51_fD B (p51_fZ Fm) X z = p51_fZ (p51_fD B Fm) X z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_FD_UNIQUE THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_P55L51_FZ_HASDER THEN
  EXISTS_TAC `O:complex->bool` THEN ASM_REWRITE_TAC[]);;

let NS_P55L51_FC_Z = prove
 (`!j B O (Fm:real^1->complex->complex).
     &0 < B /\ open O /\ p51_fC j B O Fm ==> p51_fC j B O (p51_fZ Fm)`,
  INDUCT_TAC THENL [SIMP_TAC[p51_fC; NS_P55L51_FCONT_Z]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_FC_SUC_INTRO THEN
  EXISTS_TAC `p51_fZ (p51_fD B (Fm:real^1->complex->complex))` THEN
  SUBGOAL_THEN `p51_fC (SUC 0) B O (Fm:real^1->complex->complex)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FC_LE THEN EXISTS_TAC `SUC j` THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FCONT_Z THEN ASM_MESON_TAC[NS_P55L51_FC_FCONT];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_FZ_HASDER THEN
    EXISTS_TAC `O:complex->bool` THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `p51_fC (SUC j) B O (Fm:real^1->complex->complex)` THEN
    SIMP_TAC[p51_fC]]);;
let NS_P55L51_FM_EXPLICIT = prove
 (`!B O k (Fm:real^1->complex->complex) x z.
     p51_fcont B O Fm /\ x IN interval[vec 0,lift B] /\ &0 < drop x /\ z IN O
     ==> p51_fM k Fm x z =
         Cx(inv(drop x pow (k + 1))) *
         integral (interval[vec 0,x]) (\s. Cx(drop s pow k) * Fm s z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `interval[vec 0:real^1,x] SUBSET interval[vec 0,lift B]` ASSUME_TAC THENL
   [UNDISCH_TAC `(x:real^1) IN interval[vec 0,lift B]` THEN
    REWRITE_TAC[SUBSET_INTERVAL_1; IN_INTERVAL_1; DROP_VEC; LIFT_DROP] THEN
    REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(\s. Cx(drop s pow k) * (Fm:real^1->complex->complex) s z)
                continuous_on interval[vec 0,x]` ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC THENL
     [REWRITE_TAC[CX_POW] THEN MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_POW THEN
      MATCH_MP_TAC CONTINUOUS_ON_CX_DROP THEN REWRITE_TAC[CONTINUOUS_ON_ID];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `interval[vec 0,lift B]` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_P55L51_FCONT_SLICE_X THEN
      EXISTS_TAC `O:complex->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\s. Cx(drop s pow k) * (Fm:real^1->complex->complex) s z`; `x:real^1`]
    NS_P55L51_INTEGRAL_SCALE01) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\t. Cx(drop(drop t % x) pow k) * (Fm:real^1->complex->complex) (drop t % x) z) =
    (\t. Cx(drop x pow k) * (Cx(drop t pow k) * Fm (drop t % x) z))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; DROP_CMUL; REAL_POW_MUL; CX_MUL] THEN
    REWRITE_TAC[COMPLEX_MUL_AC]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\t. Cx(drop t pow k) * (Fm:real^1->complex->complex) (drop t % x) z)
    integrable_on interval[vec 0,vec 1]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `Fm:real^1->complex->complex`; `k:num`;
                   `z:complex`] NS_P55L51_FCONT_SCALE_ST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(\t:real^1. Cx(drop t pow k) * (Fm:real^1->complex->complex) (drop t % x) z) =
      (\q:real^(1,1)finite_sum. Cx(drop(fstcart q) pow k) * Fm (drop(fstcart q) % sndcart q) z) o
      (\t. pastecart t x)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
      REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `interval[vec 0:real^1,vec 1] PCROSS interval[vec 0,lift B]` THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; PASTECART_IN_PCROSS]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_COMPLEX_LMUL] THEN DISCH_TAC THEN
  REWRITE_TAC[p51_fM] THEN
  SUBGOAL_THEN `~(drop x pow k = &0)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_NZ THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o AP_TERM `\w:complex. Cx(inv(drop x pow k)) * w`) THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
  ASM_SIMP_TAC[REAL_MUL_LINV; COMPLEX_MUL_LID] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_CMUL; COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[REAL_POW_ADD; REAL_POW_1; REAL_INV_MUL]);;
let NS_P55L51_INVPOW_ALG = prove
 (`!w k. ~(w = Cx(&0))
         ==> --(Cx(&k) * w pow (k - 1) * Cx(&1)) / (w pow k) pow 2 =
             --(Cx(&k) * inv(w pow (k + 1)))`,
  REPEAT STRIP_TAC THEN DISJ_CASES_TAC(SPEC `k:num` num_CASES) THENL
   [ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_NEG_0; complex_div] THEN
    REWRITE_TAC[COMPLEX_MUL_LZERO]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `m:num` SUBST1_TAC) THEN
  REWRITE_TAC[ARITH_RULE `SUC m - 1 = m`] THEN
  SUBGOAL_THEN `(w:complex) pow (SUC m) pow 2 = w pow m * w pow (SUC m + 1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_POW_POW; GSYM COMPLEX_POW_ADD] THEN AP_TERM_TAC THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~((w:complex) pow m = Cx(&0)) /\ ~(w pow (SUC m + 1) = Cx(&0))`
  MP_TAC THENL [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; ALL_TAC] THEN
  CONV_TAC COMPLEX_FIELD);;

let NS_P55L51_HASDER_CXINVPOW = prove
 (`!k (x:real^1).
     &0 < drop x
     ==> ((\y. Cx(inv(drop y pow k))) has_vector_derivative
          --(Cx(&k) * inv(Cx(drop x) pow (k + 1)))) (at x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(Cx(drop x) = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[CX_INV; CX_POW] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP NS_P55L51_INVPOW_ALG th)]) THEN
  MP_TAC(INST [`\w:complex. inv(w pow k)`,`f:complex->complex`;
               `--(Cx(&k) * Cx(drop x) pow (k - 1) * Cx(&1)) / (Cx(drop x) pow k) pow 2`,
               `f':complex`;
               `x:real^1`,`a:real^1`] HAS_VECTOR_DERIVATIVE_REAL_COMPLEX) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`\w:complex. w pow k`; `Cx(&k) * Cx(drop x) pow (k - 1) * Cx(&1)`;
                 `Cx(drop x)`] HAS_COMPLEX_DERIVATIVE_INV_AT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[COMPLEX_POW_EQ_0] THEN
  MP_TAC(ISPECL [`\w:complex. w`; `Cx(&1)`; `Cx(drop x)`; `k:num`]
    HAS_COMPLEX_DERIVATIVE_POW_AT) THEN
  REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_ID]);;
let NS_P55L51_GAIN_INTERIOR = prove
 (`!B O k (Fm:real^1->complex->complex) x z.
     p51_fcont B O Fm /\ &0 < drop x /\ drop x < B /\ z IN O
     ==> ((\y. p51_fX (p51_fM k Fm) y z) has_vector_derivative
          (Fm x z - Cx(&k) * p51_fM k Fm x z)) (at x)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `J = \y. integral (interval[vec 0,y])
                        (\s. Cx(drop s pow k) * (Fm:real^1->complex->complex) s z)` THEN
  SUBGOAL_THEN `(x:real^1) IN interval[vec 0,lift B]` ASSUME_TAC THENL
   [REWRITE_TAC[IN_INTERVAL_1; DROP_VEC; LIFT_DROP] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\s. Cx(drop s pow k) * (Fm:real^1->complex->complex) s z)
    continuous_on interval[vec 0,lift B]` ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC THENL
     [REWRITE_TAC[CX_POW] THEN MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_POW THEN
      MATCH_MP_TAC CONTINUOUS_ON_CX_DROP THEN REWRITE_TAC[CONTINUOUS_ON_ID];
      MATCH_MP_TAC NS_P55L51_FCONT_SLICE_X THEN
      EXISTS_TAC `O:complex->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((J:real^1->complex) has_vector_derivative
     (Cx(drop x pow k) * (Fm:real^1->complex->complex) x z)) (at x)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\s. Cx(drop s pow k) * (Fm:real^1->complex->complex) s z`;
                   `vec 0:real^1`; `lift B`] INTEGRAL_HAS_VECTOR_DERIVATIVE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:real^1`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN EXPAND_TAC "J" THEN
    SUBGOAL_THEN `(x:real^1) IN interval(vec 0,lift B)` ASSUME_TAC THENL
     [REWRITE_TAC[IN_INTERVAL_1; DROP_VEC; LIFT_DROP] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_VECTOR_DERIVATIVE_WITHIN_SUBSET)) THEN
    DISCH_THEN(MP_TAC o SPEC `interval(vec 0:real^1,lift B)`) THEN
    REWRITE_TAC[INTERVAL_OPEN_SUBSET_CLOSED] THEN
    REWRITE_TAC[has_vector_derivative] THEN
    ASM_SIMP_TAC[HAS_DERIVATIVE_WITHIN_OPEN; OPEN_INTERVAL];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_AT THEN
  EXISTS_TAC `\y. Cx(inv(drop y pow k)) * (J:real^1->complex) y` THEN
  EXISTS_TAC `min (drop x) (B - drop x)` THEN
  CONJ_TAC THENL [REWRITE_TAC[REAL_LT_MIN] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `y:real^1` THEN REWRITE_TAC[REAL_LT_MIN; dist; NORM_REAL; GSYM drop; DROP_SUB] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `&0 < drop y /\ (y:real^1) IN interval[vec 0,lift B]` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[IN_INTERVAL_1; DROP_VEC; LIFT_DROP] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[p51_fX] THEN
    MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `k:num`; `Fm:real^1->complex->complex`;
                   `y:real^1`; `z:complex`] NS_P55L51_FM_EXPLICIT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "J" THEN
    REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[REAL_POW_ADD; REAL_POW_1; REAL_INV_MUL] THEN
    SUBGOAL_THEN `~(drop y = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`( * ):complex->complex->complex`;
                 `\y:real^1. Cx(inv(drop y pow k))`; `J:real^1->complex`;
                 `--(Cx(&k) * inv(Cx(drop x) pow (k + 1)))`;
                 `Cx(drop x pow k) * (Fm:real^1->complex->complex) x z`;
                 `x:real^1`] HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
  ASM_SIMP_TAC[BILINEAR_COMPLEX_MUL; NS_P55L51_HASDER_CXINVPOW] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `k:num`; `Fm:real^1->complex->complex`;
                 `x:real^1`; `z:complex`] NS_P55L51_FM_EXPLICIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN EXPAND_TAC "J" THEN
  REWRITE_TAC[] THEN
  ABBREV_TAC `I0 = integral (interval[vec 0,x])
                     (\s. Cx(drop s pow k) * (Fm:real^1->complex->complex) s z)` THEN
  SUBGOAL_THEN `~(Cx(drop x) = Cx(&0))` ASSUME_TAC THENL
   [REWRITE_TAC[CX_INJ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[CX_INV; CX_POW] THEN
  SUBGOAL_THEN `~(Cx(drop x) pow k = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `~(Cx(drop x) pow (k + 1) = Cx(&0))` MP_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_POW_EQ_0]; ALL_TAC] THEN
  CONV_TAC COMPLEX_FIELD);;
let NS_P55L51_FCONT_XM = prove
 (`!B O k (Fm:real^1->complex->complex).
     &0 < B /\ open O /\ p51_fcont B O Fm ==> p51_fcont B O (p51_fX (p51_fM k Fm))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`0`; `B:real`; `O:complex->bool`; `p51_fM k (Fm:real^1->complex->complex)`]
    NS_P55L51_FC_XMUL) THEN
  ASM_SIMP_TAC[p51_fC; NS_P55L51_FCONT_M]);;

let NS_P55L51_GAIN_SLICES = prove
 (`!B O k (Fm:real^1->complex->complex) z.
     &0 < B /\ open O /\ p51_fcont B O Fm /\ z IN O
     ==> (\y. p51_fX (p51_fM k Fm) y z) continuous_on interval[vec 0,lift B] /\
         (\s. Fm s z - Cx(&k) * p51_fM k Fm s z) continuous_on interval[vec 0,lift B]`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`B:real`; `O:complex->bool`;
                   `p51_fX (p51_fM k (Fm:real^1->complex->complex))`; `z:complex`]
      NS_P55L51_FCONT_SLICE_X) THEN
    ASM_SIMP_TAC[NS_P55L51_FCONT_XM];
    MATCH_MP_TAC CONTINUOUS_ON_SUB THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `Fm:real^1->complex->complex`; `z:complex`]
        NS_P55L51_FCONT_SLICE_X) THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_LMUL THEN
      MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `p51_fM k (Fm:real^1->complex->complex)`;
                     `z:complex`] NS_P55L51_FCONT_SLICE_X) THEN
      ASM_SIMP_TAC[NS_P55L51_FCONT_M]]]);;
let NS_P55L51_GAIN_INTEGRATED = prove
 (`!B O k (Fm:real^1->complex->complex) X z.
     &0 < B /\ open O /\ p51_fcont B O Fm /\ X IN interval[vec 0,lift B] /\ z IN O
     ==> p51_fX (p51_fM k Fm) X z =
         integral (interval[vec 0,X]) (\s. Fm s z - Cx(&k) * p51_fM k Fm s z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `k:num`; `Fm:real^1->complex->complex`;
                 `z:complex`] NS_P55L51_GAIN_SLICES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `g = \s. (Fm:real^1->complex->complex) s z - Cx(&k) * p51_fM k Fm s z` THEN
  SUBGOAL_THEN `interval[vec 0:real^1,X] SUBSET interval[vec 0,lift B]` ASSUME_TAC THENL
   [UNDISCH_TAC `(X:real^1) IN interval[vec 0,lift B]` THEN
    REWRITE_TAC[SUBSET_INTERVAL_1; IN_INTERVAL_1; DROP_VEC; LIFT_DROP] THEN
    REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN interval[vec 0,lift B]
        ==> ((\u. integral (interval[vec 0,u]) (g:real^1->complex)) has_vector_derivative g y)
            (at y within interval[vec 0,lift B])`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`g:real^1->complex`; `vec 0:real^1`; `lift B`]
      INTEGRAL_HAS_VECTOR_DERIVATIVE) THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN
  MP_TAC(ISPECL
   [`\y. p51_fX (p51_fM k (Fm:real^1->complex->complex)) y z -
         integral (interval[vec 0,y]) (g:real^1->complex)`;
    `vec 0:real^1`; `X:real^1`; `{vec 0:real^1, X}`; `vec 0:complex`]
   HAS_DERIVATIVE_ZERO_UNIQUE_STRONG_INTERVAL) THEN
  REWRITE_TAC[COMPLEX_VEC_0] THEN ANTS_TAC THENL
   [ALL_TAC;
    DISCH_THEN(MP_TAC o SPEC `X:real^1`) THEN
    REWRITE_TAC[ENDS_IN_INTERVAL; INTERVAL_EQ_EMPTY_1] THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(X:real^1) IN interval[vec 0,lift B]` THEN
      REWRITE_TAC[IN_INTERVAL_1; DROP_VEC] THEN REAL_ARITH_TAC;
      REWRITE_TAC[]]] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[COUNTABLE_INSERT; COUNTABLE_SING];
    MATCH_MP_TAC CONTINUOUS_ON_SUB THEN CONJ_TAC THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `interval[vec 0,lift B]` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN
    X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN
    MATCH_MP_TAC DIFFERENTIABLE_IMP_CONTINUOUS_WITHIN THEN
    REWRITE_TAC[differentiable] THEN
    EXISTS_TAC `\h:real^1. drop h % (g:real^1->complex) y` THEN
    REWRITE_TAC[GSYM has_vector_derivative] THEN ASM_SIMP_TAC[];
    REWRITE_TAC[p51_fX; DROP_VEC; COMPLEX_MUL_LZERO; INTEGRAL_REFL] THEN
    REWRITE_TAC[COMPLEX_VEC_0; COMPLEX_SUB_REFL];
    ALL_TAC] THEN
  X_GEN_TAC `y:real^1` THEN
  REWRITE_TAC[IN_DIFF; IN_INSERT; NOT_IN_EMPTY; DE_MORGAN_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < drop y /\ drop y < B /\ (y:real^1) IN interval[vec 0,lift B]`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(y:real^1) IN interval[vec 0,X]` THEN
    UNDISCH_TAC `(X:real^1) IN interval[vec 0,lift B]` THEN
    UNDISCH_TAC `~(y:real^1 = vec 0)` THEN UNDISCH_TAC `~(y:real^1 = X)` THEN
    REWRITE_TAC[IN_INTERVAL_1; DROP_VEC; LIFT_DROP; GSYM DROP_EQ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(\h:real^1. Cx(&0)) = (\h. drop h % ((g:real^1->complex) y - g y))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; COMPLEX_SUB_REFL; COMPLEX_CMUL; COMPLEX_MUL_RZERO]; ALL_TAC] THEN
  REWRITE_TAC[GSYM has_vector_derivative] THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN EXPAND_TAC "g" THEN BETA_TAC THEN
    MATCH_MP_TAC NS_P55L51_GAIN_INTERIOR THEN EXISTS_TAC `B:real` THEN
    EXISTS_TAC `O:complex->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_WITHIN_SUBSET THEN
    EXISTS_TAC `interval[vec 0,lift B]` THEN ASM_SIMP_TAC[]]);;
let NS_P55L51_GAIN = prove
 (`!B O k (Fm:real^1->complex->complex) X z.
     &0 < B /\ open O /\ p51_fcont B O Fm /\ X IN interval[vec 0,lift B] /\ z IN O
     ==> ((\x. p51_fX (p51_fM k Fm) x z) has_vector_derivative
          (Fm X z - Cx(&k) * p51_fM k Fm X z)) (at X within interval[vec 0,lift B])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `k:num`; `Fm:real^1->complex->complex`;
                 `z:complex`] NS_P55L51_GAIN_SLICES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_WITHIN THEN
  EXISTS_TAC `\x. integral (interval[vec 0,x])
                    (\s. (Fm:real^1->complex->complex) s z - Cx(&k) * p51_fM k Fm s z)` THEN
  EXISTS_TAC `&1` THEN ASM_REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC NS_P55L51_GAIN_INTEGRATED THEN
    EXISTS_TAC `B:real` THEN EXISTS_TAC `O:complex->bool` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`\s. (Fm:real^1->complex->complex) s z - Cx(&k) * p51_fM k Fm s z`;
                   `vec 0:real^1`; `lift B`] INTEGRAL_HAS_VECTOR_DERIVATIVE) THEN
    ASM_SIMP_TAC[]]);;

let NS_P55L51_FD_XM = prove
 (`!B O k (Fm:real^1->complex->complex) X z.
     &0 < B /\ open O /\ p51_fcont B O Fm /\ X IN interval[vec 0,lift B] /\ z IN O
     ==> p51_fD B (p51_fX (p51_fM k Fm)) X z = Fm X z - Cx(&k) * p51_fM k Fm X z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_FD_UNIQUE THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_P55L51_GAIN THEN
  EXISTS_TAC `O:complex->bool` THEN ASM_REWRITE_TAC[]);;

let NS_P55L51_FC_XM = prove
 (`!j B O k (Fm:real^1->complex->complex).
     &0 < B /\ open O /\ p51_fC j B O Fm ==> p51_fC (SUC j) B O (p51_fX (p51_fM k Fm))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_FC_SUC_INTRO THEN
  EXISTS_TAC `\X z. (Fm:real^1->complex->complex) X z - Cx(&k) * p51_fM k Fm X z` THEN
  SUBGOAL_THEN `p51_fcont B O (Fm:real^1->complex->complex)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_P55L51_FC_FCONT]; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_P55L51_FCONT_XM] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_GAIN THEN
    EXISTS_TAC `O:complex->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_P55L51_FC_SUB THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC NS_P55L51_FC_CMUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC NS_P55L51_FC_M THEN ASM_REWRITE_TAC[]]);;

(* ========================================================================= *)
(* Fragment f2: neighbourhoods of [-1,1], the nested Cauchy estimate and    *)
(* integral bounds for the weighted means.                                  *)
(* ========================================================================= *)

let NS_P55L51_ODOM_OPEN = prove
 (`!r. open(p51_odom r)`,
  GEN_TAC THEN REWRITE_TAC[OPEN_CONTAINS_BALL; p51_odom; IN_ELIM_THM] THEN
  X_GEN_TAC `z:complex` THEN DISCH_THEN(X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `r - norm(z - Cx t)` THEN ASM_REWRITE_TAC[REAL_SUB_LT] THEN
  REWRITE_TAC[SUBSET; IN_BALL; IN_ELIM_THM] THEN X_GEN_TAC `w:complex` THEN DISCH_TAC THEN
  EXISTS_TAC `t:real` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `dist(z:complex,w) < r - norm(z - Cx t)` THEN
  REWRITE_TAC[dist] THEN CONV_TAC NORM_ARITH);;

let NS_P55L51_CDOM_ODOM = prove
 (`!r r0. r < r0 ==> p51_cdom r SUBSET p51_odom r0`,
  REWRITE_TAC[SUBSET; p51_cdom; p51_odom; IN_ELIM_THM] THEN
  MESON_TAC[REAL_LET_TRANS]);;

let NS_P55L51_ODOM_CDOM = prove
 (`!r. p51_odom r SUBSET p51_cdom r`,
  REWRITE_TAC[SUBSET; p51_cdom; p51_odom; IN_ELIM_THM] THEN
  MESON_TAC[REAL_LT_IMP_LE]);;

let NS_P55L51_CDOM_MONO = prove
 (`!r s. r <= s ==> p51_cdom r SUBSET p51_cdom s`,
  REWRITE_TAC[SUBSET; p51_cdom; IN_ELIM_THM] THEN MESON_TAC[REAL_LE_TRANS]);;

let NS_P55L51_ODOM_MONO = prove
 (`!r s. r <= s ==> p51_odom r SUBSET p51_odom s`,
  REWRITE_TAC[SUBSET; p51_odom; IN_ELIM_THM] THEN MESON_TAC[REAL_LTE_TRANS]);;

let NS_P55L51_CBALL_CDOM = prove
 (`!r d w. w IN p51_cdom r ==> cball(w,d) SUBSET p51_cdom (r + d)`,
  REWRITE_TAC[SUBSET; p51_cdom; IN_ELIM_THM; IN_CBALL] THEN
  REPEAT STRIP_TAC THEN EXISTS_TAC `t:real` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `norm(w - Cx t) <= r` THEN UNDISCH_TAC `dist(w:complex,x) <= d` THEN
  REWRITE_TAC[dist] THEN CONV_TAC NORM_ARITH);;

let NS_P55L51_REAL_IN_DOM = prove
 (`!r eta. abs eta <= &1 /\ &0 < r ==> Cx eta IN p51_odom r /\ Cx eta IN p51_cdom r`,
  REWRITE_TAC[p51_odom; p51_cdom; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `eta:real` THEN ASM_REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_NORM_0] THEN
  ASM_REAL_ARITH_TAC);;

let NS_P55L51_CDOM_COMPACT = prove
 (`!r. &0 <= r ==> compact(p51_cdom r)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `p51_cdom r =
                IMAGE (\p:real^(1,2)finite_sum. Cx(drop(fstcart p)) + sndcart p)
                      (interval[--vec 1,vec 1] PCROSS cball(vec 0:complex,r))`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; p51_cdom; IN_ELIM_THM; IN_IMAGE; EXISTS_PASTECART;
                PASTECART_IN_PCROSS; FSTCART_PASTECART; SNDCART_PASTECART;
                IN_INTERVAL_1; IN_CBALL_0; DROP_NEG; DROP_VEC] THEN
    X_GEN_TAC `z:complex` THEN EQ_TAC THENL
     [DISCH_THEN(X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THEN
      EXISTS_TAC `lift t` THEN EXISTS_TAC `z - Cx t` THEN
      ASM_REWRITE_TAC[LIFT_DROP] THEN
      CONJ_TAC THENL [CONV_TAC COMPLEX_RING; ASM_REAL_ARITH_TAC];
      DISCH_THEN(X_CHOOSE_THEN `t:real^1` (X_CHOOSE_THEN `v:complex` STRIP_ASSUME_TAC)) THEN
      EXISTS_TAC `drop t` THEN ASM_REWRITE_TAC[COMPLEX_RING `(a + v) - a:complex = v`] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
  SIMP_TAC[COMPACT_PCROSS; COMPACT_INTERVAL; COMPACT_CBALL] THEN
  MATCH_MP_TAC CONTINUOUS_ON_ADD THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_CX_DROP THEN
    SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_FSTCART];
    SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_SNDCART]]);;

let NS_P55L51_E_POW_BOUND = prove
 (`!m. &(m + 1) pow m <= &3 * &m pow m`,
  GEN_TAC THEN ASM_CASES_TAC `m = 0` THENL
   [ASM_REWRITE_TAC[real_pow] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &m` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&(m + 1) = &m * (&1 + inv(&m))` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN UNDISCH_TAC `&0 < &m` THEN
    CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_MUL] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `a * b <= &3 * a <=> a * b <= a * &3`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `exp(inv(&m)) pow m` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[REAL_EXP_LE_X] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= &1 + x`) THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_EXP_N] THEN ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ] THEN
  MP_TAC E_APPROX_32 THEN REAL_ARITH_TAC);;
let NS_P55L51_NEST_ARITH = prove
 (`!B0 D m. &0 <= B0 /\ &0 < D
            ==> (B0 / (D * &(m + 1) / &(m + 2)) pow m) / (D / &(m + 2)) <=
                &3 * &(m + 1) * B0 / D pow (m + 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `m + 1` NS_P55L51_E_POW_BOUND) THEN
  REWRITE_TAC[ARITH_RULE `(m + 1) + 1 = m + 2`] THEN
  REWRITE_TAC[REAL_POW_DIV; REAL_POW_MUL; REAL_POW_ADD; REAL_POW_1] THEN
  SUBGOAL_THEN `&0 < D pow m /\ &0 < &(m + 1) pow m /\ &0 < &(m + 2) pow m /\
                &0 < &(m + 1) /\ &0 < &(m + 2)` MP_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT; REAL_OF_NUM_LT; ARITH_RULE `0 < m + 1 /\ 0 < m + 2`];
    ALL_TAC] THEN
  SPEC_TAC(`D pow m`,`a:real`) THEN SPEC_TAC(`&(m + 1) pow m`,`b:real`) THEN
  SPEC_TAC(`&(m + 2) pow m`,`c:real`) THEN
  SPEC_TAC(`&(m + 1)`,`p:real`) THEN SPEC_TAC(`&(m + 2)`,`q:real`) THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `B0 / (a * b / c) / (D / q) = (B0 * c * q) / (a * b * D) /\
                &3 * p * B0 / (a * D) = (&3 * p * B0) / (a * D)` (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN MAP_EVERY UNDISCH_TAC [`&0 < a`; `&0 < b`; `&0 < c`; `&0 < q`; `&0 < D`] THEN
    CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_LT_MUL; REAL_LE_LDIV_EQ] THEN
  SUBGOAL_THEN `(&3 * p * B0) / (a * D) * a * b * D = B0 * (&3 * p * b)` SUBST1_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`&0 < a`; `&0 < D`] THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;
let NS_P55L51_CAUCHY_NEST = prove
 (`!(f:complex->complex) B0 m r0 r.
     &0 < r /\ r < r0 /\ &0 <= B0 /\ f holomorphic_on p51_odom r0 /\
     (!s w. r <= s /\ s < r0 /\ w IN p51_cdom s ==> norm(f w) <= B0 / (r0 - s) pow m)
     ==> !w. w IN p51_cdom r
             ==> norm(complex_derivative f w) <= &3 * &(m + 1) * B0 / (r0 - r) pow (m + 1)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < r0 - r` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (r0 - r) / &(m + 2) /\ (r0 - r) / &(m + 2) < r0 - r`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_OF_NUM_LT; ARITH_RULE `0 < m + 2`] THEN
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_OF_NUM_LT; ARITH_RULE `0 < m + 2`] THEN
    MATCH_MP_TAC(REAL_ARITH `D * &1 < D * x ==> D < D * x`) THEN
    MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `p51_odom r0`; `w:complex`; `(r0 - r) / &(m + 2)`;
                 `B0 / (r0 - (r + (r0 - r) / &(m + 2))) pow m`] NS_P55L51_CAUCHY_D1) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `p51_cdom (r + (r0 - r) / &(m + 2))` THEN
      ASM_SIMP_TAC[NS_P55L51_CBALL_CDOM] THEN MATCH_MP_TAC NS_P55L51_CDOM_ODOM THEN
      ASM_REAL_ARITH_TAC;
      X_GEN_TAC `v:complex` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`r:real`; `(r0 - r) / &(m + 2)`; `w:complex`] NS_P55L51_CBALL_CDOM) THEN
      ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  SUBGOAL_THEN `r0 - (r + (r0 - r) / &(m + 2)) = (r0 - r) * &(m + 1) / &(m + 2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC NS_P55L51_NEST_ARITH THEN ASM_REWRITE_TAC[]);;
let NS_P55L51_HAS_INTEGRAL_POW01 = prove
 (`!n. ((\t. lift(drop t pow n)) has_integral lift(inv(&(n + 1))))
       (interval[vec 0,vec 1])`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`\t:real^1. lift(drop t pow (n + 1) / &(n + 1))`;
                 `\t:real^1. lift(drop t pow n)`; `vec 0:real^1`; `vec 1:real^1`]
    FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  REWRITE_TAC[DROP_VEC; REAL_POS] THEN ANTS_TAC THENL
   [X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
    MP_TAC(ISPECL [`\x. x pow (n + 1) / &(n + 1)`; `drop t pow n`; `drop t`]
      (GEN_ALL HAS_REAL_VECTOR_DERIVATIVE_AT)) THEN
    REWRITE_TAC[o_DEF; LIFT_DROP] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REAL_DIFF_TAC THEN REWRITE_TAC[ADD_SUB] THEN
    SUBGOAL_THEN `~(&(n + 1) = &0)` MP_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ARITH_TAC; CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM LIFT_SUB; DROP_VEC; REAL_POW_ONE; REAL_POW_ZERO] THEN
  REWRITE_TAC[ARITH_RULE `~(n + 1 = 0)`; real_div; REAL_MUL_LZERO; REAL_SUB_RZERO] THEN
  REWRITE_TAC[REAL_MUL_LID]);;

let NS_P55L51_INT01_POW_BOUND = prove
 (`!(h:real^1->complex) c n.
     h integrable_on interval[vec 0,vec 1] /\
     (!t. t IN interval[vec 0,vec 1] ==> norm(h t) <= c * drop t pow n)
     ==> norm(integral (interval[vec 0,vec 1]) h) <= c / &(n + 1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real^1->complex`; `\t:real^1. lift(c * drop t pow n)`;
                 `interval[vec 0:real^1,vec 1]`] INTEGRAL_NORM_BOUND_INTEGRAL) THEN
  REWRITE_TAC[LIFT_DROP] THEN
  SUBGOAL_THEN `((\t:real^1. lift(c * drop t pow n)) has_integral lift(c / &(n + 1)))
                (interval[vec 0,vec 1])` ASSUME_TAC THENL
   [REWRITE_TAC[LIFT_CMUL; real_div] THEN MATCH_MP_TAC HAS_INTEGRAL_CMUL THEN
    REWRITE_TAC[NS_P55L51_HAS_INTEGRAL_POW01]; ALL_TAC] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[integrable_on]; ALL_TAC] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN REWRITE_TAC[LIFT_DROP]);;

let NS_P55L51_FM_BOUND = prove
 (`!B O k (Fm:real^1->complex->complex) X z c m.
     p51_fcont B O Fm /\ X IN interval[vec 0,lift B] /\ z IN O /\
     (!x. x IN interval[vec 0,lift B] ==> norm(Fm x z) <= c * drop x pow m)
     ==> norm(p51_fM k Fm X z) <= c * drop X pow m / &(m + k + 1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_fM] THEN
  REWRITE_TAC[REAL_ARITH `c * x / y = (c * x) / y`] THEN
  REWRITE_TAC[ARITH_RULE `m + k + 1 = (m + k) + 1`] THEN
  MATCH_MP_TAC NS_P55L51_INT01_POW_BOUND THEN CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `Fm:real^1->complex->complex`; `k:num`;
                   `z:complex`] NS_P55L51_FCONT_SCALE_ST) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `(\t:real^1. Cx(drop t pow k) * (Fm:real^1->complex->complex) (drop t % X) z) =
      (\q:real^(1,1)finite_sum. Cx(drop(fstcart q) pow k) * Fm (drop(fstcart q) % sndcart q) z) o
      (\t. pastecart t X)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
      REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `interval[vec 0:real^1,vec 1] PCROSS interval[vec 0,lift B]` THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; PASTECART_IN_PCROSS]];
    ALL_TAC] THEN
  X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  SUBGOAL_THEN `&0 <= drop t /\ drop t <= &1` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(t:real^1) IN interval[vec 0,vec 1]` THEN
    REWRITE_TAC[IN_INTERVAL_1; DROP_VEC]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_POW; REAL_ARITH `&0 <= x ==> abs x = x`] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `drop t pow k * c * drop(drop t % X) pow m` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POW_LE] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC NS_P55L51_SCALE_IN_IB THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[DROP_CMUL; REAL_POW_MUL; REAL_POW_ADD] THEN
    REWRITE_TAC[ARITH_RULE `m + k = k + m`] THEN REWRITE_TAC[REAL_POW_ADD] THEN
    REWRITE_TAC[REAL_MUL_AC; REAL_LE_REFL]]);;

(* ========================================================================= *)
(* Fragment f3: the Volterra operator p51_K of the order-n system, closure,  *)
(* the one-step bound (Picard majorant), congruence and linearity.          *)
(* ========================================================================= *)

(* The Volterra system of order n >= 1.  Components of W: 0 phi, 1 chi_phi =  *)
(* X d_X phi, 2 u, 3 chi_u = X d_X u, 4 p.  Coefficients cf 0 .. cf 14,       *)
(* sources sr 0 .. sr 2.                                                      *)
let p51_famI = new_definition
 `p51_famI (Fm:real^1->complex->complex) = p51_fX (p51_fM 0 Fm)`;;

let p51_Gphi = new_definition
 `p51_Gphi (cf:num->real^1->complex->complex) (W:num->real^1->complex->complex) X z =
    cf 0 X z * W 1 X z + cf 1 X z * p51_fZ (W 0) X z + cf 2 X z * W 0 X z +
    cf 3 X z * W 2 X z + cf 4 X z * p51_fM 0 (W 2) X z +
    cf 5 X z * p51_fZ (p51_fM 0 (W 2)) X z`;;

let p51_Gu = new_definition
 `p51_Gu (cf:num->real^1->complex->complex) (W:num->real^1->complex->complex) X z =
    cf 6 X z * W 3 X z + cf 7 X z * p51_fZ (W 2) X z + cf 8 X z * W 2 X z +
    cf 9 X z * p51_fM 0 (W 2) X z + cf 10 X z * p51_fZ (p51_fM 0 (W 2)) X z +
    cf 11 X z * W 4 X z + cf 12 X z * p51_fZ (W 4) X z + cf 13 X z * W 0 X z`;;

let p51_Gp = new_definition
 `p51_Gp (cf:num->real^1->complex->complex) (W:num->real^1->complex->complex) X z =
    cf 14 X z * W 0 X z`;;

let p51_K = new_definition
 `p51_K (cf:num->real^1->complex->complex) (sr:num->real^1->complex->complex)
        (W:num->real^1->complex->complex) i =
    if i = 0 then p51_famI (p51_fM 1 (\X z. Cx(inv(&2)) * (p51_Gphi cf W X z + sr 0 X z)))
    else if i = 1 then p51_fX (p51_fM 1 (\X z. Cx(inv(&2)) * (p51_Gphi cf W X z + sr 0 X z)))
    else if i = 2 then p51_famI (p51_fM 0 (\X z. Cx(inv(&2)) * (p51_Gu cf W X z + sr 1 X z)))
    else if i = 3 then p51_fX (p51_fM 0 (\X z. Cx(inv(&2)) * (p51_Gu cf W X z + sr 1 X z)))
    else p51_famI (\X z. p51_Gp cf W X z + sr 2 X z)`;;

let p51_iter = new_recursive_definition num_RECURSION
 `(p51_iter (cf:num->real^1->complex->complex) (sr:num->real^1->complex->complex) 0 =
     p51_K cf sr (\i X z. Cx(&0))) /\
  (!m. p51_iter cf sr (SUC m) = p51_K cf (\i X z. Cx(&0)) (p51_iter cf sr m))`;;
let p51_Gphr = new_definition
 `p51_Gphr (cf:num->real^1->complex->complex) (W:num->real^1->complex->complex) X z =
    cf 1 X z * p51_fZ (W 0) X z + cf 2 X z * W 0 X z +
    cf 3 X z * W 2 X z + cf 4 X z * p51_fM 0 (W 2) X z +
    cf 5 X z * p51_fZ (p51_fM 0 (W 2)) X z`;;

let p51_Gur = new_definition
 `p51_Gur (cf:num->real^1->complex->complex) (W:num->real^1->complex->complex) X z =
    cf 7 X z * p51_fZ (W 2) X z + cf 8 X z * W 2 X z +
    cf 9 X z * p51_fM 0 (W 2) X z + cf 10 X z * p51_fZ (p51_fM 0 (W 2)) X z +
    cf 11 X z * W 4 X z + cf 12 X z * p51_fZ (W 4) X z + cf 13 X z * W 0 X z`;;

let NS_P55L51_GPHI_SPLIT = prove
 (`!cf (W:num->real^1->complex->complex) X z.
     p51_Gphi cf W X z = cf 0 X z * W 1 X z + p51_Gphr cf W X z /\
     p51_Gu cf W X z = cf 6 X z * W 3 X z + p51_Gur cf W X z`,
  REWRITE_TAC[p51_Gphi; p51_Gphr; p51_Gu; p51_Gur]);;

let NS_P55L51_FC_TAC =
  REPEAT(FIRST [MATCH_MP_TAC NS_P55L51_FC_ADD; MATCH_MP_TAC NS_P55L51_FC_MUL;
                MATCH_MP_TAC NS_P55L51_FC_SUB; MATCH_MP_TAC NS_P55L51_FC_Z;
                MATCH_MP_TAC NS_P55L51_FC_M; MATCH_MP_TAC NS_P55L51_FC_XMUL] THEN
         ASM_REWRITE_TAC[ETA_AX] THEN REPEAT CONJ_TAC);;

let NS_P55L51_GR_ETA = prove
 (`!(cf:num->real^1->complex->complex) (W:num->real^1->complex->complex).
     p51_Gphr cf W =
       (\X z. cf 1 X z * p51_fZ (W 0) X z + cf 2 X z * W 0 X z +
              cf 3 X z * W 2 X z + cf 4 X z * p51_fM 0 (W 2) X z +
              cf 5 X z * p51_fZ (p51_fM 0 (W 2)) X z) /\
     p51_Gur cf W =
       (\X z. cf 7 X z * p51_fZ (W 2) X z + cf 8 X z * W 2 X z +
              cf 9 X z * p51_fM 0 (W 2) X z + cf 10 X z * p51_fZ (p51_fM 0 (W 2)) X z +
              cf 11 X z * W 4 X z + cf 12 X z * p51_fZ (W 4) X z + cf 13 X z * W 0 X z) /\
     p51_Gp cf W = (\X z. cf 14 X z * W 0 X z)`,
  REWRITE_TAC[FUN_EQ_THM; p51_Gphr; p51_Gur; p51_Gp]);;

let NS_P55L51_FC_GR = prove
 (`!j B O (cf:num->real^1->complex->complex) (W:num->real^1->complex->complex).
     &0 < B /\ open O /\ (!i. p51_fC j B O (cf i)) /\
     p51_fC j B O (W 0) /\ p51_fC j B O (W 2) /\ p51_fC j B O (W 4)
     ==> p51_fC j B O (p51_Gphr cf W) /\ p51_fC j B O (p51_Gur cf W) /\
         p51_fC j B O (p51_Gp cf W)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[NS_P55L51_GR_ETA] THEN
  REPEAT CONJ_TAC THEN NS_P55L51_FC_TAC);;
let NS_P55L51_FC_G = prove
 (`!j B O (cf:num->real^1->complex->complex) (W:num->real^1->complex->complex).
     &0 < B /\ open O /\ (!i. p51_fC j B O (cf i)) /\ (!i. p51_fC j B O (W i))
     ==> p51_fC j B O (p51_Gphi cf W) /\ p51_fC j B O (p51_Gu cf W) /\
         p51_fC j B O (p51_Gp cf W)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`j:num`; `B:real`; `O:complex->bool`; `cf:num->real^1->complex->complex`;
                `W:num->real^1->complex->complex`] NS_P55L51_FC_GR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `p51_Gphi cf (W:num->real^1->complex->complex) =
                (\X z. cf 0 X z * W 1 X z + p51_Gphr cf W X z) /\
                p51_Gu cf W = (\X z. cf 6 X z * W 3 X z + p51_Gur cf W X z)`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[FUN_EQ_THM; NS_P55L51_GPHI_SPLIT]; ALL_TAC] THEN
  CONJ_TAC THEN NS_P55L51_FC_TAC);;

let NS_P55L51_FC_TAC2 =
  REPEAT(FIRST [MATCH_MP_TAC NS_P55L51_FC_ADD; MATCH_MP_TAC NS_P55L51_FC_MUL;
                MATCH_MP_TAC NS_P55L51_FC_SUB; MATCH_MP_TAC NS_P55L51_FC_Z;
                MATCH_MP_TAC NS_P55L51_FC_M; MATCH_MP_TAC NS_P55L51_FC_XMUL;
                MATCH_MP_TAC NS_P55L51_FC_CONST] THEN
         ASM_REWRITE_TAC[ETA_AX; HOLOMORPHIC_ON_CONST] THEN REPEAT CONJ_TAC);;

let NS_P55L51_FC_K = prove
 (`!j B O (cf:num->real^1->complex->complex) sr (W:num->real^1->complex->complex).
     &0 < B /\ open O /\ (!i. p51_fC j B O (cf i)) /\ (!i. p51_fC j B O (sr i)) /\
     (!i. p51_fC j B O (W i))
     ==> !i. p51_fC j B O (p51_K cf sr W i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`j:num`; `B:real`; `O:complex->bool`; `cf:num->real^1->complex->complex`;
                `W:num->real^1->complex->complex`] NS_P55L51_FC_G) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  GEN_TAC THEN REWRITE_TAC[p51_K; p51_famI] THEN
  REPEAT COND_CASES_TAC THEN NS_P55L51_FC_TAC2);;
let NS_P55L51_FC_ZERO = prove
 (`!j B O. &0 < B ==> p51_fC j B O (\X:real^1 z:complex. Cx(&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`j:num`; `B:real`; `O:complex->bool`; `\z:complex. Cx(&0)`]
    NS_P55L51_FC_CONST) THEN ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST]);;

let NS_P55L51_FC_ITER = prove
 (`!j B O (cf:num->real^1->complex->complex) sr.
     &0 < B /\ open O /\ (!i. p51_fC j B O (cf i)) /\ (!i. p51_fC j B O (sr i))
     ==> !m i. p51_fC j B O (p51_iter cf sr m i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN REWRITE_TAC[p51_iter] THEN
  MATCH_MP_TAC NS_P55L51_FC_K THEN ASM_SIMP_TAC[NS_P55L51_FC_ZERO]);;
let p51_bnd = new_definition
 `p51_bnd B r0 m A (W:num->real^1->complex->complex) <=>
    !i s x w. i <= 4 /\ &0 < s /\ s < r0 /\ x IN interval[vec 0,lift B] /\
              w IN p51_cdom s
              ==> norm(W i x w) <=
                  (if i = 1 \/ i = 3 then &(m + 1) else &1) *
                  A * drop x pow m / (r0 - s) pow m`;;

let NS_P55L51_TH_ARITH = prove
 (`!A r0 s m x. &0 < s /\ s < r0
                ==> A * x / (r0 - s) pow m = (r0 - s) * (A * x / (r0 - s) pow (m + 1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_POW_ADD; REAL_POW_1] THEN
  SUBGOAL_THEN `~(r0 - s = &0) /\ ~((r0 - s) pow m = &0)` MP_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_POW_NZ THEN ASM_REAL_ARITH_TAC];
    CONV_TAC REAL_FIELD]);;

let NS_P55L51_BND_Z = prove
 (`!B r0 m A (W:num->real^1->complex->complex) i s x w.
     &0 < B /\ &0 <= A /\ p51_bnd B r0 m A W /\
     p51_fcont B (p51_odom r0) (W i) /\ (i = 0 \/ i = 2 \/ i = 4) /\
     &0 < s /\ s < r0 /\ x IN interval[vec 0,lift B] /\ w IN p51_cdom s
     ==> norm(p51_fZ (W i) x w) <= &3 * &(m + 1) * (A * drop x pow m / (r0 - s) pow (m + 1))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[p51_fZ] THEN
  MP_TAC(ISPECL [`(W:num->real^1->complex->complex) i x`; `A * drop(x:real^1) pow m`;
                 `m:num`; `r0:real`; `s:real`] NS_P55L51_CAUCHY_NEST) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LE THEN
      UNDISCH_TAC `(x:real^1) IN interval[vec 0,lift B]` THEN
      SIMP_TAC[IN_INTERVAL_1; DROP_VEC];
      RULE_ASSUM_TAC(REWRITE_RULE[p51_fcont]) THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`s':real`; `v:complex`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [p51_bnd]) THEN
      DISCH_THEN(MP_TAC o SPECL [`i:num`; `s':real`; `x:real^1`; `v:complex`]) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ASM_REAL_ARITH_TAC];
        ALL_TAC] THEN
      SUBGOAL_THEN `~(i = 1 \/ i = 3)` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[REAL_MUL_LID; real_div; REAL_MUL_ASSOC]];
    DISCH_THEN(MP_TAC o SPEC `w:complex`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[real_div; REAL_MUL_ASSOC]]);;
let NS_P55L51_BND_M0 = prove
 (`!B r0 m A (W:num->real^1->complex->complex) s x w.
     &0 < B /\ &0 <= A /\ p51_bnd B r0 m A W /\
     p51_fcont B (p51_odom r0) (W 2) /\
     &0 < s /\ s < r0 /\ x IN interval[vec 0,lift B] /\ w IN p51_cdom s
     ==> norm(p51_fM 0 (W 2) x w) <= A * drop x pow m / ((r0 - s) pow m * &(m + 1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`B:real`; `p51_odom r0`; `0`; `(W:num->real^1->complex->complex) 2`;
                 `x:real^1`; `w:complex`; `A / (r0 - s) pow m`; `m:num`] NS_P55L51_FM_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`s:real`; `r0:real`] NS_P55L51_CDOM_ODOM) THEN ASM SET_TAC[];
      X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [p51_bnd]) THEN
      DISCH_THEN(MP_TAC o SPECL [`2`; `s:real`; `y:real^1`; `w:complex`]) THEN
      ASM_REWRITE_TAC[ARITH] THEN REWRITE_TAC[real_div; REAL_MUL_LID; REAL_MUL_AC]];
    REWRITE_TAC[ADD_CLAUSES] THEN
    MATCH_MP_TAC(REAL_ARITH `a = b ==> x <= a ==> x <= b`) THEN
    REWRITE_TAC[real_div; REAL_INV_MUL; REAL_MUL_AC]]);;

let NS_P55L51_BND_ZM0 = prove
 (`!B r0 m A (W:num->real^1->complex->complex) s x w.
     &0 < B /\ &0 <= A /\ p51_bnd B r0 m A W /\
     p51_fcont B (p51_odom r0) (W 2) /\
     &0 < s /\ s < r0 /\ x IN interval[vec 0,lift B] /\ w IN p51_cdom s
     ==> norm(p51_fZ (p51_fM 0 (W 2)) x w) <= &3 * (A * drop x pow m / (r0 - s) pow (m + 1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_fZ] THEN
  SUBGOAL_THEN `&0 <= drop(x:real^1) pow m` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN
    UNDISCH_TAC `(x:real^1) IN interval[vec 0,lift B]` THEN
    SIMP_TAC[IN_INTERVAL_1; DROP_VEC]; ALL_TAC] THEN
  MP_TAC(ISPECL [`p51_fM 0 ((W:num->real^1->complex->complex) 2) x`;
                 `A * drop(x:real^1) pow m / &(m + 1)`;
                 `m:num`; `r0:real`; `s:real`] NS_P55L51_CAUCHY_NEST) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REWRITE_TAC[REAL_POS];
      MP_TAC(ISPECL [`B:real`; `p51_odom r0`; `0`; `(W:num->real^1->complex->complex) 2`]
        NS_P55L51_FCONT_M) THEN
      ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN; p51_fcont] THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`s':real`; `v:complex`] THEN STRIP_TAC THEN
      MP_TAC(SPECL [`B:real`; `r0:real`; `m:num`; `A:real`; `W:num->real^1->complex->complex`;
                    `s':real`; `x:real^1`; `v:complex`] NS_P55L51_BND_M0) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `a = b ==> x <= a ==> x <= b`) THEN
      REWRITE_TAC[real_div; REAL_INV_MUL; REAL_MUL_AC]];
    DISCH_THEN(MP_TAC o SPEC `w:complex`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `a = b ==> x <= a ==> x <= b`) THEN
    SUBGOAL_THEN `~(&(m + 1) = &0)` MP_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_EQ] THEN ARITH_TAC; CONV_TAC REAL_FIELD]]);;
let NS_P55L51_NORM_ADD_LE = prove
 (`!(a:complex) b x y. norm a <= x /\ norm b <= y ==> norm(a + b) <= x + y`,
  CONV_TAC NORM_ARITH);;

let NS_P55L51_G_BOUND = prove
 (`!B r0 m A abar (cf:num->real^1->complex->complex) (W:num->real^1->complex->complex) s x w.
     &0 < B /\ &0 < r0 /\ &0 <= A /\ &0 <= abar /\ p51_bnd B r0 m A W /\
     (!i. p51_fcont B (p51_odom r0) (W i)) /\
     (!i x w. x IN interval[vec 0,lift B] /\ w IN p51_odom r0 ==> norm(cf i x w) <= abar) /\
     &0 < s /\ s < r0 /\ x IN interval[vec 0,lift B] /\ w IN p51_cdom s
     ==> norm(p51_Gphi cf W x w) <=
           &6 * (abar * ((r0 + &3) * &(m + 1) * (A * drop x pow m / (r0 - s) pow (m + 1)))) /\
         norm(p51_Gu cf W x w) <=
           &8 * (abar * ((r0 + &3) * &(m + 1) * (A * drop x pow m / (r0 - s) pow (m + 1)))) /\
         norm(p51_Gp cf W x w) <= abar * ((r0 - s) * (A * drop x pow m / (r0 - s) pow (m + 1)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `th = A * drop(x:real^1) pow m / (r0 - s) pow (m + 1)` THEN
  SUBGOAL_THEN `&0 <= th` ASSUME_TAC THENL
   [EXPAND_TAC "th" THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN
      UNDISCH_TAC `(x:real^1) IN interval[vec 0,lift B]` THEN
      SIMP_TAC[IN_INTERVAL_1; DROP_VEC];
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(w:complex) IN p51_odom r0` ASSUME_TAC THENL
   [MP_TAC(SPECL [`s:real`; `r0:real`] NS_P55L51_CDOM_ODOM) THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `A * drop(x:real^1) pow m / (r0 - s) pow m = (r0 - s) * th` ASSUME_TAC THENL
   [EXPAND_TAC "th" THEN MATCH_MP_TAC NS_P55L51_TH_ARITH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. i <= 4 ==> norm((W:num->real^1->complex->complex) i x w) <= (r0 - s) * &(m + 1) * th`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [p51_bnd]) THEN
    DISCH_THEN(MP_TAC o SPECL [`i:num`; `s:real`; `x:real^1`; `w:complex`]) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `c * t <= d ==> n <= c * t ==> n <= d`) THEN
    SUBGOAL_THEN `(if i = 1 \/ i = 3 then &(m + 1) else &1) <= &(m + 1)` MP_TAC THENL
     [COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL; REAL_OF_NUM_LE] THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (r0 - s) * th` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `(r0 - s) * &(m + 1) * th = &(m + 1) * ((r0 - s) * th)`] THEN
    SPEC_TAC(`(if i = 1 \/ i = 3 then &(m + 1) else &1)`,`c:real`) THEN
    SPEC_TAC(`(r0 - s) * th`,`t:real`) THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(r0 - s) * &(m + 1) * th <= (r0 + &3) * &(m + 1) * th /\
                &3 * &(m + 1) * th <= (r0 + &3) * &(m + 1) * th /\
                &3 * th <= (r0 + &3) * &(m + 1) * th`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_POS] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_POS] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(r0 + &3) * &1` THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_LMUL THEN
        REWRITE_TAC[REAL_OF_NUM_LE] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ARITH_TAC]]];
    ALL_TAC] THEN
  ABBREV_TAC `e = (r0 + &3) * &(m + 1) * th` THEN
  SUBGOAL_THEN `!i v. norm(v:complex) <= e ==> norm((cf:num->real^1->complex->complex) i x w * v) <= abar * e`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[NORM_POS_LE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(p51_fZ ((W:num->real^1->complex->complex) 0) x w) <= e /\
    norm(p51_fZ (W 2) x w) <= e /\ norm(p51_fZ (W 4) x w) <= e /\
    norm(p51_fM 0 (W 2) x w) <= e /\ norm(p51_fZ (p51_fM 0 (W 2)) x w) <= e /\
    norm(W 0 x w) <= e /\ norm(W 1 x w) <= e /\ norm(W 2 x w) <= e /\
    norm(W 3 x w) <= e /\ norm(W 4 x w) <= e`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&3 * &(m + 1) * th` THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "th" THEN MATCH_MP_TAC NS_P55L51_BND_Z THEN
      EXISTS_TAC `B:real` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&3 * &(m + 1) * th` THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "th" THEN MATCH_MP_TAC NS_P55L51_BND_Z THEN
      EXISTS_TAC `B:real` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&3 * &(m + 1) * th` THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "th" THEN MATCH_MP_TAC NS_P55L51_BND_Z THEN
      EXISTS_TAC `B:real` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(r0 - s) * &(m + 1) * th` THEN
      ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`B:real`; `r0:real`; `m:num`; `A:real`; `W:num->real^1->complex->complex`;
                    `s:real`; `x:real^1`; `w:complex`] NS_P55L51_BND_M0) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `a <= b ==> n <= a ==> n <= b`) THEN
      SUBGOAL_THEN `A * drop(x:real^1) pow m / ((r0 - s) pow m * &(m + 1)) =
                    (A * drop x pow m / (r0 - s) pow m) / &(m + 1)` SUBST1_TAC THENL
       [REWRITE_TAC[real_div; REAL_INV_MUL; REAL_MUL_AC]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[REAL_ARITH `(r0 - s) * &(m + 1) * th = &(m + 1) * ((r0 - s) * th)`] THEN
      SUBGOAL_THEN `&0 <= (r0 - s) * th` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SPEC_TAC(`(r0 - s) * th`,`t:real`) THEN GEN_TAC THEN DISCH_TAC THEN
      SIMP_TAC[REAL_LE_LDIV_EQ; REAL_OF_NUM_LT; ARITH_RULE `0 < m + 1`] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= t /\ &0 <= (k * k - &1) * t ==> t <= (k * t) * k`) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[REAL_SUB_LE; REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN
      SUBGOAL_THEN `1 * 1 <= (m + 1) * (m + 1)` MP_TAC THENL
       [MATCH_MP_TAC LE_MULT2 THEN ARITH_TAC; ARITH_TAC];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&3 * th` THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "th" THEN MATCH_MP_TAC NS_P55L51_BND_ZM0 THEN
      EXISTS_TAC `B:real` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(r0 - s) * &(m + 1) * th` THEN
      ASM_SIMP_TAC[ARITH];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(r0 - s) * &(m + 1) * th` THEN
      ASM_SIMP_TAC[ARITH];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(r0 - s) * &(m + 1) * th` THEN
      ASM_SIMP_TAC[ARITH];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(r0 - s) * &(m + 1) * th` THEN
      ASM_SIMP_TAC[ARITH];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(r0 - s) * &(m + 1) * th` THEN
      ASM_SIMP_TAC[ARITH]];
    ALL_TAC] THEN
  REWRITE_TAC[p51_Gphi; p51_Gu; p51_Gp] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[REAL_ARITH `&6 * x = x + x + x + x + x + x`] THEN
    REPEAT(MATCH_MP_TAC NS_P55L51_NORM_ADD_LE THEN CONJ_TAC) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[REAL_ARITH `&8 * x = x + x + x + x + x + x + x + x`] THEN
    REPEAT(MATCH_MP_TAC NS_P55L51_NORM_ADD_LE THEN CONJ_TAC) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[COMPLEX_NORM_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[NORM_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(r0 - s) * &1 * th` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [p51_bnd]) THEN
      DISCH_THEN(MP_TAC o SPECL [`0`; `s:real`; `x:real^1`; `w:complex`]) THEN
      ASM_REWRITE_TAC[ARITH] THEN
      REWRITE_TAC[REAL_ARITH `a * A * x / y = a * (A * x / y)`] THEN ASM_REWRITE_TAC[] THEN
      REAL_ARITH_TAC;
      REWRITE_TAC[REAL_MUL_LID; REAL_LE_REFL]]]);;
let NS_P55L51_XM_BOUND = prove
 (`!B O k (Fm:real^1->complex->complex) x w c m.
     open O /\ p51_fcont B O Fm /\ x IN interval[vec 0,lift B] /\ w IN O /\
     (!y. y IN interval[vec 0,lift B] ==> norm(Fm y w) <= c * drop y pow m)
     ==> norm(p51_fX (p51_fM k Fm) x w) <= c * drop x pow (m + 1) / &(m + k + 1) /\
         norm(p51_famI (p51_fM k Fm) x w) <=
           c * drop x pow (m + 1) / (&(m + k + 1) * &(m + 1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= drop(x:real^1)` ASSUME_TAC THENL
   [UNDISCH_TAC `(x:real^1) IN interval[vec 0,lift B]` THEN
    SIMP_TAC[IN_INTERVAL_1; DROP_VEC]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN interval[vec 0,lift B]
        ==> norm(p51_fM k (Fm:real^1->complex->complex) y w) <=
            (c / &(m + k + 1)) * drop y pow m`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `k:num`; `Fm:real^1->complex->complex`;
                   `y:real^1`; `w:complex`; `c:real`; `m:num`] NS_P55L51_FM_BOUND) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[real_div; REAL_MUL_AC]; ALL_TAC] THEN
  REWRITE_TAC[p51_famI; p51_fX; COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `drop x * (c / &(m + k + 1)) * drop(x:real^1) pow m` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[];
      REWRITE_TAC[REAL_POW_ADD; REAL_POW_1; real_div; REAL_MUL_AC; REAL_LE_REFL]];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `drop x * (c / &(m + k + 1)) * drop(x:real^1) pow m / &(m + 0 + 1)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_P55L51_FM_BOUND THEN
      MAP_EVERY EXISTS_TAC [`B:real`; `O:complex->bool`] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_P55L51_FCONT_M THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ADD_CLAUSES; REAL_POW_ADD; REAL_POW_1; real_div; REAL_INV_MUL] THEN
      REWRITE_TAC[REAL_MUL_AC; REAL_LE_REFL]]]);;
let NS_P55L51_AR_KSTEP = prove
 (`!g C n. &0 <= g /\ g <= C /\ &1 <= n
           ==> g * n / ((n + &1) * n) <= C / n /\
               g * n / (n + &1) <= (n + &1) * (C / n) /\
               g * n / (n * n) <= C / n /\
               g * n / n <= (n + &1) * (C / n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < n /\ &0 < n + &1 /\ &0 <= C` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `g * n / ((n + &1) * n) = g / (n + &1) /\ g * n / (n * n) = g / n /\
                g * n / n = g /\ (n + &1) * (C / n) = C + C / n`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT CONJ_TAC THEN MAP_EVERY UNDISCH_TAC [`&0 < n`; `&0 < n + &1`] THEN
    CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= C / n` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `g / (n + &1) <= g / n /\ g / n <= C / n` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_DIV2_EQ]];
    ALL_TAC] THEN
  SUBGOAL_THEN `g * n / (n + &1) <= g` ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;
let NS_P55L51_REAL_LE_FACTOR = prove
 (`!a b k1 k2 P. a = k1 * P /\ b = k2 * P /\ k1 <= k2 /\ &0 <= P ==> a <= b`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_REWRITE_TAC[]);;
let NS_P55L51_HALF_BOUND = prove
 (`!(Gm:real^1->complex->complex) B w gc a t A R m.
     (!y. y IN interval[vec 0,lift B]
          ==> norm(Gm y w) <= gc * (a * (t * &(m + 1) * (A * drop y pow m / R pow (m + 1)))))
     ==> !y. y IN interval[vec 0,lift B]
             ==> norm(Cx(inv(&2)) * (Gm y w + Cx(&0))) <=
                 (gc / &2 * a * t * &(m + 1) * A / R pow (m + 1)) * drop y pow m`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[COMPLEX_ADD_RID; COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
  REWRITE_TAC[REAL_ABS_INV; REAL_ABS_NUM] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `inv(&2) * gc * (a * (t * &(m + 1) * (A * drop(y:real^1) pow m / R pow (m + 1))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    REWRITE_TAC[real_div; REAL_MUL_AC; REAL_LE_REFL]]);;

let NS_P55L51_KSTEP = prove
 (`!B r0 m A abar (cf:num->real^1->complex->complex) (W:num->real^1->complex->complex).
     &0 < B /\ &0 < r0 /\ &0 <= A /\ &0 <= abar /\ p51_bnd B r0 m A W /\
     (!i. p51_fcont B (p51_odom r0) (cf i)) /\ (!i. p51_fcont B (p51_odom r0) (W i)) /\
     (!i x w. x IN interval[vec 0,lift B] /\ w IN p51_odom r0 ==> norm(cf i x w) <= abar)
     ==> p51_bnd B r0 (m + 1) (A * (&5 * (abar + &1) * (r0 + &3)) / &(m + 1))
                 (p51_K cf (\i X z. Cx(&0)) W)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[p51_bnd] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `s:real`; `x:real^1`; `w:complex`] THEN STRIP_TAC THEN
  ABBREV_TAC `C = &5 * (abar + &1) * (r0 + &3)` THEN
  SUBGOAL_THEN `(w:complex) IN p51_odom r0` ASSUME_TAC THENL
   [MP_TAC(SPECL [`s:real`; `r0:real`] NS_P55L51_CDOM_ODOM) THEN ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= drop(x:real^1)` ASSUME_TAC THENL
   [UNDISCH_TAC `(x:real^1) IN interval[vec 0,lift B]` THEN
    SIMP_TAC[IN_INTERVAL_1; DROP_VEC]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= A * drop(x:real^1) pow (m + 1) / (r0 - s) pow (m + 1)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_POW_LE] THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!(y:real^1). y IN interval[vec 0,lift B]
        ==> norm(p51_Gphi cf W y w) <=
              &6 * (abar * ((r0 + &3) * &(m + 1) * (A * drop y pow m / (r0 - s) pow (m + 1)))) /\
            norm(p51_Gu cf W y w) <=
              &8 * (abar * ((r0 + &3) * &(m + 1) * (A * drop y pow m / (r0 - s) pow (m + 1)))) /\
            norm(p51_Gp cf W y w) <=
              (abar * A / (r0 - s) pow m) * drop y pow m`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`B:real`; `r0:real`; `m:num`; `A:real`; `abar:real`;
                  `cf:num->real^1->complex->complex`; `W:num->real^1->complex->complex`;
                  `s:real`; `y:real^1`; `w:complex`] NS_P55L51_G_BOUND) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abar * ((r0 - s) * (A * drop(y:real^1) pow m / (r0 - s) pow (m + 1)))` THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `a = b ==> a <= b`) THEN
    SUBGOAL_THEN `A * drop(y:real^1) pow m / (r0 - s) pow m =
                  (r0 - s) * (A * drop y pow m / (r0 - s) pow (m + 1))` MP_TAC THENL
     [MATCH_MP_TAC NS_P55L51_TH_ARITH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[real_div; REAL_MUL_AC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&3 * abar * (r0 + &3) <= C /\ &4 * abar * (r0 + &3) <= C /\
                &0 <= &3 * abar * (r0 + &3) /\ &0 <= &4 * abar * (r0 + &3)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN
    SUBGOAL_THEN `&0 <= abar * (r0 + &3) /\ &0 <= r0 + &3` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL; ALL_TAC] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `&5 * (a + &1) * t = &5 * (a * t) + &5 * t`] THEN
    REWRITE_TAC[REAL_ARITH `k * a * t = k * (a * t)`] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= &(m + 1)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`&3 * abar * (r0 + &3)`; `C:real`; `&(m + 1)`] NS_P55L51_AR_KSTEP) THEN
  MP_TAC(SPECL [`&4 * abar * (r0 + &3)`; `C:real`; `&(m + 1)`] NS_P55L51_AR_KSTEP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `p51_fcont B (p51_odom r0)
                  (\X z. Cx(inv(&2)) * (p51_Gphi cf (W:num->real^1->complex->complex) X z + Cx(&0))) /\
                p51_fcont B (p51_odom r0) (\X z. Cx(inv(&2)) * (p51_Gu cf W X z + Cx(&0))) /\
                p51_fcont B (p51_odom r0) (\X z. p51_Gp cf W X z + Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`0`; `B:real`; `p51_odom r0`; `cf:num->real^1->complex->complex`;
                  `W:num->real^1->complex->complex`] NS_P55L51_FC_G) THEN
    ASM_REWRITE_TAC[p51_fC; NS_P55L51_ODOM_OPEN] THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM(CONJUNCT1 p51_fC)] THEN
    SUBGOAL_THEN `open(p51_odom r0)` ASSUME_TAC THENL
     [REWRITE_TAC[NS_P55L51_ODOM_OPEN]; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN NS_P55L51_FC_TAC2 THEN ASM_REWRITE_TAC[p51_fC];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((r0 - s) pow (m + 1) = &0) /\ ~(&(m + 1) = &0) /\ ~(&(m + 1) + &1 = &0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_NZ THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[p51_K; ARITH] THENL
   [MP_TAC(SPECL [`B:real`; `p51_odom r0`; `1`;
                  `\X z. Cx(inv(&2)) * (p51_Gphi cf (W:num->real^1->complex->complex) X z + Cx(&0))`;
                  `x:real^1`; `w:complex`;
                  `&6 / &2 * abar * (r0 + &3) * &(m + 1) * A / (r0 - s) pow (m + 1)`; `m:num`]
       NS_P55L51_XM_BOUND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN] THEN
      MATCH_MP_TAC NS_P55L51_HALF_BOUND THEN ASM_SIMP_TAC[];
      DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> n <= a ==> n <= b`) THEN
    MATCH_MP_TAC NS_P55L51_REAL_LE_FACTOR THEN
    MAP_EVERY EXISTS_TAC
     [`(&3 * abar * (r0 + &3)) * &(m + 1) / ((&(m + 1) + &1) * &(m + 1))`;
      `C / &(m + 1)`; `A * drop(x:real^1) pow (m + 1) / (r0 - s) pow (m + 1)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MAP_EVERY UNDISCH_TAC [`~((r0 - s) pow (m + 1) = &0)`; `~(&(m + 1) = &0)`;
                           `~(&(m + 1) + &1 = &0)`] THEN
    SPEC_TAC(`(r0 - s) pow (m + 1)`,`R1:real`) THEN
    SPEC_TAC(`drop(x:real^1) pow (m + 1)`,`X1:real`) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN SPEC_TAC(`&m:real`,`mm:real`) THEN
    REPEAT GEN_TAC THEN CONV_TAC REAL_FIELD;
    MP_TAC(SPECL [`B:real`; `p51_odom r0`; `1`;
                  `\X z. Cx(inv(&2)) * (p51_Gphi cf (W:num->real^1->complex->complex) X z + Cx(&0))`;
                  `x:real^1`; `w:complex`;
                  `&6 / &2 * abar * (r0 + &3) * &(m + 1) * A / (r0 - s) pow (m + 1)`; `m:num`]
       NS_P55L51_XM_BOUND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN] THEN
      MATCH_MP_TAC NS_P55L51_HALF_BOUND THEN ASM_SIMP_TAC[];
      DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> n <= a ==> n <= b`) THEN
    MATCH_MP_TAC NS_P55L51_REAL_LE_FACTOR THEN
    MAP_EVERY EXISTS_TAC
     [`(&3 * abar * (r0 + &3)) * &(m + 1) / (&(m + 1) + &1)`;
      `(&(m + 1) + &1) * (C / &(m + 1))`; `A * drop(x:real^1) pow (m + 1) / (r0 - s) pow (m + 1)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MAP_EVERY UNDISCH_TAC [`~((r0 - s) pow (m + 1) = &0)`; `~(&(m + 1) = &0)`;
                           `~(&(m + 1) + &1 = &0)`] THEN
    SPEC_TAC(`(r0 - s) pow (m + 1)`,`R1:real`) THEN
    SPEC_TAC(`drop(x:real^1) pow (m + 1)`,`X1:real`) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN SPEC_TAC(`&m:real`,`mm:real`) THEN
    REPEAT GEN_TAC THEN CONV_TAC REAL_FIELD;
    MP_TAC(SPECL [`B:real`; `p51_odom r0`; `0`;
                  `\X z. Cx(inv(&2)) * (p51_Gu cf (W:num->real^1->complex->complex) X z + Cx(&0))`;
                  `x:real^1`; `w:complex`;
                  `&8 / &2 * abar * (r0 + &3) * &(m + 1) * A / (r0 - s) pow (m + 1)`; `m:num`]
       NS_P55L51_XM_BOUND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN] THEN
      MATCH_MP_TAC NS_P55L51_HALF_BOUND THEN ASM_SIMP_TAC[];
      DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> n <= a ==> n <= b`) THEN
    MATCH_MP_TAC NS_P55L51_REAL_LE_FACTOR THEN
    MAP_EVERY EXISTS_TAC
     [`(&4 * abar * (r0 + &3)) * &(m + 1) / (&(m + 1) * &(m + 1))`;
      `C / &(m + 1)`; `A * drop(x:real^1) pow (m + 1) / (r0 - s) pow (m + 1)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MAP_EVERY UNDISCH_TAC [`~((r0 - s) pow (m + 1) = &0)`; `~(&(m + 1) = &0)`;
                           `~(&(m + 1) + &1 = &0)`] THEN
    SPEC_TAC(`(r0 - s) pow (m + 1)`,`R1:real`) THEN
    SPEC_TAC(`drop(x:real^1) pow (m + 1)`,`X1:real`) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN SPEC_TAC(`&m:real`,`mm:real`) THEN
    REPEAT GEN_TAC THEN CONV_TAC REAL_FIELD;
    MP_TAC(SPECL [`B:real`; `p51_odom r0`; `0`;
                  `\X z. Cx(inv(&2)) * (p51_Gu cf (W:num->real^1->complex->complex) X z + Cx(&0))`;
                  `x:real^1`; `w:complex`;
                  `&8 / &2 * abar * (r0 + &3) * &(m + 1) * A / (r0 - s) pow (m + 1)`; `m:num`]
       NS_P55L51_XM_BOUND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN] THEN
      MATCH_MP_TAC NS_P55L51_HALF_BOUND THEN ASM_SIMP_TAC[];
      DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> n <= a ==> n <= b`) THEN
    MATCH_MP_TAC NS_P55L51_REAL_LE_FACTOR THEN
    MAP_EVERY EXISTS_TAC
     [`(&4 * abar * (r0 + &3)) * &(m + 1) / &(m + 1)`;
      `(&(m + 1) + &1) * (C / &(m + 1))`; `A * drop(x:real^1) pow (m + 1) / (r0 - s) pow (m + 1)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MAP_EVERY UNDISCH_TAC [`~((r0 - s) pow (m + 1) = &0)`; `~(&(m + 1) = &0)`;
                           `~(&(m + 1) + &1 = &0)`] THEN
    SPEC_TAC(`(r0 - s) pow (m + 1)`,`R1:real`) THEN
    SPEC_TAC(`drop(x:real^1) pow (m + 1)`,`X1:real`) THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN SPEC_TAC(`&m:real`,`mm:real`) THEN
    REPEAT GEN_TAC THEN CONV_TAC REAL_FIELD;
    REWRITE_TAC[p51_famI] THEN
    MP_TAC(SPECL [`B:real`; `p51_odom r0`; `0`;
                  `\X z. p51_Gp cf (W:num->real^1->complex->complex) X z + Cx(&0)`;
                  `x:real^1`; `w:complex`; `abar * A / (r0 - s) pow m`; `m:num`]
       NS_P55L51_XM_BOUND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN; COMPLEX_ADD_RID] THEN ASM_SIMP_TAC[];
      DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> n <= a ==> n <= b`) THEN
    MATCH_MP_TAC NS_P55L51_REAL_LE_FACTOR THEN
    MAP_EVERY EXISTS_TAC
     [`abar * (r0 - s) / &(m + 1)`; `C / &(m + 1)`;
      `A * drop(x:real^1) pow (m + 1) / (r0 - s) pow (m + 1)`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `~(r0 - s = &0) /\ ~((r0 - s) pow m = &0)` MP_TAC THENL
       [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_POW_NZ THEN ASM_REAL_ARITH_TAC];
        ALL_TAC] THEN
      REWRITE_TAC[REAL_POW_ADD; REAL_POW_1] THEN
      MAP_EVERY UNDISCH_TAC [`~(&(m + 1) = &0)`] THEN
      SPEC_TAC(`(r0 - s) pow m`,`Rm:real`) THEN SPEC_TAC(`r0 - s`,`d:real`) THEN
      SPEC_TAC(`drop(x:real^1) pow m`,`Xm:real`) THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN SPEC_TAC(`&m:real`,`mm:real`) THEN
      REPEAT GEN_TAC THEN CONV_TAC REAL_FIELD;
      REAL_ARITH_TAC;
      REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [EXPAND_TAC "C" THEN
        SUBGOAL_THEN `&0 <= abar * s /\ &0 <= abar * r0` STRIP_ASSUME_TAC THENL
         [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_INV THEN REWRITE_TAC[REAL_POS]]]]);;
let NS_P55L51_FZ_CONG = prove
 (`!O (Fm:real^1->complex->complex) Gm X z.
     open O /\ z IN O /\ (!w. w IN O ==> Fm X w = Gm X w)
     ==> p51_fZ Fm X z = p51_fZ Gm X z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_fZ; complex_derivative] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `d:complex` THEN
  EQ_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_TRANSFORM_WITHIN_OPEN THENL
   [EXISTS_TAC `(Fm:real^1->complex->complex) X`;
    EXISTS_TAC `(Gm:real^1->complex->complex) X`] THEN
  EXISTS_TAC `O:complex->bool` THEN ASM_SIMP_TAC[]);;

let NS_P55L51_FM_CONG = prove
 (`!B k (Fm:real^1->complex->complex) Gm X z.
     X IN interval[vec 0,lift B] /\
     (!x. x IN interval[vec 0,lift B] ==> Fm x z = Gm x z)
     ==> p51_fM k Fm X z = p51_fM k Gm X z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_fM] THEN MATCH_MP_TAC INTEGRAL_EQ THEN
  X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC NS_P55L51_SCALE_IN_IB THEN
  ASM_REWRITE_TAC[]);;

let NS_P55L51_G_CONG = prove
 (`!B O (cf:num->real^1->complex->complex) (V:num->real^1->complex->complex) V'.
     open O /\
     (!i X z. X IN interval[vec 0,lift B] /\ z IN O ==> V i X z = V' i X z)
     ==> !X z. X IN interval[vec 0,lift B] /\ z IN O
               ==> p51_Gphi cf V X z = p51_Gphi cf V' X z /\
                   p51_Gu cf V X z = p51_Gu cf V' X z /\
                   p51_Gp cf V X z = p51_Gp cf V' X z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. p51_fZ ((V:num->real^1->complex->complex) i) X z = p51_fZ (V' i) X z`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_P55L51_FZ_CONG THEN EXISTS_TAC `O:complex->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN O ==> p51_fM 0 ((V:num->real^1->complex->complex) 2) X w = p51_fM 0 (V' 2) X w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_FM_CONG THEN
    EXISTS_TAC `B:real` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p51_fZ (p51_fM 0 ((V:num->real^1->complex->complex) 2)) X z =
    p51_fZ (p51_fM 0 (V' 2)) X z`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FZ_CONG THEN EXISTS_TAC `O:complex->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[p51_Gphi; p51_Gu; p51_Gp]);;

let NS_P55L51_K_CONG = prove
 (`!B O (cf:num->real^1->complex->complex) sr (V:num->real^1->complex->complex) V'.
     open O /\
     (!i X z. X IN interval[vec 0,lift B] /\ z IN O ==> V i X z = V' i X z)
     ==> !i X z. X IN interval[vec 0,lift B] /\ z IN O
                 ==> p51_K cf sr V i X z = p51_K cf sr V' i X z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`B:real`; `O:complex->bool`; `cf:num->real^1->complex->complex`;
                `V:num->real^1->complex->complex`; `V':num->real^1->complex->complex`]
    NS_P55L51_G_CONG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[p51_K; p51_famI] THEN
  ASM_CASES_TAC `i = 0` THEN ASM_REWRITE_TAC[] THEN
  TRY(ASM_CASES_TAC `i = 1` THEN ASM_REWRITE_TAC[]) THEN
  TRY(ASM_CASES_TAC `i = 2` THEN ASM_REWRITE_TAC[]) THEN
  TRY(ASM_CASES_TAC `i = 3` THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[p51_fX] THEN AP_TERM_TAC THEN
  REPEAT(MATCH_MP_TAC NS_P55L51_FM_CONG THEN EXISTS_TAC `B:real` THEN
         ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC) THEN
  ASM_SIMP_TAC[]);;
let NS_P55L51_FM_INTEGRABLE = prove
 (`!B O k (Fm:real^1->complex->complex) X z.
     p51_fcont B O Fm /\ X IN interval[vec 0,lift B] /\ z IN O
     ==> (\t. Cx(drop t pow k) * Fm (drop t % X) z) integrable_on interval[vec 0,vec 1]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
  MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `Fm:real^1->complex->complex`; `k:num`;
                 `z:complex`] NS_P55L51_FCONT_SCALE_ST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\t:real^1. Cx(drop t pow k) * (Fm:real^1->complex->complex) (drop t % X) z) =
    (\q:real^(1,1)finite_sum. Cx(drop(fstcart q) pow k) * Fm (drop(fstcart q) % sndcart q) z) o
    (\t. pastecart t X)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
    REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `interval[vec 0:real^1,vec 1] PCROSS interval[vec 0,lift B]` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; PASTECART_IN_PCROSS]]);;

let NS_P55L51_FZ_ADD = prove
 (`!B O (Fm:real^1->complex->complex) Gm X z.
     open O /\ p51_fcont B O Fm /\ p51_fcont B O Gm /\
     X IN interval[vec 0,lift B] /\ z IN O
     ==> p51_fZ (\X z. Fm X z + Gm X z) X z = p51_fZ Fm X z + p51_fZ Gm X z`,
  REWRITE_TAC[p51_fcont] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[p51_fZ] THEN
  REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC COMPLEX_DERIVATIVE_ADD THEN
  CONJ_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
  EXISTS_TAC `O:complex->bool` THEN ASM_SIMP_TAC[]);;

let NS_P55L51_FM_ADD = prove
 (`!B O k (Fm:real^1->complex->complex) Gm X z.
     p51_fcont B O Fm /\ p51_fcont B O Gm /\
     X IN interval[vec 0,lift B] /\ z IN O
     ==> p51_fM k (\X z. Fm X z + Gm X z) X z = p51_fM k Fm X z + p51_fM k Gm X z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_fM; COMPLEX_ADD_LDISTRIB] THEN
  MATCH_MP_TAC INTEGRAL_ADD THEN CONJ_TAC THEN
  MATCH_MP_TAC NS_P55L51_FM_INTEGRABLE THEN
  MAP_EVERY EXISTS_TAC [`B:real`; `O:complex->bool`] THEN ASM_REWRITE_TAC[]);;

let NS_P55L51_FM_CMUL = prove
 (`!B O k c (Fm:real^1->complex->complex) X z.
     p51_fcont B O Fm /\ X IN interval[vec 0,lift B] /\ z IN O
     ==> p51_fM k (\X z. c * Fm X z) X z = c * p51_fM k Fm X z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_fM] THEN
  REWRITE_TAC[COMPLEX_RING `a * c * b:complex = c * a * b`] THEN
  MATCH_MP_TAC INTEGRAL_COMPLEX_LMUL THEN
  MATCH_MP_TAC NS_P55L51_FM_INTEGRABLE THEN
  MAP_EVERY EXISTS_TAC [`B:real`; `O:complex->bool`] THEN ASM_REWRITE_TAC[]);;
let NS_P55L51_LIN_M = prove
 (`!B O k (H:real^1->complex->complex) H1 H2.
     open O /\ p51_fcont B O H1 /\ p51_fcont B O H2 /\
     (!X z. X IN interval[vec 0,lift B] /\ z IN O ==> H X z = H1 X z + H2 X z)
     ==> !X z. X IN interval[vec 0,lift B] /\ z IN O
               ==> p51_fM k H X z = p51_fM k H1 X z + p51_fM k H2 X z /\
                   p51_fX (p51_fM k H) X z = p51_fX (p51_fM k H1) X z + p51_fX (p51_fM k H2) X z /\
                   p51_famI (p51_fM k H) X z =
                   p51_famI (p51_fM k H1) X z + p51_famI (p51_fM k H2) X z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!X z. X IN interval[vec 0,lift B] /\ z IN O
                      ==> p51_fM k (H:real^1->complex->complex) X z =
                          p51_fM k H1 X z + p51_fM k H2 X z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `p51_fM k (\X z. (H1:real^1->complex->complex) X z + H2 X z) X z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L51_FM_CONG THEN EXISTS_TAC `B:real` THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_P55L51_FM_ADD THEN MAP_EVERY EXISTS_TAC [`B:real`; `O:complex->bool`] THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[p51_fX; p51_famI] THEN
  CONJ_TAC THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  REWRITE_TAC[GSYM COMPLEX_ADD_LDISTRIB] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `p51_fM 0 (\X z. p51_fM k (H1:real^1->complex->complex) X z + p51_fM k H2 X z) X z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FM_CONG THEN EXISTS_TAC `B:real` THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_P55L51_FM_ADD THEN MAP_EVERY EXISTS_TAC [`B:real`; `O:complex->bool`] THEN
    ASM_SIMP_TAC[NS_P55L51_FCONT_M]]);;
let NS_P55L51_G_ADD = prove
 (`!B O (cf:num->real^1->complex->complex) (V1:num->real^1->complex->complex) V2.
     open O /\ (!i. p51_fcont B O (V1 i)) /\ (!i. p51_fcont B O (V2 i))
     ==> !X z. X IN interval[vec 0,lift B] /\ z IN O
               ==> p51_Gphi cf (\j X z. V1 j X z + V2 j X z) X z =
                   p51_Gphi cf V1 X z + p51_Gphi cf V2 X z /\
                   p51_Gu cf (\j X z. V1 j X z + V2 j X z) X z =
                   p51_Gu cf V1 X z + p51_Gu cf V2 X z /\
                   p51_Gp cf (\j X z. V1 j X z + V2 j X z) X z =
                   p51_Gp cf V1 X z + p51_Gp cf V2 X z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. p51_fZ (\X z. (V1:num->real^1->complex->complex) j X z + V2 j X z) X z =
        p51_fZ (V1 j) X z + p51_fZ (V2 j) X z`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_P55L51_FZ_ADD THEN
    MAP_EVERY EXISTS_TAC [`B:real`; `O:complex->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!X z. X IN interval[vec 0,lift B] /\ z IN O
          ==> p51_fM 0 (\X z. (V1:num->real^1->complex->complex) 2 X z + V2 2 X z) X z =
              p51_fM 0 (V1 2) X z + p51_fM 0 (V2 2) X z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_FM_ADD THEN
    MAP_EVERY EXISTS_TAC [`B:real`; `O:complex->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p51_fZ (p51_fM 0 (\X z. (V1:num->real^1->complex->complex) 2 X z + V2 2 X z)) X z =
    p51_fZ (p51_fM 0 (V1 2)) X z + p51_fZ (p51_fM 0 (V2 2)) X z`
  ASSUME_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `p51_fZ (\X z. p51_fM 0 ((V1:num->real^1->complex->complex) 2) X z +
                              p51_fM 0 (V2 2) X z) X z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L51_FZ_CONG THEN EXISTS_TAC `O:complex->bool` THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_P55L51_FZ_ADD THEN
      MAP_EVERY EXISTS_TAC [`B:real`; `O:complex->bool`] THEN
      ASM_SIMP_TAC[NS_P55L51_FCONT_M]];
    ALL_TAC] THEN
  REWRITE_TAC[p51_Gphi; p51_Gu; p51_Gp] THEN ASM_SIMP_TAC[] THEN
  CONV_TAC COMPLEX_RING);;

let NS_P55L51_LIN_XM = prove
 (`!B O k (H:real^1->complex->complex) H1 H2 X z.
     open O /\ p51_fcont B O H1 /\ p51_fcont B O H2 /\
     (!X z. X IN interval[vec 0,lift B] /\ z IN O ==> H X z = H1 X z + H2 X z) /\
     X IN interval[vec 0,lift B] /\ z IN O
     ==> p51_fX (p51_fM k H) X z = p51_fX (p51_fM k H1) X z + p51_fX (p51_fM k H2) X z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`B:real`; `O:complex->bool`; `k:num`; `H:real^1->complex->complex`;
                `H1:real^1->complex->complex`; `H2:real^1->complex->complex`] NS_P55L51_LIN_M) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`X:real^1`; `z:complex`]) THEN
  ASM_SIMP_TAC[]);;

let NS_P55L51_LIN_IM = prove
 (`!B O k (H:real^1->complex->complex) H1 H2 X z.
     open O /\ p51_fcont B O H1 /\ p51_fcont B O H2 /\
     (!X z. X IN interval[vec 0,lift B] /\ z IN O ==> H X z = H1 X z + H2 X z) /\
     X IN interval[vec 0,lift B] /\ z IN O
     ==> p51_famI (p51_fM k H) X z = p51_famI (p51_fM k H1) X z + p51_famI (p51_fM k H2) X z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`B:real`; `O:complex->bool`; `k:num`; `H:real^1->complex->complex`;
                `H1:real^1->complex->complex`; `H2:real^1->complex->complex`] NS_P55L51_LIN_M) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`X:real^1`; `z:complex`]) THEN
  ASM_SIMP_TAC[]);;

let NS_P55L51_K_ADD = prove
 (`!B O (cf:num->real^1->complex->complex) sr (V1:num->real^1->complex->complex) V2.
     &0 < B /\ open O /\ (!i. p51_fcont B O (cf i)) /\ (!i. p51_fcont B O (sr i)) /\
     (!i. p51_fcont B O (V1 i)) /\ (!i. p51_fcont B O (V2 i))
     ==> !i X z. X IN interval[vec 0,lift B] /\ z IN O
                 ==> p51_K cf sr (\j X z. V1 j X z + V2 j X z) i X z =
                     p51_K cf sr V1 i X z + p51_K cf (\i X z. Cx(&0)) V2 i X z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`B:real`; `O:complex->bool`; `cf:num->real^1->complex->complex`;
                `V1:num->real^1->complex->complex`; `V2:num->real^1->complex->complex`]
    NS_P55L51_G_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`0`; `B:real`; `O:complex->bool`; `cf:num->real^1->complex->complex`;
                `V1:num->real^1->complex->complex`] NS_P55L51_FC_G) THEN
  MP_TAC(SPECL [`0`; `B:real`; `O:complex->bool`; `cf:num->real^1->complex->complex`;
                `V2:num->real^1->complex->complex`] NS_P55L51_FC_G) THEN
  ASM_REWRITE_TAC[p51_fC] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[p51_K] THEN
  ASM_CASES_TAC `i = 0` THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_P55L51_LIN_IM THEN MAP_EVERY EXISTS_TAC [`B:real`; `O:complex->bool`] THEN ASM_REWRITE_TAC[] THEN
     (CONJ_TAC THENL
       [REWRITE_TAC[GSYM(CONJUNCT1 p51_fC)] THEN NS_P55L51_FC_TAC2 THEN
        ASM_REWRITE_TAC[p51_fC]; ALL_TAC]) THEN
     (CONJ_TAC THENL
       [REWRITE_TAC[GSYM(CONJUNCT1 p51_fC)] THEN NS_P55L51_FC_TAC2 THEN
        ASM_REWRITE_TAC[p51_fC]; ALL_TAC]) THEN
     REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_CASES_TAC `i = 1` THENL
   [ASM_REWRITE_TAC[ARITH] THEN MATCH_MP_TAC NS_P55L51_LIN_XM THEN MAP_EVERY EXISTS_TAC [`B:real`; `O:complex->bool`] THEN ASM_REWRITE_TAC[] THEN
     (CONJ_TAC THENL
       [REWRITE_TAC[GSYM(CONJUNCT1 p51_fC)] THEN NS_P55L51_FC_TAC2 THEN
        ASM_REWRITE_TAC[p51_fC]; ALL_TAC]) THEN
     (CONJ_TAC THENL
       [REWRITE_TAC[GSYM(CONJUNCT1 p51_fC)] THEN NS_P55L51_FC_TAC2 THEN
        ASM_REWRITE_TAC[p51_fC]; ALL_TAC]) THEN
     REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_CASES_TAC `i = 2` THENL
   [ASM_REWRITE_TAC[ARITH] THEN MATCH_MP_TAC NS_P55L51_LIN_IM THEN MAP_EVERY EXISTS_TAC [`B:real`; `O:complex->bool`] THEN ASM_REWRITE_TAC[] THEN
     (CONJ_TAC THENL
       [REWRITE_TAC[GSYM(CONJUNCT1 p51_fC)] THEN NS_P55L51_FC_TAC2 THEN
        ASM_REWRITE_TAC[p51_fC]; ALL_TAC]) THEN
     (CONJ_TAC THENL
       [REWRITE_TAC[GSYM(CONJUNCT1 p51_fC)] THEN NS_P55L51_FC_TAC2 THEN
        ASM_REWRITE_TAC[p51_fC]; ALL_TAC]) THEN
     REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_CASES_TAC `i = 3` THENL
   [ASM_REWRITE_TAC[ARITH] THEN MATCH_MP_TAC NS_P55L51_LIN_XM THEN MAP_EVERY EXISTS_TAC [`B:real`; `O:complex->bool`] THEN ASM_REWRITE_TAC[] THEN
     (CONJ_TAC THENL
       [REWRITE_TAC[GSYM(CONJUNCT1 p51_fC)] THEN NS_P55L51_FC_TAC2 THEN
        ASM_REWRITE_TAC[p51_fC]; ALL_TAC]) THEN
     (CONJ_TAC THENL
       [REWRITE_TAC[GSYM(CONJUNCT1 p51_fC)] THEN NS_P55L51_FC_TAC2 THEN
        ASM_REWRITE_TAC[p51_fC]; ALL_TAC]) THEN
     REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[p51_famI] THEN MATCH_MP_TAC NS_P55L51_LIN_XM THEN MAP_EVERY EXISTS_TAC [`B:real`; `O:complex->bool`] THEN ASM_REWRITE_TAC[] THEN
     (CONJ_TAC THENL
       [REWRITE_TAC[GSYM(CONJUNCT1 p51_fC)] THEN NS_P55L51_FC_TAC2 THEN
        ASM_REWRITE_TAC[p51_fC]; ALL_TAC]) THEN
     (CONJ_TAC THENL
       [REWRITE_TAC[GSYM(CONJUNCT1 p51_fC)] THEN NS_P55L51_FC_TAC2 THEN
        ASM_REWRITE_TAC[p51_fC]; ALL_TAC]) THEN
     REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN CONV_TAC COMPLEX_RING);;

(* ========================================================================= *)
(* Fragment f4: the Picard series: crude operator bound, iterate bounds,     *)
(* uniform summation, the limit and the fixed point (NS_P55L51_PICARD).     *)
(* ========================================================================= *)

let NS_P55L51_AR_K0 = prove
 (`!a x B d. &0 <= a /\ &0 <= x /\ x <= B /\ &1 <= d ==> a * x / d <= a * (B + &1)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `a * x` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < d` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]);;
let NS_P55L51_K0_BOUND = prove
 (`!B O s s' abar delta (cf:num->real^1->complex->complex) (D:num->real^1->complex->complex).
     &0 < B /\ open O /\ &0 <= s /\ s < s' /\ p51_cdom s' SUBSET O /\
     &0 <= abar /\ &0 <= delta /\
     (!i. p51_fcont B O (D i)) /\ (!i. p51_fcont B O (cf i)) /\
     (!i x w. x IN interval[vec 0,lift B] /\ w IN O ==> norm(cf i x w) <= abar) /\
     (!i x w. i <= 4 /\ x IN interval[vec 0,lift B] /\ w IN p51_cdom s'
              ==> norm(D i x w) <= delta)
     ==> !i X z. X IN interval[vec 0,lift B] /\ z IN p51_cdom s
                 ==> norm(p51_K cf (\i X z. Cx(&0)) D i X z) <=
                     &8 * (abar * (&1 + inv(s' - s)) * delta) * (B + &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `X:real^1`; `z:complex`] THEN STRIP_TAC THEN
  ABBREV_TAC `kap = abar * (&1 + inv(s' - s)) * delta` THEN
  SUBGOAL_THEN `&0 < s' - s /\ &0 <= inv(s' - s)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= kap /\ abar * delta <= kap /\ abar * (inv(s' - s) * delta) <= kap`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "kap" THEN
    SUBGOAL_THEN `&0 <= abar * delta /\ &0 <= abar * inv(s' - s) * delta` MP_TAC THENL
     [CONJ_TAC THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `cball(z:complex,s' - s) SUBSET p51_cdom s'` ASSUME_TAC THENL
   [MP_TAC(SPECL [`s:real`; `s' - s`; `z:complex`] NS_P55L51_CBALL_CDOM) THEN
    ASM_REWRITE_TAC[REAL_ARITH `s + (s' - s) = s'`]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:complex) IN p51_cdom s'` ASSUME_TAC THENL
   [MP_TAC(SPECL [`s:real`; `s':real`] NS_P55L51_CDOM_MONO) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM SET_TAC[]]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN interval[vec 0,lift B]
        ==> norm(p51_Gphi cf D x z) <= &6 * kap /\ norm(p51_Gu cf D x z) <= &8 * kap /\
            norm(p51_Gp cf D x z) <= kap`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!j. j <= 4 ==> norm(p51_fZ ((D:num->real^1->complex->complex) j) x z) <= inv(s' - s) * delta`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[p51_fZ] THEN
      MP_TAC(ISPECL [`(D:num->real^1->complex->complex) j x`; `O:complex->bool`; `z:complex`;
                     `s' - s`; `delta:real`] NS_P55L51_CAUCHY_D1) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [RULE_ASSUM_TAC(REWRITE_RULE[p51_fcont]) THEN ASM_SIMP_TAC[];
          CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
          REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[]];
        REWRITE_TAC[real_div; REAL_MUL_AC]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!w. w IN p51_cdom s' ==> norm(p51_fM 0 ((D:num->real^1->complex->complex) 2) x w) <= delta`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `0`; `(D:num->real^1->complex->complex) 2`;
                     `x:real^1`; `w:complex`; `delta:real`; `0`] NS_P55L51_FM_BOUND) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[real_pow; REAL_MUL_RID] THEN CONJ_TAC THENL
         [ASM SET_TAC[]; REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
          ASM_REWRITE_TAC[] THEN ARITH_TAC];
        REWRITE_TAC[real_pow; ARITH; REAL_DIV_1; REAL_MUL_RID]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `norm(p51_fZ (p51_fM 0 ((D:num->real^1->complex->complex) 2)) x z) <= inv(s' - s) * delta`
    ASSUME_TAC THENL
     [REWRITE_TAC[p51_fZ] THEN
      MP_TAC(ISPECL [`p51_fM 0 ((D:num->real^1->complex->complex) 2) x`; `O:complex->bool`;
                     `z:complex`; `s' - s`; `delta:real`] NS_P55L51_CAUCHY_D1) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `0`; `(D:num->real^1->complex->complex) 2`]
            NS_P55L51_FCONT_M) THEN ASM_REWRITE_TAC[p51_fcont] THEN ASM_SIMP_TAC[];
          CONJ_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
          REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[]];
        REWRITE_TAC[real_div; REAL_MUL_AC]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!j. j <= 4 ==> norm((D:num->real^1->complex->complex) j x z) <= delta`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!j (v:complex). norm v <= delta \/ norm v <= inv(s' - s) * delta
                  ==> norm((cf:num->real^1->complex->complex) j x z * v) <= kap`
    ASSUME_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL] THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abar * delta`;
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abar * (inv(s' - s) * delta)`] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[NORM_POS_LE] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[p51_Gphi; p51_Gu; p51_Gp] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_ARITH `&6 * x = x + x + x + x + x + x`];
      REWRITE_TAC[REAL_ARITH `&8 * x = x + x + x + x + x + x + x + x`];
      ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC NS_P55L51_NORM_ADD_LE THEN CONJ_TAC) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[ARITH; CONJUNCT1 LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= drop(X:real^1) /\ drop X <= B` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(X:real^1) IN interval[vec 0,lift B]` THEN
    REWRITE_TAC[IN_INTERVAL_1; DROP_VEC; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN `(z:complex) IN O` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= kap * B` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`0`; `B:real`; `O:complex->bool`; `cf:num->real^1->complex->complex`;
                `D:num->real^1->complex->complex`] NS_P55L51_FC_G) THEN
  ASM_REWRITE_TAC[p51_fC] THEN STRIP_TAC THEN
  SUBGOAL_THEN `p51_fcont B O
                  (\X z. Cx(inv(&2)) * (p51_Gphi cf (D:num->real^1->complex->complex) X z + Cx(&0))) /\
                p51_fcont B O (\X z. Cx(inv(&2)) * (p51_Gu cf D X z + Cx(&0))) /\
                p51_fcont B O (\X z. p51_Gp cf D X z + Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REWRITE_TAC[GSYM(CONJUNCT1 p51_fC)] THEN NS_P55L51_FC_TAC2 THEN
    ASM_REWRITE_TAC[p51_fC]; ALL_TAC] THEN
  ASM_CASES_TAC `i = 0` THENL
   [ASM_REWRITE_TAC[p51_K] THEN
    MP_TAC(SPECL [`B:real`; `O:complex->bool`; `1`; `\X z. Cx(inv(&2)) * (p51_Gphi cf (D:num->real^1->complex->complex) X z + Cx(&0))`;
                  `X:real^1`; `z:complex`; `&3 * kap`; `0`] NS_P55L51_XM_BOUND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[real_pow; REAL_MUL_RID] THEN X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN
        REWRITE_TAC[COMPLEX_ADD_RID; COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_INV; REAL_ABS_NUM] THEN
        MATCH_MP_TAC(REAL_ARITH `x <= &6 * k ==> inv(&2) * x <= &3 * k`) THEN ASM_SIMP_TAC[];
      DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
    REWRITE_TAC[ARITH; REAL_POW_1] THEN
    MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&3 * kap) * (B + &1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L51_AR_K0 THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `i = 1` THENL
   [ASM_REWRITE_TAC[p51_K; ARITH] THEN
    MP_TAC(SPECL [`B:real`; `O:complex->bool`; `1`; `\X z. Cx(inv(&2)) * (p51_Gphi cf (D:num->real^1->complex->complex) X z + Cx(&0))`;
                  `X:real^1`; `z:complex`; `&3 * kap`; `0`] NS_P55L51_XM_BOUND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[real_pow; REAL_MUL_RID] THEN X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN
        REWRITE_TAC[COMPLEX_ADD_RID; COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_INV; REAL_ABS_NUM] THEN
        MATCH_MP_TAC(REAL_ARITH `x <= &6 * k ==> inv(&2) * x <= &3 * k`) THEN ASM_SIMP_TAC[];
      DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
    REWRITE_TAC[ARITH; REAL_POW_1] THEN
    MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&3 * kap) * (B + &1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L51_AR_K0 THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `i = 2` THENL
   [ASM_REWRITE_TAC[p51_K; ARITH] THEN
    MP_TAC(SPECL [`B:real`; `O:complex->bool`; `0`; `\X z. Cx(inv(&2)) * (p51_Gu cf (D:num->real^1->complex->complex) X z + Cx(&0))`;
                  `X:real^1`; `z:complex`; `&4 * kap`; `0`] NS_P55L51_XM_BOUND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[real_pow; REAL_MUL_RID] THEN X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN
        REWRITE_TAC[COMPLEX_ADD_RID; COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_INV; REAL_ABS_NUM] THEN
        MATCH_MP_TAC(REAL_ARITH `x <= &8 * k ==> inv(&2) * x <= &4 * k`) THEN ASM_SIMP_TAC[];
      DISCH_THEN(MP_TAC o CONJUNCT2)] THEN
    REWRITE_TAC[ARITH; REAL_POW_1] THEN
    MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&4 * kap) * (B + &1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L51_AR_K0 THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_CASES_TAC `i = 3` THENL
   [ASM_REWRITE_TAC[p51_K; ARITH] THEN
    MP_TAC(SPECL [`B:real`; `O:complex->bool`; `0`; `\X z. Cx(inv(&2)) * (p51_Gu cf (D:num->real^1->complex->complex) X z + Cx(&0))`;
                  `X:real^1`; `z:complex`; `&4 * kap`; `0`] NS_P55L51_XM_BOUND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[real_pow; REAL_MUL_RID] THEN X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN
        REWRITE_TAC[COMPLEX_ADD_RID; COMPLEX_NORM_MUL; COMPLEX_NORM_CX; REAL_ABS_INV; REAL_ABS_NUM] THEN
        MATCH_MP_TAC(REAL_ARITH `x <= &8 * k ==> inv(&2) * x <= &4 * k`) THEN ASM_SIMP_TAC[];
      DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
    REWRITE_TAC[ARITH; REAL_POW_1] THEN
    MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&4 * kap) * (B + &1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L51_AR_K0 THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[p51_K; p51_famI] THEN
    MP_TAC(SPECL [`B:real`; `O:complex->bool`; `0`; `\X z. p51_Gp cf (D:num->real^1->complex->complex) X z + Cx(&0)`;
                  `X:real^1`; `z:complex`; `&1 * kap`; `0`] NS_P55L51_XM_BOUND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[real_pow; REAL_MUL_RID] THEN X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN
        REWRITE_TAC[COMPLEX_ADD_RID; REAL_MUL_LID] THEN ASM_SIMP_TAC[];
      DISCH_THEN(MP_TAC o CONJUNCT1)] THEN
    REWRITE_TAC[ARITH; REAL_POW_1] THEN
    MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&1 * kap) * (B + &1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L51_AR_K0 THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC]);;
let NS_P55L51_FCONT_BOUNDED = prove
 (`!B O (Fm:real^1->complex->complex) k.
     p51_fcont B O Fm /\ compact k /\ k SUBSET O
     ==> ?M. &0 <= M /\
             !x w. x IN interval[vec 0,lift B] /\ w IN k ==> norm(Fm x w) <= M`,
  REWRITE_TAC[p51_fcont] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `IMAGE (\p:real^(1,2)finite_sum. (Fm:real^1->complex->complex) (fstcart p) (sndcart p))
                      (interval[vec 0,lift B] PCROSS k)` COMPACT_IMP_BOUNDED) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
    ASM_SIMP_TAC[COMPACT_PCROSS; COMPACT_INTERVAL] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `interval[vec 0,lift B] PCROSS (O:complex->bool)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC PCROSS_MONO THEN ASM_REWRITE_TAC[SUBSET_REFL];
    ALL_TAC] THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; FORALL_IN_PCROSS] THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
  MESON_TAC[REAL_LT_IMP_LE]);;

let NS_P55L51_FCONT_MONO = prove
 (`!B O O' (Fm:real^1->complex->complex).
     p51_fcont B O Fm /\ O' SUBSET O ==> p51_fcont B O' Fm`,
  REWRITE_TAC[p51_fcont] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `interval[vec 0,lift B] PCROSS (O:complex->bool)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC PCROSS_MONO THEN ASM_REWRITE_TAC[SUBSET_REFL];
    MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `O:complex->bool` THEN
    ASM_SIMP_TAC[]]);;

let NS_P55L51_ITER_BOUND = prove
 (`!B r0 abar Q (cf:num->real^1->complex->complex) sr.
     &0 < B /\ &0 < r0 /\ &0 <= abar /\ &0 <= Q /\
     (!i. p51_fcont B (p51_odom r0) (cf i)) /\ (!i. p51_fcont B (p51_odom r0) (sr i)) /\
     (!i x w. x IN interval[vec 0,lift B] /\ w IN p51_odom r0 ==> norm(cf i x w) <= abar) /\
     p51_bnd B r0 0 Q (p51_iter cf sr 0)
     ==> !m. p51_bnd B r0 m (Q * (&5 * (abar + &1) * (r0 + &3)) pow m / &(FACT m))
                     (p51_iter cf sr m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [ASM_REWRITE_TAC[real_pow; FACT; REAL_DIV_1; REAL_MUL_RID]; ALL_TAC] THEN
  REWRITE_TAC[p51_iter; ADD1] THEN
  MP_TAC(SPECL [`B:real`; `r0:real`; `m:num`;
                `Q * (&5 * (abar + &1) * (r0 + &3)) pow m / &(FACT m)`; `abar:real`;
                `cf:num->real^1->complex->complex`;
                `p51_iter (cf:num->real^1->complex->complex) sr m`] NS_P55L51_KSTEP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_DIV THEN
      REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC REAL_POW_LE THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
      GEN_TAC THEN REWRITE_TAC[GSYM(CONJUNCT1 p51_fC)] THEN
      SPEC_TAC(`i:num`,`i:num`) THEN SPEC_TAC(`m:num`,`m:num`) THEN
      MATCH_MP_TAC NS_P55L51_FC_ITER THEN ASM_REWRITE_TAC[p51_fC; NS_P55L51_ODOM_OPEN]];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[GSYM ADD1; FACT; GSYM REAL_OF_NUM_MUL; real_pow] THEN
  SUBGOAL_THEN `~(&(FACT m) = &0)` MP_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_EQ; FACT_NZ]; ALL_TAC] THEN
  REWRITE_TAC[ADD1; GSYM REAL_OF_NUM_ADD] THEN CONV_TAC REAL_FIELD);;
let NS_P55L51_EXP_SUMMABLE = prove
 (`!Q b. &0 <= Q /\ &0 <= b
         ==> ?l. ((lift o (\m. Q * b pow m / &(FACT m))) sums l) (from 0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SERIES_RATIO THEN
  EXISTS_TAC `inv(&2)` THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  MP_TAC(SPEC `&2 * b` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
  X_GEN_TAC `n:num` THEN REWRITE_TAC[GE] THEN DISCH_TAC THEN
  REWRITE_TAC[o_THM; NORM_LIFT] THEN
  SUBGOAL_THEN `&0 <= Q * b pow n / &(FACT n) /\ &0 <= Q * b pow (SUC n) / &(FACT(SUC n))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_POS]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
  SUBGOAL_THEN `Q * b pow (SUC n) / &(FACT(SUC n)) =
                (Q * b pow n / &(FACT n)) * (b / &(n + 1))` SUBST1_TAC THENL
   [REWRITE_TAC[FACT; real_pow; GSYM REAL_OF_NUM_MUL; ADD1] THEN
    SUBGOAL_THEN `~(&(FACT n) = &0) /\ ~(&(n + 1) = &0)` MP_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_EQ; FACT_NZ] THEN ARITH_TAC; CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 / &2 * Q * b pow n / &(FACT n) = (Q * b pow n / &(FACT n)) * inv(&2)`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < &(n + 1)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  SUBGOAL_THEN `&N <= &n` MP_TAC THENL [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN ASM_REAL_ARITH_TAC);;
let NS_P55L51_ODOM_LOCAL = prove
 (`!r0 z0. z0 IN p51_odom r0
           ==> ?s d. &0 < s /\ s < r0 /\ &0 < d /\
                     cball(z0,d) SUBSET p51_cdom s /\ cball(z0,d) SUBSET p51_odom r0`,
  REWRITE_TAC[p51_odom; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `(norm(z0 - Cx t) + r0) / &2` THEN
  EXISTS_TAC `(r0 - norm(z0 - Cx t)) / &2` THEN
  SUBGOAL_THEN `&0 <= norm(z0 - Cx t)` ASSUME_TAC THENL [REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
    REWRITE_TAC[SUBSET; IN_CBALL; p51_cdom; IN_ELIM_THM] THEN X_GEN_TAC `w:complex` THEN
    DISCH_TAC THEN EXISTS_TAC `t:real` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `dist(z0:complex,w) <= (r0 - norm(z0 - Cx t)) / &2` THEN
    REWRITE_TAC[dist] THEN CONV_TAC NORM_ARITH;
    REWRITE_TAC[SUBSET; IN_CBALL; IN_ELIM_THM] THEN X_GEN_TAC `w:complex` THEN
    DISCH_TAC THEN EXISTS_TAC `t:real` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `dist(z0:complex,w) <= (r0 - norm(z0 - Cx t)) / &2` THEN
    UNDISCH_TAC `norm(z0 - Cx t) < r0` THEN
    REWRITE_TAC[dist] THEN CONV_TAC NORM_ARITH]);;

let NS_P55L51_ITER_GE4 = prove
 (`!(cf:num->real^1->complex->complex) sr m i. 4 <= i ==> p51_iter cf sr m i = p51_iter cf sr m 4`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(i = 0) /\ ~(i = 1) /\ ~(i = 2) /\ ~(i = 3)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  DISJ_CASES_TAC(SPEC `m:num` num_CASES) THENL
   [ASM_REWRITE_TAC[p51_iter; p51_K; ARITH]; ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `n:num` SUBST1_TAC) THEN
  ASM_REWRITE_TAC[p51_iter; p51_K; ARITH]);;
let NS_P55L51_ITER_MAJ = prove
 (`!B r0 C Q (W:num->num->real^1->complex->complex).
     &0 < B /\ &0 <= C /\ &0 <= Q /\
     (!m. p51_bnd B r0 m (Q * C pow m / &(FACT m)) (W m))
     ==> !m i s x w. i <= 4 /\ &0 < s /\ s < r0 /\ x IN interval[vec 0,lift B] /\
                     w IN p51_cdom s
                     ==> norm(W m i x w) <= Q * (&2 * C * B / (r0 - s)) pow m / &(FACT m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`] ) THEN REWRITE_TAC[p51_bnd] THEN
  DISCH_THEN(MP_TAC o SPECL [`i:num`; `s:real`; `x:real^1`; `w:complex`]) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> n <= a ==> n <= b`) THEN
  SUBGOAL_THEN `&0 <= drop(x:real^1) /\ drop x <= B` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(x:real^1) IN interval[vec 0,lift B]` THEN
    REWRITE_TAC[IN_INTERVAL_1; DROP_VEC; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN `(if i = 1 \/ i = 3 then &(m + 1) else &1) <= &2 pow m` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&(m + 1)` THEN CONJ_TAC THENL
     [COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL; REAL_OF_NUM_LE] THEN ARITH_TAC;
      REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE] THEN
      MP_TAC(SPEC `m:num` LT_POW2_REFL) THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `drop(x:real^1) pow m <= B pow m` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (r0 - s) pow m /\ &0 < &(FACT m)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
                    REWRITE_TAC[REAL_OF_NUM_LT; FACT_LT]]; ALL_TAC] THEN
  MATCH_MP_TAC NS_P55L51_REAL_LE_FACTOR THEN
  MAP_EVERY EXISTS_TAC
   [`(if i = 1 \/ i = 3 then &(m + 1) else &1) * drop(x:real^1) pow m`;
    `&2 pow m * B pow m`; `Q * C pow m / (&(FACT m) * (r0 - s) pow m)`] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`&0 < (r0 - s) pow m`; `&0 < &(FACT m)`] THEN
    CONV_TAC REAL_FIELD;
    REWRITE_TAC[REAL_POW_DIV; REAL_POW_MUL] THEN
    MAP_EVERY UNDISCH_TAC [`&0 < (r0 - s) pow m`; `&0 < &(FACT m)`] THEN
    CONV_TAC REAL_FIELD;
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_POW_LE] THEN
    COND_CASES_TAC THEN REWRITE_TAC[REAL_POS];
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_DIV THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_LE_MUL; REAL_LT_IMP_LE]]);;
let NS_P55L51_SUM_UNIFORM = prove
 (`!(W:num->real^1->complex->complex) B S Q b.
     &0 <= Q /\ &0 <= b /\
     (!m x w. x IN interval[vec 0,lift B] /\ w IN S ==> norm(W m x w) <= Q * b pow m / &(FACT m))
     ==> (!x w. x IN interval[vec 0,lift B] /\ w IN S
                ==> ((\m. W m x w) sums (infsum (from 0) (\m. W m x w))) (from 0)) /\
         (!e. &0 < e
              ==> ?N. !n x w. N <= n /\ x IN interval[vec 0,lift B] /\ w IN S
                              ==> norm(vsum(0..n) (\m. W m x w) -
                                       infsum (from 0) (\m. W m x w)) < e)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\(p:real^1#complex) m. (W:num->real^1->complex->complex) m (FST p) (SND p)`;
                 `\m. Q * b pow m / &(FACT m)`;
                 `\p:real^1#complex. FST p IN interval[vec 0,lift B] /\ SND p IN S`;
                 `from 0`] SERIES_COMPARISON_UNIFORM) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC NS_P55L51_EXP_SUMMABLE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    EXISTS_TAC `0` THEN REWRITE_TAC[FORALL_PAIR_THM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `l:real^1#complex->complex`
    (ASSUME_TAC o REWRITE_RULE[FROM_0; INTER_UNIV; FORALL_PAIR_THM])) THEN
  SUBGOAL_THEN
   `!x w. x IN interval[vec 0,lift B] /\ w IN S
          ==> ((\m. (W:num->real^1->complex->complex) m x w) sums l(x,w)) (from 0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[sums; FROM_0; INTER_UNIV; LIM_SEQUENTIALLY] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N:num` THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x w. x IN interval[vec 0,lift B] /\ w IN S
          ==> infsum (from 0) (\m. (W:num->real^1->complex->complex) m x w) = l(x,w)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC INFSUM_UNIQUE THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `x:real^1`; `w:complex`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `x:real^1`; `w:complex`]) THEN
  ASM_REWRITE_TAC[dist]);;
let NS_P55L51_LIMIT_FCONT = prove
 (`!(W:num->real^1->complex->complex) B r0 Q C.
     &0 < B /\ &0 < r0 /\ &0 <= Q /\ &0 <= C /\
     (!m. p51_fcont B (p51_odom r0) (W m)) /\
     (!m s x w. &0 < s /\ s < r0 /\ x IN interval[vec 0,lift B] /\ w IN p51_cdom s
                ==> norm(W m x w) <= Q * (&2 * C * B / (r0 - s)) pow m / &(FACT m))
     ==> p51_fcont B (p51_odom r0) (\X z. infsum (from 0) (\m. W m X z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!s. &0 < s /\ s < r0
        ==> !e. &0 < e
                ==> ?N. !n x w. N <= n /\ x IN interval[vec 0,lift B] /\ w IN p51_cdom s
                                ==> norm(vsum(0..n) (\m. (W:num->real^1->complex->complex) m x w) -
                                         infsum (from 0) (\m. W m x w)) < e`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`W:num->real^1->complex->complex`; `B:real`; `p51_cdom s`; `Q:real`;
                   `&2 * C * B / (r0 - s)`] NS_P55L51_SUM_UNIFORM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN TRY ASM_REAL_ARITH_TAC THEN
        MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. p51_fcont B (p51_odom r0)
          (\X z. vsum(0..n) (\m. (W:num->real^1->complex->complex) m X z))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM(CONJUNCT1 p51_fC)] THEN
    MATCH_MP_TAC NS_P55L51_FC_VSUM THEN ASM_REWRITE_TAC[FINITE_NUMSEG; p51_fC];
    ALL_TAC] THEN
  REWRITE_TAC[p51_fcont] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L51_CONT_ON_LOCAL THEN REWRITE_TAC[FORALL_IN_PCROSS] THEN
    MAP_EVERY X_GEN_TAC [`X0:real^1`; `z0:complex`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`r0:real`; `z0:complex`] NS_P55L51_ODOM_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `s:real` (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `d:real` THEN EXISTS_TAC `interval[vec 0,lift B] PCROSS cball(z0:complex,d)` THEN
    ASM_REWRITE_TAC[PASTECART_IN_PCROSS; CENTRE_IN_CBALL] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_INTER; FORALL_PASTECART; PASTECART_IN_PCROSS; IN_BALL] THEN
      MAP_EVERY X_GEN_TAC [`X:real^1`; `z:complex`] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[IN_CBALL] THEN
      MP_TAC(ISPECL [`pastecart (X0:real^1) (z0:complex)`;
                     `pastecart (X:real^1) (z:complex)`] DIST_SNDCART) THEN
      REWRITE_TAC[SNDCART_PASTECART] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC(ISPEC `sequentially` CONTINUOUS_UNIFORM_LIMIT) THEN
    EXISTS_TAC `\n (p:real^(1,2)finite_sum).
                  vsum(0..n) (\m. (W:num->real^1->complex->complex) m (fstcart p) (sndcart p))` THEN
    REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
     [MATCH_MP_TAC ALWAYS_EVENTUALLY THEN X_GEN_TAC `n:num` THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `interval[vec 0,lift B] PCROSS p51_odom r0` THEN CONJ_TAC THENL
       [FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN SIMP_TAC[p51_fcont];
        MATCH_MP_TAC PCROSS_MONO THEN ASM_REWRITE_TAC[SUBSET_REFL]];
      ALL_TAC] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
    EXISTS_TAC `N:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REWRITE_TAC[FORALL_IN_PCROSS; FSTCART_PASTECART; SNDCART_PASTECART] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `X:real^1` THEN DISCH_TAC THEN
  MATCH_MP_TAC HOLOMORPHIC_UNIFORM_SEQUENCE THEN
  EXISTS_TAC `\n z. vsum(0..n) (\m. (W:num->real^1->complex->complex) m X z)` THEN
  REWRITE_TAC[NS_P55L51_ODOM_OPEN] THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
    REWRITE_TAC[p51_fcont] THEN DISCH_THEN(MP_TAC o SPEC `X:real^1` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  X_GEN_TAC `z0:complex` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`r0:real`; `z0:complex`] NS_P55L51_ODOM_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:real` (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
  EXISTS_TAC `N:num` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  X_GEN_TAC `y:complex` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM SET_TAC[]);;
let NS_P55L51_K_CONG1 = prove
 (`!B O (cf:num->real^1->complex->complex) sr (V:num->real^1->complex->complex) V' i X z.
     open O /\
     (!i X z. X IN interval[vec 0,lift B] /\ z IN O ==> V i X z = V' i X z) /\
     X IN interval[vec 0,lift B] /\ z IN O
     ==> p51_K cf sr V i X z = p51_K cf sr V' i X z`,
  MESON_TAC[NS_P55L51_K_CONG]);;

let NS_P55L51_PSUM_REC = prove
 (`!B O (cf:num->real^1->complex->complex) sr.
     &0 < B /\ open O /\ (!i. p51_fcont B O (cf i)) /\ (!i. p51_fcont B O (sr i))
     ==> !N i X z. X IN interval[vec 0,lift B] /\ z IN O
                   ==> p51_K cf sr (\j X z. vsum(0..N) (\m. p51_iter cf sr m j X z)) i X z =
                       vsum(0..SUC N) (\m. p51_iter cf sr m i X z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!m i. p51_fcont B O (p51_iter (cf:num->real^1->complex->complex) sr m i)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[GSYM(CONJUNCT1 p51_fC)] THEN
    SPEC_TAC(`i:num`,`i:num`) THEN SPEC_TAC(`m:num`,`m:num`) THEN
    MATCH_MP_TAC NS_P55L51_FC_ITER THEN ASM_REWRITE_TAC[p51_fC]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!N i. p51_fcont B O (\X z. vsum(0..N) (\m. p51_iter (cf:num->real^1->complex->complex) sr m i X z))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[GSYM(CONJUNCT1 p51_fC)] THEN
    MATCH_MP_TAC NS_P55L51_FC_VSUM THEN ASM_REWRITE_TAC[FINITE_NUMSEG; p51_fC; ETA_AX];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH; LE_0] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `p51_K cf sr (\j X z. (\i X z. Cx(&0)) j X z +
                  p51_iter (cf:num->real^1->complex->complex) sr 0 j X z) i X z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L51_K_CONG1 THEN MAP_EVERY EXISTS_TAC [`B:real`; `O:complex->bool`] THEN
      ASM_REWRITE_TAC[COMPLEX_ADD_LID];
      ALL_TAC] THEN
    MP_TAC(SPECL [`B:real`; `O:complex->bool`; `cf:num->real^1->complex->complex`;
                  `sr:num->real^1->complex->complex`; `\i:num X:real^1 z:complex. Cx(&0)`;
                  `p51_iter (cf:num->real^1->complex->complex) sr 0`] NS_P55L51_K_ADD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM(CONJUNCT1 p51_fC)] THEN
      ASM_SIMP_TAC[NS_P55L51_FC_ZERO];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`i:num`; `X:real^1`; `z:complex`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[num_CONV `1`; p51_iter];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `p51_K cf sr (\j X z. vsum(0..N) (\m. p51_iter cf sr m j X z) +
                p51_iter (cf:num->real^1->complex->complex) sr (SUC N) j X z) i X z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L51_K_CONG1 THEN MAP_EVERY EXISTS_TAC [`B:real`; `O:complex->bool`] THEN
    ASM_REWRITE_TAC[VSUM_CLAUSES_NUMSEG; LE_0];
    ALL_TAC] THEN
  MP_TAC(SPECL [`B:real`; `O:complex->bool`; `cf:num->real^1->complex->complex`;
                `sr:num->real^1->complex->complex`;
                `\j X z. vsum(0..N) (\m. p51_iter (cf:num->real^1->complex->complex) sr m j X z)`;
                `p51_iter (cf:num->real^1->complex->complex) sr (SUC N)`] NS_P55L51_K_ADD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`i:num`; `X:real^1`; `z:complex`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `X:real^1`; `z:complex`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  GEN_REWRITE_TAC (RAND_CONV) [VSUM_CLAUSES_NUMSEG] THEN
  REWRITE_TAC[LE_0; p51_iter]);;
let NS_P55L51_ITER0_BOUND = prove
 (`!B r0 O0 (cf:num->real^1->complex->complex) sr.
     &0 < B /\ &0 < r0 /\ open O0 /\ p51_cdom r0 SUBSET O0 /\
     (!i. p51_fcont B O0 (cf i)) /\ (!i. p51_fcont B O0 (sr i))
     ==> ?Q. &0 <= Q /\ p51_bnd B r0 0 Q (p51_iter cf sr 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. ?M. &0 <= M /\ !x w. x IN interval[vec 0,lift B] /\ w IN p51_cdom r0
                          ==> norm(p51_iter (cf:num->real^1->complex->complex) sr 0 i x w) <= M`
  MP_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_P55L51_FCONT_BOUNDED THEN EXISTS_TAC `O0:complex->bool` THEN
    ASM_SIMP_TAC[NS_P55L51_CDOM_COMPACT; REAL_LT_IMP_LE; ETA_AX] THEN
    REWRITE_TAC[GSYM(CONJUNCT1 p51_fC)] THEN
    MP_TAC(SPECL [`0`; `B:real`; `O0:complex->bool`; `cf:num->real^1->complex->complex`;
                  `sr:num->real^1->complex->complex`] NS_P55L51_FC_ITER) THEN
    ASM_REWRITE_TAC[p51_fC] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `M:num->real`) THEN
  EXISTS_TAC `sum(0..4) (M:num->real)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[p51_bnd; real_pow; REAL_DIV_1; REAL_MUL_RID] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `s:real`; `x:real^1`; `w:complex`] THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `sum(0..4) (M:num->real)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(M:num->real) i` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPECL [`s:real`; `r0:real`] NS_P55L51_CDOM_MONO) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM SET_TAC[]];
      MP_TAC(ISPECL [`{i:num}`; `0..4`; `M:num->real`] SUM_SUBSET_SIMPLE) THEN
      ANTS_TAC THENL
       [REWRITE_TAC[FINITE_NUMSEG; SUBSET; IN_SING; IN_NUMSEG; IN_DIFF] THEN
        ASM_MESON_TAC[LE_0];
        REWRITE_TAC[SUM_SING]]];
    COND_CASES_TAC THEN REWRITE_TAC[REAL_MUL_LID; REAL_LE_REFL] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN
    CONJ_TAC THENL [ARITH_TAC; MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN ASM_MESON_TAC[]]]);;
let NS_P55L51_FIXPT_EPS = prove
 (`!B r0 abar (cf:num->real^1->complex->complex) sr (W:num->real^1->complex->complex)
    i X z s s' kap.
     &0 < B /\ &0 < r0 /\ &0 <= abar /\
     (!i. p51_fcont B (p51_odom r0) (cf i)) /\ (!i. p51_fcont B (p51_odom r0) (sr i)) /\
     (!i x w. x IN interval[vec 0,lift B] /\ w IN p51_odom r0 ==> norm(cf i x w) <= abar) /\
     (!i. p51_fcont B (p51_odom r0) (W i)) /\
     (!i s e. &0 < s /\ s < r0 /\ &0 < e
              ==> ?N. !n x w. N <= n /\ x IN interval[vec 0,lift B] /\ w IN p51_cdom s
                              ==> norm(vsum(0..n) (\m. p51_iter cf sr m i x w) - W i x w) < e) /\
     X IN interval[vec 0,lift B] /\ open(p51_odom r0) /\
     &0 < s /\ z IN p51_cdom s /\ s < s' /\ s' < r0 /\ &0 < s' /\
     p51_cdom s' SUBSET p51_odom r0 /\ z IN p51_odom r0 /\
     &8 * abar * (&1 + inv(s' - s)) * (B + &1) = kap /\ &0 <= kap /\
     (!N j. p51_fcont B (p51_odom r0)
              (\X z. vsum(0..N) (\m. p51_iter cf sr m j X z)))
     ==> !e. &0 < e ==> norm(W i X z - p51_K cf sr W i X z) < e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ABBREV_TAC `del = e / (&2 * (kap + &1))` THEN
  SUBGOAL_THEN `&0 < del /\ kap * del < e / &2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "del" THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `kap * e / (&2 * (kap + &1)) = (e / &2) * (kap / (kap + &1))`
    SUBST1_TAC THENL [UNDISCH_TAC `&0 <= kap` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LT_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_ARITH `&0 <= k ==> &0 < k + &1`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ?N. !n x w. N <= n /\ x IN interval[vec 0,lift B] /\ w IN p51_cdom s'
                    ==> norm(vsum(0..n) (\m. p51_iter (cf:num->real^1->complex->complex) sr m j x w) -
                             (W:num->real^1->complex->complex) j x w) < del`
  MP_TAC THENL [GEN_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `NN:num->num`) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`i:num`; `s:real`; `e / &2`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `N1:num`) THEN
  SUBGOAL_THEN
   `(!j. j <= 4 ==> (NN:num->num) j <= N1 + NN 0 + NN 1 + NN 2 + NN 3 + NN 4) /\
    N1 <= SUC(N1 + NN 0 + NN 1 + NN 2 + NN 3 + NN 4)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ALL_TAC; ARITH_TAC] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `j = 0 \/ j = 1 \/ j = 2 \/ j = 3 \/ j = 4` MP_TAC THENL
     [ASM_ARITH_TAC; STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `n = N1 + (NN:num->num) 0 + NN 1 + NN 2 + NN 3 + NN 4` THEN
  ABBREV_TAC `D = \j X z. (W:num->real^1->complex->complex) j X z -
                          vsum(0..n) (\m. p51_iter (cf:num->real^1->complex->complex) sr m j X z)` THEN
  SUBGOAL_THEN `!j. p51_fcont B (p51_odom r0) ((D:num->real^1->complex->complex) j)`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "D" THEN REWRITE_TAC[GSYM(CONJUNCT1 p51_fC)] THEN
    MATCH_MP_TAC NS_P55L51_FC_SUB THEN ASM_REWRITE_TAC[p51_fC; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j x w. j <= 4 /\ x IN interval[vec 0,lift B] /\ w IN p51_cdom s'
            ==> norm((D:num->real^1->complex->complex) j x w) <= del`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "D" THEN REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[NORM_SUB] THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (is_forall o concl) o
      check (fun th -> can (find_term ((=) `del:real`)) (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`B:real`; `p51_odom r0`; `s:real`; `s':real`; `abar:real`; `del:real`;
                `cf:num->real^1->complex->complex`; `D:num->real^1->complex->complex`]
    NS_P55L51_K0_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    DISCH_THEN(MP_TAC o SPECL [`i:num`; `X:real^1`; `z:complex`])] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `p51_K cf sr (W:num->real^1->complex->complex) i X z =
    vsum(0..SUC n) (\m. p51_iter cf sr m i X z) + p51_K cf (\i X z. Cx(&0)) D i X z`
  SUBST1_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `p51_K cf sr (\j X z. vsum(0..n) (\m. p51_iter (cf:num->real^1->complex->complex) sr m j X z) +
                                     (D:num->real^1->complex->complex) j X z) i X z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L51_K_CONG1 THEN
      MAP_EVERY EXISTS_TAC [`B:real`; `p51_odom r0`] THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "D" THEN REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
      ALL_TAC] THEN
    MP_TAC(SPECL [`B:real`; `p51_odom r0`; `cf:num->real^1->complex->complex`;
                  `sr:num->real^1->complex->complex`;
                  `\j X z. vsum(0..n) (\m. p51_iter (cf:num->real^1->complex->complex) sr m j X z)`;
                  `D:num->real^1->complex->complex`] NS_P55L51_K_ADD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`i:num`; `X:real^1`; `z:complex`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(SPECL [`B:real`; `p51_odom r0`; `cf:num->real^1->complex->complex`;
                  `sr:num->real^1->complex->complex`] NS_P55L51_PSUM_REC) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`n:num`; `i:num`; `X:real^1`; `z:complex`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(vsum(0..SUC n) (\m. p51_iter (cf:num->real^1->complex->complex) sr m i X z) -
         (W:num->real^1->complex->complex) i X z) < e / &2`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term ((=) `N1:num`)) (concl th) &&
                                                  is_forall(concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&8 * (abar * (&1 + inv(s' - s)) * del) * (B + &1) = kap * del` SUBST_ALL_TAC THENL
   [EXPAND_TAC "kap" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`norm(vsum(0..SUC n) (\m. p51_iter (cf:num->real^1->complex->complex) sr m i X z) -
          (W:num->real^1->complex->complex) i X z) < e / &2`;
    `norm(p51_K (cf:num->real^1->complex->complex) (\i X z. Cx(&0)) D i X z) <= kap * del`;
    `kap * del < e / &2`] THEN
  SPEC_TAC(`kap * del`,`kd:real`) THEN GEN_TAC THEN
  CONV_TAC NORM_ARITH);;


let NS_P55L51_FIXPT = prove
 (`!B r0 abar (cf:num->real^1->complex->complex) sr (W:num->real^1->complex->complex).
     &0 < B /\ &0 < r0 /\ &0 <= abar /\
     (!i. p51_fcont B (p51_odom r0) (cf i)) /\ (!i. p51_fcont B (p51_odom r0) (sr i)) /\
     (!i x w. x IN interval[vec 0,lift B] /\ w IN p51_odom r0 ==> norm(cf i x w) <= abar) /\
     (!i. p51_fcont B (p51_odom r0) (W i)) /\
     (!i s e. &0 < s /\ s < r0 /\ &0 < e
              ==> ?N. !n x w. N <= n /\ x IN interval[vec 0,lift B] /\ w IN p51_cdom s
                              ==> norm(vsum(0..n) (\m. p51_iter cf sr m i x w) - W i x w) < e)
     ==> !i X z. X IN interval[vec 0,lift B] /\ z IN p51_odom r0
                 ==> W i X z = p51_K cf sr W i X z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `X:real^1`; `z:complex`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(p51_odom r0)` ASSUME_TAC THENL [REWRITE_TAC[NS_P55L51_ODOM_OPEN]; ALL_TAC] THEN
  MP_TAC(SPECL [`r0:real`; `z:complex`] NS_P55L51_ODOM_LOCAL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:real` (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `(z:complex) IN p51_cdom s` ASSUME_TAC THENL
   [SUBGOAL_THEN `(z:complex) IN cball(z,d)` MP_TAC THENL
     [REWRITE_TAC[CENTRE_IN_CBALL] THEN ASM_REAL_ARITH_TAC; ASM SET_TAC[]]; ALL_TAC] THEN
  SUBGOAL_THEN `s < (s + r0) / &2 /\ (s + r0) / &2 < r0 /\ &0 < (s + r0) / &2`
  STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `p51_cdom ((s + r0) / &2) SUBSET p51_odom r0` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L51_CDOM_ODOM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &8 * abar * (&1 + inv((s + r0) / &2 - s)) * (B + &1)` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= inv((s + r0) / &2 - s)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!N j. p51_fcont B (p51_odom r0)
            (\X z. vsum(0..N) (\m. p51_iter (cf:num->real^1->complex->complex) sr m j X z))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[GSYM(CONJUNCT1 p51_fC)] THEN
    MATCH_MP_TAC NS_P55L51_FC_VSUM THEN ASM_REWRITE_TAC[FINITE_NUMSEG; ETA_AX] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[p51_fC] THEN
    MP_TAC(SPECL [`0`; `B:real`; `p51_odom r0`; `cf:num->real^1->complex->complex`;
                  `sr:num->real^1->complex->complex`] NS_P55L51_FC_ITER) THEN
    ASM_REWRITE_TAC[p51_fC] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`B:real`; `r0:real`; `abar:real`; `cf:num->real^1->complex->complex`;
                `sr:num->real^1->complex->complex`; `W:num->real^1->complex->complex`;
                `i:num`; `X:real^1`; `z:complex`; `s:real`; `(s + r0) / &2`;
                `&8 * abar * (&1 + inv((s + r0) / &2 - s)) * (B + &1)`] NS_P55L51_FIXPT_EPS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ONCE_REWRITE_TAC[GSYM COMPLEX_SUB_0] THEN REWRITE_TAC[GSYM COMPLEX_NORM_ZERO] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ ~(&0 < x) ==> x = &0`) THEN
  REWRITE_TAC[NORM_POS_LE] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `norm((W:num->real^1->complex->complex) i X z -
                                    p51_K cf sr W i X z)`) THEN
  ASM_REWRITE_TAC[REAL_LT_REFL]);;
let NS_P55L51_PICARD = prove
 (`!B r0 O0 abar (cf:num->real^1->complex->complex) sr.
     &0 < B /\ &0 < r0 /\ open O0 /\ p51_cdom r0 SUBSET O0 /\ &0 <= abar /\
     (!i. p51_fcont B O0 (cf i)) /\ (!i. p51_fcont B O0 (sr i)) /\
     (!i x w. x IN interval[vec 0,lift B] /\ w IN p51_odom r0 ==> norm(cf i x w) <= abar)
     ==> ?W:num->real^1->complex->complex.
           (!i. p51_fcont B (p51_odom r0) (W i)) /\
           (!i X z. X IN interval[vec 0,lift B] /\ z IN p51_odom r0
                    ==> W i X z = p51_K cf sr W i X z) /\
           (!i X z. X IN interval[vec 0,lift B] /\ z IN p51_odom r0
                    ==> ((\m. p51_iter cf sr m i X z) sums W i X z) (from 0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `p51_odom r0 SUBSET O0` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `p51_cdom r0` THEN
    ASM_REWRITE_TAC[NS_P55L51_ODOM_CDOM]; ALL_TAC] THEN
  SUBGOAL_THEN `(!i. p51_fcont B (p51_odom r0) ((cf:num->real^1->complex->complex) i)) /\
                (!i. p51_fcont B (p51_odom r0) ((sr:num->real^1->complex->complex) i))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN GEN_TAC THEN MATCH_MP_TAC NS_P55L51_FCONT_MONO THEN
    EXISTS_TAC `O0:complex->bool` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!m i. p51_fcont B (p51_odom r0) (p51_iter (cf:num->real^1->complex->complex) sr m i)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[GSYM(CONJUNCT1 p51_fC)] THEN
    SPEC_TAC(`i:num`,`i:num`) THEN SPEC_TAC(`m:num`,`m:num`) THEN
    MATCH_MP_TAC NS_P55L51_FC_ITER THEN ASM_REWRITE_TAC[p51_fC; NS_P55L51_ODOM_OPEN];
    ALL_TAC] THEN
  MP_TAC(SPECL [`B:real`; `r0:real`; `O0:complex->bool`; `cf:num->real^1->complex->complex`;
                `sr:num->real^1->complex->complex`] NS_P55L51_ITER0_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `Q:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`B:real`; `r0:real`; `abar:real`; `Q:real`; `cf:num->real^1->complex->complex`;
                `sr:num->real^1->complex->complex`] NS_P55L51_ITER_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `C = &5 * (abar + &1) * (r0 + &3)` THEN
  SUBGOAL_THEN `&0 <= C` ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`B:real`; `r0:real`; `C:real`; `Q:real`;
                 `p51_iter (cf:num->real^1->complex->complex) sr`] NS_P55L51_ITER_MAJ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i m s x w. &0 < s /\ s < r0 /\ x IN interval[vec 0,lift B] /\ w IN p51_cdom s
                ==> norm(p51_iter (cf:num->real^1->complex->complex) sr m i x w) <=
                    Q * (&2 * C * B / (r0 - s)) pow m / &(FACT m)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_CASES_TAC `i <= 4` THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `p51_iter (cf:num->real^1->complex->complex) sr m i = p51_iter cf sr m 4`
      SUBST1_TAC THENL
       [MATCH_MP_TAC NS_P55L51_ITER_GE4 THEN ASM_ARITH_TAC;
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i s. &0 < s /\ s < r0
          ==> (!x w. x IN interval[vec 0,lift B] /\ w IN p51_cdom s
                     ==> ((\m. p51_iter (cf:num->real^1->complex->complex) sr m i x w) sums
                          infsum (from 0) (\m. p51_iter cf sr m i x w)) (from 0)) /\
              (!e. &0 < e
                   ==> ?N. !n x w. N <= n /\ x IN interval[vec 0,lift B] /\ w IN p51_cdom s
                                   ==> norm(vsum(0..n) (\m. p51_iter cf sr m i x w) -
                                            infsum (from 0) (\m. p51_iter cf sr m i x w)) < e)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_SUM_UNIFORM THEN
    MAP_EVERY EXISTS_TAC [`Q:real`; `&2 * C * B / (r0 - s)`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN TRY ASM_REAL_ARITH_TAC THEN
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `\i X z. infsum (from 0) (\m. p51_iter (cf:num->real^1->complex->complex) sr m i X z)` THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!i. p51_fcont B (p51_odom r0)
          (\X z. infsum (from 0) (\m. p51_iter (cf:num->real^1->complex->complex) sr m i X z))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MP_TAC(ISPECL [`\m. p51_iter (cf:num->real^1->complex->complex) sr m i`;
                                `B:real`; `r0:real`; `Q:real`; `C:real`] NS_P55L51_LIMIT_FCONT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`B:real`; `r0:real`; `abar:real`; `cf:num->real^1->complex->complex`;
                  `sr:num->real^1->complex->complex`;
                  `\i X z. infsum (from 0) (\m. p51_iter (cf:num->real^1->complex->complex) sr m i X z)`]
      NS_P55L51_FIXPT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`r0:real`; `z:complex`] NS_P55L51_ODOM_LOCAL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `s:real` (X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `s:real`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(z:complex) IN cball(z,d)` MP_TAC THENL
   [REWRITE_TAC[CENTRE_IN_CBALL] THEN ASM_REAL_ARITH_TAC; ASM SET_TAC[]]);;

let NS_P55L51_FM_FX = prove
 (`!B O k (G:real^1->complex->complex) X z.
     p51_fcont B O G /\ X IN interval[vec 0,lift B] /\ z IN O
     ==> p51_fM k (p51_fX G) X z = p51_fX (p51_fM (k + 1) G) X z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_fM; p51_fX] THEN
  SUBGOAL_THEN
   `(\t. Cx(drop t pow k) * Cx(drop(drop t % X)) * (G:real^1->complex->complex) (drop t % X) z) =
    (\t. Cx(drop X) * (Cx(drop t pow (k + 1)) * G (drop t % X) z))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; DROP_CMUL; CX_MUL; REAL_POW_ADD; REAL_POW_1] THEN
    REPEAT GEN_TAC THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_COMPLEX_LMUL THEN
  MATCH_MP_TAC NS_P55L51_FM_INTEGRABLE THEN
  MAP_EVERY EXISTS_TAC [`B:real`; `O:complex->bool`] THEN ASM_REWRITE_TAC[]);;
let p51_psiP = new_definition
 `p51_psiP (cf:num->real^1->complex->complex) (sr:num->real^1->complex->complex) W =
    p51_fM 1 (\X z. Cx(inv(&2)) * (p51_Gphi cf W X z + sr 0 X z))`;;

let p51_psiU = new_definition
 `p51_psiU (cf:num->real^1->complex->complex) (sr:num->real^1->complex->complex) W =
    p51_fM 0 (\X z. Cx(inv(&2)) * (p51_Gu cf W X z + sr 1 X z))`;;

let p51_gP = new_definition
 `p51_gP (cf:num->real^1->complex->complex) (sr:num->real^1->complex->complex) W =
    (\X z. p51_Gp cf W X z + sr 2 X z)`;;

let NS_P55L51_K_SHAPE = prove
 (`!(cf:num->real^1->complex->complex) sr W.
     p51_K cf sr W 0 = p51_famI (p51_psiP cf sr W) /\
     p51_K cf sr W 1 = p51_fX (p51_psiP cf sr W) /\
     p51_K cf sr W 2 = p51_famI (p51_psiU cf sr W) /\
     p51_K cf sr W 3 = p51_fX (p51_psiU cf sr W) /\
     (!i. 4 <= i ==> p51_K cf sr W i = p51_famI (p51_gP cf sr W))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p51_K; p51_psiP; p51_psiU; p51_gP; ARITH] THEN
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(i = 0) /\ ~(i = 1) /\ ~(i = 2) /\ ~(i = 3)` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ASM_REWRITE_TAC[]]);;
let NS_P55L51_PSI_SPLIT = prove
 (`!B O (cf:num->real^1->complex->complex) sr (W:num->real^1->complex->complex).
     &0 < B /\ open O /\ (!i. p51_fcont B O (cf i)) /\ (!i. p51_fcont B O (sr i)) /\
     (!i. p51_fcont B O (W i)) /\
     (!i X z. X IN interval[vec 0,lift B] /\ z IN O ==> W i X z = p51_K cf sr W i X z)
     ==> !X z. X IN interval[vec 0,lift B] /\ z IN O
               ==> p51_psiP cf sr W X z =
                   Cx(inv(&2)) * p51_fX (p51_fM 2 (\X z. cf 0 X z * p51_psiP cf sr W X z)) X z +
                   Cx(inv(&2)) * p51_fM 1 (\X z. p51_Gphr cf W X z + sr 0 X z) X z /\
                   p51_psiU cf sr W X z =
                   Cx(inv(&2)) * p51_fX (p51_fM 1 (\X z. cf 6 X z * p51_psiU cf sr W X z)) X z +
                   Cx(inv(&2)) * p51_fM 0 (\X z. p51_Gur cf W X z + sr 1 X z) X z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`0`; `B:real`; `O:complex->bool`; `cf:num->real^1->complex->complex`;
                `W:num->real^1->complex->complex`] NS_P55L51_FC_GR) THEN
  ASM_REWRITE_TAC[p51_fC] THEN STRIP_TAC THEN
  SUBGOAL_THEN `p51_fcont B O (p51_psiP (cf:num->real^1->complex->complex) sr W) /\
                p51_fcont B O (p51_psiU cf sr W)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[p51_psiP; p51_psiU] THEN CONJ_TAC THEN MATCH_MP_TAC NS_P55L51_FCONT_M THEN
    ASM_REWRITE_TAC[GSYM(CONJUNCT1 p51_fC)] THEN
    MP_TAC(SPECL [`0`; `B:real`; `O:complex->bool`; `cf:num->real^1->complex->complex`;
                  `W:num->real^1->complex->complex`] NS_P55L51_FC_G) THEN
    ASM_REWRITE_TAC[p51_fC] THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM(CONJUNCT1 p51_fC)] THEN NS_P55L51_FC_TAC2 THEN ASM_REWRITE_TAC[p51_fC];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [p51_psiP] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `p51_fM 1 (\X z. Cx(inv(&2)) * (cf 0 X z * p51_fX (p51_psiP cf sr W) X z) +
                               Cx(inv(&2)) * (p51_Gphr cf (W:num->real^1->complex->complex) X z + sr 0 X z)) X z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L51_FM_CONG THEN EXISTS_TAC `B:real` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN REWRITE_TAC[NS_P55L51_GPHI_SPLIT] THEN
      SUBGOAL_THEN `(W:num->real^1->complex->complex) 1 x z = p51_fX (p51_psiP cf sr W) x z`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[] THEN REWRITE_TAC[NS_P55L51_K_SHAPE]; CONV_TAC COMPLEX_RING];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `p51_fcont B O (\X z. (cf:num->real^1->complex->complex) 0 X z * p51_psiP cf sr W X z) /\
      p51_fcont B O (\X z. cf 0 X z * p51_fX (p51_psiP cf sr (W:num->real^1->complex->complex)) X z) /\
      p51_fcont B O (\X z. p51_Gphr cf (W:num->real^1->complex->complex) X z + sr 0 X z)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN REWRITE_TAC[GSYM(CONJUNCT1 p51_fC)] THEN NS_P55L51_FC_TAC2 THEN
      ASM_REWRITE_TAC[p51_fC]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `p51_fM 1 (\X z. Cx(inv(&2)) * (cf 0 X z * p51_fX (p51_psiP cf sr W) X z)) X z +
                p51_fM 1 (\X z. Cx(inv(&2)) *
                                (p51_Gphr cf (W:num->real^1->complex->complex) X z + sr 0 X z)) X z` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `1`;
                     `\X z. Cx(inv(&2)) * ((cf:num->real^1->complex->complex) 0 X z *
                                           p51_fX (p51_psiP cf sr W) X z)`;
                     `\X z. Cx(inv(&2)) * (p51_Gphr cf (W:num->real^1->complex->complex) X z + sr 0 X z)`;
                     `X:real^1`; `z:complex`] NS_P55L51_FM_ADD) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [CONJ_TAC THEN REWRITE_TAC[GSYM(CONJUNCT1 p51_fC)] THEN NS_P55L51_FC_TAC2 THEN
        ASM_REWRITE_TAC[p51_fC];
        REWRITE_TAC[COMPLEX_MUL_ASSOC]];
      ALL_TAC] THEN
    BINOP_TAC THENL
     [MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `1`; `Cx(inv(&2))`;
                     `\X z. (cf:num->real^1->complex->complex) 0 X z * p51_fX (p51_psiP cf sr W) X z`;
                     `X:real^1`; `z:complex`] NS_P55L51_FM_CMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `p51_fM 1 (p51_fX (\X z. (cf:num->real^1->complex->complex) 0 X z *
                                          p51_psiP cf sr W X z)) X z` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NS_P55L51_FM_CONG THEN EXISTS_TAC `B:real` THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[p51_fX] THEN REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
        MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `1`;
                       `\X z. (cf:num->real^1->complex->complex) 0 X z * p51_psiP cf sr W X z`;
                       `X:real^1`; `z:complex`] NS_P55L51_FM_FX) THEN
        ASM_REWRITE_TAC[ARITH]];
      MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `1`; `Cx(inv(&2))`;
                     `\X z. p51_Gphr cf (W:num->real^1->complex->complex) X z + sr 0 X z`;
                     `X:real^1`; `z:complex`] NS_P55L51_FM_CMUL) THEN
      ASM_REWRITE_TAC[]];
    GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [p51_psiU] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `p51_fM 0 (\X z. Cx(inv(&2)) * (cf 6 X z * p51_fX (p51_psiU cf sr W) X z) +
                               Cx(inv(&2)) * (p51_Gur cf (W:num->real^1->complex->complex) X z + sr 1 X z)) X z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L51_FM_CONG THEN EXISTS_TAC `B:real` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN REWRITE_TAC[NS_P55L51_GPHI_SPLIT] THEN
      SUBGOAL_THEN `(W:num->real^1->complex->complex) 3 x z = p51_fX (p51_psiU cf sr W) x z`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[] THEN REWRITE_TAC[NS_P55L51_K_SHAPE]; CONV_TAC COMPLEX_RING];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `p51_fcont B O (\X z. (cf:num->real^1->complex->complex) 6 X z * p51_psiU cf sr W X z) /\
      p51_fcont B O (\X z. cf 6 X z * p51_fX (p51_psiU cf sr (W:num->real^1->complex->complex)) X z) /\
      p51_fcont B O (\X z. p51_Gur cf (W:num->real^1->complex->complex) X z + sr 1 X z)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN REWRITE_TAC[GSYM(CONJUNCT1 p51_fC)] THEN NS_P55L51_FC_TAC2 THEN
      ASM_REWRITE_TAC[p51_fC]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `p51_fM 0 (\X z. Cx(inv(&2)) * (cf 6 X z * p51_fX (p51_psiU cf sr W) X z)) X z +
                p51_fM 0 (\X z. Cx(inv(&2)) *
                                (p51_Gur cf (W:num->real^1->complex->complex) X z + sr 1 X z)) X z` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `0`;
                     `\X z. Cx(inv(&2)) * ((cf:num->real^1->complex->complex) 6 X z *
                                           p51_fX (p51_psiU cf sr W) X z)`;
                     `\X z. Cx(inv(&2)) * (p51_Gur cf (W:num->real^1->complex->complex) X z + sr 1 X z)`;
                     `X:real^1`; `z:complex`] NS_P55L51_FM_ADD) THEN
      ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
       [CONJ_TAC THEN REWRITE_TAC[GSYM(CONJUNCT1 p51_fC)] THEN NS_P55L51_FC_TAC2 THEN
        ASM_REWRITE_TAC[p51_fC];
        REWRITE_TAC[COMPLEX_MUL_ASSOC]];
      ALL_TAC] THEN
    BINOP_TAC THENL
     [MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `0`; `Cx(inv(&2))`;
                     `\X z. (cf:num->real^1->complex->complex) 6 X z * p51_fX (p51_psiU cf sr W) X z`;
                     `X:real^1`; `z:complex`] NS_P55L51_FM_CMUL) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `p51_fM 0 (p51_fX (\X z. (cf:num->real^1->complex->complex) 6 X z *
                                          p51_psiU cf sr W X z)) X z` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NS_P55L51_FM_CONG THEN EXISTS_TAC `B:real` THEN ASM_REWRITE_TAC[] THEN
        REWRITE_TAC[p51_fX] THEN REPEAT STRIP_TAC THEN CONV_TAC COMPLEX_RING;
        MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `0`;
                       `\X z. (cf:num->real^1->complex->complex) 6 X z * p51_psiU cf sr W X z`;
                       `X:real^1`; `z:complex`] NS_P55L51_FM_FX) THEN
        ASM_REWRITE_TAC[ARITH]];
      MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `0`; `Cx(inv(&2))`;
                     `\X z. p51_Gur cf (W:num->real^1->complex->complex) X z + sr 1 X z`;
                     `X:real^1`; `z:complex`] NS_P55L51_FM_CMUL) THEN
      ASM_REWRITE_TAC[]]]);;
let NS_P55L51_FIX_SHAPE = prove
 (`!B O (cf:num->real^1->complex->complex) sr (W:num->real^1->complex->complex).
     (!i X z. X IN interval[vec 0,lift B] /\ z IN O ==> W i X z = p51_K cf sr W i X z)
     ==> (!X z. X IN interval[vec 0,lift B] /\ z IN O
                ==> W 0 X z = p51_famI (p51_psiP cf sr W) X z /\
                    W 1 X z = p51_fX (p51_psiP cf sr W) X z /\
                    W 2 X z = p51_famI (p51_psiU cf sr W) X z /\
                    W 3 X z = p51_fX (p51_psiU cf sr W) X z) /\
         (!i X z. 4 <= i /\ X IN interval[vec 0,lift B] /\ z IN O
                  ==> W i X z = p51_famI (p51_gP cf sr W) X z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
   [FIRST_ASSUM(MP_TAC o SPECL [`0`; `X:real^1`; `z:complex`]);
    FIRST_ASSUM(MP_TAC o SPECL [`1`; `X:real^1`; `z:complex`]);
    FIRST_ASSUM(MP_TAC o SPECL [`2`; `X:real^1`; `z:complex`]);
    FIRST_ASSUM(MP_TAC o SPECL [`3`; `X:real^1`; `z:complex`]);
    FIRST_ASSUM(MP_TAC o SPECL [`i:num`; `X:real^1`; `z:complex`])] THEN
  ANTS_TAC THEN TRY(CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC) THEN
  DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[NS_P55L51_K_SHAPE]);;
let NS_P55L51_BOOT = prove
 (`!B O (cf:num->real^1->complex->complex) sr (W:num->real^1->complex->complex).
     &0 < B /\ open O /\ (!i. p51_fam B O (cf i)) /\ (!i. p51_fam B O (sr i)) /\
     (!i. p51_fcont B O (W i)) /\
     (!i X z. X IN interval[vec 0,lift B] /\ z IN O ==> W i X z = p51_K cf sr W i X z)
     ==> (!i. p51_fam B O (W i)) /\ p51_fam B O (p51_psiP cf sr W) /\
         p51_fam B O (p51_psiU cf sr W)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(!i. p51_fcont B O ((cf:num->real^1->complex->complex) i)) /\
                (!i. p51_fcont B O ((sr:num->real^1->complex->complex) i))`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[p51_fam]) THEN
    ASM_MESON_TAC[NS_P55L51_FC_FCONT]; ALL_TAC] THEN
  MP_TAC(SPECL [`B:real`; `O:complex->bool`; `cf:num->real^1->complex->complex`;
                `sr:num->real^1->complex->complex`; `W:num->real^1->complex->complex`]
    NS_P55L51_FIX_SHAPE) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `p51_fC 0 B O (p51_psiP (cf:num->real^1->complex->complex) sr (W:num->real^1->complex->complex)) /\ p51_fC 0 B O (p51_psiU cf sr W) /\
                p51_fC 0 B O (p51_gP (cf:num->real^1->complex->complex) sr (W:num->real^1->complex->complex))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[p51_psiP; p51_psiU; p51_gP] THEN
    MP_TAC(SPECL [`0`; `B:real`; `O:complex->bool`; `cf:num->real^1->complex->complex`;
                  `W:num->real^1->complex->complex`] NS_P55L51_FC_G) THEN
    ASM_REWRITE_TAC[p51_fC] THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM(CONJUNCT1 p51_fC)] THEN REPEAT CONJ_TAC THEN NS_P55L51_FC_TAC2 THEN
    ASM_REWRITE_TAC[p51_fC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. p51_fC (SUC j) B O ((W:num->real^1->complex->complex) 0) /\
        p51_fC (SUC j) B O (W 2) /\ p51_fC (SUC j) B O (W 4) /\
        p51_fC j B O (p51_psiP (cf:num->real^1->complex->complex) sr (W:num->real^1->complex->complex)) /\ p51_fC j B O (p51_psiU (cf:num->real^1->complex->complex) sr (W:num->real^1->complex->complex))`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_P55L51_FC_EQ THENL
       [EXISTS_TAC `p51_famI (p51_psiP (cf:num->real^1->complex->complex) sr (W:num->real^1->complex->complex))`;
        EXISTS_TAC `p51_famI (p51_psiU (cf:num->real^1->complex->complex) sr (W:num->real^1->complex->complex))`;
        EXISTS_TAC `p51_famI (p51_gP (cf:num->real^1->complex->complex) sr (W:num->real^1->complex->complex))`] THEN
      ASM_SIMP_TAC[ARITH_RULE `4 <= 4`; NS_P55L51_K_SHAPE] THEN REWRITE_TAC[p51_famI] THEN
      MATCH_MP_TAC NS_P55L51_FC_XM THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `(!i. p51_fC (SUC j) B O ((cf:num->real^1->complex->complex) i)) /\
                  (!i. p51_fC (SUC j) B O ((sr:num->real^1->complex->complex) i)) /\
                  (!i. p51_fC j B O ((cf:num->real^1->complex->complex) i))`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[p51_fam]) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPECL [`SUC j`; `B:real`; `O:complex->bool`; `cf:num->real^1->complex->complex`;
                  `W:num->real^1->complex->complex`] NS_P55L51_FC_GR) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `p51_fC (SUC j) B O (p51_psiP (cf:num->real^1->complex->complex) sr (W:num->real^1->complex->complex)) /\
                  p51_fC (SUC j) B O (p51_psiU (cf:num->real^1->complex->complex) sr (W:num->real^1->complex->complex))` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC NS_P55L51_FC_EQ THENL
       [EXISTS_TAC `\X z. Cx(inv(&2)) *
                          p51_fX (p51_fM 2 (\X z. (cf:num->real^1->complex->complex) 0 X z *
                                                   (p51_psiP (cf:num->real^1->complex->complex) sr (W:num->real^1->complex->complex)) X z)) X z +
                          Cx(inv(&2)) *
                          p51_fM 1 (\X z. p51_Gphr cf (W:num->real^1->complex->complex) X z +
                                          sr 0 X z) X z` THEN
        CONJ_TAC THENL [MATCH_MP_TAC NS_P55L51_FC_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
      MATCH_MP_TAC NS_P55L51_FC_CMUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
      TRY(MATCH_MP_TAC NS_P55L51_FC_XM THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC NS_P55L51_FC_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN NO_TAC) THEN
      MATCH_MP_TAC NS_P55L51_FC_M THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_P55L51_FC_ADD THEN ASM_REWRITE_TAC[ETA_AX]; REPEAT STRIP_TAC THEN BETA_TAC THEN
        MP_TAC(SPECL [`B:real`; `O:complex->bool`; `cf:num->real^1->complex->complex`;
                      `sr:num->real^1->complex->complex`; `W:num->real^1->complex->complex`]
          NS_P55L51_PSI_SPLIT) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPECL [`X:real^1`; `z:complex`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(fun th -> FIRST
          [GEN_REWRITE_TAC RAND_CONV [CONJUNCT1 th] THEN REFL_TAC;
           GEN_REWRITE_TAC RAND_CONV [CONJUNCT2 th] THEN REFL_TAC])];
        EXISTS_TAC `\X z. Cx(inv(&2)) *
                          p51_fX (p51_fM 1 (\X z. (cf:num->real^1->complex->complex) 6 X z *
                                                   (p51_psiU (cf:num->real^1->complex->complex) sr (W:num->real^1->complex->complex)) X z)) X z +
                          Cx(inv(&2)) *
                          p51_fM 0 (\X z. p51_Gur cf (W:num->real^1->complex->complex) X z +
                                          sr 1 X z) X z` THEN
        CONJ_TAC THENL [MATCH_MP_TAC NS_P55L51_FC_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
      MATCH_MP_TAC NS_P55L51_FC_CMUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
      TRY(MATCH_MP_TAC NS_P55L51_FC_XM THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC NS_P55L51_FC_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN NO_TAC) THEN
      MATCH_MP_TAC NS_P55L51_FC_M THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_P55L51_FC_ADD THEN ASM_REWRITE_TAC[ETA_AX]; REPEAT STRIP_TAC THEN BETA_TAC THEN
        MP_TAC(SPECL [`B:real`; `O:complex->bool`; `cf:num->real^1->complex->complex`;
                      `sr:num->real^1->complex->complex`; `W:num->real^1->complex->complex`]
          NS_P55L51_PSI_SPLIT) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(MP_TAC o SPECL [`X:real^1`; `z:complex`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        DISCH_THEN(fun th -> FIRST
          [GEN_REWRITE_TAC RAND_CONV [CONJUNCT1 th] THEN REFL_TAC;
           GEN_REWRITE_TAC RAND_CONV [CONJUNCT2 th] THEN REFL_TAC])]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_P55L51_FC_EQ THENL
     [EXISTS_TAC `p51_famI (p51_psiP (cf:num->real^1->complex->complex) sr (W:num->real^1->complex->complex))`;
      EXISTS_TAC `p51_famI (p51_psiU (cf:num->real^1->complex->complex) sr (W:num->real^1->complex->complex))`;
      EXISTS_TAC `p51_famI (p51_gP (cf:num->real^1->complex->complex) sr (W:num->real^1->complex->complex))`] THEN
    ASM_SIMP_TAC[ARITH_RULE `4 <= 4`; NS_P55L51_K_SHAPE] THEN REWRITE_TAC[p51_famI] THEN
    MATCH_MP_TAC NS_P55L51_FC_XM THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[p51_gP] THEN
    MATCH_MP_TAC NS_P55L51_FC_ADD THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `p51_fam B O (p51_psiP (cf:num->real^1->complex->complex) sr (W:num->real^1->complex->complex)) /\ p51_fam B O (p51_psiU (cf:num->real^1->complex->complex) sr (W:num->real^1->complex->complex)) /\
                p51_fam B O ((W:num->real^1->complex->complex) 0) /\ p51_fam B O (W 2) /\
                p51_fam B O (W 4)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[p51_fam] THEN REPEAT CONJ_TAC THEN GEN_TAC THEN
    ASM_MESON_TAC[NS_P55L51_FC_SUC_IMP];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN
  REWRITE_TAC[p51_fam] THEN X_GEN_TAC `j:num` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[p51_fam]) THEN
  ASM_CASES_TAC `i = 0` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `i = 2` THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `i = 1` THENL
   [MATCH_MP_TAC NS_P55L51_FC_EQ THEN EXISTS_TAC `p51_fX (p51_psiP (cf:num->real^1->complex->complex) sr (W:num->real^1->complex->complex))` THEN
    ASM_SIMP_TAC[NS_P55L51_FC_XMUL; NS_P55L51_K_SHAPE]; ALL_TAC] THEN
  ASM_CASES_TAC `i = 3` THENL
   [MATCH_MP_TAC NS_P55L51_FC_EQ THEN EXISTS_TAC `p51_fX (p51_psiU (cf:num->real^1->complex->complex) sr (W:num->real^1->complex->complex))` THEN
    ASM_SIMP_TAC[NS_P55L51_FC_XMUL; NS_P55L51_K_SHAPE]; ALL_TAC] THEN
  MATCH_MP_TAC NS_P55L51_FC_EQ THEN EXISTS_TAC `(W:num->real^1->complex->complex) 4` THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `4 <= i` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH_RULE `4 <= 4`; NS_P55L51_K_SHAPE]);;
let NS_P55L51_FD_FX = prove
 (`!B O (Fm:real^1->complex->complex) X z.
     &0 < B /\ p51_fC (SUC 0) B O Fm /\ X IN interval[vec 0,lift B] /\ z IN O
     ==> p51_fD B (p51_fX Fm) X z = Fm X z + Cx(drop X) * p51_fD B Fm X z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_FD_UNIQUE THEN ASM_REWRITE_TAC[p51_fX] THEN
  UNDISCH_TAC `p51_fC (SUC 0) B O (Fm:real^1->complex->complex)` THEN
  REWRITE_TAC[p51_fC] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`( * ):complex->complex->complex`; `\x:real^1. Cx(drop x)`;
                 `\x. (Fm:real^1->complex->complex) x z`; `Cx(&1)`;
                 `p51_fD B (Fm:real^1->complex->complex) X z`;
                 `X:real^1`; `interval[vec 0,lift B]`] HAS_VECTOR_DERIVATIVE_BILINEAR_WITHIN) THEN
  REWRITE_TAC[BILINEAR_COMPLEX_MUL] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN REWRITE_TAC[has_vector_derivative] THEN
    SUBGOAL_THEN `(\x:real^1. drop x % Cx(&1)) = (\x. Cx(drop x))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; COMPLEX_CMUL; COMPLEX_MUL_RID]; ALL_TAC] THEN
    MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
    REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; CX_ADD; CX_MUL; COMPLEX_CMUL];
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC COMPLEX_RING]);;
let NS_P55L51_FC_MONO = prove
 (`!j B O O' (Fm:real^1->complex->complex).
     p51_fC j B O Fm /\ O' SUBSET O ==> p51_fC j B O' Fm`,
  INDUCT_TAC THEN REWRITE_TAC[p51_fC] THENL
   [MESON_TAC[NS_P55L51_FCONT_MONO]; ALL_TAC] THEN
  REPEAT STRIP_TAC THENL
   [ASM_MESON_TAC[NS_P55L51_FCONT_MONO];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM SET_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `O:complex->bool` THEN ASM_REWRITE_TAC[]]);;

let NS_P55L51_FAM_MONO = prove
 (`!B O O' (Fm:real^1->complex->complex).
     p51_fam B O Fm /\ O' SUBSET O ==> p51_fam B O' Fm`,
  REWRITE_TAC[p51_fam] THEN MESON_TAC[NS_P55L51_FC_MONO]);;
let NS_P55L51_FD_FAMI = prove
 (`!B O (Fm:real^1->complex->complex) X z.
     &0 < B /\ open O /\ p51_fcont B O Fm /\ X IN interval[vec 0,lift B] /\ z IN O
     ==> p51_fD B (p51_famI Fm) X z = Fm X z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_famI] THEN
  MP_TAC(SPECL [`B:real`; `O:complex->bool`; `0`; `Fm:real^1->complex->complex`;
                `X:real^1`; `z:complex`] NS_P55L51_FD_XM) THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO]);;

let NS_P55L51_FCONT_SRCS = prove
 (`!B O (cf:num->real^1->complex->complex) sr (W:num->real^1->complex->complex).
     &0 < B /\ open O /\ (!i. p51_fcont B O (cf i)) /\ (!i. p51_fcont B O (sr i)) /\
     (!i. p51_fcont B O (W i))
     ==> p51_fcont B O (\X z. Cx(inv(&2)) * (p51_Gphi cf W X z + sr 0 X z)) /\
         p51_fcont B O (\X z. Cx(inv(&2)) * (p51_Gu cf W X z + sr 1 X z)) /\
         p51_fcont B O (p51_gP cf sr W)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`0`; `B:real`; `O:complex->bool`; `cf:num->real^1->complex->complex`;
                `W:num->real^1->complex->complex`] NS_P55L51_FC_G) THEN
  ASM_REWRITE_TAC[p51_fC] THEN STRIP_TAC THEN
  SUBGOAL_THEN `p51_fcont B O (\X:real^1 z:complex. Cx(inv(&2)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `\z:complex. Cx(inv(&2))`]
      NS_P55L51_FCONT_CONST) THEN
    REWRITE_TAC[HOLOMORPHIC_ON_CONST]; ALL_TAC] THEN
  REWRITE_TAC[p51_gP] THEN REPEAT CONJ_TAC THEN
  REPEAT((MATCH_MP_TAC NS_P55L51_FCONT_MUL ORELSE MATCH_MP_TAC NS_P55L51_FCONT_ADD) THEN
         CONJ_TAC) THEN
  ASM_REWRITE_TAC[ETA_AX]);;
let NS_P55L51_VOLTERRA = prove
 (`!B r0 O0 abar (cf:num->real^1->complex->complex) sr.
     &0 < B /\ &0 < r0 /\ open O0 /\ p51_cdom r0 SUBSET O0 /\ &0 <= abar /\
     (!i. p51_fam B O0 (cf i)) /\ (!i. p51_fam B O0 (sr i)) /\
     (!i x w. x IN interval[vec 0,lift B] /\ w IN p51_odom r0 ==> norm(cf i x w) <= abar)
     ==> ?W:num->real^1->complex->complex.
           (!i. p51_fam B (p51_odom r0) (W i)) /\
           (!z. z IN p51_odom r0
                ==> W 0 (vec 0) z = Cx(&0) /\ W 2 (vec 0) z = Cx(&0) /\ W 4 (vec 0) z = Cx(&0)) /\
           (!X z. X IN interval[vec 0,lift B] /\ z IN p51_odom r0
                  ==> W 1 X z = Cx(drop X) * p51_fD B (W 0) X z /\
                      W 3 X z = Cx(drop X) * p51_fD B (W 2) X z /\
                      Cx(&2) * (Cx(drop X) * p51_fD B (p51_fD B (W 0)) X z +
                                Cx(&2) * p51_fD B (W 0) X z) =
                      p51_Gphi cf W X z + sr 0 X z /\
                      Cx(&2) * (Cx(drop X) * p51_fD B (p51_fD B (W 2)) X z +
                                p51_fD B (W 2) X z) =
                      p51_Gu cf W X z + sr 1 X z /\
                      p51_fD B (W 4) X z = p51_Gp cf W X z + sr 2 X z) /\
           (!i X z. X IN interval[vec 0,lift B] /\ z IN p51_odom r0
                    ==> ((\m. p51_iter cf sr m i X z) sums W i X z) (from 0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(!i. p51_fcont B O0 ((cf:num->real^1->complex->complex) i)) /\
                (!i. p51_fcont B O0 ((sr:num->real^1->complex->complex) i))`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[p51_fam]) THEN ASM_MESON_TAC[NS_P55L51_FC_FCONT]; ALL_TAC] THEN
  MP_TAC(SPECL [`B:real`; `r0:real`; `O0:complex->bool`; `abar:real`;
                `cf:num->real^1->complex->complex`; `sr:num->real^1->complex->complex`]
    NS_P55L51_PICARD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `W:num->real^1->complex->complex` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `W:num->real^1->complex->complex` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `open(p51_odom r0) /\ p51_odom r0 SUBSET O0` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_P55L51_ODOM_OPEN] THEN MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `p51_cdom r0` THEN ASM_REWRITE_TAC[NS_P55L51_ODOM_CDOM]; ALL_TAC] THEN
  SUBGOAL_THEN `(!i. p51_fam B (p51_odom r0) ((cf:num->real^1->complex->complex) i)) /\
                (!i. p51_fam B (p51_odom r0) ((sr:num->real^1->complex->complex) i))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN GEN_TAC THEN MATCH_MP_TAC NS_P55L51_FAM_MONO THEN
    EXISTS_TAC `O0:complex->bool` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`B:real`; `p51_odom r0`; `cf:num->real^1->complex->complex`;
                `sr:num->real^1->complex->complex`; `W:num->real^1->complex->complex`]
    NS_P55L51_BOOT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`B:real`; `p51_odom r0`; `cf:num->real^1->complex->complex`;
                `sr:num->real^1->complex->complex`; `W:num->real^1->complex->complex`]
    NS_P55L51_FIX_SHAPE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "SH") (LABEL_TAC "SH4")) THEN
  SUBGOAL_THEN `vec 0 IN interval[vec 0:real^1,lift B]` ASSUME_TAC THENL
   [REWRITE_TAC[IN_INTERVAL_1; DROP_VEC; LIFT_DROP] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `4 <= 4`; NS_P55L51_K_SHAPE] THEN
    REWRITE_TAC[p51_famI; p51_fX; DROP_VEC; COMPLEX_MUL_LZERO];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`X:real^1`; `z:complex`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(!i. p51_fcont B (p51_odom r0) ((cf:num->real^1->complex->complex) i)) /\
                (!i. p51_fcont B (p51_odom r0) ((sr:num->real^1->complex->complex) i)) /\
                p51_fcont B (p51_odom r0) (p51_psiP cf sr W) /\
                p51_fcont B (p51_odom r0) (p51_psiU cf sr W) /\
                p51_fC (SUC 0) B (p51_odom r0) (p51_psiP cf sr W) /\
                p51_fC (SUC 0) B (p51_odom r0) (p51_psiU cf sr W)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[p51_fam]) THEN ASM_MESON_TAC[NS_P55L51_FC_FCONT]; ALL_TAC] THEN
  MP_TAC(SPECL [`B:real`; `p51_odom r0`; `cf:num->real^1->complex->complex`;
                `sr:num->real^1->complex->complex`; `W:num->real^1->complex->complex`]
    NS_P55L51_FCONT_SRCS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN interval[vec 0,lift B]
        ==> p51_fD B ((W:num->real^1->complex->complex) 0) x z = p51_psiP cf sr W x z /\
            p51_fD B (W 2) x z = p51_psiU cf sr W x z /\
            p51_fD B (W 4) x z = p51_gP cf sr W x z`
  (LABEL_TAC "D") THENL
   [X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `p51_fD B (p51_famI (p51_psiP (cf:num->real^1->complex->complex) sr W)) x z`;
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `p51_fD B (p51_famI (p51_psiU (cf:num->real^1->complex->complex) sr W)) x z`;
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `p51_fD B (p51_famI (p51_gP (cf:num->real^1->complex->complex) sr W)) x z`] THEN
    (CONJ_TAC THENL
      [MATCH_MP_TAC NS_P55L51_FD_EQ THEN ASM_SIMP_TAC[ARITH_RULE `4 <= 4`; NS_P55L51_K_SHAPE];
       MATCH_MP_TAC NS_P55L51_FD_FAMI THEN EXISTS_TAC `p51_odom r0` THEN ASM_REWRITE_TAC[]]);
    ALL_TAC] THEN
  USE_THEN "D" (MP_TAC o SPEC `X:real^1`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  USE_THEN "SH" (MP_TAC o SPECL [`X:real^1`; `z:complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[p51_fX] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `p51_fD B (p51_fD B ((W:num->real^1->complex->complex) 0)) X z =
    p51_fD B (p51_psiP cf sr W) X z /\
    p51_fD B (p51_fD B (W 2)) X z = p51_fD B (p51_psiU cf sr W) X z`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_P55L51_FD_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `p51_fD B (p51_fX (p51_psiP (cf:num->real^1->complex->complex) sr W)) X z =
    Cx(inv(&2)) * (p51_Gphi cf W X z + sr 0 X z) - p51_psiP cf sr W X z`
  ASSUME_TAC THENL
   [REWRITE_TAC[p51_psiP] THEN
    MP_TAC(SPECL [`B:real`; `p51_odom r0`; `1`;
                  `\X z. Cx(inv(&2)) * (p51_Gphi (cf:num->real^1->complex->complex) W X z +
                                         sr 0 X z)`;
                  `X:real^1`; `z:complex`] NS_P55L51_FD_XM) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LID] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p51_fD B (p51_fX (p51_psiU (cf:num->real^1->complex->complex) sr W)) X z =
    Cx(inv(&2)) * (p51_Gu cf W X z + sr 1 X z)`
  ASSUME_TAC THENL
   [REWRITE_TAC[p51_psiU] THEN
    MP_TAC(SPECL [`B:real`; `p51_odom r0`; `0`;
                  `\X z. Cx(inv(&2)) * (p51_Gu (cf:num->real^1->complex->complex) W X z +
                                         sr 1 X z)`;
                  `X:real^1`; `z:complex`] NS_P55L51_FD_XM) THEN
    ASM_REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_SUB_RZERO] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[th]);
    ALL_TAC] THEN
  MP_TAC(SPECL [`B:real`; `p51_odom r0`; `p51_psiP (cf:num->real^1->complex->complex) sr W`;
                `X:real^1`; `z:complex`] NS_P55L51_FD_FX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`B:real`; `p51_odom r0`; `p51_psiU (cf:num->real^1->complex->complex) sr W`;
                `X:real^1`; `z:complex`] NS_P55L51_FD_FX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `Cx(&2) * Cx(inv(&2)) = Cx(&1)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM CX_MUL] THEN AP_TERM_TAC THEN CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  ASM_REWRITE_TAC[p51_gP] THEN
  MATCH_MP_TAC(COMPLEX_RING
   `!h a p s b q t:complex.
      Cx(&2) * h = Cx(&1) /\ h * s - p = p + a /\ h * t = q + b
      ==> Cx(&2) * (a + Cx(&2) * p) = s /\ Cx(&2) * (b + q) = t`) THEN
  EXISTS_TAC `Cx(inv(&2))` THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Realness on the real segment: families real at Cx t for abs t < 1.       *)
(* ------------------------------------------------------------------------- *)

let p51_rr = new_definition
 `p51_rr B (Fm:real^1->complex->complex) <=>
    !X t. X IN interval[vec 0,lift B] /\ abs t < &1 ==> real(Fm X (Cx t))`;;

let NS_P55L51_RR_ADD = prove
 (`!B (Fm:real^1->complex->complex) Gm.
     p51_rr B Fm /\ p51_rr B Gm ==> p51_rr B (\X z. Fm X z + Gm X z)`,
  REWRITE_TAC[p51_rr] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_ADD THEN
  ASM_SIMP_TAC[]);;

let NS_P55L51_RR_SUB = prove
 (`!B (Fm:real^1->complex->complex) Gm.
     p51_rr B Fm /\ p51_rr B Gm ==> p51_rr B (\X z. Fm X z - Gm X z)`,
  REWRITE_TAC[p51_rr] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_SUB THEN
  ASM_SIMP_TAC[]);;

let NS_P55L51_RR_MUL = prove
 (`!B (Fm:real^1->complex->complex) Gm.
     p51_rr B Fm /\ p51_rr B Gm ==> p51_rr B (\X z. Fm X z * Gm X z)`,
  REWRITE_TAC[p51_rr] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_MUL THEN
  ASM_SIMP_TAC[]);;

let NS_P55L51_RR_NEG = prove
 (`!B (Fm:real^1->complex->complex).
     p51_rr B Fm ==> p51_rr B (\X z. --(Fm X z))`,
  REWRITE_TAC[p51_rr] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_NEG THEN
  ASM_SIMP_TAC[]);;

let NS_P55L51_RR_CONST = prove
 (`!B (c:complex->complex).
     (!t. abs t < &1 ==> real(c(Cx t))) ==> p51_rr B (\X:real^1 z. c z)`,
  SIMP_TAC[p51_rr]);;

let NS_P55L51_RR_CX = prove
 (`!B a. p51_rr B (\X:real^1 z:complex. Cx a)`,
  REWRITE_TAC[p51_rr; REAL_CX]);;

let NS_P55L51_RR_XID = prove
 (`!B. p51_rr B (\X:real^1 z:complex. Cx(drop X))`,
  REWRITE_TAC[p51_rr; REAL_CX]);;

let NS_P55L51_RR_FX = prove
 (`!B (Fm:real^1->complex->complex). p51_rr B Fm ==> p51_rr B (p51_fX Fm)`,
  REWRITE_TAC[p51_rr; p51_fX] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_MUL THEN
  ASM_SIMP_TAC[REAL_CX]);;

let NS_P55L51_RR_FM = prove
 (`!B O k (Fm:real^1->complex->complex).
     p51_fcont B O Fm /\ (!t. abs t < &1 ==> Cx t IN O) /\ p51_rr B Fm
     ==> p51_rr B (p51_fM k Fm)`,
  REWRITE_TAC[p51_rr; p51_fM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC REAL_COMPLEX_INTEGRAL THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FM_INTEGRABLE THEN
    MAP_EVERY EXISTS_TAC [`B:real`; `O:complex->bool`] THEN ASM_SIMP_TAC[];
    X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN BETA_TAC THEN MATCH_MP_TAC REAL_MUL THEN
    REWRITE_TAC[REAL_CX] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[NS_P55L51_SCALE_IN_IB]]);;

let NS_P55L51_REAL_CDERIV = prove
 (`!(f:complex->complex) t d.
     &0 < d /\ f complex_differentiable at (Cx t) /\
     (!s. abs(s - t) < d ==> real(f(Cx s)))
     ==> real(complex_derivative f (Cx t))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPEC `at (Cx t) within real` REAL_LIM) THEN
  EXISTS_TAC `\y. ((f:complex->complex) y - f (Cx t)) / (y - Cx t)` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[GSYM HAS_COMPLEX_DERIVATIVE_WITHIN] THEN
    MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_AT_WITHIN THEN
    ASM_REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE];
    REWRITE_TAC[TRIVIAL_LIMIT_WITHIN_REAL; REAL_CX];
    REWRITE_TAC[EVENTUALLY_WITHIN] THEN EXISTS_TAC `d:real` THEN
    ASM_REWRITE_TAC[IN] THEN X_GEN_TAC `y:complex` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o GEN_REWRITE_RULE I [REAL]) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[DIST_CX]) THEN
    MATCH_MP_TAC REAL_DIV THEN CONJ_TAC THEN MATCH_MP_TAC REAL_SUB THEN
    REWRITE_TAC[REAL_CX] THEN CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC]);;

let NS_P55L51_RR_FZ = prove
 (`!B O (Fm:real^1->complex->complex).
     open O /\ (!t. abs t < &1 ==> Cx t IN O) /\ p51_fcont B O Fm /\ p51_rr B Fm
     ==> p51_rr B (p51_fZ Fm)`,
  REWRITE_TAC[p51_rr; p51_fZ; p51_fcont] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NS_P55L51_REAL_CDERIV THEN EXISTS_TAC `&1 - abs t` THEN
  ASM_REWRITE_TAC[REAL_SUB_LT] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `O:complex->bool` THEN ASM_SIMP_TAC[];
    X_GEN_TAC `s:real` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

let NS_P55L51_RR_FD = prove
 (`!B O (Fm:real^1->complex->complex).
     &0 < B /\ (!t. abs t < &1 ==> Cx t IN O) /\ p51_fC (SUC 0) B O Fm /\ p51_rr B Fm
     ==> p51_rr B (p51_fD B Fm)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p51_rr] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`X:real^1`; `t:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `((\x. (Fm:real^1->complex->complex) x (Cx t)) has_vector_derivative
                 p51_fD B Fm X (Cx t)) (at X within interval[vec 0,lift B])`
  ASSUME_TAC THENL
   [UNDISCH_TAC `p51_fC (SUC 0) B O (Fm:real^1->complex->complex)` THEN
    REWRITE_TAC[p51_fC] THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\x. (Fm:real^1->complex->complex) x (Cx t)`;
                 `p51_fD B (Fm:real^1->complex->complex) X (Cx t)`;
                 `X:real^1`; `interval[vec 0:real^1,lift B]`; `2`]
    HAS_VECTOR_DERIVATIVE_LIFT_COMPONENT_WITHIN) THEN
  ASM_REWRITE_TAC[DIMINDEX_2; ARITH] THEN DISCH_TAC THEN
  SUBGOAL_THEN `((\x. lift(((Fm:real^1->complex->complex) x (Cx t))$2)) has_vector_derivative
                 vec 0) (at X within interval[vec 0,lift B])` ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_WITHIN THEN
    MAP_EVERY EXISTS_TAC [`(\x. vec 0):real^1->real^1`; `&1`] THEN
    ASM_REWRITE_TAC[REAL_LT_01; HAS_VECTOR_DERIVATIVE_CONST] THEN
    X_GEN_TAC `y:real^1` THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM LIFT_NUM; LIFT_EQ; GSYM IM_DEF] THEN
    ASM_MESON_TAC[real]; ALL_TAC] THEN
  REWRITE_TAC[real; IM_DEF] THEN
  SUBGOAL_THEN `lift((p51_fD B (Fm:real^1->complex->complex) X (Cx t))$2) = vec 0`
   (fun th -> MP_TAC th THEN REWRITE_TAC[GSYM LIFT_NUM; LIFT_EQ]) THEN
  MATCH_MP_TAC VECTOR_DERIVATIVE_UNIQUE_WITHIN_CLOSED_INTERVAL THEN
  MAP_EVERY EXISTS_TAC
   [`\x. lift(((Fm:real^1->complex->complex) x (Cx t))$2)`; `vec 0:real^1`;
    `lift B`; `X:real^1`] THEN
  ASM_REWRITE_TAC[DROP_VEC; LIFT_DROP]);;

let NS_P55L51_RR_G = prove
 (`!B O (cf:num->real^1->complex->complex) (W:num->real^1->complex->complex).
     open O /\ (!t. abs t < &1 ==> Cx t IN O) /\
     (!i. p51_fcont B O (W i)) /\ (!i. p51_rr B (cf i)) /\ (!i. p51_rr B (W i))
     ==> p51_rr B (p51_Gphi cf W) /\ p51_rr B (p51_Gu cf W) /\ p51_rr B (p51_Gp cf W)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. p51_rr B (p51_fZ ((W:num->real^1->complex->complex) i)) /\
                    p51_rr B (p51_fM 0 (W i)) /\ p51_rr B (p51_fZ (p51_fM 0 (W i)))`
  MP_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `p51_fcont B O (p51_fM 0 ((W:num->real^1->complex->complex) i)) /\
                  p51_rr B (p51_fM 0 (W i))` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[NS_P55L51_FCONT_M] THEN MATCH_MP_TAC NS_P55L51_RR_FM THEN
      EXISTS_TAC `O:complex->bool` THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC NS_P55L51_RR_FZ THEN
    EXISTS_TAC `O:complex->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[p51_rr]) THEN REWRITE_TAC[p51_rr] THEN
  STRIP_TAC THEN REWRITE_TAC[p51_Gphi; p51_Gu; p51_Gp] THEN REPEAT STRIP_TAC THEN
  REPEAT((MATCH_MP_TAC REAL_ADD ORELSE MATCH_MP_TAC REAL_MUL) THEN CONJ_TAC) THEN
  ASM_SIMP_TAC[]);;

let NS_P55L51_RR_K = prove
 (`!B O (cf:num->real^1->complex->complex) sr (W:num->real^1->complex->complex).
     &0 < B /\ open O /\ (!t. abs t < &1 ==> Cx t IN O) /\
     (!i. p51_fcont B O (cf i)) /\ (!i. p51_fcont B O (sr i)) /\ (!i. p51_fcont B O (W i)) /\
     (!i. p51_rr B (cf i)) /\ (!i. p51_rr B (sr i)) /\ (!i. p51_rr B (W i))
     ==> !i. p51_rr B (p51_K cf sr W i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`B:real`; `O:complex->bool`; `cf:num->real^1->complex->complex`;
                `W:num->real^1->complex->complex`] NS_P55L51_RR_G) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`B:real`; `O:complex->bool`; `cf:num->real^1->complex->complex`;
                `sr:num->real^1->complex->complex`; `W:num->real^1->complex->complex`]
    NS_P55L51_FCONT_SRCS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `p51_rr B (\X z. Cx(inv(&2)) * (p51_Gphi cf (W:num->real^1->complex->complex) X z + sr 0 X z)) /\
    p51_rr B (\X z. Cx(inv(&2)) * (p51_Gu cf W X z + sr 1 X z)) /\
    p51_rr B (p51_gP cf sr W)`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[p51_rr]) THEN REWRITE_TAC[p51_rr; p51_gP] THEN
    REPEAT STRIP_TAC THEN
    REPEAT((MATCH_MP_TAC REAL_ADD ORELSE MATCH_MP_TAC REAL_MUL) THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_CX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!g:real^1->complex->complex k. p51_fcont B O g /\ p51_rr B g
       ==> p51_fcont B O (p51_fM k g) /\ p51_rr B (p51_fM k g)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_P55L51_FCONT_M] THEN
    MATCH_MP_TAC NS_P55L51_RR_FM THEN EXISTS_TAC `O:complex->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[p51_gP]) THEN
  GEN_TAC THEN REWRITE_TAC[p51_K] THEN
  REPEAT COND_CASES_TAC THEN REWRITE_TAC[p51_famI] THEN
  MATCH_MP_TAC NS_P55L51_RR_FX THEN ASM_MESON_TAC[]);;

let NS_P55L51_RR_ITER = prove
 (`!B O (cf:num->real^1->complex->complex) sr.
     &0 < B /\ open O /\ (!t. abs t < &1 ==> Cx t IN O) /\
     (!i. p51_fcont B O (cf i)) /\ (!i. p51_fcont B O (sr i)) /\
     (!i. p51_rr B (cf i)) /\ (!i. p51_rr B (sr i))
     ==> !m i. p51_rr B (p51_iter cf sr m i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!m i. p51_fcont B O (p51_iter (cf:num->real^1->complex->complex) sr m i)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC(SPEC `0` NS_P55L51_FC_FCONT) THEN
    MP_TAC(SPECL [`0`; `B:real`; `O:complex->bool`; `cf:num->real^1->complex->complex`;
                  `sr:num->real^1->complex->complex`] NS_P55L51_FC_ITER) THEN
    ASM_REWRITE_TAC[p51_fC] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `p51_fcont B O (\X:real^1 z:complex. Cx(&0)) /\ p51_rr B (\X:real^1 z:complex. Cx(&0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_P55L51_RR_CX] THEN
    MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `\z:complex. Cx(&0)`] NS_P55L51_FCONT_CONST) THEN
    REWRITE_TAC[HOLOMORPHIC_ON_CONST]; ALL_TAC] THEN
  INDUCT_TAC THEN REWRITE_TAC[p51_iter] THEN
  MATCH_MP_TAC NS_P55L51_RR_K THEN EXISTS_TAC `O:complex->bool` THEN ASM_REWRITE_TAC[]);;
let NS_P55L51_VOLTERRA_R = prove
 (`!B r0 O0 abar (cf:num->real^1->complex->complex) sr.
     &0 < B /\ &0 < r0 /\ open O0 /\ p51_cdom r0 SUBSET O0 /\ &0 <= abar /\
     (!i. p51_fam B O0 (cf i)) /\ (!i. p51_fam B O0 (sr i)) /\
     (!i x w. x IN interval[vec 0,lift B] /\ w IN p51_odom r0 ==> norm(cf i x w) <= abar) /\
     (!i. p51_rr B (cf i)) /\ (!i. p51_rr B (sr i))
     ==> ?W:num->real^1->complex->complex.
           (!i. p51_fam B (p51_odom r0) (W i)) /\ (!i. p51_rr B (W i)) /\
           (!z. z IN p51_odom r0
                ==> W 0 (vec 0) z = Cx(&0) /\ W 2 (vec 0) z = Cx(&0) /\ W 4 (vec 0) z = Cx(&0)) /\
           (!X z. X IN interval[vec 0,lift B] /\ z IN p51_odom r0
                  ==> W 1 X z = Cx(drop X) * p51_fD B (W 0) X z /\
                      W 3 X z = Cx(drop X) * p51_fD B (W 2) X z /\
                      Cx(&2) * (Cx(drop X) * p51_fD B (p51_fD B (W 0)) X z +
                                Cx(&2) * p51_fD B (W 0) X z) =
                      p51_Gphi cf W X z + sr 0 X z /\
                      Cx(&2) * (Cx(drop X) * p51_fD B (p51_fD B (W 2)) X z +
                                p51_fD B (W 2) X z) =
                      p51_Gu cf W X z + sr 1 X z /\
                      p51_fD B (W 4) X z = p51_Gp cf W X z + sr 2 X z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`B:real`; `r0:real`; `O0:complex->bool`; `abar:real`;
                `cf:num->real^1->complex->complex`; `sr:num->real^1->complex->complex`]
    NS_P55L51_VOLTERRA) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `W:num->real^1->complex->complex` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `p51_odom r0 SUBSET O0 /\ open(p51_odom r0) /\
                (!t. abs t < &1 ==> Cx t IN p51_odom r0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_P55L51_ODOM_OPEN] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `p51_cdom r0` THEN
      ASM_REWRITE_TAC[NS_P55L51_ODOM_CDOM];
      REPEAT STRIP_TAC THEN MP_TAC(SPECL [`r0:real`; `t:real`] NS_P55L51_REAL_IN_DOM) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`B:real`; `p51_odom r0`; `cf:num->real^1->complex->complex`;
                `sr:num->real^1->complex->complex`] NS_P55L51_RR_ITER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN GEN_TAC THEN
    MATCH_MP_TAC NS_P55L51_FCONT_MONO THEN EXISTS_TAC `O0:complex->bool` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(SPEC `0` NS_P55L51_FC_FCONT) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[p51_fam]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[p51_rr] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `X:real^1`; `t:real`] THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_SERIES THEN
  MAP_EVERY EXISTS_TAC [`\m. p51_iter (cf:num->real^1->complex->complex) sr m i X (Cx t)`;
                        `from 0`] THEN
  ASM_SIMP_TAC[]);;

(* Copied with renamed names from the unit nsr_bridge.ml:
   Frechet differentiability from continuous partial derivatives; that unit
   needs ns_m6_base.ml, which is not loaded here. *)


(* A derivative along a line at a shifted base point is the derivative of  *)
(* the line function at the shifted parameter.                             *)
let NS_P55L51_BR_LINE_SHIFT = prove
 (`!(f:real^N->real) D (y:real^N) e s.
     ((\r. f((y + s % e) + r % e)) has_real_derivative D) (atreal (&0))
     ==> ((\r. f(y + r % e)) has_real_derivative D) (atreal s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\r:real. r - s`; `\r. (f:real^N->real)((y + s % e) + r % e)`;
                 `&1`; `D:real`; `s:real`] REAL_DIFF_CHAIN_ATREAL) THEN
  REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_RID] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REAL_DIFF_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM] THEN X_GEN_TAC `r:real` THEN AP_TERM_TAC THEN
  VECTOR_ARITH_TAC);;

(* Mean value bound along a coordinate segment: the derivative of the     *)
(* line function stays within B of D on the segment from 0 to a.         *)
let NS_P55L51_BR_SEGMENT_BOUND = prove
 (`!(f:real^N->real) (g:real^N->real) (y:real^N) e a D B.
     (!r. r IN real_interval[min (&0) a,max (&0) a]
          ==> ((\r'. f((y + r % e) + r' % e)) has_real_derivative g(y + r % e))
              (atreal (&0)) /\
              abs(g(y + r % e) - D) <= B)
     ==> abs(f(y + a % e) - f y - a * D) <= B * abs a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\r. (f:real^N->real)(y + r % e) - r * D`;
                 `\r. (g:real^N->real)(y + r % e) - D`;
                 `real_interval[min (&0) a,max (&0) a]`; `B:real`]
         REAL_DIFFERENTIABLE_BOUND) THEN
  REWRITE_TAC[IS_REALINTERVAL_INTERVAL] THEN ANTS_TAC THENL
   [X_GEN_TAC `r:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `r:real`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L51_BR_LINE_SHIFT THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`\r:real. r`; `&1`; `D:real`; `r:real`]
             HAS_REAL_DERIVATIVE_RMUL_ATREAL) THEN
      REWRITE_TAC[HAS_REAL_DERIVATIVE_ID; REAL_MUL_LID]];
    DISCH_THEN(MP_TAC o SPECL [`a:real`; `&0`]) THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_LZERO; REAL_SUB_RZERO; VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN
    REAL_ARITH_TAC]);;

(* Zeroing the last active coordinate of h.                              *)
let NS_P55L51_BR_DROP_LAST = prove
 (`!m (h:real^N).
     SUC m <= dimindex(:N) /\
     (!i. SUC m < i /\ i <= dimindex(:N) ==> h$i = &0)
     ==> (!i. m < i /\ i <= dimindex(:N)
              ==> (h - h$(SUC m) % basis(SUC m))$i = &0) /\
         (!k. 1 <= k /\ k <= m ==> (h - h$(SUC m) % basis(SUC m))$k = h$k) /\
         norm(h - h$(SUC m) % basis(SUC m)) <= &2 * norm h /\
         abs(h$(SUC m)) <= norm h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs((h:real^N)$(SUC m)) <= norm h` ASSUME_TAC THENL
   [REWRITE_TAC[COMPONENT_LE_NORM]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `1 <= i` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT; BASIS_COMPONENT] THEN
    ASM_CASES_TAC `i = SUC m` THEN ASM_REWRITE_TAC[] THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_RZERO; REAL_SUB_RZERO] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `k <= dimindex(:N) /\ ~(k = SUC m)` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT; BASIS_COMPONENT] THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC(NORM_ARITH `norm(c:real^N) <= norm h ==> norm(h - c) <= &2 * norm h`) THEN
    REWRITE_TAC[NORM_MUL] THEN
    SUBGOAL_THEN `norm(basis(SUC m):real^N) = &1` SUBST1_TAC THENL
     [MATCH_MP_TAC NORM_BASIS THEN ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[REAL_MUL_RID]]);;

(* The telescoping estimate over the first m coordinates, by induction    *)
(* on m (the vector h has zero coordinates beyond m).                    *)
let NS_P55L51_BR_TELESCOPE = prove
 (`!m (f:real^N->real) (d:num->real^N->real) s x.
     m <= dimindex(:N) /\ open s /\ x IN s /\
     (!k y. 1 <= k /\ k <= dimindex(:N) /\ y IN s
            ==> ((\r. f(y + r % basis k)) has_real_derivative d k y) (atreal (&0))) /\
     (!k. 1 <= k /\ k <= dimindex(:N) ==> (d k) real_continuous (at x))
     ==> !e. &0 < e
             ==> ?del. &0 < del /\
                       !h. norm h < del /\
                           (!i. m < i /\ i <= dimindex(:N) ==> h$i = &0)
                           ==> abs(f(x + h) - f x - sum(1..m) (\k. h$k * d k x))
                               <= e * norm h`,
  INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN
    X_GEN_TAC `h:real^N` THEN STRIP_TAC THEN
    SUBGOAL_THEN `h:real^N = vec 0` SUBST1_TAC THENL
     [REWRITE_TAC[CART_EQ; VEC_COMPONENT] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      SIMP_TAC[VECTOR_ADD_RID; SUM_TRIV_NUMSEG; ARITH; NORM_0] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`f:real^N->real`; `d:num->real^N->real`;
                       `s:real^N->bool`; `x:real^N`] THEN
  STRIP_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`f:real^N->real`; `d:num->real^N->real`;
                                `s:real^N->bool`; `x:real^N`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `e / &4`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih"))) THEN
  SUBGOAL_THEN `(d:num->real^N->real) (SUC m) real_continuous (at x)` MP_TAC THENL
   [FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS1; continuous_at; o_THM; DIST_LIFT] THEN
  DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "cont"))) THEN
  FIRST_ASSUM(MP_TAC o SPEC `x:real^N` o GEN_REWRITE_RULE I [OPEN_CONTAINS_BALL]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `d3:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min (d1 / &2) (min d2 d3 / &3)` THEN
  CONJ_TAC THENL [REWRITE_TAC[REAL_LT_MIN] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `h:real^N` THEN REWRITE_TAC[REAL_LT_MIN] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:num`; `h:real^N`] NS_P55L51_BR_DROP_LAST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `abs((f:real^N->real)(x + (h - h$(SUC m) % basis(SUC m))) - f x -
        sum(1..m) (\k. h$k * (d:num->real^N->real) k x))
    <= e / &2 * norm(h:real^N)`
  ASSUME_TAC THENL
   [REMOVE_THEN "ih" (MP_TAC o SPEC `h - (h:real^N)$(SUC m) % basis(SUC m)`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `sum(1..m) (\k. (h - (h:real^N)$(SUC m) % basis(SUC m))$k *
                     (d:num->real^N->real) k x) =
      sum(1..m) (\k. h$k * d k x)`
    SUBST1_TAC THENL
     [MATCH_MP_TAC SUM_EQ_NUMSEG THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
    MATCH_MP_TAC(REAL_ARITH `x <= e / &4 * (&2 * n) ==> x <= e / &2 * n`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `abs((f:real^N->real)(x + h) - f(x + (h - h$(SUC m) % basis(SUC m))) -
        h$(SUC m) * (d:num->real^N->real) (SUC m) x)
    <= e / &2 * abs((h:real^N)$(SUC m))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `x + h:real^N = (x + (h - h$(SUC m) % basis(SUC m))) +
                                  h$(SUC m) % basis(SUC m)`
    (fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o LAND_CONV o LAND_CONV o RAND_CONV) [th])
    THENL [VECTOR_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_P55L51_BR_SEGMENT_BOUND THEN
    EXISTS_TAC `(d:num->real^N->real) (SUC m)` THEN
    X_GEN_TAC `r:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `norm(((x + (h - (h:real^N)$(SUC m) % basis(SUC m))) + r % basis(SUC m)) - x)
      < min d2 d3`
    ASSUME_TAC THENL
     [REWRITE_TAC[VECTOR_ARITH `((x + y) + z) - x:real^N = y + z`] THEN
      MATCH_MP_TAC REAL_LET_TRANS THEN
      EXISTS_TAC `norm(h - (h:real^N)$(SUC m) % basis(SUC m)) + abs r` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(NORM_ARITH `norm(b:real^N) <= c ==> norm(a + b) <= norm a + c`) THEN
        REWRITE_TAC[NORM_MUL] THEN
        SUBGOAL_THEN `norm(basis(SUC m):real^N) = &1` SUBST1_TAC THENL
         [MATCH_MP_TAC NORM_BASIS THEN ASM_ARITH_TAC; ALL_TAC] THEN
        REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `abs r <= abs((h:real^N)$(SUC m))` MP_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_ASSUM MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
       [ARITH_TAC; ASM_REWRITE_TAC[]; ALL_TAC] THEN
      FIRST_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET]) THEN
      REWRITE_TAC[IN_BALL; dist] THEN ONCE_REWRITE_TAC[NORM_SUB] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_IMP_LE THEN USE_THEN "cont" MATCH_MP_TAC THEN
    REWRITE_TAC[dist] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `e / &2 * abs((h:real^N)$(SUC m)) <= e / &2 * norm h` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[SUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC m`] THEN
  MATCH_MP_TAC(REAL_ARITH
   `!a e2. abs(a - b - c) <= e / &2 * n /\ abs(fh - a - hd) <= e2 /\ e2 <= e / &2 * n
         ==> abs(fh - b - (c + hd)) <= e * n`) THEN
  EXISTS_TAC `(f:real^N->real)(x + (h - h$(SUC m) % basis(SUC m)))` THEN
  EXISTS_TAC `e / &2 * abs((h:real^N)$(SUC m))` THEN
  ASM_REWRITE_TAC[]);;

(* B1.                                                                    *)
let NS_P55L51_C1_FROM_PARTIALS = prove
 (`!(f:real^N->real) (d:num->real^N->real) s.
     open s /\
     (!k x. 1 <= k /\ k <= dimindex(:N) /\ x IN s
            ==> ((\r. f(x + r % basis k)) has_real_derivative d k x) (atreal (&0))) /\
     (!k x. 1 <= k /\ k <= dimindex(:N) /\ x IN s ==> (d k) real_continuous (at x))
     ==> !x. x IN s
             ==> ((\y. lift(f y)) has_derivative
                  (\h. lift(sum(1..dimindex(:N)) (\k. h$k * d k x)))) (at x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:real^N` THEN DISCH_TAC THEN
  REWRITE_TAC[HAS_DERIVATIVE_AT_ALT] THEN CONJ_TAC THENL
   [REWRITE_TAC[linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
    REWRITE_TAC[REAL_ADD_RDISTRIB; SUM_ADD_NUMSEG; GSYM REAL_MUL_ASSOC; SUM_LMUL;
                LIFT_ADD; LIFT_CMUL];
    ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`dimindex(:N)`; `f:real^N->real`; `d:num->real^N->real`;
                 `s:real^N->bool`; `x:real^N`] NS_P55L51_BR_TELESCOPE) THEN
  ASM_SIMP_TAC[LE_REFL] THEN
  DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `del:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real^N` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y - x:real^N`) THEN
  ASM_REWRITE_TAC[VECTOR_ARITH `x + (y - x):real^N = y`] THEN
  ANTS_TAC THENL [REPEAT STRIP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM LIFT_SUB; NORM_LIFT]);;

(* ------------------------------------------------------------------------- *)
(* Real slices of a family: w = (X, eta) maps to Re F(X)(eta); family        *)
(* derivatives along lists of indices (1: X-derivative, 2: eta-derivative).  *)
(* ------------------------------------------------------------------------- *)

let p51_DL = define
 `(!B (Fm:real^1->complex->complex). p51_DL B [] Fm = Fm) /\
  (!B i l (Fm:real^1->complex->complex).
     p51_DL B (CONS i l) Fm =
       if i = 1 then p51_fD B (p51_DL B l Fm) else p51_fZ (p51_DL B l Fm))`;;

let p51_sl = new_definition
 `p51_sl (Fm:real^1->complex->complex) (w:real^2) = lift(Re(Fm (lift(w$1)) (Cx(w$2))))`;;

let p51_slab = new_definition
 `p51_slab B (O:complex->bool) = {y:real^2 | &0 < y$1 /\ y$1 < B /\ Cx(y$2) IN O}`;;

let NS_P55L51_DL_APPEND = prove
 (`!l m B (Fm:real^1->complex->complex).
     p51_DL B (APPEND l m) Fm = p51_DL B l (p51_DL B m Fm)`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[APPEND; p51_DL]);;

let NS_P55L51_FAM_FZ = prove
 (`!B O (Fm:real^1->complex->complex).
     &0 < B /\ open O /\ p51_fam B O Fm ==> p51_fam B O (p51_fZ Fm)`,
  REWRITE_TAC[p51_fam] THEN MESON_TAC[NS_P55L51_FC_Z]);;

let NS_P55L51_FAM_DL = prove
 (`!l B O (Fm:real^1->complex->complex).
     &0 < B /\ open O /\ p51_fam B O Fm ==> p51_fam B O (p51_DL B l Fm)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[p51_DL] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `p51_fam B O (p51_DL B t (Fm:real^1->complex->complex))` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  COND_CASES_TAC THEN ASM_MESON_TAC[NS_P55L51_FAM_FD; NS_P55L51_FAM_FZ]);;

let NS_P55L51_RR_DL = prove
 (`!l B O (Fm:real^1->complex->complex).
     &0 < B /\ open O /\ (!s. abs s < &1 ==> Cx s IN O) /\
     p51_fam B O Fm /\ p51_rr B Fm
     ==> p51_rr B (p51_DL B l Fm)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[p51_DL] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `p51_fam B O (p51_DL B t (Fm:real^1->complex->complex)) /\
                p51_rr B (p51_DL B t Fm)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_P55L51_FAM_DL]; ALL_TAC] THEN
  COND_CASES_TAC THENL
   [MATCH_MP_TAC NS_P55L51_RR_FD THEN EXISTS_TAC `O:complex->bool` THEN
    RULE_ASSUM_TAC(REWRITE_RULE[p51_fam]) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_P55L51_RR_FZ THEN EXISTS_TAC `O:complex->bool` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC(SPEC `0` NS_P55L51_FC_FCONT) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[p51_fam]) THEN ASM_REWRITE_TAC[]]);;

let NS_P55L51_HRD_X = prove
 (`!(g:real^1->complex) d a.
     (g has_vector_derivative d) (at (lift a))
     ==> ((\r. Re(g(lift(a + r)))) has_real_derivative Re d) (atreal (&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HAS_REAL_VECTOR_DERIVATIVE_AT] THEN
  SUBGOAL_THEN `(lift o (\r. Re((g:real^1->complex)(lift(a + r)))) o drop) =
                (\x. lift(Re(g x))) o (\u:real^1. lift a + u)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_ADD; LIFT_DROP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\u:real^1. lift a + u`; `\x:real^1. lift(Re((g:real^1->complex) x))`;
                 `vec 1:real^1`; `lift(Re d)`; `lift(&0)`] VECTOR_DIFF_CHAIN_AT) THEN
  REWRITE_TAC[DROP_VEC; VECTOR_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`\u:real^1. lift a`; `vec 0:real^1`; `\u:real^1. u`; `vec 1:real^1`;
                   `at (lift(&0))`] HAS_VECTOR_DERIVATIVE_ADD) THEN
    REWRITE_TAC[HAS_VECTOR_DERIVATIVE_CONST; HAS_VECTOR_DERIVATIVE_ID; VECTOR_ADD_LID];
    REWRITE_TAC[LIFT_NUM; VECTOR_ADD_RID; RE_DEF] THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_LIFT_COMPONENT_AT THEN
    ASM_REWRITE_TAC[DIMINDEX_2; ARITH]]);;

let NS_P55L51_HRD_Z = prove
 (`!(f:complex->complex) f' b.
     (f has_complex_derivative f') (at (Cx b))
     ==> ((\r. Re(f(Cx(b + r)))) has_real_derivative Re f') (atreal (&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:real^1. (f:complex->complex)(Cx(drop x))`; `f':complex`; `b:real`]
    NS_P55L51_HRD_X) THEN
  REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(INST [`lift b`,`a:real^1`] HAS_VECTOR_DERIVATIVE_REAL_COMPLEX) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_P55L51_CX2_LINEAR = prove
 (`linear (\y:real^2. Cx(y$2))`,
  REWRITE_TAC[linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; CX_ADD; CX_MUL;
              COMPLEX_CMUL]);;

let NS_P55L51_SLAB_OPEN = prove
 (`!B O. open O ==> open(p51_slab B O)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `p51_slab B O = {y:real^2 | y$1 > &0} INTER {y:real^2 | y$1 < B} INTER
                               {y:real^2 | (\y. Cx(y$2)) y IN O}` SUBST1_TAC THENL
   [REWRITE_TAC[p51_slab; EXTENSION; IN_INTER; IN_ELIM_THM; real_gt]; ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
  REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN ASM_REWRITE_TAC[] THEN
  GEN_TAC THEN MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN
  REWRITE_TAC[NS_P55L51_CX2_LINEAR]);;

let NS_P55L51_VD_INTERIOR = prove
 (`!(g:real^1->complex) d B x.
     (g has_vector_derivative d) (at x within interval[vec 0,lift B]) /\
     &0 < drop x /\ drop x < B
     ==> (g has_vector_derivative d) (at x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[has_vector_derivative] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real^1->complex`; `\h:real^1. drop h % (d:complex)`; `x:real^1`;
                 `interval(vec 0:real^1,lift B)`] HAS_DERIVATIVE_WITHIN_OPEN) THEN
  REWRITE_TAC[OPEN_INTERVAL; IN_INTERVAL_1; DROP_VEC; LIFT_DROP] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC HAS_DERIVATIVE_WITHIN_SUBSET THEN
  EXISTS_TAC `interval[vec 0:real^1,lift B]` THEN
  ASM_REWRITE_TAC[INTERVAL_OPEN_SUBSET_CLOSED]);;

let NS_P55L51_SL_CONT = prove
 (`!B O (H:real^1->complex->complex) y.
     open O /\ p51_fcont B O H /\ y IN p51_slab B O
     ==> (\y. Re(H (lift(y$1)) (Cx(y$2)))) real_continuous (at y)`,
  REWRITE_TAC[p51_fcont; p51_slab; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS1] THEN
  SUBGOAL_THEN `(lift o (\y:real^2. Re((H:real^1->complex->complex) (lift(y$1)) (Cx(y$2))))) =
                (\p:real^(1,2)finite_sum. lift(Re(H (fstcart p) (sndcart p)))) o
                (\y:real^2. pastecart (lift(y$1)) (Cx(y$2)))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_AT_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN MATCH_MP_TAC LINEAR_PASTECART THEN
    REWRITE_TAC[LINEAR_LIFT_COMPONENT; NS_P55L51_CX2_LINEAR];
    MATCH_MP_TAC CONTINUOUS_ON_INTERIOR THEN
    EXISTS_TAC `interval[vec 0:real^1,lift B] PCROSS (O:complex->bool)` THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `(\p:real^(1,2)finite_sum.
                       lift(Re((H:real^1->complex->complex) (fstcart p) (sndcart p)))) =
                    (\z. lift(Re z)) o (\p. H (fstcart p) (sndcart p))` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
      REWRITE_TAC[linear; RE_ADD; RE_MUL_CX; LIFT_ADD; LIFT_CMUL; COMPLEX_CMUL];
      REWRITE_TAC[INTERIOR_PCROSS; INTERIOR_INTERVAL] THEN
      ASM_SIMP_TAC[INTERIOR_OPEN; PASTECART_IN_PCROSS; IN_INTERVAL_1; DROP_VEC; LIFT_DROP]]]);;
let NS_P55L51_SL_HASDER = prove
 (`!B O (G:real^1->complex->complex) w.
     &0 < B /\ open O /\ p51_fam B O G /\ w IN p51_slab B O
     ==> (p51_sl G has_derivative
          (\v. vsum(1..dimindex(:2))
                (\i. v$i % p51_sl (if i = 1 then p51_fD B G else p51_fZ G) w))) (at w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`B:real`; `O:complex->bool`; `G:real^1->complex->complex`]
    NS_P55L51_FAM_FD) THEN
  MP_TAC(SPECL [`B:real`; `O:complex->bool`; `G:real^1->complex->complex`]
    NS_P55L51_FAM_FZ) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `p51_fcont B O (p51_fD B (G:real^1->complex->complex)) /\
                p51_fcont B O (p51_fZ G) /\ p51_fcont B O G` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC(SPEC `0` NS_P55L51_FC_FCONT) THEN
    RULE_ASSUM_TAC(REWRITE_RULE[p51_fam]) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!X. X IN interval[vec 0,lift B]
                    ==> (G:real^1->complex->complex) X holomorphic_on O`
  ASSUME_TAC THENL
   [UNDISCH_TAC `p51_fcont B O (G:real^1->complex->complex)` THEN
    SIMP_TAC[p51_fcont]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\y:real^2. Re((G:real^1->complex->complex) (lift(y$1)) (Cx(y$2)))`;
                 `\k (y:real^2). drop(p51_sl (if k = 1 then p51_fD B G
                                              else p51_fZ (G:real^1->complex->complex)) y)`;
                 `p51_slab B O`] NS_P55L51_C1_FROM_PARTIALS) THEN
  ASM_SIMP_TAC[NS_P55L51_SLAB_OPEN; DIMINDEX_2] THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MAP_EVERY X_GEN_TAC [`k:num`; `y:real^2`] THEN STRIP_TAC THEN
    UNDISCH_TAC `(y:real^2) IN p51_slab B O` THEN
    REWRITE_TAC[p51_slab; IN_ELIM_THM] THEN STRIP_TAC THEN
    (SUBGOAL_THEN `lift((y:real^2)$1) IN interval[vec 0,lift B]` ASSUME_TAC THENL
     [REWRITE_TAC[NS_P55L51_IN_IB; LIFT_DROP] THEN ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
    (SUBGOAL_THEN `k = 1 \/ k = 2` MP_TAC THENL
      [ASM_ARITH_TAC; ALL_TAC]) THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ARITH] THENL
     [SIMP_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; BASIS_COMPONENT; DIMINDEX_2;
               ARITH; REAL_MUL_RID; REAL_MUL_RZERO; REAL_ADD_RID; p51_sl; LIFT_DROP] THEN
      MP_TAC(ISPECL [`\x:real^1. (G:real^1->complex->complex) x (Cx((y:real^2)$2))`;
                     `p51_fD B (G:real^1->complex->complex) (lift((y:real^2)$1)) (Cx(y$2))`;
                     `(y:real^2)$1`] NS_P55L51_HRD_X) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC NS_P55L51_VD_INTERIOR THEN EXISTS_TAC `B:real` THEN
      ASM_SIMP_TAC[LIFT_DROP; NS_P55L51_IN_IB] THEN ASM_REAL_ARITH_TAC;
      SIMP_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; BASIS_COMPONENT; DIMINDEX_2;
               ARITH; REAL_MUL_RID; REAL_MUL_RZERO; REAL_ADD_RID; p51_sl; LIFT_DROP] THEN
      REWRITE_TAC[p51_fZ] THEN MATCH_MP_TAC NS_P55L51_HRD_Z THEN
      REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
      EXISTS_TAC `O:complex->bool` THEN ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[NS_P55L51_IN_IB; LIFT_DROP] THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[p51_sl; LIFT_DROP] THEN MATCH_MP_TAC NS_P55L51_SL_CONT THEN
      MAP_EVERY EXISTS_TAC [`B:real`; `O:complex->bool`] THEN
      ASM_REWRITE_TAC[p51_slab; IN_ELIM_THM; ETA_AX];
      REWRITE_TAC[p51_sl; LIFT_DROP] THEN MATCH_MP_TAC NS_P55L51_SL_CONT THEN
      MAP_EVERY EXISTS_TAC [`B:real`; `O:complex->bool`] THEN
      ASM_REWRITE_TAC[p51_slab; IN_ELIM_THM; ETA_AX]];
    DISCH_THEN(MP_TAC o SPEC `w:real^2`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC EQ_IMP THEN REWRITE_TAC[DIMINDEX_2] THEN
    AP_THM_TAC THEN BINOP_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; p51_sl; LIFT_SUM; o_DEF; LIFT_CMUL; LIFT_DROP]]);;

let NS_P55L51_SL_SMOOTH = prove
 (`!B O (G:real^1->complex->complex).
     &0 < B /\ open O /\ p51_fam B O G
     ==> (!l. ALL (\i. 1 <= i /\ i <= dimindex(:2)) l
              ==> smooth_map_on (p51_slab B O) (p51_sl (p51_DL B l G))) /\
         (!l x. ALL (\i. 1 <= i /\ i <= dimindex(:2)) l /\ x IN p51_slab B O
                ==> iterated_partial l (p51_sl G) x = p51_sl (p51_DL B l G) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p51_slab B O`; `\l. p51_sl (p51_DL B l (G:real^1->complex->complex))`]
    SMOOTH_MAP_ON_PARTIAL_FAMILY) THEN
  MP_TAC(ISPECL [`p51_slab B O`; `\l. p51_sl (p51_DL B l (G:real^1->complex->complex))`]
    SMOOTH_MAP_ON_PARTIAL_FAMILY_ITERATED) THEN
  SUBGOAL_THEN `open(p51_slab B O) /\
     (!l x. ALL (\i. 1 <= i /\ i <= dimindex(:2)) l /\ x IN p51_slab B O
            ==> (p51_sl (p51_DL B l (G:real^1->complex->complex)) has_derivative
                 (\v. vsum(1..dimindex(:2)) (\i. v$i % p51_sl (p51_DL B (CONS i l) G) x)))
                (at x))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_P55L51_SLAB_OPEN] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[p51_DL] THEN MATCH_MP_TAC NS_P55L51_SL_HASDER THEN
    EXISTS_TAC `O:complex->bool` THEN ASM_SIMP_TAC[NS_P55L51_FAM_DL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`l:num list`; `[]:num list`; `x:real^2`]) THEN
    ASM_REWRITE_TAC[ALL; APPEND_NIL; p51_DL]]);;

(* ------------------------------------------------------------------------- *)
(* Derivative identities for families.                                       *)
(* ------------------------------------------------------------------------- *)

let NS_P55L51_FD_ADD = prove
 (`!B O (Fm:real^1->complex->complex) Gm X z.
     &0 < B /\ p51_fC (SUC 0) B O Fm /\ p51_fC (SUC 0) B O Gm /\
     X IN interval[vec 0,lift B] /\ z IN O
     ==> p51_fD B (\X z. Fm X z + Gm X z) X z = p51_fD B Fm X z + p51_fD B Gm X z`,
  REWRITE_TAC[p51_fC] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_FD_UNIQUE THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD THEN ASM_SIMP_TAC[]);;

let NS_P55L51_FD_MUL = prove
 (`!B O (Fm:real^1->complex->complex) Gm X z.
     &0 < B /\ p51_fC (SUC 0) B O Fm /\ p51_fC (SUC 0) B O Gm /\
     X IN interval[vec 0,lift B] /\ z IN O
     ==> p51_fD B (\X z. Fm X z * Gm X z) X z =
         Fm X z * p51_fD B Gm X z + p51_fD B Fm X z * Gm X z`,
  REWRITE_TAC[p51_fC] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_FD_UNIQUE THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`( * ):complex->complex->complex`;
                 `\x. (Fm:real^1->complex->complex) x z`;
                 `\x. (Gm:real^1->complex->complex) x z`;
                 `p51_fD B (Fm:real^1->complex->complex) X z`;
                 `p51_fD B (Gm:real^1->complex->complex) X z`;
                 `X:real^1`; `interval[vec 0:real^1,lift B]`]
    HAS_VECTOR_DERIVATIVE_BILINEAR_WITHIN) THEN
  ASM_SIMP_TAC[BILINEAR_COMPLEX_MUL]);;

let NS_P55L51_FD_CONST = prove
 (`!B (c:complex->complex) X z.
     &0 < B /\ X IN interval[vec 0,lift B]
     ==> p51_fD B (\X:real^1 z. c z) X z = Cx(&0)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_FD_UNIQUE THEN
  ASM_REWRITE_TAC[GSYM COMPLEX_VEC_0; HAS_VECTOR_DERIVATIVE_CONST]);;

let NS_P55L51_FD_XID = prove
 (`!B X z. &0 < B /\ X IN interval[vec 0,lift B]
           ==> p51_fD B (\X:real^1 z:complex. Cx(drop X)) X z = Cx(&1)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_FD_UNIQUE THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
  REWRITE_TAC[has_vector_derivative] THEN
  SUBGOAL_THEN `(\x:real^1. drop x % Cx(&1)) = (\x. Cx(drop x))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; COMPLEX_CMUL; COMPLEX_MUL_RID]; ALL_TAC] THEN
  MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
  REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; CX_ADD; CX_MUL; COMPLEX_CMUL]);;

let NS_P55L51_FZ_MUL = prove
 (`!B O (Fm:real^1->complex->complex) Gm X z.
     open O /\ p51_fcont B O Fm /\ p51_fcont B O Gm /\
     X IN interval[vec 0,lift B] /\ z IN O
     ==> p51_fZ (\X z. Fm X z * Gm X z) X z =
         Fm X z * p51_fZ Gm X z + p51_fZ Fm X z * Gm X z`,
  REWRITE_TAC[p51_fcont; p51_fZ] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_MUL_AT THEN
  REWRITE_TAC[ETA_AX; HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
  CONJ_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
  EXISTS_TAC `O:complex->bool` THEN ASM_SIMP_TAC[]);;

let NS_P55L51_FZ_ADD2 = prove
 (`!B O (Fm:real^1->complex->complex) Gm X z.
     open O /\ p51_fcont B O Fm /\ p51_fcont B O Gm /\
     X IN interval[vec 0,lift B] /\ z IN O
     ==> p51_fZ (\X z. Fm X z + Gm X z) X z = p51_fZ Fm X z + p51_fZ Gm X z`,
  REWRITE_TAC[p51_fcont; p51_fZ] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
  MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_ADD THEN
  REWRITE_TAC[ETA_AX; HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
  CONJ_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
  EXISTS_TAC `O:complex->bool` THEN ASM_SIMP_TAC[]);;

let NS_P55L51_FZ_CONST = prove
 (`!(c:complex->complex) X z. p51_fZ (\X:real^1 z. c z) X z = complex_derivative c z`,
  REWRITE_TAC[p51_fZ; ETA_AX]);;

let NS_P55L51_FM_ETA = prove
 (`!k (Fm:real^1->complex->complex) X.
     p51_fM k Fm X =
     (\w. integral (interval[vec 0,vec 1]) (\t. Cx(drop t pow k) * Fm (drop t % X) w))`,
  REWRITE_TAC[FUN_EQ_THM; p51_fM]);;

let NS_P55L51_FZ_M = prove
 (`!B O k (Fm:real^1->complex->complex) X z.
     open O /\ p51_fcont B O Fm /\ X IN interval[vec 0,lift B] /\ z IN O
     ==> p51_fZ (p51_fM k Fm) X z = p51_fM k (p51_fZ Fm) X z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_fZ; NS_P55L51_FM_ETA] THEN
  MP_TAC(ISPECL
   [`\(t:real^1) (w:complex). Cx(drop t pow k) * (Fm:real^1->complex->complex) (drop t % X) w`;
    `vec 0:real^1`; `vec 1:real^1`; `O:complex->bool`] NS_P55L51_HOLO_PARAM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\p:real^(1,2)finite_sum.
           Cx(drop(fstcart p) pow k) *
           (Fm:real^1->complex->complex) (drop(fstcart p) % X) (sndcart p)) =
        (\q:real^((1,2)finite_sum,1)finite_sum.
           Cx(drop(sndcart q) pow k) *
           Fm (drop(sndcart q) % fstcart(fstcart q)) (sndcart(fstcart q))) o
        (\p. pastecart (pastecart X (sndcart p)) (fstcart p))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN CONJ_TAC THENL
         [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
          SIMP_TAC[CONTINUOUS_ON_CONST; LINEAR_CONTINUOUS_ON; LINEAR_SNDCART];
          SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_FSTCART; ETA_AX]];
        MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
        EXISTS_TAC `(interval[vec 0,lift B] PCROSS (O:complex->bool)) PCROSS
                    interval[vec 0:real^1,vec 1]` THEN
        ASM_SIMP_TAC[NS_P55L51_FCONT_SCALE_JOINT] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_PCROSS; PASTECART_IN_PCROSS;
                    FSTCART_PASTECART; SNDCART_PASTECART] THEN
        ASM_SIMP_TAC[]];
      X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST; ETA_AX] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[p51_fcont]) THEN
      ASM_MESON_TAC[NS_P55L51_SCALE_IN_IB]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `z:complex` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC INTEGRAL_EQ THEN
  X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC COMPLEX_DERIVATIVE_LMUL THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
  EXISTS_TAC `O:complex->bool` THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[p51_fcont]) THEN
  ASM_MESON_TAC[NS_P55L51_SCALE_IN_IB]);;
(* ------------------------------------------------------------------------- *)
(* The representation calculus: a real profile f represented on the strip  *)
(* 0 <= X <= c, abs eta < 1 by a family F, with all partial derivatives.     *)
(* ------------------------------------------------------------------------- *)

let p51_strip = new_definition
 `p51_strip c = {w:real^2 | &0 <= w$1 /\ w$1 <= c /\ abs(w$2) < &1}`;;

let p51_setup = new_definition
 `p51_setup h B (O:complex->bool) c (V:real^2->bool) <=>
    &0 <= h /\ h < &1 / &100 /\ &0 < c /\ c < B /\
    open O /\ (!t. abs t < &1 ==> Cx t IN O) /\ (!z. z IN O ==> norm z < &2) /\
    open V /\ p51_strip c SUBSET V /\ (!w. w IN V ==> abs(w$2) < &1) /\
    (!w s. w IN V /\ s IN real_interval[&0,&1] ==> vector[s * w$1; w$2]:real^2 IN V)`;;

let p51_rep0 = new_definition
 `p51_rep0 c (f:real^2->real^1) (Fm:real^1->complex->complex) <=>
    !w. w IN p51_strip c
        ==> f w = lift(Re(Fm (lift(w$1)) (Cx(w$2)))) /\ real(Fm (lift(w$1)) (Cx(w$2)))`;;

let p51_repk = define
 `(!B c (f:real^2->real^1) (Fm:real^1->complex->complex).
     p51_repk B c 0 f Fm <=> p51_rep0 c f Fm) /\
  (!B c k (f:real^2->real^1) (Fm:real^1->complex->complex).
     p51_repk B c (SUC k) f Fm <=>
     p51_rep0 c f Fm /\
     p51_repk B c k (partial_derivative 1 f) (p51_fD B Fm) /\
     p51_repk B c k (partial_derivative 2 f) (p51_fZ Fm))`;;

let p51_rep = new_definition
 `p51_rep B (O:complex->bool) c (V:real^2->bool) (f:real^2->real^1)
          (Fm:real^1->complex->complex) <=>
    smooth_map_on V f /\ p51_fam B O Fm /\ !k. p51_repk B c k f Fm`;;

let NS_P55L51_STRIP_PTS = prove
 (`!h B O c V (w:real^2).
     p51_setup h B O c V /\ w IN p51_strip c
     ==> w IN V /\ lift(w$1) IN interval[vec 0,lift B] /\ Cx(w$2) IN O`,
  REWRITE_TAC[p51_setup] THEN REPEAT STRIP_TAC THENL
   [ASM SET_TAC[];
    UNDISCH_TAC `(w:real^2) IN p51_strip c` THEN
    REWRITE_TAC[p51_strip; IN_ELIM_THM; NS_P55L51_IN_IB; LIFT_DROP] THEN ASM_REAL_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN UNDISCH_TAC `(w:real^2) IN p51_strip c` THEN
    REWRITE_TAC[p51_strip; IN_ELIM_THM] THEN REAL_ARITH_TAC]);;

let NS_P55L51_SETUP_B = prove
 (`!h B O c V. p51_setup h B O c V ==> &0 < B /\ open O /\ open V`,
  REWRITE_TAC[p51_setup] THEN REPEAT STRIP_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
  ASM_REAL_ARITH_TAC);;

let NS_P55L51_FAM_ADD = prove
 (`!B O (Fm:real^1->complex->complex) Gm.
     &0 < B /\ p51_fam B O Fm /\ p51_fam B O Gm ==> p51_fam B O (\X z. Fm X z + Gm X z)`,
  SIMP_TAC[p51_fam; NS_P55L51_FC_ADD]);;

let NS_P55L51_FAM_MUL = prove
 (`!B O (Fm:real^1->complex->complex) Gm.
     &0 < B /\ p51_fam B O Fm /\ p51_fam B O Gm ==> p51_fam B O (\X z. Fm X z * Gm X z)`,
  SIMP_TAC[p51_fam; NS_P55L51_FC_MUL]);;

let NS_P55L51_FAM_CONST = prove
 (`!B O (c:complex->complex). &0 < B /\ c holomorphic_on O ==> p51_fam B O (\X:real^1 z. c z)`,
  SIMP_TAC[p51_fam; NS_P55L51_FC_CONST]);;

let NS_P55L51_FAM_XID = prove
 (`!B O. &0 < B ==> p51_fam B O (\X:real^1 z:complex. Cx(drop X))`,
  SIMP_TAC[p51_fam; NS_P55L51_FC_XID]);;

let NS_P55L51_FAM_FCONT = prove
 (`!B O (Fm:real^1->complex->complex). p51_fam B O Fm ==> p51_fcont B O Fm`,
  REWRITE_TAC[p51_fam] THEN MESON_TAC[NS_P55L51_FC_FCONT]);;

let NS_P55L51_FAM_C1 = prove
 (`!B O (Fm:real^1->complex->complex). p51_fam B O Fm ==> p51_fC (SUC 0) B O Fm`,
  SIMP_TAC[p51_fam]);;

let NS_P55L51_REPK_MONO = prove
 (`!k B c (f:real^2->real^1) (Fm:real^1->complex->complex).
     p51_repk B c (SUC k) f Fm ==> p51_repk B c k f Fm`,
  INDUCT_TAC THENL [SIMP_TAC[p51_repk]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[p51_repk] THEN ASM_MESON_TAC[]);;

let NS_P55L51_REPK_0 = prove
 (`!k B c (f:real^2->real^1) (Fm:real^1->complex->complex).
     p51_repk B c k f Fm ==> p51_rep0 c f Fm`,
  INDUCT_TAC THEN SIMP_TAC[p51_repk]);;

let NS_P55L51_REP0_EQ = prove
 (`!h B O c V (f:real^2->real^1) g (Fm:real^1->complex->complex) Gm.
     p51_setup h B O c V /\
     (!w. w IN V ==> f w = g w) /\
     (!X z. X IN interval[vec 0,lift B] /\ z IN O ==> Fm X z = Gm X z) /\
     p51_rep0 c f Fm
     ==> p51_rep0 c g Gm`,
  REWRITE_TAC[p51_rep0] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `B:real`; `O:complex->bool`; `c:real`; `V:real^2->bool`;
                `w:real^2`] NS_P55L51_STRIP_PTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:real^2`) THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[] THEN MESON_TAC[]);;

let NS_P55L51_REPK_EQ = prove
 (`!k h B O c V (f:real^2->real^1) g (Fm:real^1->complex->complex) Gm.
     p51_setup h B O c V /\
     (!w. w IN V ==> f w = g w) /\
     (!X z. X IN interval[vec 0,lift B] /\ z IN O ==> Fm X z = Gm X z) /\
     p51_repk B c k f Fm
     ==> p51_repk B c k g Gm`,
  INDUCT_TAC THENL
   [REWRITE_TAC[p51_repk] THEN MESON_TAC[NS_P55L51_REP0_EQ]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[p51_repk] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55L51_SETUP_B) THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L51_REP0_EQ THEN
    MAP_EVERY EXISTS_TAC [`h:real`; `B:real`; `O:complex->bool`; `V:real^2->bool`;
                          `f:real^2->real^1`; `Fm:real^1->complex->complex`] THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`h:real`; `O:complex->bool`; `V:real^2->bool`;
                          `partial_derivative 1 (f:real^2->real^1)`;
                          `p51_fD B (Fm:real^1->complex->complex)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
      EXISTS_TAC `V:real^2->bool` THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_FD_EQ THEN ASM_SIMP_TAC[]];
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY EXISTS_TAC [`h:real`; `O:complex->bool`; `V:real^2->bool`;
                          `partial_derivative 2 (f:real^2->real^1)`;
                          `p51_fZ (Fm:real^1->complex->complex)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
      EXISTS_TAC `V:real^2->bool` THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_FZ_CONG THEN
      EXISTS_TAC `O:complex->bool` THEN ASM_SIMP_TAC[]]]);;
let NS_P55L51_RE_MUL_REAL = prove
 (`!x y. real x ==> Re(x * y) = Re x * Re y`,
  SIMP_TAC[real; complex_mul; RE; REAL_MUL_LZERO; REAL_SUB_RZERO]);;

let NS_P55L51_REP0_ADD = prove
 (`!c (f:real^2->real^1) g (Fm:real^1->complex->complex) Gm.
     p51_rep0 c f Fm /\ p51_rep0 c g Gm ==> p51_rep0 c (\w. f w + g w) (\X z. Fm X z + Gm X z)`,
  REWRITE_TAC[p51_rep0] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `w:real^2`)) THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_ADD; RE_ADD; LIFT_ADD]);;

let NS_P55L51_REP0_MUL = prove
 (`!c (f:real^2->real^1) g (Fm:real^1->complex->complex) Gm.
     p51_rep0 c f Fm /\ p51_rep0 c g Gm
     ==> p51_rep0 c (\w. drop(f w) % g w) (\X z. Fm X z * Gm X z)`,
  REWRITE_TAC[p51_rep0] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `w:real^2`)) THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_MUL; NS_P55L51_RE_MUL_REAL; LIFT_DROP] THEN
  REWRITE_TAC[LIFT_CMUL]);;

let NS_P55L51_REPK_ADD = prove
 (`!k h B O c V (f:real^2->real^1) g (Fm:real^1->complex->complex) Gm.
     p51_setup h B O c V /\ smooth_map_on V f /\ smooth_map_on V g /\
     p51_fam B O Fm /\ p51_fam B O Gm /\
     p51_repk B c k f Fm /\ p51_repk B c k g Gm
     ==> p51_repk B c k (\w. f w + g w) (\X z. Fm X z + Gm X z)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[p51_repk] THEN MESON_TAC[NS_P55L51_REP0_ADD]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[p51_repk] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55L51_SETUP_B) THEN
  ASM_SIMP_TAC[NS_P55L51_REP0_ADD] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L51_REPK_EQ THEN
    MAP_EVERY EXISTS_TAC
     [`h:real`; `O:complex->bool`; `V:real^2->bool`;
      `\w. partial_derivative 1 (f:real^2->real^1) w + partial_derivative 1 g w`;
      `\X z. p51_fD B (Fm:real^1->complex->complex) X z + p51_fD B Gm X z`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_ADD THEN
      ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE];
      REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_P55L51_FD_ADD THEN
      EXISTS_TAC `O:complex->bool` THEN ASM_SIMP_TAC[NS_P55L51_FAM_C1];
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`h:real`; `O:complex->bool`; `V:real^2->bool`] THEN
      ASM_SIMP_TAC[ETA_AX; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; NS_P55L51_FAM_FD]];
    MATCH_MP_TAC NS_P55L51_REPK_EQ THEN
    MAP_EVERY EXISTS_TAC
     [`h:real`; `O:complex->bool`; `V:real^2->bool`;
      `\w. partial_derivative 2 (f:real^2->real^1) w + partial_derivative 2 g w`;
      `\X z. p51_fZ (Fm:real^1->complex->complex) X z + p51_fZ Gm X z`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_ADD THEN
      ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE];
      REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_P55L51_FZ_ADD2 THEN
      MAP_EVERY EXISTS_TAC [`B:real`; `O:complex->bool`] THEN
      ASM_SIMP_TAC[NS_P55L51_FAM_FCONT];
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`h:real`; `O:complex->bool`; `V:real^2->bool`] THEN
      ASM_SIMP_TAC[ETA_AX; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; NS_P55L51_FAM_FZ]]]);;
let NS_P55L51_REPK_MUL = prove
 (`!k h B O c V (f:real^2->real^1) g (Fm:real^1->complex->complex) Gm.
     p51_setup h B O c V /\ smooth_map_on V f /\ smooth_map_on V g /\
     p51_fam B O Fm /\ p51_fam B O Gm /\
     p51_repk B c k f Fm /\ p51_repk B c k g Gm
     ==> p51_repk B c k (\w. drop(f w) % g w) (\X z. Fm X z * Gm X z)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[p51_repk] THEN MESON_TAC[NS_P55L51_REP0_MUL]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[p51_repk] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55L51_SETUP_B) THEN
  SUBGOAL_THEN `p51_repk B c k (f:real^2->real^1) Fm /\ p51_repk B c k (g:real^2->real^1) Gm`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_P55L51_REPK_MONO THEN ONCE_REWRITE_TAC[p51_repk] THEN
    ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!i. smooth_map_on V (partial_derivative i (f:real^2->real^1))) /\
    (!i. smooth_map_on V (partial_derivative i (g:real^2->real^1))) /\
    p51_fam B O (p51_fD B (Fm:real^1->complex->complex)) /\ p51_fam B O (p51_fD B Gm) /\
    p51_fam B O (p51_fZ (Fm:real^1->complex->complex)) /\ p51_fam B O (p51_fZ Gm)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; NS_P55L51_FAM_FD; NS_P55L51_FAM_FZ];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_P55L51_REP0_MUL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L51_REPK_EQ THEN
    MAP_EVERY EXISTS_TAC
     [`h:real`; `O:complex->bool`; `V:real^2->bool`;
      `\w. drop((f:real^2->real^1) w) % partial_derivative 1 g w +
           drop(partial_derivative 1 f w) % (g:real^2->real^1) w`;
      `\X z. (Fm:real^1->complex->complex) X z * p51_fD B Gm X z +
             p51_fD B Fm X z * Gm X z`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_MUL THEN
      ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE];
      REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_P55L51_FD_MUL THEN
      EXISTS_TAC `O:complex->bool` THEN ASM_SIMP_TAC[NS_P55L51_FAM_C1];
      MATCH_MP_TAC NS_P55L51_REPK_ADD THEN
      MAP_EVERY EXISTS_TAC [`h:real`; `O:complex->bool`; `V:real^2->bool`] THEN
      ASM_SIMP_TAC[ETA_AX; SMOOTH_MAP_ON_MUL_DROP_OPEN; NS_P55L51_FAM_MUL] THEN
      CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`h:real`; `O:complex->bool`; `V:real^2->bool`] THEN
      ASM_REWRITE_TAC[ETA_AX]];
    MATCH_MP_TAC NS_P55L51_REPK_EQ THEN
    MAP_EVERY EXISTS_TAC
     [`h:real`; `O:complex->bool`; `V:real^2->bool`;
      `\w. drop((f:real^2->real^1) w) % partial_derivative 2 g w +
           drop(partial_derivative 2 f w) % (g:real^2->real^1) w`;
      `\X z. (Fm:real^1->complex->complex) X z * p51_fZ Gm X z +
             p51_fZ Fm X z * Gm X z`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_MUL THEN
      ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE];
      REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_P55L51_FZ_MUL THEN
      MAP_EVERY EXISTS_TAC [`B:real`; `O:complex->bool`] THEN
      ASM_SIMP_TAC[NS_P55L51_FAM_FCONT];
      MATCH_MP_TAC NS_P55L51_REPK_ADD THEN
      MAP_EVERY EXISTS_TAC [`h:real`; `O:complex->bool`; `V:real^2->bool`] THEN
      ASM_SIMP_TAC[ETA_AX; SMOOTH_MAP_ON_MUL_DROP_OPEN; NS_P55L51_FAM_MUL] THEN
      CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`h:real`; `O:complex->bool`; `V:real^2->bool`] THEN
      ASM_REWRITE_TAC[ETA_AX]]]);;

let NS_P55L51_REPK_CONST = prove
 (`!k h B O c V a.
     p51_setup h B O c V ==> p51_repk B c k (\w:real^2. lift a) (\X:real^1 z:complex. Cx a)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[p51_repk; p51_rep0; RE_CX; REAL_CX]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[p51_repk] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55L51_SETUP_B) THEN
  SUBGOAL_THEN `p51_repk B c k (\w:real^2. lift(&0)) (\X:real^1 z:complex. Cx(&0))`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`h:real`; `B:real`; `O:complex->bool`; `c:real`;
                                  `V:real^2->bool`; `&0`]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[p51_rep0; RE_CX; REAL_CX] THEN CONJ_TAC THEN
  MATCH_MP_TAC NS_P55L51_REPK_EQ THEN
  MAP_EVERY EXISTS_TAC [`h:real`; `O:complex->bool`; `V:real^2->bool`;
                        `\w:real^2. lift(&0)`; `\X:real^1 z:complex. Cx(&0)`] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[PARTIAL_DERIVATIVE_CONST; LIFT_NUM] THEN
  ASM_SIMP_TAC[NS_P55L51_FD_CONST; NS_P55L51_FZ_CONST; COMPLEX_DERIVATIVE_CONST]);;

let NS_P55L51_REPK_COORD1 = prove
 (`!k h B O c V.
     p51_setup h B O c V
     ==> p51_repk B c k (\w:real^2. lift(w$1)) (\X:real^1 z:complex. Cx(drop X))`,
  INDUCT_TAC THENL
   [REWRITE_TAC[p51_repk; p51_rep0; RE_CX; REAL_CX; LIFT_DROP]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[p51_repk] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55L51_SETUP_B) THEN
  MP_TAC(SPECL [`k:num`; `h:real`; `B:real`; `O:complex->bool`; `c:real`; `V:real^2->bool`]
    NS_P55L51_REPK_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[p51_rep0; RE_CX; REAL_CX; LIFT_DROP] THEN CONJ_TAC THEN
  MATCH_MP_TAC NS_P55L51_REPK_EQ THENL
   [MAP_EVERY EXISTS_TAC [`h:real`; `O:complex->bool`; `V:real^2->bool`;
                          `\w:real^2. lift(&1)`; `\X:real^1 z:complex. Cx(&1)`];
    MAP_EVERY EXISTS_TAC [`h:real`; `O:complex->bool`; `V:real^2->bool`;
                          `\w:real^2. lift(&0)`; `\X:real^1 z:complex. Cx(&0)`]] THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[PARTIAL_DERIVATIVE_LINEAR; LINEAR_LIFT_COMPONENT; BASIS_COMPONENT; DIMINDEX_2;
           ARITH] THEN
  ASM_SIMP_TAC[NS_P55L51_FD_XID; p51_fZ; COMPLEX_DERIVATIVE_CONST]);;

let NS_P55L51_REPK_COORD2 = prove
 (`!k h B O c V.
     p51_setup h B O c V
     ==> p51_repk B c k (\w:real^2. lift(w$2)) (\X:real^1 z:complex. z)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[p51_repk; p51_rep0; RE_CX; REAL_CX]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[p51_repk] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55L51_SETUP_B) THEN
  MP_TAC(SPECL [`k:num`; `h:real`; `B:real`; `O:complex->bool`; `c:real`; `V:real^2->bool`]
    NS_P55L51_REPK_CONST) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[p51_rep0; RE_CX; REAL_CX] THEN CONJ_TAC THEN
  MATCH_MP_TAC NS_P55L51_REPK_EQ THENL
   [MAP_EVERY EXISTS_TAC [`h:real`; `O:complex->bool`; `V:real^2->bool`;
                          `\w:real^2. lift(&0)`; `\X:real^1 z:complex. Cx(&0)`];
    MAP_EVERY EXISTS_TAC [`h:real`; `O:complex->bool`; `V:real^2->bool`;
                          `\w:real^2. lift(&1)`; `\X:real^1 z:complex. Cx(&1)`]] THEN
  ASM_REWRITE_TAC[] THEN
  SIMP_TAC[PARTIAL_DERIVATIVE_LINEAR; LINEAR_LIFT_COMPONENT; BASIS_COMPONENT; DIMINDEX_2;
           ARITH] THEN
  MP_TAC(ISPECL [`B:real`; `\z:complex. z`] NS_P55L51_FD_CONST) THEN
  ASM_SIMP_TAC[p51_fZ; COMPLEX_DERIVATIVE_ID; ETA_AX]);;
(* Smoothness of lifted real expressions. *)
let NS_P55L51_RS_ADD = prove
 (`!s (e1:real^M->real) e2.
     open s /\ smooth_map_on s (\x. lift(e1 x)) /\ smooth_map_on s (\x. lift(e2 x))
     ==> smooth_map_on s (\x. lift(e1 x + e2 x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(e1 x)`; `\x:real^M. lift(e2 x)`]
    SMOOTH_MAP_ON_LIFT_ADD) THEN ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_P55L51_RS_SUB = prove
 (`!s (e1:real^M->real) e2.
     open s /\ smooth_map_on s (\x. lift(e1 x)) /\ smooth_map_on s (\x. lift(e2 x))
     ==> smooth_map_on s (\x. lift(e1 x - e2 x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(e1 x)`; `\x:real^M. lift(e2 x)`]
    SMOOTH_MAP_ON_LIFT_SUB) THEN ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_P55L51_RS_MUL = prove
 (`!s (e1:real^M->real) e2.
     open s /\ smooth_map_on s (\x. lift(e1 x)) /\ smooth_map_on s (\x. lift(e2 x))
     ==> smooth_map_on s (\x. lift(e1 x * e2 x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(e1 x)`; `\x:real^M. lift(e2 x)`]
    SMOOTH_MAP_ON_LIFT_MUL) THEN ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_P55L51_RS_NEG = prove
 (`!s (e:real^M->real).
     open s /\ smooth_map_on s (\x. lift(e x)) ==> smooth_map_on s (\x. lift(--(e x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(e x)`] SMOOTH_MAP_ON_LIFT_NEG) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_P55L51_RS_POW = prove
 (`!s (e:real^M->real) n.
     open s /\ smooth_map_on s (\x. lift(e x)) ==> smooth_map_on s (\x. lift(e x pow n))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(e x)`; `n:num`] SMOOTH_MAP_ON_LIFT_POW) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_P55L51_RS_INV = prove
 (`!s (e:real^M->real).
     open s /\ smooth_map_on s (\x. lift(e x)) /\ (!x. x IN s ==> ~(e x = &0))
     ==> smooth_map_on s (\x. lift(inv(e x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(e x)`] SMOOTH_MAP_ON_LIFT_INV) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NS_P55L51_RS_CONST = prove
 (`!s a. smooth_map_on (s:real^M->bool) (\x. lift a)`,
  REWRITE_TAC[SMOOTH_MAP_ON_CONST]);;

let NS_P55L51_RS_DROP = prove
 (`!s (f:real^M->real^1). smooth_map_on s f ==> smooth_map_on s (\x. lift(drop(f x)))`,
  REWRITE_TAC[LIFT_DROP; ETA_AX]);;

let NS_P55L51_RS_TAC =
  REPEAT(FIRST [MATCH_MP_TAC NS_P55L51_RS_ADD; MATCH_MP_TAC NS_P55L51_RS_SUB;
                MATCH_MP_TAC NS_P55L51_RS_MUL; MATCH_MP_TAC NS_P55L51_RS_NEG;
                MATCH_MP_TAC NS_P55L51_RS_POW; MATCH_MP_TAC NS_P55L51_RS_INV] THEN
         REPEAT CONJ_TAC) THEN
  ASM_SIMP_TAC[NS_P55L51_RS_CONST; SMOOTH_MAP_ON_LIFT_COORDINATE];;

let NS_P55L51_SETUP_L = prove
 (`!h B O c V.
     p51_setup h B O c V
     ==> (!w. w IN V ==> &1 / &2 <= &1 - &2 * h * w$2 pow 2) /\
         (!z. z IN O ==> ~(Cx(&1) - Cx(&2 * h) * z pow 2 = Cx(&0)))`,
  REWRITE_TAC[p51_setup] THEN REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN `abs((w:real^2)$2) < &1` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(w:real^2)$2 pow 2 <= &1` ASSUME_TAC THENL
     [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
      SUBGOAL_THEN `&1 = &1 pow 2` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= h * (w:real^2)$2 pow 2 /\ h * (w:real^2)$2 pow 2 <= h`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `norm(z:complex) < &2` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `norm(Cx(&2 * h) * (z:complex) pow 2) = &1` MP_TAC THENL
     [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `norm(Cx(&1))` THEN CONJ_TAC THENL
       [AP_TERM_TAC THEN UNDISCH_TAC `Cx(&1) - Cx(&2 * h) * (z:complex) pow 2 = Cx(&0)` THEN
        CONV_TAC COMPLEX_RING;
        REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; COMPLEX_NORM_POW] THEN
    SUBGOAL_THEN `norm(z:complex) pow 2 <= &4` ASSUME_TAC THENL
     [SUBGOAL_THEN `&4 = &2 pow 2` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[NORM_POS_LE] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `abs(&2 * h) * norm(z:complex) pow 2 <= abs(&2 * h) * &4` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= h ==> abs(&2 * h) = &2 * h`] THEN ASM_REAL_ARITH_TAC]);;
let NS_P55L51_FUN2_PARTIALS = prove
 (`!(phi:real->real) phi' (w:real^2).
     (phi has_real_derivative phi') (atreal (w$2))
     ==> partial_derivative 1 (\w:real^2. lift(phi(w$2))) w = vec 0 /\
         partial_derivative 2 (\w:real^2. lift(phi(w$2))) w = lift phi'`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_REAL_FRECHET_DERIVATIVE_AT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `((\w:real^2. lift(phi(w$2))) has_derivative
                 (\v. phi' % lift(v$2))) (at w)` ASSUME_TAC THENL
   [SUBGOAL_THEN `(\w:real^2. lift(phi(w$2))) = (lift o phi o drop) o (\w:real^2. lift(w$2))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
    SUBGOAL_THEN `(\v:real^2. phi' % lift(v$2)) = (\x. phi' % x) o (\v:real^2. lift(v$2))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC DIFF_CHAIN_AT THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN REWRITE_TAC[LINEAR_LIFT_COMPONENT];
      ASM_REWRITE_TAC[LIFT_DROP]];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE th]) THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_2; ARITH; LIFT_NUM; VECTOR_MUL_RZERO] THEN
  REWRITE_TAC[GSYM LIFT_NUM; GSYM LIFT_CMUL; REAL_MUL_RID]);;

let NS_P55L51_INVL_RDER = prove
 (`!h x. ~(&1 - &2 * h * x pow 2 = &0)
         ==> ((\t. inv(&1 - &2 * h * t pow 2)) has_real_derivative
              (&4 * h * (x * (inv(&1 - &2 * h * x pow 2) * inv(&1 - &2 * h * x pow 2)))))
             (atreal x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(DISCH_ALL(REAL_DIFF_CONV
    `((\t. inv(&1 - &2 * h * t pow 2)) has_real_derivative f') (atreal x)`)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC NUM_REDUCE_CONV THEN UNDISCH_TAC `~(&1 - &2 * h * x pow 2 = &0)` THEN
  CONV_TAC REAL_FIELD);;

let NS_P55L51_INVL_CDER = prove
 (`!h z. ~(Cx(&1) - Cx(&2 * h) * z pow 2 = Cx(&0))
         ==> complex_derivative (\z. inv(Cx(&1) - Cx(&2 * h) * z pow 2)) z =
             Cx(&4 * h) * (z * (inv(Cx(&1) - Cx(&2 * h) * z pow 2) *
                                inv(Cx(&1) - Cx(&2 * h) * z pow 2)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_COMPLEX_DERIVATIVE_DERIVATIVE THEN
  MP_TAC(DISCH_ALL(COMPLEX_DIFF_CONV
    `((\z. inv(Cx(&1) - Cx(&2 * h) * z pow 2)) has_complex_derivative f') (at z)`)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC NUM_REDUCE_CONV THEN UNDISCH_TAC `~(Cx(&1) - Cx(&2 * h) * z pow 2 = Cx(&0))` THEN
  REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_FIELD);;
let NS_P55L51_INVL_SMOOTH_FAM = prove
 (`!h B O c V.
     p51_setup h B O c V
     ==> smooth_map_on V (\w:real^2. lift(inv(&1 - &2 * h * w$2 pow 2))) /\
         p51_fam B O (\X:real^1 z:complex. inv(Cx(&1) - Cx(&2 * h) * z pow 2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55L51_SETUP_B) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_P55L51_SETUP_L) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "LV") (LABEL_TAC "LO")) THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L51_RS_INV THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [NS_P55L51_RS_TAC;
      X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
      USE_THEN "LV" (MP_TAC o SPEC `w:real^2`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC]];
    MATCH_MP_TAC NS_P55L51_FAM_CONST THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_INV THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN REWRITE_TAC[HOLOMORPHIC_ON_ID]]);;

let NS_P55L51_REPK_INVL = prove
 (`!k h B O c V.
     p51_setup h B O c V
     ==> p51_repk B c k (\w:real^2. lift(inv(&1 - &2 * h * w$2 pow 2)))
                        (\X:real^1 z:complex. inv(Cx(&1) - Cx(&2 * h) * z pow 2))`,
  INDUCT_TAC THENL
   [REWRITE_TAC[p51_repk; p51_rep0] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM CX_POW; GSYM CX_MUL; GSYM CX_SUB; GSYM CX_INV; RE_CX; REAL_CX;
                REAL_MUL_ASSOC];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55L51_SETUP_B) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_P55L51_SETUP_L) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "LV") (LABEL_TAC "LO")) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55L51_INVL_SMOOTH_FAM) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`h:real`; `B:real`; `O:complex->bool`; `c:real`;
                                `V:real^2->bool`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`k:num`; `h:real`; `B:real`; `O:complex->bool`; `c:real`; `V:real^2->bool`;
                `&4 * h`] NS_P55L51_REPK_CONST) THEN
  MP_TAC(SPECL [`k:num`; `h:real`; `B:real`; `O:complex->bool`; `c:real`; `V:real^2->bool`;
                `&0`] NS_P55L51_REPK_CONST) THEN
  MP_TAC(SPECL [`k:num`; `h:real`; `B:real`; `O:complex->bool`; `c:real`; `V:real^2->bool`]
    NS_P55L51_REPK_COORD2) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `!w:real^2. w IN V
      ==> partial_derivative 1 (\w:real^2. lift(inv(&1 - &2 * h * w$2 pow 2))) w = vec 0 /\
          partial_derivative 2 (\w:real^2. lift(inv(&1 - &2 * h * w$2 pow 2))) w =
          lift(&4 * h * (w$2 * (inv(&1 - &2 * h * w$2 pow 2) *
                                inv(&1 - &2 * h * w$2 pow 2))))`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC NS_P55L51_FUN2_PARTIALS THEN MATCH_MP_TAC NS_P55L51_INVL_RDER THEN
    USE_THEN "LV" (MP_TAC o SPEC `w:real^2`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[p51_repk] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L51_REPK_0 THEN MAP_EVERY EXISTS_TAC [`k:num`; `B:real`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_P55L51_REPK_EQ THEN
    MAP_EVERY EXISTS_TAC [`h:real`; `O:complex->bool`; `V:real^2->bool`;
                          `\w:real^2. lift(&0)`; `\X:real^1 z:complex. Cx(&0)`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[LIFT_NUM];
      REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC NS_P55L51_FD_CONST THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC NS_P55L51_REPK_EQ THEN
    MAP_EVERY EXISTS_TAC
     [`h:real`; `O:complex->bool`; `V:real^2->bool`;
      `\w:real^2. drop(lift(&4 * h)) % (drop(lift(w$2)) %
                    (drop(lift(inv(&1 - &2 * h * w$2 pow 2))) %
                     lift(inv(&1 - &2 * h * w$2 pow 2))))`;
      `\X:real^1 z:complex. Cx(&4 * h) * (z * (inv(Cx(&1) - Cx(&2 * h) * z pow 2) *
                                               inv(Cx(&1) - Cx(&2 * h) * z pow 2)))`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[LIFT_DROP; GSYM LIFT_CMUL; REAL_MUL_ASSOC];
      REPEAT STRIP_TAC THEN REWRITE_TAC[p51_fZ] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_P55L51_INVL_CDER THEN
      USE_THEN "LO" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REPEAT(MATCH_MP_TAC NS_P55L51_REPK_MUL THEN
             MAP_EVERY EXISTS_TAC [`h:real`; `O:complex->bool`; `V:real^2->bool`] THEN
             ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC) THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_CONST; SMOOTH_MAP_ON_LIFT_COORDINATE;
                   SMOOTH_MAP_ON_MUL_DROP_OPEN; NS_P55L51_FAM_CONST; NS_P55L51_FAM_MUL;
                   HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID; ETA_AX]]]);;
let NS_P55L51_CINT_RE = prove
 (`!(g:real^1->complex).
     g integrable_on interval[vec 0,vec 1]
     ==> real_integral (real_interval[&0,&1]) (\s. Re(g(lift s))) =
         Re(integral (interval[vec 0,vec 1]) g)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
  REWRITE_TAC[HAS_REAL_INTEGRAL; LIFT_NUM] THEN
  SUBGOAL_THEN `(lift o (\s. Re((g:real^1->complex)(lift s))) o drop) = (\z. lift(Re z)) o g`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`g:real^1->complex`; `integral (interval[vec 0,vec 1]) (g:real^1->complex)`;
                 `interval[vec 0:real^1,vec 1]`; `\z:complex. lift(Re z)`]
    HAS_INTEGRAL_LINEAR) THEN
  ASM_REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL] THEN ANTS_TAC THENL
   [REWRITE_TAC[linear; RE_ADD; RE_MUL_CX; LIFT_ADD; LIFT_CMUL; COMPLEX_CMUL]; SIMP_TAC[]]);;

let NS_P55L51_REP0_AVG = prove
 (`!h B O c V m (f:real^2->real^1) (Fm:real^1->complex->complex).
     p51_setup h B O c V /\ p51_fam B O Fm /\ p51_rep0 c f Fm
     ==> p51_rep0 c (\w. lift(real_integral (real_interval[&0,&1])
                                (\s. s pow m * ns_pv f (s * w$1) (w$2))))
                    (p51_fM m Fm)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[p51_rep0] THEN
  X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `B:real`; `O:complex->bool`; `c:real`; `V:real^2->bool`;
                `w:real^2`] NS_P55L51_STRIP_PTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `p51_fcont B O (Fm:real^1->complex->complex)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_P55L51_FAM_FCONT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN interval[vec 0,vec 1]
        ==> real(Cx(drop t pow m) * (Fm:real^1->complex->complex) (drop t % lift(w$1)) (Cx(w$2))) /\
            Re(Cx(drop t pow m) * Fm (drop t % lift(w$1)) (Cx(w$2))) =
            drop t pow m * ns_pv f (drop t * (w:real^2)$1) (w$2)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; DROP_VEC] THEN DISCH_TAC THEN
    UNDISCH_TAC `p51_rep0 c (f:real^2->real^1) Fm` THEN REWRITE_TAC[p51_rep0] THEN
    DISCH_THEN(MP_TAC o SPEC `vector[drop t * (w:real^2)$1; w$2]:real^2`) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `(w:real^2) IN p51_strip c` THEN
      REWRITE_TAC[p51_strip; IN_ELIM_THM; VECTOR_2] THEN STRIP_TAC THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        TRANS_TAC REAL_LE_TRANS `(w:real^2)$1` THEN ASM_REWRITE_TAC[] THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[VECTOR_2; ns_pv; LIFT_CMUL; LIFT_DROP] THEN STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_MUL; REAL_CX; RE_MUL_CX; LIFT_DROP];
    ALL_TAC] THEN
  REWRITE_TAC[p51_fM] THEN CONJ_TAC THENL
   [AP_TERM_TAC THEN
    MP_TAC(ISPEC `\t:real^1. Cx(drop t pow m) *
                   (Fm:real^1->complex->complex) (drop t % lift((w:real^2)$1)) (Cx(w$2))`
      NS_P55L51_CINT_RE) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC NS_P55L51_FM_INTEGRABLE THEN
      MAP_EVERY EXISTS_TAC [`B:real`; `O:complex->bool`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN MATCH_MP_TAC REAL_INTEGRAL_EQ THEN
    X_GEN_TAC `s:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `lift s`) THEN
    REWRITE_TAC[IN_INTERVAL_1; DROP_VEC; LIFT_DROP] THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC REAL_COMPLEX_INTEGRAL THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L51_FM_INTEGRABLE THEN
      MAP_EVERY EXISTS_TAC [`B:real`; `O:complex->bool`] THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[]]]);;
let NS_P55L51_REPK_AVG = prove
 (`!k h B O c V m (f:real^2->real^1) (Fm:real^1->complex->complex).
     p51_setup h B O c V /\ smooth_map_on V f /\ p51_fam B O Fm /\ p51_repk B c k f Fm
     ==> p51_repk B c k (\w. lift(real_integral (real_interval[&0,&1])
                                   (\s. s pow m * ns_pv f (s * w$1) (w$2))))
                        (p51_fM m Fm)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[p51_repk] THEN MESON_TAC[NS_P55L51_REP0_AVG]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[p51_repk] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_P55L51_SETUP_B) THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `f:real^2->real^1`; `m:num`] NS_AVG_POW_SMOOTH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `p51_setup h B O c V` THEN
    SIMP_TAC[p51_setup]; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `(!i. smooth_map_on V (partial_derivative i (f:real^2->real^1))) /\
    p51_fam B O (p51_fD B (Fm:real^1->complex->complex)) /\ p51_fam B O (p51_fZ Fm) /\
    p51_fcont B O Fm /\ p51_fC (SUC 0) B O Fm`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; NS_P55L51_FAM_FD; NS_P55L51_FAM_FZ;
                 NS_P55L51_FAM_FCONT; NS_P55L51_FAM_C1];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L51_REP0_AVG THEN
    MAP_EVERY EXISTS_TAC [`h:real`; `B:real`; `O:complex->bool`; `V:real^2->bool`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_P55L51_REPK_0 THEN
    MAP_EVERY EXISTS_TAC [`SUC k`; `B:real`] THEN ONCE_REWRITE_TAC[p51_repk] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_P55L51_REPK_EQ THEN
    MAP_EVERY EXISTS_TAC
     [`h:real`; `O:complex->bool`; `V:real^2->bool`;
      `\w:real^2. lift(real_integral (real_interval[&0,&1])
             (\s. s pow (m + 1) * ns_pv (partial_derivative 1 (f:real^2->real^1)) (s * w$1) (w$2)))`;
      `p51_fM (m + 1) (p51_fD B (Fm:real^1->complex->complex))`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM LIFT_DROP] THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[ns_pX; ns_pv];
      REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_P55L51_FD_M THEN
      EXISTS_TAC `O:complex->bool` THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`h:real`; `O:complex->bool`; `V:real^2->bool`] THEN
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC NS_P55L51_REPK_EQ THEN
    MAP_EVERY EXISTS_TAC
     [`h:real`; `O:complex->bool`; `V:real^2->bool`;
      `\w:real^2. lift(real_integral (real_interval[&0,&1])
             (\s. s pow m * ns_pv (partial_derivative 2 (f:real^2->real^1)) (s * w$1) (w$2)))`;
      `p51_fM m (p51_fZ (Fm:real^1->complex->complex))`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM LIFT_DROP] THEN ASM_SIMP_TAC[] THEN
      REWRITE_TAC[ns_peta; ns_pv];
      REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_P55L51_FZ_M THEN
      MAP_EVERY EXISTS_TAC [`B:real`; `O:complex->bool`] THEN ASM_REWRITE_TAC[];
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`h:real`; `O:complex->bool`; `V:real^2->bool`] THEN
      ASM_REWRITE_TAC[]]]);;
(* ------------------------------------------------------------------------- *)
(* Representation at all orders: closure lemmas.                             *)
(* ------------------------------------------------------------------------- *)

let NS_P55L51_REP_EQ = prove
 (`!h B O c V (f:real^2->real^1) g (Fm:real^1->complex->complex) Gm.
     p51_setup h B O c V /\ p51_rep B O c V f Fm /\
     (!w. w IN V ==> f w = g w) /\
     (!X z. X IN interval[vec 0,lift B] /\ z IN O ==> Fm X z = Gm X z)
     ==> p51_rep B O c V g Gm`,
  REWRITE_TAC[p51_rep] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN EXISTS_TAC `f:real^2->real^1` THEN
    ASM_MESON_TAC[NS_P55L51_SETUP_B];
    MATCH_MP_TAC NS_P55L51_FAM_EQ THEN EXISTS_TAC `Fm:real^1->complex->complex` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_P55L51_REPK_EQ THEN
    MAP_EVERY EXISTS_TAC [`h:real`; `O:complex->bool`; `V:real^2->bool`;
                          `f:real^2->real^1`; `Fm:real^1->complex->complex`] THEN
    ASM_REWRITE_TAC[]]);;

let NS_P55L51_REP_ADD = prove
 (`!h B O c V (f:real^2->real^1) g (Fm:real^1->complex->complex) Gm.
     p51_setup h B O c V /\ p51_rep B O c V f Fm /\ p51_rep B O c V g Gm
     ==> p51_rep B O c V (\w. f w + g w) (\X z. Fm X z + Gm X z)`,
  REWRITE_TAC[p51_rep] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_MESON_TAC[NS_P55L51_SETUP_B];
    MATCH_MP_TAC NS_P55L51_FAM_ADD THEN ASM_MESON_TAC[NS_P55L51_SETUP_B];
    MATCH_MP_TAC NS_P55L51_REPK_ADD THEN
    MAP_EVERY EXISTS_TAC [`h:real`; `O:complex->bool`; `V:real^2->bool`] THEN
    ASM_REWRITE_TAC[]]);;

let NS_P55L51_REP_MUL = prove
 (`!h B O c V (f:real^2->real^1) g (Fm:real^1->complex->complex) Gm.
     p51_setup h B O c V /\ p51_rep B O c V f Fm /\ p51_rep B O c V g Gm
     ==> p51_rep B O c V (\w. drop(f w) % g w) (\X z. Fm X z * Gm X z)`,
  REWRITE_TAC[p51_rep] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_MESON_TAC[NS_P55L51_SETUP_B];
    MATCH_MP_TAC NS_P55L51_FAM_MUL THEN ASM_MESON_TAC[NS_P55L51_SETUP_B];
    MATCH_MP_TAC NS_P55L51_REPK_MUL THEN
    MAP_EVERY EXISTS_TAC [`h:real`; `O:complex->bool`; `V:real^2->bool`] THEN
    ASM_REWRITE_TAC[]]);;

let NS_P55L51_REP_CONST = prove
 (`!h B O c V a.
     p51_setup h B O c V ==> p51_rep B O c V (\w:real^2. lift a) (\X:real^1 z:complex. Cx a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_rep; SMOOTH_MAP_ON_CONST] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `\z:complex. Cx a`] NS_P55L51_FAM_CONST) THEN
    REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN ASM_MESON_TAC[NS_P55L51_SETUP_B];
    ASM_MESON_TAC[NS_P55L51_REPK_CONST]]);;

let NS_P55L51_REP_COORD1 = prove
 (`!h B O c V.
     p51_setup h B O c V
     ==> p51_rep B O c V (\w:real^2. lift(w$1)) (\X:real^1 z:complex. Cx(drop X))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_rep] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COORDINATE THEN ASM_MESON_TAC[NS_P55L51_SETUP_B];
    MATCH_MP_TAC NS_P55L51_FAM_XID THEN ASM_MESON_TAC[NS_P55L51_SETUP_B];
    ASM_MESON_TAC[NS_P55L51_REPK_COORD1]]);;

let NS_P55L51_REP_COORD2 = prove
 (`!h B O c V.
     p51_setup h B O c V
     ==> p51_rep B O c V (\w:real^2. lift(w$2)) (\X:real^1 z:complex. z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_rep] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COORDINATE THEN ASM_MESON_TAC[NS_P55L51_SETUP_B];
    MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `\z:complex. z`] NS_P55L51_FAM_CONST) THEN
    REWRITE_TAC[HOLOMORPHIC_ON_ID; ETA_AX] THEN ASM_MESON_TAC[NS_P55L51_SETUP_B];
    ASM_MESON_TAC[NS_P55L51_REPK_COORD2]]);;

let NS_P55L51_REP_INVL = prove
 (`!h B O c V.
     p51_setup h B O c V
     ==> p51_rep B O c V (\w:real^2. lift(inv(&1 - &2 * h * w$2 pow 2)))
                         (\X:real^1 z:complex. inv(Cx(&1) - Cx(&2 * h) * z pow 2))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_rep] THEN
  MP_TAC(SPECL [`h:real`; `B:real`; `O:complex->bool`; `c:real`; `V:real^2->bool`]
    NS_P55L51_INVL_SMOOTH_FAM) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN GEN_TAC THEN
  MATCH_MP_TAC NS_P55L51_REPK_INVL THEN
  MAP_EVERY EXISTS_TAC [`O:complex->bool`; `V:real^2->bool`] THEN ASM_REWRITE_TAC[]);;

let NS_P55L51_REP_AVG = prove
 (`!h B O c V m (f:real^2->real^1) (Fm:real^1->complex->complex).
     p51_setup h B O c V /\ p51_rep B O c V f Fm
     ==> p51_rep B O c V
           (\w. lift(real_integral (real_interval[&0,&1])
                       (\s. s pow m * ns_pv f (s * w$1) (w$2))))
           (p51_fM m Fm)`,
  REWRITE_TAC[p51_rep] THEN REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`V:real^2->bool`; `f:real^2->real^1`; `m:num`] NS_AVG_POW_SMOOTH) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `p51_setup h B O c V` THEN SIMP_TAC[p51_setup];
      SIMP_TAC[]];
    REWRITE_TAC[p51_fam] THEN GEN_TAC THEN MATCH_MP_TAC NS_P55L51_FC_M THEN
    RULE_ASSUM_TAC(REWRITE_RULE[p51_fam]) THEN ASM_MESON_TAC[NS_P55L51_SETUP_B];
    MATCH_MP_TAC NS_P55L51_REPK_AVG THEN
    MAP_EVERY EXISTS_TAC [`h:real`; `O:complex->bool`; `V:real^2->bool`] THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[p51_fam] THEN ASM_REWRITE_TAC[]]);;

let NS_P55L51_REP_D1 = prove
 (`!h B O c V (f:real^2->real^1) (Fm:real^1->complex->complex).
     p51_setup h B O c V /\ p51_rep B O c V f Fm
     ==> p51_rep B O c V (partial_derivative 1 f) (p51_fD B Fm)`,
  REWRITE_TAC[p51_rep] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_MESON_TAC[NS_P55L51_SETUP_B];
    ASM_SIMP_TAC[NS_P55L51_FAM_FD];
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC k`) THEN SIMP_TAC[p51_repk]]);;

let NS_P55L51_REP_D2 = prove
 (`!h B O c V (f:real^2->real^1) (Fm:real^1->complex->complex).
     p51_setup h B O c V /\ p51_rep B O c V f Fm
     ==> p51_rep B O c V (partial_derivative 2 f) (p51_fZ Fm)`,
  REWRITE_TAC[p51_rep] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_MESON_TAC[NS_P55L51_SETUP_B];
    MATCH_MP_TAC NS_P55L51_FAM_FZ THEN ASM_MESON_TAC[NS_P55L51_SETUP_B];
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC k`) THEN SIMP_TAC[p51_repk]]);;

let NS_P55L51_REP_VAL = prove
 (`!B O c V (f:real^2->real^1) (Fm:real^1->complex->complex) w.
     p51_rep B O c V f Fm /\ w IN p51_strip c
     ==> f w = lift(Re(Fm (lift(w$1)) (Cx(w$2)))) /\ real(Fm (lift(w$1)) (Cx(w$2)))`,
  REWRITE_TAC[p51_rep] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN REWRITE_TAC[p51_repk; p51_rep0] THEN
  ASM_SIMP_TAC[]);;

let NS_P55L51_REP_DL = prove
 (`!l h B O c V (f:real^2->real^1) (Fm:real^1->complex->complex).
     p51_setup h B O c V /\ p51_rep B O c V f Fm /\ ALL (\i. i = 1 \/ i = 2) l
     ==> p51_rep B O c V (iterated_partial l f) (p51_DL B l Fm)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial; p51_DL; ALL] THENL
   [MESON_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  SUBGOAL_THEN `p51_rep B O c V (iterated_partial t (f:real^2->real^1))
                                (p51_DL B t (Fm:real^1->complex->complex))`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THEN ASM_REWRITE_TAC[ARITH] THENL
   [MATCH_MP_TAC NS_P55L51_REP_D1; MATCH_MP_TAC NS_P55L51_REP_D2] THEN
  EXISTS_TAC `h':real` THEN ASM_REWRITE_TAC[]);;
(* ------------------------------------------------------------------------- *)
(* Representation of lifted real expressions (R-forms).                      *)
(* ------------------------------------------------------------------------- *)

let NS_P55L51_R_ATOM = prove
 (`!h B O c V. p51_setup h B O c V
     ==> !(f:real^2->real^1) (Fm:real^1->complex->complex).
           p51_rep B O c V f Fm ==> p51_rep B O c V (\w. lift(drop(f w))) Fm`,
  REWRITE_TAC[LIFT_DROP; ETA_AX]);;

let NS_P55L51_R_ADD = prove
 (`!h B O c V. p51_setup h B O c V
     ==> !(e1:real^2->real) e2 (E1:real^1->complex->complex) E2.
           p51_rep B O c V (\w. lift(e1 w)) E1 /\ p51_rep B O c V (\w. lift(e2 w)) E2
           ==> p51_rep B O c V (\w. lift(e1 w + e2 w)) (\X z. E1 X z + E2 X z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `B:real`; `O:complex->bool`; `c:real`; `V:real^2->bool`;
                 `\w:real^2. lift(e1 w)`; `\w:real^2. lift(e2 w)`;
                 `E1:real^1->complex->complex`; `E2:real^1->complex->complex`]
    NS_P55L51_REP_ADD) THEN
  ASM_REWRITE_TAC[GSYM LIFT_ADD]);;

let NS_P55L51_R_MUL = prove
 (`!h B O c V. p51_setup h B O c V
     ==> !(e1:real^2->real) e2 (E1:real^1->complex->complex) E2.
           p51_rep B O c V (\w. lift(e1 w)) E1 /\ p51_rep B O c V (\w. lift(e2 w)) E2
           ==> p51_rep B O c V (\w. lift(e1 w * e2 w)) (\X z. E1 X z * E2 X z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `B:real`; `O:complex->bool`; `c:real`; `V:real^2->bool`;
                 `\w:real^2. lift(e1 w)`; `\w:real^2. lift(e2 w)`;
                 `E1:real^1->complex->complex`; `E2:real^1->complex->complex`]
    NS_P55L51_REP_MUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP; GSYM LIFT_CMUL]);;

let NS_P55L51_R_CONST = prove
 (`!h B O c V. p51_setup h B O c V
     ==> !a. p51_rep B O c V (\w:real^2. lift a) (\X:real^1 z:complex. Cx a)`,
  MESON_TAC[NS_P55L51_REP_CONST]);;

let NS_P55L51_R_X = prove
 (`!h B O c V. p51_setup h B O c V
     ==> p51_rep B O c V (\w:real^2. lift(w$1)) (\X:real^1 z:complex. Cx(drop X))`,
  MESON_TAC[NS_P55L51_REP_COORD1]);;

let NS_P55L51_R_ETA = prove
 (`!h B O c V. p51_setup h B O c V
     ==> p51_rep B O c V (\w:real^2. lift(w$2)) (\X:real^1 z:complex. z)`,
  MESON_TAC[NS_P55L51_REP_COORD2]);;

let NS_P55L51_R_NEG = prove
 (`!h B O c V. p51_setup h B O c V
     ==> !(e:real^2->real) (E:real^1->complex->complex).
           p51_rep B O c V (\w. lift(e w)) E
           ==> p51_rep B O c V (\w. lift(--(e w))) (\X z. --(E X z))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_REP_EQ THEN
  MAP_EVERY EXISTS_TAC [`h:real`; `\w:real^2. lift(--(&1) * e w)`;
                        `\X:real^1 z:complex. Cx(--(&1)) * E X z`] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_MUL_LNEG; REAL_MUL_LID; COMPLEX_MUL_LNEG; COMPLEX_MUL_LID; CX_NEG] THEN
  MP_TAC(SPECL [`h:real`; `B:real`; `O:complex->bool`; `c:real`; `V:real^2->bool`]
    NS_P55L51_R_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL
    [`\w:real^2. --(&1)`; `e:real^2->real`; `\X:real^1 z:complex. Cx(--(&1))`;
     `E:real^1->complex->complex`]) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN ANTS_TAC THENL
   [MP_TAC(SPECL [`h:real`; `B:real`; `O:complex->bool`; `c:real`; `V:real^2->bool`]
      NS_P55L51_R_CONST) THEN ASM_SIMP_TAC[];
    REWRITE_TAC[REAL_MUL_LNEG; REAL_MUL_LID; COMPLEX_MUL_LNEG; COMPLEX_MUL_LID; CX_NEG]]);;
let NS_P55L51_R_SUB = prove
 (`!h B O c V. p51_setup h B O c V
     ==> !(e1:real^2->real) e2 (E1:real^1->complex->complex) E2.
           p51_rep B O c V (\w. lift(e1 w)) E1 /\ p51_rep B O c V (\w. lift(e2 w)) E2
           ==> p51_rep B O c V (\w. lift(e1 w - e2 w)) (\X z. E1 X z - E2 X z)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[real_sub; complex_sub] THEN
  MP_TAC(SPECL [`h:real`; `B:real`; `O:complex->bool`; `c:real`; `V:real^2->bool`]
    NS_P55L51_R_ADD) THEN
  MP_TAC(SPECL [`h:real`; `B:real`; `O:complex->bool`; `c:real`; `V:real^2->bool`]
    NS_P55L51_R_NEG) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_conj(lhand(snd(strip_forall(concl th)))))) THEN
  ASM_SIMP_TAC[]);;

let NS_P55L51_R_DIVL = prove
 (`!h B O c V. p51_setup h B O c V
     ==> !(e:real^2->real) (E:real^1->complex->complex).
           p51_rep B O c V (\w. lift(e w)) E
           ==> p51_rep B O c V (\w. lift(e w / (&1 - &2 * h * w$2 pow 2)))
                               (\X z. E X z / (Cx(&1) - Cx(&2 * h) * z pow 2))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_div; complex_div] THEN
  MP_TAC(SPECL [`h:real`; `B:real`; `O:complex->bool`; `c:real`; `V:real^2->bool`]
    NS_P55L51_R_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`h:real`; `B:real`; `O:complex->bool`; `c:real`; `V:real^2->bool`]
    NS_P55L51_REP_INVL) THEN ASM_REWRITE_TAC[]);;

let NS_P55L51_R_DIVC = prove
 (`!h B O c V. p51_setup h B O c V
     ==> !(e:real^2->real) (E:real^1->complex->complex) a.
           p51_rep B O c V (\w. lift(e w)) E
           ==> p51_rep B O c V (\w. lift(e w / a)) (\X z. E X z / Cx a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_div; complex_div; GSYM CX_INV] THEN
  MP_TAC(SPECL [`h:real`; `B:real`; `O:complex->bool`; `c:real`; `V:real^2->bool`]
    NS_P55L51_R_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL
    [`e:real^2->real`; `\w:real^2. inv a`; `E:real^1->complex->complex`;
     `\X:real^1 z:complex. Cx(inv a)`]) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(SPECL [`h:real`; `B:real`; `O:complex->bool`; `c:real`; `V:real^2->bool`]
    NS_P55L51_R_CONST) THEN ASM_SIMP_TAC[]);;

let NS_P55L51_R_POW = prove
 (`!h B O c V. p51_setup h B O c V
     ==> !n (e:real^2->real) (E:real^1->complex->complex).
           p51_rep B O c V (\w. lift(e w)) E
           ==> p51_rep B O c V (\w. lift(e w pow n)) (\X z. E X z pow n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[real_pow; complex_pow] THENL
   [MP_TAC(SPECL [`h:real`; `B:real`; `O:complex->bool`; `c:real`; `V:real^2->bool`]
      NS_P55L51_R_CONST) THEN ASM_SIMP_TAC[];
    MP_TAC(SPECL [`h:real`; `B:real`; `O:complex->bool`; `c:real`; `V:real^2->bool`]
      NS_P55L51_R_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

let NS_P55L51_R_D1 = prove
 (`!h B O c V. p51_setup h B O c V
     ==> !(f:real^2->real^1) (Fm:real^1->complex->complex).
           p51_rep B O c V f Fm
           ==> p51_rep B O c V (\w. lift(drop(partial_derivative 1 f w))) (p51_fD B Fm)`,
  REWRITE_TAC[LIFT_DROP; ETA_AX] THEN MESON_TAC[NS_P55L51_REP_D1]);;

let NS_P55L51_R_D2 = prove
 (`!h B O c V. p51_setup h B O c V
     ==> !(f:real^2->real^1) (Fm:real^1->complex->complex).
           p51_rep B O c V f Fm
           ==> p51_rep B O c V (\w. lift(drop(partial_derivative 2 f w))) (p51_fZ Fm)`,
  REWRITE_TAC[LIFT_DROP; ETA_AX] THEN MESON_TAC[NS_P55L51_REP_D2]);;

let NS_P55L51_R_AVG0 = prove
 (`!h B O c V. p51_setup h B O c V
     ==> !(f:real^2->real^1) (Fm:real^1->complex->complex).
           p51_rep B O c V f Fm
           ==> p51_rep B O c V
                 (\w. lift(real_integral (real_interval[&0,&1]) (\s. ns_pv f (s * w$1) (w$2))))
                 (p51_fM 0 Fm)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `B:real`; `O:complex->bool`; `c:real`; `V:real^2->bool`; `0`;
                `f:real^2->real^1`; `Fm:real^1->complex->complex`] NS_P55L51_REP_AVG) THEN
  ASM_REWRITE_TAC[real_pow; REAL_MUL_LID]);;

let NS_P55L51_R_AVGE = prove
 (`!h B O c V. p51_setup h B O c V
     ==> !(f:real^2->real^1) (Fm:real^1->complex->complex).
           p51_rep B O c V f Fm
           ==> p51_rep B O c V
                 (\w. lift(real_integral (real_interval[&0,&1]) (\s. ns_peta f (s * w$1) (w$2))))
                 (p51_fM 0 (p51_fZ Fm))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x eta. ns_peta (f:real^2->real^1) x eta = ns_pv (partial_derivative 2 f) x eta`
  (fun th -> REWRITE_TAC[th]) THENL [REWRITE_TAC[ns_peta; ns_pv]; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `B:real`; `O:complex->bool`; `c:real`; `V:real^2->bool`]
    NS_P55L51_R_AVG0) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC NS_P55L51_REP_D2 THEN EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[]);;

let NS_P55L51_R_SUM = prove
 (`!h B O c V. p51_setup h B O c V
     ==> !n (e:num->real^2->real) (E:num->real^1->complex->complex).
           (!i. i <= n ==> p51_rep B O c V (\w. lift(e i w)) (E i))
           ==> p51_rep B O c V (\w. lift(sum(0..n) (\i. e i w)))
                               (\X z. vsum(0..n) (\i. E i X z))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[SUM_CLAUSES_NUMSEG; VSUM_CLAUSES_NUMSEG; LE_0] THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN REWRITE_TAC[LE_REFL; ETA_AX];
    MP_TAC(SPECL [`h:real`; `B:real`; `O:complex->bool`; `c:real`; `V:real^2->bool`]
      NS_P55L51_R_ADD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPEC `SUC n`) THEN REWRITE_TAC[LE_REFL; ETA_AX]]]);;

(* ------------------------------------------------------------------------- *)
(* Family versions of the operators of ns_similarity and ns_p55_base.        *)
(* ------------------------------------------------------------------------- *)

let p51_qTb = new_definition
 `p51_qTb B h b (Fm:real^1->complex->complex) =
    \X z. (Cx(--b) * Fm X z + Cx(&1 / &2 - h) * z * p51_fZ Fm X z +
           Cx(drop X) * p51_fD B Fm X z) / (Cx(&1) - Cx(&2 * h) * z pow 2)`;;

let p51_qZb = new_definition
 `p51_qZb B h b (Fm:real^1->complex->complex) =
    \X z. (Cx(&2) * Cx b * z * Fm X z + (Cx(&1) - z pow 2) * p51_fZ Fm X z -
           Cx(&2) * z * Cx(drop X) * p51_fD B Fm X z) / (Cx(&1) - Cx(&2 * h) * z pow 2)`;;

let p51_qV0X = new_definition
 `p51_qV0X h n (Fm:real^1->complex->complex) =
    \X z. (Cx(&2) * z * Fm X z -
           Cx(&2) * z * Cx((&1 / &2 - h) + ns_p55_lam h n) * p51_fM 0 Fm X z -
           (Cx(&1) - z pow 2) * p51_fM 0 (p51_fZ Fm) X z) /
          (Cx(&1) - Cx(&2 * h) * z pow 2)`;;

let p51_qVm = new_definition
 `p51_qVm h n (Fm:real^1->complex->complex) = \X z. Cx(drop X) * p51_qV0X h n Fm X z`;;

let p51_qZ2 = new_definition
 `p51_qZ2 B h a (Fm:real^1->complex->complex) =
    p51_qZb B h (a - (&1 / &2 - h)) (p51_qZb B h a Fm)`;;

let NS_P55L51_VEC2_ETA = prove
 (`!w:real^2. vector[w$1; w$2] = w`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2]);;

let NS_P55L51_R_PV = prove
 (`!h B O c V. p51_setup h B O c V
     ==> !(f:real^2->real^1) (Fm:real^1->complex->complex).
           p51_rep B O c V f Fm ==> p51_rep B O c V (\w. lift(ns_pv f (w$1) (w$2))) Fm`,
  REWRITE_TAC[ns_pv; NS_P55L51_VEC2_ETA; LIFT_DROP; ETA_AX]);;

let NS_P55L51_R_PD1 = prove
 (`!h B O c V. p51_setup h B O c V
     ==> !(f:real^2->real^1) (Fm:real^1->complex->complex).
           p51_rep B O c V f Fm ==> p51_rep B O c V (partial_derivative 1 f) (p51_fD B Fm)`,
  MESON_TAC[NS_P55L51_REP_D1]);;

let NS_P55L51_R_PD2 = prove
 (`!h B O c V. p51_setup h B O c V
     ==> !(f:real^2->real^1) (Fm:real^1->complex->complex).
           p51_rep B O c V f Fm ==> p51_rep B O c V (partial_derivative 2 f) (p51_fZ Fm)`,
  MESON_TAC[NS_P55L51_REP_D2]);;

let NS_P55L51_R_PX = prove
 (`!h B O c V. p51_setup h B O c V
     ==> !(f:real^2->real^1) (Fm:real^1->complex->complex).
           p51_rep B O c V f Fm
           ==> p51_rep B O c V (\w. lift(ns_pX f (w$1) (w$2))) (p51_fD B Fm)`,
  REWRITE_TAC[ns_pX; NS_P55L51_VEC2_ETA; LIFT_DROP; ETA_AX] THEN
  MESON_TAC[NS_P55L51_REP_D1]);;

let NS_P55L51_R_PXX = prove
 (`!h B O c V. p51_setup h B O c V
     ==> !(f:real^2->real^1) (Fm:real^1->complex->complex).
           p51_rep B O c V f Fm
           ==> p51_rep B O c V (\w. lift(ns_p55_pXX f (w$1) (w$2)))
                               (p51_fD B (p51_fD B Fm))`,
  REWRITE_TAC[ns_p55_pXX; NS_P55L51_VEC2_ETA; LIFT_DROP; ETA_AX] THEN
  MESON_TAC[NS_P55L51_REP_D1]);;

let NS_P55L51_R_TAC_GEN (extra:thm list) setup_th =
  let mk th = MATCH_MP th setup_th in
  let imps = map mk ([NS_P55L51_R_DIVL; NS_P55L51_R_DIVC; NS_P55L51_R_ADD;
                      NS_P55L51_R_SUB; NS_P55L51_R_MUL; NS_P55L51_R_NEG; NS_P55L51_R_POW;
                      NS_P55L51_R_SUM; NS_P55L51_R_D1; NS_P55L51_R_D2; NS_P55L51_R_AVG0;
                      NS_P55L51_R_AVGE; NS_P55L51_R_PV; NS_P55L51_R_PX; NS_P55L51_R_PXX] @
                     extra @ [NS_P55L51_R_PD1; NS_P55L51_R_PD2; NS_P55L51_R_ATOM]) in
  let accs = map mk [NS_P55L51_R_X; NS_P55L51_R_ETA; NS_P55L51_R_CONST] in
  let gen_tac (asl,w as g) =
    if is_forall w then (REPEAT GEN_TAC THEN DISCH_TAC) g else failwith "R_TAC" in
  REPEAT(REWRITE_TAC[ETA_AX] THEN
         FIRST (map MATCH_ACCEPT_TAC accs @ map MATCH_MP_TAC imps @ [gen_tac]) THEN
         REPEAT CONJ_TAC) THEN
  ASM_REWRITE_TAC[ETA_AX];;

let NS_P55L51_R_TB = prove
 (`!h B O c V. p51_setup h B O c V
     ==> !b (f:real^2->real^1) (Fm:real^1->complex->complex).
           p51_rep B O c V f Fm
           ==> p51_rep B O c V (\w. lift(ns_Tb h b f w)) (p51_qTb B h b Fm)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ns_Tb; p51_qTb] THEN
  NS_P55L51_R_TAC_GEN [] (ASSUME `p51_setup h B O c V`));;

let NS_P55L51_R_ZB = prove
 (`!h B O c V. p51_setup h B O c V
     ==> !b (f:real^2->real^1) (Fm:real^1->complex->complex).
           p51_rep B O c V f Fm
           ==> p51_rep B O c V (\w. lift(ns_Zb h b f w)) (p51_qZb B h b Fm)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ns_Zb; p51_qZb] THEN
  NS_P55L51_R_TAC_GEN [] (ASSUME `p51_setup h B O c V`));;
let NS_P55L51_R_Z2 = prove
 (`!h B O c V. p51_setup h B O c V
     ==> !a (f:real^2->real^1) (Fm:real^1->complex->complex).
           p51_rep B O c V f Fm
           ==> p51_rep B O c V (\w. lift(ns_p55_Z2 h a f w)) (p51_qZ2 B h a Fm)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ns_p55_Z2; p51_qZ2] THEN
  NS_P55L51_R_TAC_GEN [NS_P55L51_R_ZB] (ASSUME `p51_setup h B O c V`));;

let NS_P55L51_R_V0X = prove
 (`!h B O c V. p51_setup h B O c V
     ==> !n (f:real^2->real^1) (Fm:real^1->complex->complex).
           p51_rep B O c V f Fm
           ==> p51_rep B O c V (\w. lift(ns_p55_V0X h n f (w$1) (w$2))) (p51_qV0X h n Fm)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ns_p55_V0X; ns_avg; ns_avg_eta; ns_dd; ns_Lh; p51_qV0X] THEN
  NS_P55L51_R_TAC_GEN [] (ASSUME `p51_setup h B O c V`));;

let NS_P55L51_R_V0XM = prove
 (`!h B O c V. p51_setup h B O c V
     ==> !n (f:real^2->real^1) (Fm:real^1->complex->complex).
           p51_rep B O c V f Fm
           ==> p51_rep B O c V (ns_p55_V0Xm h n f) (p51_qV0X h n Fm)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_p55_V0Xm h n (f:real^2->real^1) =
                (\w. lift(ns_p55_V0X h n f (w$1) (w$2)))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_p55_V0Xm]; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `B:real`; `O:complex->bool`; `c:real`; `V:real^2->bool`]
    NS_P55L51_R_V0X) THEN ASM_SIMP_TAC[]);;

let NS_P55L51_R_VM = prove
 (`!h B O c V. p51_setup h B O c V
     ==> !n (f:real^2->real^1) (Fm:real^1->complex->complex).
           p51_rep B O c V f Fm
           ==> p51_rep B O c V (ns_p55_Vm h n f) (p51_qVm h n Fm)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_p55_Vm h n (f:real^2->real^1) =
                (\w. lift(w$1 * ns_p55_V0X h n f (w$1) (w$2)))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_p55_Vm]; ALL_TAC] THEN
  REWRITE_TAC[p51_qVm] THEN
  NS_P55L51_R_TAC_GEN [NS_P55L51_R_V0X] (ASSUME `p51_setup h B O c V`));;
let NS_P55L51_R_COND = prove
 (`!h B O c V. p51_setup h B O c V
     ==> !b (e1:real^2->real) e2 (E1:real^1->complex->complex) E2.
           p51_rep B O c V (\w. lift(e1 w)) E1 /\ p51_rep B O c V (\w. lift(e2 w)) E2
           ==> p51_rep B O c V (\w. lift(if b then e1 w else e2 w))
                               (\X z. if b then E1 X z else E2 X z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  ASM_CASES_TAC `b:bool` THEN ASM_REWRITE_TAC[ETA_AX] THEN SIMP_TAC[]);;

let p51_qrth = new_definition
 `p51_qrth B h (FsF:num->real^1->complex->complex) (UsF:num->real^1->complex->complex) n =
    \X z.
    p51_qTb B h (--(&1 + h) + ns_p55_lam h n) (FsF n) X z +
    vsum(0..n) (\i. p51_qV0X h i (UsF i) X z *
                    (Cx(drop X) * p51_fD B (FsF (n - i)) X z + FsF (n - i) X z) +
                    UsF i X z *
                    p51_qZb B h (--(&1 + h) + ns_p55_lam h (n - i)) (FsF (n - i)) X z) -
    Cx(&2) * (Cx(drop X) * p51_fD B (p51_fD B (FsF n)) X z + Cx(&2) * p51_fD B (FsF n) X z) -
    (if n = 0 then Cx(&0)
     else p51_qZ2 B h (--(&1 + h) + ns_p55_lam h (n - 1)) (FsF (n - 1)) X z)`;;

let p51_qrz = new_definition
 `p51_qrz B h (UsF:num->real^1->complex->complex) (PsF:num->real^1->complex->complex) n =
    \X z.
    p51_qTb B h (--(&1 / &2 + h) + ns_p55_lam h n) (UsF n) X z +
    vsum(0..n) (\i. p51_qV0X h i (UsF i) X z * Cx(drop X) * p51_fD B (UsF (n - i)) X z +
                    UsF i X z *
                    p51_qZb B h (--(&1 / &2 + h) + ns_p55_lam h (n - i)) (UsF (n - i)) X z) +
    p51_qZb B h (--(&1 + &2 * h) + ns_p55_lam h n) (PsF n) X z -
    Cx(&2) * (Cx(drop X) * p51_fD B (p51_fD B (UsF n)) X z + p51_fD B (UsF n) X z) -
    (if n = 0 then Cx(&0)
     else p51_qZ2 B h (--(&1 / &2 + h) + ns_p55_lam h (n - 1)) (UsF (n - 1)) X z)`;;

let p51_qom = new_definition
 `p51_qom B h (UsF:num->real^1->complex->complex) k =
    \X z.
    p51_qTb B h (ns_p55_lam h k - &1) (p51_qV0X h k (UsF k)) X z +
    vsum(0..k) (\i. p51_qV0X h i (UsF i) X z *
                    (p51_fD B (p51_qVm h (k - i) (UsF (k - i))) X z -
                     p51_qV0X h (k - i) (UsF (k - i)) X z / Cx(&2)) +
                    UsF i X z *
                    p51_qZb B h (ns_p55_lam h (k - i) - &1) (p51_qV0X h (k - i) (UsF (k - i))) X z) -
    Cx(&2) * p51_fD B (p51_fD B (p51_qVm h k (UsF k))) X z -
    (if k = 0 then Cx(&0)
     else p51_qZ2 B h (ns_p55_lam h (k - 1) - &1) (p51_qV0X h (k - 1) (UsF (k - 1))) X z)`;;

let p51_qprhs = new_definition
 `p51_qprhs B h (FsF:num->real^1->complex->complex) (UsF:num->real^1->complex->complex) n =
    \X z.
    vsum(0..n) (\i. FsF i X z * FsF (n - i) X z) -
    (if n = 0 then Cx(&0) else p51_qom B h UsF (n - 1) X z / Cx(&2))`;;

let NS_P55L51_SUB_LE_ALL = prove
 (`!n i. n - i <= (n:num)`, ARITH_TAC);;

let NS_P55L51_R_OM = prove
 (`!h B O c V. p51_setup h B O c V
     ==> !k (Us:num->real^2->real^1) (UsF:num->real^1->complex->complex).
           (!j. j <= k ==> p51_rep B O c V (Us j) (UsF j))
           ==> p51_rep B O c V (\w. lift(ns_p55_omega h Us k (w$1) (w$2))) (p51_qom B h UsF k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ns_p55_omega; p51_qom; NS_P55L51_VEC2_ETA] THEN
  NS_P55L51_R_TAC_GEN [NS_P55L51_R_COND; NS_P55L51_R_TB; NS_P55L51_R_ZB; NS_P55L51_R_Z2;
                       NS_P55L51_R_V0X; NS_P55L51_R_V0XM; NS_P55L51_R_VM]
    (ASSUME `p51_setup h B O c V`) THEN
  ASM_SIMP_TAC[NS_P55L51_SUB_LE_ALL; LE_REFL]);;
let NS_P55L51_R_RTH = prove
 (`!h B O c V. p51_setup h B O c V
     ==> !n (Fs:num->real^2->real^1) Us (FsF:num->real^1->complex->complex) UsF.
           (!j. j <= n ==> p51_rep B O c V (Fs j) (FsF j)) /\
           (!j. j <= n ==> p51_rep B O c V (Us j) (UsF j))
           ==> p51_rep B O c V (\w. lift(ns_p55_rth h Fs Us n (w$1) (w$2)))
                               (p51_qrth B h FsF UsF n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ns_p55_rth; p51_qrth; NS_P55L51_VEC2_ETA] THEN
  NS_P55L51_R_TAC_GEN [NS_P55L51_R_COND; NS_P55L51_R_TB; NS_P55L51_R_ZB; NS_P55L51_R_Z2;
                       NS_P55L51_R_V0X]
    (ASSUME `p51_setup h B O c V`) THEN
  ASM_SIMP_TAC[NS_P55L51_SUB_LE_ALL; LE_REFL]);;

let NS_P55L51_R_RZ = prove
 (`!h B O c V. p51_setup h B O c V
     ==> !n (Us:num->real^2->real^1) Ps (UsF:num->real^1->complex->complex) PsF.
           (!j. j <= n ==> p51_rep B O c V (Us j) (UsF j)) /\
           p51_rep B O c V (Ps n) (PsF n)
           ==> p51_rep B O c V (\w. lift(ns_p55_rz h Us Ps n (w$1) (w$2)))
                               (p51_qrz B h UsF PsF n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ns_p55_rz; p51_qrz; NS_P55L51_VEC2_ETA] THEN
  NS_P55L51_R_TAC_GEN [NS_P55L51_R_COND; NS_P55L51_R_TB; NS_P55L51_R_ZB; NS_P55L51_R_Z2;
                       NS_P55L51_R_V0X]
    (ASSUME `p51_setup h B O c V`) THEN
  ASM_SIMP_TAC[NS_P55L51_SUB_LE_ALL; LE_REFL]);;

let NS_P55L51_R_PRHS = prove
 (`!h B O c V. p51_setup h B O c V
     ==> !n (Fs:num->real^2->real^1) Us (FsF:num->real^1->complex->complex) UsF.
           (!j. j <= n ==> p51_rep B O c V (Fs j) (FsF j)) /\
           (!j. j <= n ==> p51_rep B O c V (Us j) (UsF j))
           ==> p51_rep B O c V (\w. lift(ns_p55_prhs h Fs Us n (w$1) (w$2)))
                               (p51_qprhs B h FsF UsF n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!j. j <= n - 1 ==> p51_rep B O c V ((Us:num->real^2->real^1) j)
                                                 ((UsF:num->real^1->complex->complex) j)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_p55_prhs; p51_qprhs] THEN
  NS_P55L51_R_TAC_GEN [NS_P55L51_R_COND; NS_P55L51_R_OM]
    (ASSUME `p51_setup h B O c V`) THEN
  ASM_SIMP_TAC[NS_P55L51_SUB_LE_ALL; LE_REFL]);;

(* ------------------------------------------------------------------------- *)
(* Families that are real on the real segment: closure (famr).               *)
(* ------------------------------------------------------------------------- *)

let p51_fsetup = new_definition
 `p51_fsetup h B (O:complex->bool) <=>
    &0 <= h /\ h < &1 / &100 /\ &0 < B /\ open O /\
    (!t. abs t < &1 ==> Cx t IN O) /\ (!z. z IN O ==> norm z < &2)`;;

let p51_famr = new_definition
 `p51_famr B (O:complex->bool) (Fm:real^1->complex->complex) <=>
    p51_fam B O Fm /\ p51_rr B Fm`;;

let NS_P55L51_SETUP_FSETUP = prove
 (`!h B O c V. p51_setup h B O c V ==> p51_fsetup h B O`,
  REWRITE_TAC[p51_setup; p51_fsetup] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NS_P55L51_FSETUP_L = prove
 (`!h B O. p51_fsetup h B O
           ==> !z. z IN O ==> ~(Cx(&1) - Cx(&2 * h) * z pow 2 = Cx(&0))`,
  REWRITE_TAC[p51_fsetup] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `norm(z:complex) < &2` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `norm(Cx(&2 * h) * (z:complex) pow 2) = &1` MP_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `norm(Cx(&1))` THEN CONJ_TAC THENL
     [AP_TERM_TAC THEN UNDISCH_TAC `Cx(&1) - Cx(&2 * h) * (z:complex) pow 2 = Cx(&0)` THEN
      CONV_TAC COMPLEX_RING;
      REWRITE_TAC[COMPLEX_NORM_CX] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; COMPLEX_NORM_POW] THEN
  SUBGOAL_THEN `norm(z:complex) pow 2 <= &4` ASSUME_TAC THENL
   [SUBGOAL_THEN `&4 = &2 pow 2` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[NORM_POS_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(&2 * h) * norm(z:complex) pow 2 <= abs(&2 * h) * &4` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= h ==> abs(&2 * h) = &2 * h`] THEN ASM_REAL_ARITH_TAC);;

let NS_P55L51_FR_ADD = prove
 (`!h B O. p51_fsetup h B O
     ==> !(Fm:real^1->complex->complex) Gm.
           p51_famr B O Fm /\ p51_famr B O Gm ==> p51_famr B O (\X z. Fm X z + Gm X z)`,
  REWRITE_TAC[p51_fsetup; p51_famr] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FAM_ADD THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_P55L51_RR_ADD THEN ASM_REWRITE_TAC[]]);;

let NS_P55L51_FR_MUL = prove
 (`!h B O. p51_fsetup h B O
     ==> !(Fm:real^1->complex->complex) Gm.
           p51_famr B O Fm /\ p51_famr B O Gm ==> p51_famr B O (\X z. Fm X z * Gm X z)`,
  REWRITE_TAC[p51_fsetup; p51_famr] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FAM_MUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_P55L51_RR_MUL THEN ASM_REWRITE_TAC[]]);;

let NS_P55L51_FR_SUB = prove
 (`!h B O. p51_fsetup h B O
     ==> !(Fm:real^1->complex->complex) Gm.
           p51_famr B O Fm /\ p51_famr B O Gm ==> p51_famr B O (\X z. Fm X z - Gm X z)`,
  REWRITE_TAC[p51_fsetup; p51_famr; p51_fam] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FC_SUB THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_P55L51_RR_SUB THEN ASM_REWRITE_TAC[]]);;

let NS_P55L51_FR_NEG = prove
 (`!h B O. p51_fsetup h B O
     ==> !(Fm:real^1->complex->complex).
           p51_famr B O Fm ==> p51_famr B O (\X z. --(Fm X z))`,
  REWRITE_TAC[p51_fsetup; p51_famr; p51_fam] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FC_NEG THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_P55L51_RR_NEG THEN ASM_REWRITE_TAC[]]);;

let NS_P55L51_FR_CX = prove
 (`!h B O. p51_fsetup h B O ==> !a. p51_famr B O (\X:real^1 z:complex. Cx a)`,
  REWRITE_TAC[p51_fsetup; p51_famr; NS_P55L51_RR_CX] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `\z:complex. Cx a`] NS_P55L51_FAM_CONST) THEN
  ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST]);;

let NS_P55L51_FR_ZID = prove
 (`!h B O. p51_fsetup h B O ==> p51_famr B O (\X:real^1 z:complex. z)`,
  REWRITE_TAC[p51_fsetup; p51_famr; p51_rr; REAL_CX] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `\z:complex. z`] NS_P55L51_FAM_CONST) THEN
  ASM_REWRITE_TAC[HOLOMORPHIC_ON_ID; ETA_AX]);;

let NS_P55L51_FR_XID = prove
 (`!h B O. p51_fsetup h B O ==> p51_famr B O (\X:real^1 z:complex. Cx(drop X))`,
  REWRITE_TAC[p51_fsetup; p51_famr; NS_P55L51_RR_XID] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NS_P55L51_FAM_XID THEN ASM_REWRITE_TAC[]);;

let NS_P55L51_FR_POW = prove
 (`!h B O. p51_fsetup h B O
     ==> !n (Fm:real^1->complex->complex).
           p51_famr B O Fm ==> p51_famr B O (\X z. Fm X z pow n)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN REWRITE_TAC[complex_pow] THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`h:real`; `B:real`; `O:complex->bool`] NS_P55L51_FR_CX) THEN
    ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`h:real`; `B:real`; `O:complex->bool`] NS_P55L51_FR_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[ETA_AX]]);;

let NS_P55L51_FR_FD = prove
 (`!h B O. p51_fsetup h B O
     ==> !(Fm:real^1->complex->complex).
           p51_famr B O Fm ==> p51_famr B O (p51_fD B Fm)`,
  REWRITE_TAC[p51_fsetup; p51_famr] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[NS_P55L51_FAM_FD] THEN MATCH_MP_TAC NS_P55L51_RR_FD THEN
  EXISTS_TAC `O:complex->bool` THEN ASM_SIMP_TAC[NS_P55L51_FAM_C1]);;

let NS_P55L51_FR_FZ = prove
 (`!h B O. p51_fsetup h B O
     ==> !(Fm:real^1->complex->complex).
           p51_famr B O Fm ==> p51_famr B O (p51_fZ Fm)`,
  REWRITE_TAC[p51_fsetup; p51_famr] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[NS_P55L51_FAM_FZ] THEN MATCH_MP_TAC NS_P55L51_RR_FZ THEN
  EXISTS_TAC `O:complex->bool` THEN ASM_SIMP_TAC[NS_P55L51_FAM_FCONT]);;

let NS_P55L51_FR_FM = prove
 (`!h B O. p51_fsetup h B O
     ==> !k (Fm:real^1->complex->complex).
           p51_famr B O Fm ==> p51_famr B O (p51_fM k Fm)`,
  REWRITE_TAC[p51_fsetup; p51_famr] THEN REPEAT STRIP_TAC THENL
   [REWRITE_TAC[p51_fam] THEN GEN_TAC THEN MATCH_MP_TAC NS_P55L51_FC_M THEN
    RULE_ASSUM_TAC(REWRITE_RULE[p51_fam]) THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_P55L51_RR_FM THEN EXISTS_TAC `O:complex->bool` THEN
    ASM_SIMP_TAC[NS_P55L51_FAM_FCONT]]);;

let NS_P55L51_FR_VSUM = prove
 (`!h B O. p51_fsetup h B O
     ==> !(G:num->real^1->complex->complex) s.
           FINITE s /\ (!i. i IN s ==> p51_famr B O (G i))
           ==> p51_famr B O (\X z. vsum s (\i. G i X z))`,
  REWRITE_TAC[p51_fsetup; p51_famr; p51_fam; p51_rr] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FC_VSUM THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC REAL_VSUM THEN ASM_SIMP_TAC[]]);;

let NS_P55L51_FR_DIVL = prove
 (`!h B O. p51_fsetup h B O
     ==> !(Fm:real^1->complex->complex).
           p51_famr B O Fm
           ==> p51_famr B O (\X z. Fm X z / (Cx(&1) - Cx(&2 * h) * z pow 2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_P55L51_FSETUP_L) THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[complex_div] THEN
  MP_TAC(SPECL [`h:real`; `B:real`; `O:complex->bool`] NS_P55L51_FR_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX] THEN
  UNDISCH_TAC `p51_fsetup h B O` THEN REWRITE_TAC[p51_fsetup; p51_famr; p51_rr] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FAM_CONST THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_INV THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_POW THEN REWRITE_TAC[HOLOMORPHIC_ON_ID];
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[GSYM CX_POW; GSYM CX_MUL; GSYM CX_SUB; GSYM CX_INV; REAL_CX]]);;

let NS_P55L51_FR_DIVC = prove
 (`!h B O. p51_fsetup h B O
     ==> !(Fm:real^1->complex->complex) a.
           p51_famr B O Fm ==> p51_famr B O (\X z. Fm X z / Cx a)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[complex_div; GSYM CX_INV] THEN
  MP_TAC(SPECL [`h:real`; `B:real`; `O:complex->bool`] NS_P55L51_FR_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[ETA_AX] THEN
  MP_TAC(SPECL [`h:real`; `B:real`; `O:complex->bool`] NS_P55L51_FR_CX) THEN
  ASM_SIMP_TAC[]);;

(* Eta reduction of families \X z. g X z only (g free of X and z). *)
let NS_P55L51_ETA2_CONV tm =
  let x,b = dest_abs tm in
  let y,c = dest_abs b in
  let f,y' = dest_comb c in
  if y' <> y || vfree_in y f then failwith "ETA2" else
  let g,x' = dest_comb f in
  if x' <> x || vfree_in x g || vfree_in y g then failwith "ETA2" else
  (ABS_CONV ETA_CONV THENC ETA_CONV) tm;;

let NS_P55L51_FR_TAC_GEN (extra:thm list) fsetup_th =
  let mk th = MATCH_MP th fsetup_th in
  let imps = map mk ([NS_P55L51_FR_DIVL; NS_P55L51_FR_DIVC; NS_P55L51_FR_ADD;
                      NS_P55L51_FR_SUB; NS_P55L51_FR_MUL; NS_P55L51_FR_NEG;
                      NS_P55L51_FR_POW; NS_P55L51_FR_VSUM; NS_P55L51_FR_FD;
                      NS_P55L51_FR_FZ; NS_P55L51_FR_FM] @ extra) in
  let accs = map mk [NS_P55L51_FR_CX; NS_P55L51_FR_ZID; NS_P55L51_FR_XID] in
  let gen_tac (asl,w as g) =
    if is_forall w then (REPEAT GEN_TAC THEN DISCH_TAC) g else failwith "FR_TAC" in
  REPEAT(BETA_TAC THEN CONV_TAC(TOP_DEPTH_CONV NS_P55L51_ETA2_CONV) THEN
         FIRST (map MATCH_ACCEPT_TAC accs @ map MATCH_MP_TAC imps @ [gen_tac]) THEN
         REPEAT CONJ_TAC) THEN
  CONV_TAC(TOP_DEPTH_CONV NS_P55L51_ETA2_CONV) THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG];;

let NS_P55L51_FR_QTB = prove
 (`!h B O. p51_fsetup h B O
     ==> !b (Fm:real^1->complex->complex).
           p51_famr B O Fm ==> p51_famr B O (p51_qTb B h b Fm)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[p51_qTb] THEN NS_P55L51_FR_TAC_GEN [] (ASSUME `p51_fsetup h B O`));;

let NS_P55L51_FR_QZB = prove
 (`!h B O. p51_fsetup h B O
     ==> !b (Fm:real^1->complex->complex).
           p51_famr B O Fm ==> p51_famr B O (p51_qZb B h b Fm)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[p51_qZb] THEN NS_P55L51_FR_TAC_GEN [] (ASSUME `p51_fsetup h B O`));;

let NS_P55L51_FR_QV0X = prove
 (`!h B O. p51_fsetup h B O
     ==> !n (Fm:real^1->complex->complex).
           p51_famr B O Fm ==> p51_famr B O (p51_qV0X h n Fm)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[p51_qV0X] THEN NS_P55L51_FR_TAC_GEN [] (ASSUME `p51_fsetup h B O`));;

let NS_P55L51_FR_QVM = prove
 (`!h B O. p51_fsetup h B O
     ==> !n (Fm:real^1->complex->complex).
           p51_famr B O Fm ==> p51_famr B O (p51_qVm h n Fm)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[p51_qVm] THEN
  NS_P55L51_FR_TAC_GEN [NS_P55L51_FR_QV0X] (ASSUME `p51_fsetup h B O`));;

let NS_P55L51_FR_QZ2 = prove
 (`!h B O. p51_fsetup h B O
     ==> !a (Fm:real^1->complex->complex).
           p51_famr B O Fm ==> p51_famr B O (p51_qZ2 B h a Fm)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[p51_qZ2] THEN
  NS_P55L51_FR_TAC_GEN [NS_P55L51_FR_QZB] (ASSUME `p51_fsetup h B O`));;

let NS_P55L51_FR_QOM = prove
 (`!h B O. p51_fsetup h B O
     ==> !k (UsF:num->real^1->complex->complex).
           (!j. j <= k ==> p51_famr B O (UsF j))
           ==> p51_famr B O (p51_qom B h UsF k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[p51_qom] THEN
  ASM_CASES_TAC `k = 0` THEN ASM_REWRITE_TAC[] THEN
  NS_P55L51_FR_TAC_GEN [NS_P55L51_FR_QTB; NS_P55L51_FR_QZB; NS_P55L51_FR_QV0X;
                        NS_P55L51_FR_QVM; NS_P55L51_FR_QZ2] (ASSUME `p51_fsetup h B O`) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_NUMSEG]) THEN
  ASM_SIMP_TAC[NS_P55L51_SUB_LE_ALL; LE_REFL; ARITH_RULE `k - 1 <= k`]);;

let NS_P55L51_FR_COND = prove
 (`!h B O. p51_fsetup h B O
     ==> !b (Fm:real^1->complex->complex) Gm.
           p51_famr B O Fm /\ p51_famr B O Gm
           ==> p51_famr B O (\X z. if b then Fm X z else Gm X z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  ASM_CASES_TAC `b:bool` THEN ASM_REWRITE_TAC[ETA_AX] THEN SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The order-n instance: coefficients (from the order-0 families) and        *)
(* sources (from the lower orders) of the generic singular system.           *)
(* ------------------------------------------------------------------------- *)

let p51_cfs = new_definition
 `p51_cfs B h (F0:real^1->complex->complex) (U0:real^1->complex->complex) n =
   \i X z.
   if i = 0 \/ i = 6 then
     (Cx(&1) - Cx(&2) * z * U0 X z) / (Cx(&1) - Cx(&2 * h) * z pow 2) +
     p51_qV0X h 0 U0 X z
   else if i = 1 \/ i = 7 then
     (Cx(&1 / &2 - h) * z + U0 X z * (Cx(&1) - z pow 2)) / (Cx(&1) - Cx(&2 * h) * z pow 2)
   else if i = 2 then
     (Cx(--(--(&1 + h) + ns_p55_lam h n)) +
      Cx(&2) * Cx(--(&1 + h) + ns_p55_lam h n) * z * U0 X z) /
     (Cx(&1) - Cx(&2 * h) * z pow 2) + p51_qV0X h 0 U0 X z
   else if i = 3 then
     Cx(&2) * z * (Cx(drop X) * p51_fD B F0 X z + F0 X z) / (Cx(&1) - Cx(&2 * h) * z pow 2) +
     p51_qZb B h (--(&1 + h) + ns_p55_lam h 0) F0 X z
   else if i = 4 then
     --(Cx(&2) * z * Cx((&1 / &2 - h) + ns_p55_lam h n) *
        (Cx(drop X) * p51_fD B F0 X z + F0 X z)) / (Cx(&1) - Cx(&2 * h) * z pow 2)
   else if i = 5 then
     --((Cx(&1) - z pow 2) * (Cx(drop X) * p51_fD B F0 X z + F0 X z)) /
     (Cx(&1) - Cx(&2 * h) * z pow 2)
   else if i = 8 then
     (Cx(--(--(&1 / &2 + h) + ns_p55_lam h n)) +
      Cx(&2) * Cx(--(&1 / &2 + h) + ns_p55_lam h n) * z * U0 X z) /
     (Cx(&1) - Cx(&2 * h) * z pow 2) +
     Cx(&2) * z * (Cx(drop X) * p51_fD B U0 X z) / (Cx(&1) - Cx(&2 * h) * z pow 2) +
     p51_qZb B h (--(&1 / &2 + h) + ns_p55_lam h 0) U0 X z
   else if i = 9 then
     --(Cx(&2) * z * Cx((&1 / &2 - h) + ns_p55_lam h n) * (Cx(drop X) * p51_fD B U0 X z)) /
     (Cx(&1) - Cx(&2 * h) * z pow 2)
   else if i = 10 then
     --((Cx(&1) - z pow 2) * (Cx(drop X) * p51_fD B U0 X z)) /
     (Cx(&1) - Cx(&2 * h) * z pow 2)
   else if i = 11 then
     Cx(&2) * Cx(--(&1 + &2 * h) + ns_p55_lam h n) * z / (Cx(&1) - Cx(&2 * h) * z pow 2)
   else if i = 12 then
     (Cx(&1) - z pow 2) / (Cx(&1) - Cx(&2 * h) * z pow 2)
   else if i = 13 then
     --(Cx(&2) * z * Cx(drop X) * (Cx(&2) * F0 X z)) / (Cx(&1) - Cx(&2 * h) * z pow 2)
   else if i = 14 then Cx(&2) * F0 X z
   else Cx(&0)`;;

let p51_srs = new_definition
 `p51_srs B h (FsF:num->real^1->complex->complex) (UsF:num->real^1->complex->complex) n =
   \i X z.
   if i = 0 then
     vsum(1..n-1) (\i. p51_qV0X h i (UsF i) X z *
                       (Cx(drop X) * p51_fD B (FsF (n - i)) X z + FsF (n - i) X z) +
                       UsF i X z *
                       p51_qZb B h (--(&1 + h) + ns_p55_lam h (n - i)) (FsF (n - i)) X z) -
     p51_qZ2 B h (--(&1 + h) + ns_p55_lam h (n - 1)) (FsF (n - 1)) X z
   else if i = 1 then
     vsum(1..n-1) (\i. p51_qV0X h i (UsF i) X z * Cx(drop X) * p51_fD B (UsF (n - i)) X z +
                       UsF i X z *
                       p51_qZb B h (--(&1 / &2 + h) + ns_p55_lam h (n - i)) (UsF (n - i)) X z) -
     p51_qZ2 B h (--(&1 / &2 + h) + ns_p55_lam h (n - 1)) (UsF (n - 1)) X z -
     Cx(&2) * z * Cx(drop X) *
     (vsum(1..n-1) (\i. FsF i X z * FsF (n - i) X z) - p51_qom B h UsF (n - 1) X z / Cx(&2)) /
     (Cx(&1) - Cx(&2 * h) * z pow 2)
   else if i = 2 then
     vsum(1..n-1) (\i. FsF i X z * FsF (n - i) X z) - p51_qom B h UsF (n - 1) X z / Cx(&2)
   else Cx(&0)`;;

let NS_P55L51_FR_CFS = prove
 (`!h B O (F0:real^1->complex->complex) U0 n.
     p51_fsetup h B O /\ p51_famr B O F0 /\ p51_famr B O U0
     ==> !i. p51_famr B O (p51_cfs B h F0 U0 n i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN REWRITE_TAC[p51_cfs] THEN
  NS_P55L51_FR_TAC_GEN [NS_P55L51_FR_COND; NS_P55L51_FR_QV0X; NS_P55L51_FR_QZB]
    (ASSUME `p51_fsetup h B O`));;

let NS_P55L51_FR_SRS = prove
 (`!h B O (FsF:num->real^1->complex->complex) UsF n.
     p51_fsetup h B O /\ 1 <= n /\
     (!j. j < n ==> p51_famr B O (FsF j)) /\ (!j. j < n ==> p51_famr B O (UsF j))
     ==> !i. p51_famr B O (p51_srs B h FsF UsF n i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `B:real`; `O:complex->bool`] NS_P55L51_FR_QOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`n - 1`; `UsF:num->real^1->complex->complex`]) THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  SUBGOAL_THEN `!i. i IN 1..n-1 ==> p51_famr B O ((FsF:num->real^1->complex->complex) i) /\
                                    p51_famr B O (FsF (n - i)) /\
                                    p51_famr B O ((UsF:num->real^1->complex->complex) i) /\
                                    p51_famr B O (UsF (n - i))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `p51_famr B O ((FsF:num->real^1->complex->complex) (n - 1)) /\
                p51_famr B O ((UsF:num->real^1->complex->complex) (n - 1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  GEN_TAC THEN REWRITE_TAC[p51_srs] THEN
  NS_P55L51_FR_TAC_GEN [NS_P55L51_FR_COND; NS_P55L51_FR_QV0X; NS_P55L51_FR_QZB;
                        NS_P55L51_FR_QZ2]
    (ASSUME `p51_fsetup h B O`) THEN
  ASM_SIMP_TAC[]);;
let NS_P55L51_VSUM_SPLIT3 = prove
 (`!(f:num->real^N) n. 1 <= n ==> vsum(0..n) f = f 0 + vsum(1..n-1) f + f n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?k. n = SUC k` (X_CHOOSE_THEN `k:num` SUBST1_TAC) THENL
   [EXISTS_TAC `n - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0] THEN REWRITE_TAC[ARITH_RULE `0 + 1 = 1`; SUC_SUB1] THEN
  REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC k`]);;

let NS_P55L51_ID_PRHS = prove
 (`!B h (FsF:num->real^1->complex->complex) UsF (W:num->real^1->complex->complex) n X z.
     1 <= n /\ FsF n = W 0
     ==> p51_qprhs B h FsF UsF n X z =
         p51_Gp (p51_cfs B h (FsF 0) (UsF 0) n) W X z + p51_srs B h FsF UsF n 2 X z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[p51_qprhs; p51_Gp; p51_cfs; p51_srs] THEN ASM_REWRITE_TAC[ARITH] THEN
  ASM_SIMP_TAC[NS_P55L51_VSUM_SPLIT3] THEN REWRITE_TAC[SUB_0; SUB_REFL] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let NS_P55L51_ID_RTH = prove
 (`!B h (FsF:num->real^1->complex->complex) UsF (W:num->real^1->complex->complex) n X z.
     1 <= n /\ FsF n = W 0 /\ UsF n = W 2 /\
     p51_fZ (p51_fM 0 (W 2)) X z = p51_fM 0 (p51_fZ (W 2)) X z /\
     W 1 X z = Cx(drop X) * p51_fD B (W 0) X z
     ==> p51_qrth B h FsF UsF n X z =
         p51_Gphi (p51_cfs B h (FsF 0) (UsF 0) n) W X z + p51_srs B h FsF UsF n 0 X z -
         Cx(&2) * (Cx(drop X) * p51_fD B (p51_fD B (W 0)) X z + Cx(&2) * p51_fD B (W 0) X z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[p51_qrth; p51_Gphi; p51_cfs; p51_srs] THEN ASM_REWRITE_TAC[ARITH] THEN
  ASM_SIMP_TAC[NS_P55L51_VSUM_SPLIT3] THEN REWRITE_TAC[SUB_0; SUB_REFL] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[p51_qTb; p51_qZb; p51_qV0X; complex_div] THEN
  CONV_TAC COMPLEX_RING);;
let NS_P55L51_ID_RZ = prove
 (`!B h (FsF:num->real^1->complex->complex) UsF PsF (W:num->real^1->complex->complex) n X z.
     1 <= n /\ FsF n = W 0 /\ UsF n = W 2 /\ PsF n = W 4 /\
     p51_fZ (p51_fM 0 (W 2)) X z = p51_fM 0 (p51_fZ (W 2)) X z /\
     W 3 X z = Cx(drop X) * p51_fD B (W 2) X z /\
     p51_fD B (W 4) X z =
     p51_Gp (p51_cfs B h (FsF 0) (UsF 0) n) W X z + p51_srs B h FsF UsF n 2 X z
     ==> p51_qrz B h UsF PsF n X z =
         p51_Gu (p51_cfs B h (FsF 0) (UsF 0) n) W X z + p51_srs B h FsF UsF n 1 X z -
         Cx(&2) * (Cx(drop X) * p51_fD B (p51_fD B (W 2)) X z + p51_fD B (W 2) X z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(n = 0)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[p51_qrz; p51_qZb] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[p51_Gu; p51_Gp; p51_cfs; p51_srs] THEN ASM_REWRITE_TAC[ARITH] THEN
  ASM_SIMP_TAC[NS_P55L51_VSUM_SPLIT3] THEN REWRITE_TAC[SUB_0; SUB_REFL] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[p51_qTb; p51_qZb; p51_qV0X; complex_div] THEN
  CONV_TAC COMPLEX_RING);;

(* ------------------------------------------------------------------------- *)
(* The recursion over the order n (family level).                            *)
(* ------------------------------------------------------------------------- *)

let p51_vsol = new_definition
 `p51_vsol B r0 (cf:num->real^1->complex->complex) sr (W:num->real^1->complex->complex) <=>
    (!i. p51_fam B (p51_odom r0) (W i)) /\ (!i. p51_rr B (W i)) /\
    (!z. z IN p51_odom r0
         ==> W 0 (vec 0) z = Cx(&0) /\ W 2 (vec 0) z = Cx(&0) /\ W 4 (vec 0) z = Cx(&0)) /\
    (!X z. X IN interval[vec 0,lift B] /\ z IN p51_odom r0
           ==> W 1 X z = Cx(drop X) * p51_fD B (W 0) X z /\
               W 3 X z = Cx(drop X) * p51_fD B (W 2) X z /\
               Cx(&2) * (Cx(drop X) * p51_fD B (p51_fD B (W 0)) X z +
                         Cx(&2) * p51_fD B (W 0) X z) =
               p51_Gphi cf W X z + sr 0 X z /\
               Cx(&2) * (Cx(drop X) * p51_fD B (p51_fD B (W 2)) X z +
                         p51_fD B (W 2) X z) =
               p51_Gu cf W X z + sr 1 X z /\
               p51_fD B (W 4) X z = p51_Gp cf W X z + sr 2 X z)`;;

let p51_rad = new_definition
 `p51_rad rc n = rc / &(n + 1)`;;

let p51_stepW = new_definition
 `p51_stepW B h rc (F0:real^1->complex->complex) U0
            (H:num->(real^1->complex->complex)#(real^1->complex->complex)#(real^1->complex->complex))
            n =
    @W:num->real^1->complex->complex.
       p51_vsol B (p51_rad rc n) (p51_cfs B h F0 U0 n)
                (p51_srs B h (\j. FST(H j)) (\j. FST(SND(H j))) n) W`;;

let p51_hist = new_recursive_definition num_RECURSION
 `(p51_hist B h rc (F0:real^1->complex->complex) U0 P0 0 = (\j:num. (F0,U0,P0))) /\
  (!n. p51_hist B h rc F0 U0 P0 (SUC n) =
     \j. if j <= n then p51_hist B h rc F0 U0 P0 n j
         else (p51_stepW B h rc F0 U0 (p51_hist B h rc F0 U0 P0 n) (SUC n) 0,
               p51_stepW B h rc F0 U0 (p51_hist B h rc F0 U0 P0 n) (SUC n) 2,
               p51_stepW B h rc F0 U0 (p51_hist B h rc F0 U0 P0 n) (SUC n) 4))`;;

let p51_seqF = new_definition
 `p51_seqF B h rc (F0:real^1->complex->complex) U0 P0 n =
    FST(p51_hist B h rc F0 U0 P0 n n)`;;

let p51_seqU = new_definition
 `p51_seqU B h rc (F0:real^1->complex->complex) U0 P0 n =
    FST(SND(p51_hist B h rc F0 U0 P0 n n))`;;

let p51_seqP = new_definition
 `p51_seqP B h rc (F0:real^1->complex->complex) U0 P0 n =
    SND(SND(p51_hist B h rc F0 U0 P0 n n))`;;

let NS_P55L51_HIST_STABLE = prove
 (`!B h rc (F0:real^1->complex->complex) U0 P0 m j.
     j <= m ==> p51_hist B h rc F0 U0 P0 m j = p51_hist B h rc F0 U0 P0 j j`,
  REPEAT GEN_TAC THEN SPEC_TAC(`j:num`,`j:num`) THEN SPEC_TAC(`m:num`,`m:num`) THEN
  INDUCT_TAC THENL
   [SIMP_TAC[LE] THEN REWRITE_TAC[p51_hist]; ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  ASM_CASES_TAC `j <= m:num` THENL
   [ASM_SIMP_TAC[p51_hist]; ALL_TAC] THEN
  SUBGOAL_THEN `j = SUC m` SUBST1_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]]);;

let NS_P55L51_SEQ_0 = prove
 (`!B h rc (F0:real^1->complex->complex) U0 P0.
     p51_seqF B h rc F0 U0 P0 0 = F0 /\ p51_seqU B h rc F0 U0 P0 0 = U0 /\
     p51_seqP B h rc F0 U0 P0 0 = P0`,
  REWRITE_TAC[p51_seqF; p51_seqU; p51_seqP; p51_hist]);;

let NS_P55L51_SEQ_SUC = prove
 (`!B h rc (F0:real^1->complex->complex) U0 P0 m.
     let H = p51_hist B h rc F0 U0 P0 m in
     p51_seqF B h rc F0 U0 P0 (SUC m) = p51_stepW B h rc F0 U0 H (SUC m) 0 /\
     p51_seqU B h rc F0 U0 P0 (SUC m) = p51_stepW B h rc F0 U0 H (SUC m) 2 /\
     p51_seqP B h rc F0 U0 P0 (SUC m) = p51_stepW B h rc F0 U0 H (SUC m) 4 /\
     (!j. j <= m ==> FST(H j) = p51_seqF B h rc F0 U0 P0 j /\
                     FST(SND(H j)) = p51_seqU B h rc F0 U0 P0 j)`,
  REPEAT GEN_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[p51_seqF; p51_seqU; p51_seqP] THEN
  REWRITE_TAC[p51_hist; ARITH_RULE `~(SUC m <= m)`] THEN
  SIMP_TAC[NS_P55L51_HIST_STABLE]);;
(* Structural congruence: equal leaves under sums over index ranges. *)
let NS_P55L51_CONG_TAC (leaf:tactic) =
  let is_vsum_eq w =
    try let l = lhs w in
        let f,args = strip_comb l in
        fst(dest_const f) = "vsum" && length args = 2
    with Failure _ -> false in
  let rec tac g =
    (FIRST [REFL_TAC;
            leaf;
            (fun (asl,w as gl) ->
               if is_vsum_eq w
               then (MATCH_MP_TAC VSUM_EQ THEN GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN tac) gl
               else failwith "CONG_TAC: not a sum");
            (fun (asl,w as gl) ->
               if is_abs(lhs w) then (ABS_TAC THEN tac) gl else failwith "CONG_TAC: not abs");
            (MK_COMB_TAC THEN tac)]) g in
  tac;;

let NS_P55L51_QOM_CONG = prove
 (`!B h (U1:num->real^1->complex->complex) U2 k.
     (!j. j <= k ==> U1 j = U2 j) ==> p51_qom B h U1 k = p51_qom B h U2 k`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_qom] THEN
  NS_P55L51_CONG_TAC
   (FIRST_ASSUM MATCH_MP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[IN_NUMSEG]) THEN
    ASM_ARITH_TAC));;

let NS_P55L51_SRS_CONG = prove
 (`!B h (F1:num->real^1->complex->complex) F2 (U1:num->real^1->complex->complex) U2 n.
     1 <= n /\ (!j. j < n ==> F1 j = F2 j) /\ (!j. j < n ==> U1 j = U2 j)
     ==> p51_srs B h F1 U1 n = p51_srs B h F2 U2 n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_srs] THEN
  NS_P55L51_CONG_TAC
   (FIRST [MATCH_MP_TAC NS_P55L51_QOM_CONG THEN GEN_TAC THEN DISCH_TAC THEN
           FIRST_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
           FIRST_ASSUM MATCH_MP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[IN_NUMSEG]) THEN
           ASM_ARITH_TAC]));;
let NS_P55L51_FAMR_MONO = prove
 (`!B O O' (Fm:real^1->complex->complex).
     p51_famr B O Fm /\ O' SUBSET O ==> p51_famr B O' Fm`,
  REWRITE_TAC[p51_famr] THEN MESON_TAC[NS_P55L51_FAM_MONO]);;

let NS_P55L51_RAD = prove
 (`!rc n. &0 < rc /\ rc < &1
          ==> &0 < p51_rad rc n /\ p51_rad rc n < &1 /\ p51_rad rc (SUC n) < p51_rad rc n /\
              p51_rad rc 0 = rc /\ (!m. m <= n ==> p51_rad rc n <= p51_rad rc m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[p51_rad] THEN
  SUBGOAL_THEN `!k. &0 < &(k + 1)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV];
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN TRANS_TAC REAL_LTE_TRANS `&1` THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&1 <= &(n + 1)` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE] THEN ARITH_TAC; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_INV2 THEN ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN ARITH_TAC;
    REWRITE_TAC[ARITH_RULE `0 + 1 = 1`; REAL_DIV_1];
    REPEAT STRIP_TAC THEN REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC]);;

let NS_P55L51_ODOM_FSETUP = prove
 (`!h B r. &0 <= h /\ h < &1 / &100 /\ &0 < B /\ &0 < r /\ r < &1
           ==> p51_fsetup h B (p51_odom r)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_fsetup; NS_P55L51_ODOM_OPEN] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MP_TAC(SPECL [`r:real`; `t:real`] NS_P55L51_REAL_IN_DOM) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    REWRITE_TAC[p51_odom; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`z:complex`; `Cx t`] NORM_TRIANGLE_SUB) THEN
    REWRITE_TAC[COMPLEX_NORM_CX] THEN ASM_REAL_ARITH_TAC]);;
let NS_P55L51_CFS_BOUND = prove
 (`!h B O0 r (F0:real^1->complex->complex) U0 n.
     p51_fsetup h B O0 /\ p51_famr B O0 F0 /\ p51_famr B O0 U0 /\ &0 <= r /\
     p51_cdom r SUBSET O0
     ==> ?a. &0 <= a /\
             !i x w. x IN interval[vec 0,lift B] /\ w IN p51_odom r
                     ==> norm(p51_cfs B h F0 U0 n i x w) <= a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `B:real`; `O0:complex->bool`; `F0:real^1->complex->complex`;
                `U0:real^1->complex->complex`; `n:num`] NS_P55L51_FR_CFS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!i. ?M. &0 <= M /\
            !x w. x IN interval[vec 0,lift B] /\ w IN p51_cdom r
                  ==> norm(p51_cfs B h (F0:real^1->complex->complex) U0 n i x w) <= M`
  MP_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_P55L51_FCONT_BOUNDED THEN EXISTS_TAC `O0:complex->bool` THEN
    ASM_SIMP_TAC[NS_P55L51_CDOM_COMPACT] THEN MATCH_MP_TAC NS_P55L51_FAM_FCONT THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN SIMP_TAC[p51_famr; ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_THEN `M:num->real` ASSUME_TAC) THEN
  MP_TAC(ISPECL [`M:num->real`; `0..15`] UPPER_BOUND_FINITE_SET_REAL) THEN
  REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; LE_0] THEN
  DISCH_THEN(X_CHOOSE_TAC `a:real`) THEN EXISTS_TAC `a:real` THEN CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(M:num->real) 0` THEN ASM_SIMP_TAC[ARITH]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `i <= 15` THENL
   [TRANS_TAC REAL_LE_TRANS `(M:num->real) i` THEN ASM_SIMP_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o CONJUNCT2 o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[NS_P55L51_ODOM_CDOM; SUBSET];
    SUBGOAL_THEN `~(i = 0) /\ ~(i = 1) /\ ~(i = 2) /\ ~(i = 3) /\ ~(i = 4) /\ ~(i = 5) /\
                  ~(i = 6) /\ ~(i = 7) /\ ~(i = 8) /\ ~(i = 9) /\ ~(i = 10) /\ ~(i = 11) /\
                  ~(i = 12) /\ ~(i = 13) /\ ~(i = 14)` STRIP_ASSUME_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[p51_cfs; COMPLEX_NORM_0] THEN
    TRANS_TAC REAL_LE_TRANS `(M:num->real) 0` THEN ASM_SIMP_TAC[ARITH]]);;

let NS_P55L51_VSOL_EXISTS = prove
 (`!h B r0 O0 (cf:num->real^1->complex->complex) sr.
     p51_fsetup h B O0 /\ &0 < r0 /\ p51_cdom r0 SUBSET O0 /\
     (!i. p51_famr B O0 (cf i)) /\ (!i. p51_famr B O0 (sr i)) /\
     (?a. &0 <= a /\
          !i x w. x IN interval[vec 0,lift B] /\ w IN p51_odom r0 ==> norm(cf i x w) <= a)
     ==> ?W. p51_vsol B r0 cf sr W`,
  REWRITE_TAC[p51_famr; p51_fsetup; p51_vsol] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NS_P55L51_VOLTERRA_R THEN
  MAP_EVERY EXISTS_TAC [`O0:complex->bool`; `a:real`] THEN ASM_REWRITE_TAC[]);;
let NS_P55L51_STEP_VSOL = prove
 (`!h B rc (F0:real^1->complex->complex) U0 P0 m.
     &0 <= h /\ h < &1 / &100 /\ &0 < B /\ &0 < rc /\ rc < &1 /\
     p51_famr B (p51_odom rc) F0 /\ p51_famr B (p51_odom rc) U0 /\
     (!j. j <= m ==> p51_famr B (p51_odom(p51_rad rc j)) (p51_seqF B h rc F0 U0 P0 j) /\
                     p51_famr B (p51_odom(p51_rad rc j)) (p51_seqU B h rc F0 U0 P0 j))
     ==> p51_vsol B (p51_rad rc (SUC m)) (p51_cfs B h F0 U0 (SUC m))
                  (p51_srs B h (p51_seqF B h rc F0 U0 P0) (p51_seqU B h rc F0 U0 P0) (SUC m))
                  (p51_stepW B h rc F0 U0 (p51_hist B h rc F0 U0 P0 m) (SUC m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`B:real`; `h:real`; `rc:real`; `F0:real^1->complex->complex`;
                `U0:real^1->complex->complex`; `P0:real^1->complex->complex`; `m:num`]
    NS_P55L51_SEQ_SUC) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `p51_srs B h (\j. FST(p51_hist B h rc F0 U0 P0 m j))
               (\j. FST(SND(p51_hist B h rc (F0:real^1->complex->complex) U0 P0 m j))) (SUC m) =
    p51_srs B h (p51_seqF B h rc F0 U0 P0) (p51_seqU B h rc F0 U0 P0) (SUC m)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L51_SRS_CONG THEN REWRITE_TAC[ARITH_RULE `1 <= SUC m`] THEN
    CONJ_TAC THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[ARITH_RULE `j < SUC m ==> j <= m`];
    ALL_TAC] THEN
  REWRITE_TAC[p51_stepW] THEN ASM_REWRITE_TAC[] THEN CONV_TAC SELECT_CONV THEN
  MP_TAC(SPECL [`rc:real`; `m:num`] NS_P55L51_RAD) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `p51_odom(p51_rad rc m) SUBSET p51_odom rc /\
                (!j. j <= m ==> p51_odom(p51_rad rc m) SUBSET p51_odom(p51_rad rc j))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L51_ODOM_MONO THEN
      SUBGOAL_THEN `p51_rad rc m <= p51_rad rc 0` MP_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ASM_REWRITE_TAC[]];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_ODOM_MONO THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_P55L51_VSOL_EXISTS THEN
  MAP_EVERY EXISTS_TAC [`h:real`; `p51_odom(p51_rad rc m)`] THEN
  SUBGOAL_THEN `p51_fsetup h B (p51_odom(p51_rad rc m))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L51_ODOM_FSETUP THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `p51_famr B (p51_odom(p51_rad rc m)) (F0:real^1->complex->complex) /\
                p51_famr B (p51_odom(p51_rad rc m)) (U0:real^1->complex->complex)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_P55L51_FAMR_MONO THEN
    EXISTS_TAC `p51_odom rc` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`rc:real`; `SUC m`] NS_P55L51_RAD) THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_P55L51_CDOM_ODOM THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_P55L51_FR_CFS THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_P55L51_FR_SRS THEN
    ASM_REWRITE_TAC[ARITH_RULE `1 <= SUC m`] THEN CONJ_TAC THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN MATCH_MP_TAC NS_P55L51_FAMR_MONO THEN
    EXISTS_TAC `p51_odom(p51_rad rc j)` THEN
    ASM_SIMP_TAC[ARITH_RULE `j < SUC m ==> j <= m`];
    MATCH_MP_TAC NS_P55L51_CFS_BOUND THEN
    EXISTS_TAC `p51_odom(p51_rad rc m)` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`rc:real`; `SUC m`] NS_P55L51_RAD) THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      MATCH_MP_TAC NS_P55L51_CDOM_ODOM THEN ASM_REWRITE_TAC[]]]);;
let NS_P55L51_FAMSEQ = prove
 (`!h B rc (F0:real^1->complex->complex) U0 P0.
     &0 <= h /\ h < &1 / &100 /\ &0 < B /\ &0 < rc /\ rc < &1 /\
     p51_famr B (p51_odom rc) F0 /\ p51_famr B (p51_odom rc) U0 /\
     p51_famr B (p51_odom rc) P0
     ==> !n. p51_famr B (p51_odom(p51_rad rc n)) (p51_seqF B h rc F0 U0 P0 n) /\
             p51_famr B (p51_odom(p51_rad rc n)) (p51_seqU B h rc F0 U0 P0 n) /\
             p51_famr B (p51_odom(p51_rad rc n)) (p51_seqP B h rc F0 U0 P0 n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC num_WF THEN INDUCT_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[NS_P55L51_SEQ_0] THEN
    MP_TAC(SPECL [`rc:real`; `0`] NS_P55L51_RAD) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `B:real`; `rc:real`; `F0:real^1->complex->complex`;
                `U0:real^1->complex->complex`; `P0:real^1->complex->complex`; `n:num`]
    NS_P55L51_STEP_VSOL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN
    ASM_SIMP_TAC[ARITH_RULE `j <= n ==> j < SUC n`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`B:real`; `h:real`; `rc:real`; `F0:real^1->complex->complex`;
                `U0:real^1->complex->complex`; `P0:real^1->complex->complex`; `n:num`]
    NS_P55L51_SEQ_SUC) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[p51_vsol; p51_famr] THEN SIMP_TAC[]);;

let NS_P55L51_STEP_EQ = prove
 (`!B h r (FsF:num->real^1->complex->complex) UsF PsF (W:num->real^1->complex->complex) n.
     1 <= n /\ FsF n = W 0 /\ UsF n = W 2 /\ PsF n = W 4 /\
     p51_vsol B r (p51_cfs B h (FsF 0) (UsF 0) n) (p51_srs B h FsF UsF n) W
     ==> (!z. z IN p51_odom r
              ==> FsF n (vec 0) z = Cx(&0) /\ UsF n (vec 0) z = Cx(&0) /\
                  PsF n (vec 0) z = Cx(&0)) /\
         (!X z. X IN interval[vec 0,lift B] /\ z IN p51_odom r
                ==> p51_qrth B h FsF UsF n X z = Cx(&0) /\
                    p51_qrz B h UsF PsF n X z = Cx(&0) /\
                    p51_fD B (PsF n) X z = p51_qprhs B h FsF UsF n X z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p51_vsol] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  TRY(CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
  MAP_EVERY X_GEN_TAC [`X:real^1`; `z:complex`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `p51_fZ (p51_fM 0 ((W:num->real^1->complex->complex) 2)) X z =
                p51_fM 0 (p51_fZ (W 2)) X z` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L51_FZ_M THEN
    MAP_EVERY EXISTS_TAC [`B:real`; `p51_odom r`] THEN
    ASM_SIMP_TAC[NS_P55L51_ODOM_OPEN; NS_P55L51_FAM_FCONT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`X:real^1`; `z:complex`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPECL [`B:real`; `h:real`; `FsF:num->real^1->complex->complex`;
                `UsF:num->real^1->complex->complex`; `W:num->real^1->complex->complex`;
                `n:num`; `X:real^1`; `z:complex`] NS_P55L51_ID_RTH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`B:real`; `h:real`; `FsF:num->real^1->complex->complex`;
                `UsF:num->real^1->complex->complex`; `PsF:num->real^1->complex->complex`;
                `W:num->real^1->complex->complex`;
                `n:num`; `X:real^1`; `z:complex`] NS_P55L51_ID_RZ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(SPECL [`B:real`; `h:real`; `FsF:num->real^1->complex->complex`;
                `UsF:num->real^1->complex->complex`; `W:num->real^1->complex->complex`;
                `n:num`; `X:real^1`; `z:complex`] NS_P55L51_ID_PRHS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[COMPLEX_RING `a + b - c = Cx(&0) <=> c = a + b`] THEN
  ASM_REWRITE_TAC[]);;

let NS_P55L51_FAMSEQ_EQ = prove
 (`!h B rc (F0:real^1->complex->complex) U0 P0 n.
     &0 <= h /\ h < &1 / &100 /\ &0 < B /\ &0 < rc /\ rc < &1 /\
     p51_famr B (p51_odom rc) F0 /\ p51_famr B (p51_odom rc) U0 /\
     p51_famr B (p51_odom rc) P0 /\ 1 <= n
     ==> (!z. z IN p51_odom(p51_rad rc n)
              ==> p51_seqF B h rc F0 U0 P0 n (vec 0) z = Cx(&0) /\
                  p51_seqU B h rc F0 U0 P0 n (vec 0) z = Cx(&0) /\
                  p51_seqP B h rc F0 U0 P0 n (vec 0) z = Cx(&0)) /\
         (!X z. X IN interval[vec 0,lift B] /\ z IN p51_odom(p51_rad rc n)
                ==> p51_qrth B h (p51_seqF B h rc F0 U0 P0) (p51_seqU B h rc F0 U0 P0) n X z =
                    Cx(&0) /\
                    p51_qrz B h (p51_seqU B h rc F0 U0 P0) (p51_seqP B h rc F0 U0 P0) n X z =
                    Cx(&0) /\
                    p51_fD B (p51_seqP B h rc F0 U0 P0 n) X z =
                    p51_qprhs B h (p51_seqF B h rc F0 U0 P0) (p51_seqU B h rc F0 U0 P0) n X z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `?m. n = SUC m` (X_CHOOSE_THEN `m:num` SUBST_ALL_TAC) THENL
   [EXISTS_TAC `n - 1` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `B:real`; `rc:real`; `F0:real^1->complex->complex`;
                `U0:real^1->complex->complex`; `P0:real^1->complex->complex`]
    NS_P55L51_FAMSEQ) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `B:real`; `rc:real`; `F0:real^1->complex->complex`;
                `U0:real^1->complex->complex`; `P0:real^1->complex->complex`; `m:num`]
    NS_P55L51_STEP_VSOL) THEN
  ASM_SIMP_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`B:real`; `h:real`; `rc:real`; `F0:real^1->complex->complex`;
                `U0:real^1->complex->complex`; `P0:real^1->complex->complex`; `m:num`]
    NS_P55L51_SEQ_SUC) THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_P55L51_STEP_EQ THEN
  EXISTS_TAC `p51_stepW B h rc (F0:real^1->complex->complex) U0
                (p51_hist B h rc F0 U0 P0 m) (SUC m)` THEN
  ASM_REWRITE_TAC[ARITH_RULE `1 <= SUC m`; NS_P55L51_SEQ_0]);;

(* ------------------------------------------------------------------------- *)
(* Representations from iterated partials on the strip; boundary values.    *)
(* ------------------------------------------------------------------------- *)

let NS_P55L51_ALL_12 = prove
 (`!l. ALL (\i. 1 <= i /\ i <= dimindex(:2)) l <=> ALL (\i. i = 1 \/ i = 2) l`,
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[ALL; DIMINDEX_2] THEN
  MATCH_MP_TAC(TAUT `(a <=> b) ==> (a /\ c <=> b /\ c)`) THEN ARITH_TAC);;

let NS_P55L51_REPK_FROM_LISTS = prove
 (`!k B c (f:real^2->real^1) (Fm:real^1->complex->complex).
     (!l w. ALL (\i. i = 1 \/ i = 2) l /\ w IN p51_strip c
            ==> iterated_partial l f w = lift(Re(p51_DL B l Fm (lift(w$1)) (Cx(w$2)))) /\
                real(p51_DL B l Fm (lift(w$1)) (Cx(w$2))))
     ==> p51_repk B c k f Fm`,
  INDUCT_TAC THENL
   [REWRITE_TAC[p51_repk; p51_rep0] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`[]:num list`; `w:real^2`]) THEN
    ASM_REWRITE_TAC[ALL; iterated_partial; p51_DL] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN ONCE_REWRITE_TAC[p51_repk] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[p51_rep0] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`[]:num list`; `w:real^2`]) THEN
    ASM_REWRITE_TAC[ALL; iterated_partial; p51_DL] THEN SIMP_TAC[];
    FIRST_ASSUM MATCH_MP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`APPEND l [1]`; `w:real^2`]) THEN
    ASM_REWRITE_TAC[ALL_APPEND; ALL; ITERATED_PARTIAL_APPEND; NS_P55L51_DL_APPEND;
                    iterated_partial; p51_DL];
    FIRST_ASSUM MATCH_MP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`APPEND l [2]`; `w:real^2`]) THEN
    ASM_REWRITE_TAC[ALL_APPEND; ALL; ITERATED_PARTIAL_APPEND; NS_P55L51_DL_APPEND;
                    iterated_partial; p51_DL; ARITH]]);;

let NS_P55L51_REP_FROM_LISTS = prove
 (`!B O c V (f:real^2->real^1) (Fm:real^1->complex->complex).
     smooth_map_on V f /\ p51_fam B O Fm /\
     (!l w. ALL (\i. i = 1 \/ i = 2) l /\ w IN p51_strip c
            ==> iterated_partial l f w = lift(Re(p51_DL B l Fm (lift(w$1)) (Cx(w$2)))) /\
                real(p51_DL B l Fm (lift(w$1)) (Cx(w$2))))
     ==> p51_rep B O c V f Fm`,
  SIMP_TAC[p51_rep; NS_P55L51_REPK_FROM_LISTS]);;

let NS_P55L51_REP_OMONO = prove
 (`!B O O' c V (f:real^2->real^1) (Fm:real^1->complex->complex).
     p51_rep B O c V f Fm /\ O' SUBSET O ==> p51_rep B O' c V f Fm`,
  REWRITE_TAC[p51_rep] THEN MESON_TAC[NS_P55L51_FAM_MONO]);;

let NS_P55L51_SL_BOUNDARY = prove
 (`!B O (H:real^1->complex->complex) (f:real^2->real^1) d (w0:real^2).
     open O /\ p51_fcont B O H /\ (!t. abs t < &1 ==> Cx t IN O) /\ &0 < d /\ d <= B /\
     f continuous_on {w:real^2 | &0 <= w$1 /\ w$1 <= d /\ abs(w$2) < &1} /\
     (!w:real^2. &0 < w$1 /\ w$1 < d /\ abs(w$2) < &1 ==> f w = p51_sl H w) /\
     &0 <= w0$1 /\ w0$1 < d /\ abs(w0$2) < &1
     ==> f w0 = p51_sl H w0`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `rho = (&1 - abs((w0:real^2)$2)) / &2` THEN
  SUBGOAL_THEN `&0 < rho /\ abs((w0:real^2)$2) + rho < &1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "rho" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `s = {w:real^2 | &0 < w$1 /\ w$1 < d /\ abs(w$2 - (w0:real^2)$2) < rho}` THEN
  SUBGOAL_THEN `closure s SUBSET {w:real^2 | &0 <= w$1 /\ w$1 <= d /\ abs(w$2) < &1}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `{w:real^2 | &0 <= w$1 /\ w$1 <= d /\ abs(w$2 - (w0:real^2)$2) <= rho}` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC CLOSURE_MINIMAL THEN CONJ_TAC THENL
       [EXPAND_TAC "s" THEN REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REAL_ARITH_TAC;
        SUBGOAL_THEN `{w:real^2 | &0 <= w$1 /\ w$1 <= d /\ abs(w$2 - (w0:real^2)$2) <= rho} =
                      {w | w$1 >= &0} INTER {w | w$1 <= d} INTER
                      {w | w$2 <= (w0:real^2)$2 + rho} INTER {w | w$2 >= (w0:real^2)$2 - rho}` SUBST1_TAC THENL
         [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
        REPEAT(MATCH_MP_TAC CLOSED_INTER THEN CONJ_TAC) THEN
        REWRITE_TAC[CLOSED_HALFSPACE_COMPONENT_LE; CLOSED_HALFSPACE_COMPONENT_GE]];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:real^2->real^1`; `p51_sl (H:real^1->complex->complex)`]
    CONTINUOUS_AGREE_ON_CLOSURE) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[CONTINUOUS_ON_SUBSET];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `{w:real^2 | &0 <= w$1 /\ w$1 <= d /\ abs(w$2) < &1}` THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `p51_sl (H:real^1->complex->complex) =
                    (\p:real^(1,2)finite_sum. lift(Re(H (fstcart p) (sndcart p)))) o
                    (\w:real^2. pastecart (lift(w$1)) (Cx(w$2)))` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM; p51_sl; FSTCART_PASTECART; SNDCART_PASTECART];
        ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
       [MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN MATCH_MP_TAC LINEAR_PASTECART THEN
        REWRITE_TAC[LINEAR_LIFT_COMPONENT; NS_P55L51_CX2_LINEAR];
        ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `interval[vec 0:real^1,lift B] PCROSS (O:complex->bool)` THEN
      CONJ_TAC THENL
       [SUBGOAL_THEN `(\p:real^(1,2)finite_sum.
                         lift(Re((H:real^1->complex->complex) (fstcart p) (sndcart p)))) =
                      (\z. lift(Re z)) o (\p. H (fstcart p) (sndcart p))` SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
        RULE_ASSUM_TAC(REWRITE_RULE[p51_fcont]) THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
        REWRITE_TAC[linear; RE_ADD; RE_MUL_CX; LIFT_ADD; LIFT_CMUL; COMPLEX_CMUL];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; PASTECART_IN_PCROSS;
                    NS_P55L51_IN_IB; LIFT_DROP] THEN
        REPEAT STRIP_TAC THEN TRY(FIRST_X_ASSUM MATCH_MP_TAC) THEN ASM_REAL_ARITH_TAC];
      EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[CLOSURE_APPROACHABLE] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  EXISTS_TAC `w0 + (min (e / &2) ((d - w0$1) / &2)) % basis 1:real^2` THEN
  EXPAND_TAC "s" THEN
  SIMP_TAC[IN_ELIM_THM; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; BASIS_COMPONENT;
           DIMINDEX_2; ARITH; REAL_MUL_RID; REAL_MUL_RZERO; REAL_ADD_RID] THEN
  REWRITE_TAC[dist; VECTOR_ARITH `(a + b) - a:real^N = b`; NORM_MUL] THEN
  SIMP_TAC[NORM_BASIS; DIMINDEX_2; ARITH; REAL_MUL_RID] THEN
  ASM_REAL_ARITH_TAC);;
let NS_P55L51_STRIP_LISTS = prove
 (`!B O c d (Fm:real^1->complex->complex) (f:real^2->real^1).
     &0 < B /\ open O /\ (!t. abs t < &1 ==> Cx t IN O) /\ p51_famr B O Fm /\
     &0 < c /\ c < d /\ d <= B /\
     (!l. ALL (\i. i = 1 \/ i = 2) l
          ==> (iterated_partial l f) continuous_on
              {w:real^2 | &0 <= w$1 /\ w$1 <= d /\ abs(w$2) < &1}) /\
     (!w:real^2. &0 < w$1 /\ w$1 < d /\ abs(w$2) < &1 ==> f w = p51_sl Fm w)
     ==> !l w. ALL (\i. i = 1 \/ i = 2) l /\ w IN p51_strip c
               ==> iterated_partial l f w =
                   lift(Re(p51_DL B l Fm (lift(w$1)) (Cx(w$2)))) /\
                   real(p51_DL B l Fm (lift(w$1)) (Cx(w$2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `p51_fam B O (Fm:real^1->complex->complex) /\ p51_rr B Fm`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[p51_famr]; ALL_TAC] THEN
  ABBREV_TAC `Q = {w:real^2 | &0 < w$1 /\ w$1 < d /\ abs(w$2) < &1}` THEN
  SUBGOAL_THEN `open (Q:real^2->bool) /\ Q SUBSET p51_slab B O` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN CONJ_TAC THENL
     [SUBGOAL_THEN `{w:real^2 | &0 < w$1 /\ w$1 < d /\ abs(w$2) < &1} =
                    {w | w$1 > &0} INTER {w | w$1 < d} INTER
                    {w | w$2 < &1} INTER {w | w$2 > -- &1}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
      REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; OPEN_HALFSPACE_COMPONENT_GT];
      REWRITE_TAC[SUBSET; IN_ELIM_THM; p51_slab] THEN REPEAT STRIP_TAC THEN
      TRY(FIRST_X_ASSUM MATCH_MP_TAC) THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`B:real`; `O:complex->bool`; `Fm:real^1->complex->complex`]
    NS_P55L51_SL_SMOOTH) THEN
  ASM_REWRITE_TAC[NS_P55L51_ALL_12] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!l w. ALL (\i. i = 1 \/ i = 2) l /\ w IN Q
          ==> iterated_partial l (f:real^2->real^1) w = p51_sl (p51_DL B l Fm) w`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `iterated_partial l (p51_sl (Fm:real^1->complex->complex)) w` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`l:num list`; `Q:real^2->bool`; `f:real^2->real^1`;
                     `p51_sl (Fm:real^1->complex->complex)`]
        NS_JET_ITERATED_PARTIAL_LOCAL_OPEN) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN EXPAND_TAC "Q" THEN REWRITE_TAC[IN_ELIM_THM] THEN
        ASM_SIMP_TAC[];
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `w:real^2`] THEN STRIP_TAC THEN
  UNDISCH_TAC `(w:real^2) IN p51_strip c` THEN REWRITE_TAC[p51_strip; IN_ELIM_THM] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM p51_sl] THEN
    MATCH_MP_TAC NS_P55L51_SL_BOUNDARY THEN
    MAP_EVERY EXISTS_TAC [`B:real`; `O:complex->bool`; `d:real`] THEN
    ASM_SIMP_TAC[ETA_AX] THEN REPEAT CONJ_TAC THEN
    FIRST [ASM_REAL_ARITH_TAC;
           MATCH_MP_TAC NS_P55L51_FAM_FCONT THEN ASM_SIMP_TAC[NS_P55L51_FAM_DL];
           REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
           EXPAND_TAC "Q" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL [`l:num list`; `B:real`; `O:complex->bool`; `Fm:real^1->complex->complex`]
      NS_P55L51_RR_DL) THEN
    ASM_REWRITE_TAC[p51_rr] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[NS_P55L51_IN_IB; LIFT_DROP] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Extension across the axis X = 0.  Space-time coordinates                  *)
(* z = pastecart x t on real^(1,1)finite_sum with eta = x and X = -t, so the *)
(* region X > 0 is t < 0 and the hyperplane lemma of ns_time_ext applies.    *)
(* ------------------------------------------------------------------------- *)

let p51_tinv = new_definition
 `p51_tinv (z:real^(1,1)finite_sum) = vector[--(drop(sndcart z)); drop(fstcart z)]:real^2`;;

let p51_tU = new_definition
 `p51_tU B (O:complex->bool) =
    {z:real^(1,1)finite_sum | --B < drop(sndcart z) /\ drop(sndcart z) < &0 /\
                              Cx(drop(fstcart z)) IN O}`;;

let p51_ts = new_definition
 `p51_ts (Hm:real^1->complex->complex) (z:real^(1,1)finite_sum) = p51_sl Hm (p51_tinv z)`;;

let p51_TL = new_recursive_definition list_RECURSION
 `(!B (Fm:real^1->complex->complex). p51_TL B [] Fm = Fm) /\
  (!B i l (Fm:real^1->complex->complex).
     p51_TL B (CONS i l) Fm =
       if i = 1 then p51_fZ (p51_TL B l Fm)
       else (\X w. --(p51_fD B (p51_TL B l Fm) X w)))`;;

let NS_P55L51_DIMINDEX_11 = prove
 (`dimindex(:(1,1)finite_sum) = 2`,
  REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_1] THEN ARITH_TAC);;

let NS_P55L51_TINV_LINEAR = prove
 (`linear p51_tinv`,
  REWRITE_TAC[linear; p51_tinv; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
              VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; FSTCART_ADD; SNDCART_ADD;
              FSTCART_CMUL; SNDCART_CMUL; DROP_ADD; DROP_CMUL] THEN
  REAL_ARITH_TAC);;

let NS_P55L51_TU_OPEN = prove
 (`!B O. open O ==> open(p51_tU B O)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `p51_tU B O =
     {z:real^(1,1)finite_sum | (lift o drop o sndcart) z IN {x:real^1 | x$1 > --B}} INTER
     {z | (lift o drop o sndcart) z IN {x:real^1 | x$1 < &0}} INTER
     {z | (Cx o drop o fstcart) z IN O}` SUBST1_TAC THENL
   [REWRITE_TAC[p51_tU; EXTENSION; IN_INTER; IN_ELIM_THM; o_THM; GSYM drop; LIFT_DROP;
                real_gt];
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT] THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN
  REWRITE_TAC[linear; o_THM; FSTCART_ADD; SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL;
              DROP_ADD; DROP_CMUL; LIFT_ADD; LIFT_CMUL; LIFT_DROP; CX_ADD; CX_MUL;
              COMPLEX_CMUL]);;

let NS_P55L51_TU_SLAB = prove
 (`!B O z. z IN p51_tU B O ==> p51_tinv z IN p51_slab B O`,
  REWRITE_TAC[p51_tU; p51_slab; p51_tinv; IN_ELIM_THM; VECTOR_2] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NS_P55L51_FAM_TL = prove
 (`!l B O (Fm:real^1->complex->complex).
     &0 < B /\ open O /\ p51_fam B O Fm ==> p51_fam B O (p51_TL B l Fm)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[p51_TL] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `p51_fam B O (p51_TL B t (Fm:real^1->complex->complex))` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  COND_CASES_TAC THENL
   [ASM_MESON_TAC[NS_P55L51_FAM_FZ];
    REWRITE_TAC[p51_fam] THEN GEN_TAC THEN MATCH_MP_TAC NS_P55L51_FC_NEG THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    MP_TAC(SPECL [`B:real`; `O:complex->bool`; `p51_TL B t (Fm:real^1->complex->complex)`]
      NS_P55L51_FAM_FD) THEN ASM_REWRITE_TAC[p51_fam] THEN SIMP_TAC[]]);;

let NS_P55L51_TS_HASDER = prove
 (`!B O (G:real^1->complex->complex) z.
     &0 < B /\ open O /\ p51_fam B O G /\ z IN p51_tU B O
     ==> (p51_ts G has_derivative
          (\v. vsum(1..dimindex(:(1,1)finite_sum))
                (\i. v$i % p51_ts (if i = 1 then p51_fZ G
                                   else (\X w. --(p51_fD B G X w))) z))) (at z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`B:real`; `O:complex->bool`; `G:real^1->complex->complex`;
                `p51_tinv z`] NS_P55L51_SL_HASDER) THEN
  ASM_SIMP_TAC[NS_P55L51_TU_SLAB] THEN DISCH_TAC THEN
  SUBGOAL_THEN `p51_ts (G:real^1->complex->complex) = p51_sl G o p51_tinv` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; p51_ts]; ALL_TAC] THEN
  MP_TAC(ISPECL [`p51_tinv`; `p51_sl (G:real^1->complex->complex)`; `p51_tinv`;
                 `\v:real^2. vsum(1..dimindex(:2))
                        (\i. v$i % p51_sl (if i = 1 then p51_fD B G else p51_fZ G)
                                          (p51_tinv z))`; `z:real^(1,1)finite_sum`]
    DIFF_CHAIN_AT) THEN
  ASM_SIMP_TAC[HAS_DERIVATIVE_LINEAR; NS_P55L51_TINV_LINEAR] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; DIMINDEX_2; NS_P55L51_DIMINDEX_11] THEN
  X_GEN_TAC `v:real^(1,1)finite_sum` THEN
  REWRITE_TAC[VSUM_2; ARITH; p51_ts; p51_tinv; VECTOR_2] THEN
  REWRITE_TAC[p51_sl; RE_NEG; LIFT_NEG] THEN
  SUBGOAL_THEN `(v:real^(1,1)finite_sum)$1 = drop(fstcart v) /\ v$2 = drop(sndcart v)`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[drop; fstcart; sndcart] THEN
    SIMP_TAC[LAMBDA_BETA; DIMINDEX_1; DIMINDEX_FINITE_SUM; ARITH; LE_REFL];
    ALL_TAC] THEN
  VECTOR_ARITH_TAC);;
let NS_P55L51_TS_SMOOTH = prove
 (`!B O (Fm:real^1->complex->complex).
     &0 < B /\ open O /\ p51_fam B O Fm
     ==> (!l. ALL (\i. 1 <= i /\ i <= dimindex(:(1,1)finite_sum)) l
              ==> smooth_map_on (p51_tU B O) (p51_ts (p51_TL B l Fm))) /\
         (!l z. ALL (\i. 1 <= i /\ i <= dimindex(:(1,1)finite_sum)) l /\ z IN p51_tU B O
                ==> iterated_partial l (p51_ts Fm) z = p51_ts (p51_TL B l Fm) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p51_tU B O`; `\l. p51_ts (p51_TL B l (Fm:real^1->complex->complex))`]
    SMOOTH_MAP_ON_PARTIAL_FAMILY) THEN
  MP_TAC(ISPECL [`p51_tU B O`; `\l. p51_ts (p51_TL B l (Fm:real^1->complex->complex))`]
    SMOOTH_MAP_ON_PARTIAL_FAMILY_ITERATED) THEN
  SUBGOAL_THEN `open(p51_tU B O) /\
     (!l z. ALL (\i. 1 <= i /\ i <= dimindex(:(1,1)finite_sum)) l /\ z IN p51_tU B O
            ==> (p51_ts (p51_TL B l (Fm:real^1->complex->complex)) has_derivative
                 (\v. vsum(1..dimindex(:(1,1)finite_sum))
                       (\i. v$i % p51_ts (p51_TL B (CONS i l) Fm) z))) (at z))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_P55L51_TU_OPEN] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[p51_TL] THEN MATCH_MP_TAC NS_P55L51_TS_HASDER THEN
    EXISTS_TAC `O:complex->bool` THEN ASM_SIMP_TAC[NS_P55L51_FAM_TL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`l:num list`; `[]:num list`; `z:real^(1,1)finite_sum`]) THEN
    ASM_REWRITE_TAC[ALL; APPEND_NIL; p51_TL]]);;

let p51_ulb = new_definition
 `p51_ulb rho1 (v:real^(1,1)finite_sum->real^1) <=>
    (?G:real^1->real^1. !e. &0 < e ==> ?d. &0 < d /\
        !z. --d < drop(sndcart z) /\ drop(sndcart z) < &0 /\ abs(drop(fstcart z)) <= rho1
            ==> norm(v z - G(fstcart z)) < e) /\
    (?M d. &0 < d /\
           !z. --d < drop(sndcart z) /\ drop(sndcart z) < &0 /\ abs(drop(fstcart z)) <= rho1
               ==> norm(v z) <= M)`;;

let NS_P55L51_ULB_ADD = prove
 (`!rho1 (v:real^(1,1)finite_sum->real^1) w.
     p51_ulb rho1 v /\ p51_ulb rho1 w ==> p51_ulb rho1 (\z. v z + w z)`,
  REWRITE_TAC[p51_ulb] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `G1:real^1->real^1`)
     (X_CHOOSE_THEN `M1:real` (X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC)))
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `G2:real^1->real^1`)
     (X_CHOOSE_THEN `M2:real` (X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC)))) THEN
  CONJ_TAC THENL
   [EXISTS_TAC `\x:real^1. (G1:real^1->real^1) x + G2 x` THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e / &2`) THEN
    ASM_REWRITE_TAC[REAL_HALF] THEN
    DISCH_THEN(X_CHOOSE_THEN `e1:real` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `e2:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `min e1 e2` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `--e1 < drop(sndcart(z:real^(1,1)finite_sum)) /\
                  --e2 < drop(sndcart z)` STRIP_ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(NORM_ARITH
     `norm(a - c:real^1) < e / &2 /\ norm(b - d) < e / &2 ==> norm((a + b) - (c + d)) < e`) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY EXISTS_TAC [`M1 + M2:real`; `min d1 d2`] THEN
    ASM_REWRITE_TAC[REAL_LT_MIN] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(NORM_ARITH `norm(a:real^1) <= x /\ norm b <= y ==> norm(a + b) <= x + y`) THEN
    CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]);;

let NS_P55L51_ULB_EQ = prove
 (`!rho1 d0 (v:real^(1,1)finite_sum->real^1) w.
     &0 < d0 /\
     (!z. --d0 < drop(sndcart z) /\ drop(sndcart z) < &0 /\ abs(drop(fstcart z)) <= rho1
          ==> v z = w z) /\
     p51_ulb rho1 v ==> p51_ulb rho1 w`,
  REWRITE_TAC[p51_ulb] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (X_CHOOSE_TAC `G:real^1->real^1`)
     (X_CHOOSE_THEN `M:real` (X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC))))) THEN
  CONJ_TAC THENL
   [EXISTS_TAC `G:real^1->real^1` THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `min d d0` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(w:real^(1,1)finite_sum->real^1) z = v z` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    MAP_EVERY EXISTS_TAC [`M:real`; `min d1 d0`] THEN
    ASM_REWRITE_TAC[REAL_LT_MIN] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(w:real^(1,1)finite_sum->real^1) z = v z` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]);;

let NS_P55L51_ULB_MULA = prove
 (`!rho1 (alpha:real^1->real^1) Ma (v:real^(1,1)finite_sum->real^1).
     (!x. norm(alpha x) <= Ma) /\ p51_ulb rho1 v
     ==> p51_ulb rho1 (\z. drop(alpha(fstcart z)) % v z)`,
  REWRITE_TAC[p51_ulb] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (X_CHOOSE_TAC `G:real^1->real^1`)
     (X_CHOOSE_THEN `M:real` (X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC)))) THEN
  SUBGOAL_THEN `&0 <= Ma` ASSUME_TAC THENL
   [ASM_MESON_TAC[NORM_POS_LE; REAL_LE_TRANS]; ALL_TAC] THEN
  CONJ_TAC THENL
   [EXISTS_TAC `\x:real^1. drop((alpha:real^1->real^1) x) % (G:real^1->real^1) x` THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e / (Ma + &1)`) THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 <= Ma ==> &0 < Ma + &1`] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM VECTOR_SUB_LDISTRIB] THEN
    REWRITE_TAC[NORM_MUL] THEN
    TRANS_TAC REAL_LET_TRANS `Ma * (e / (Ma + &1))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN
      CONJ_TAC THENL [ASM_MESON_TAC[NORM_1]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LT_IMP_LE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `Ma * (e / (Ma + &1)) = (Ma * e) / (Ma + &1)` SUBST1_TAC THENL
       [REWRITE_TAC[real_div; REAL_MUL_ASSOC]; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_ARITH `&0 <= Ma ==> &0 < Ma + &1`] THEN
      ASM_REAL_ARITH_TAC];
    MAP_EVERY EXISTS_TAC [`Ma * M:real`; `d1:real`] THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[NORM_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN
    CONJ_TAC THENL [ASM_MESON_TAC[NORM_1]; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;
let NS_P55L51_TS_ULB = prove
 (`!B O (G:real^1->complex->complex) rho1.
     &0 < B /\ p51_fcont B O G /\ (!x. abs x <= rho1 ==> Cx x IN O)
     ==> p51_ulb rho1 (p51_ts G)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `K = interval[vec 0:real^1,lift B] PCROSS interval[lift(--rho1),lift rho1]` THEN
  ABBREV_TAC `psi = \p:real^(1,1)finite_sum.
                       lift(Re((G:real^1->complex->complex) (fstcart p) (Cx(drop(sndcart p)))))` THEN
  SUBGOAL_THEN `compact (K:real^(1,1)finite_sum->bool) /\
                (psi:real^(1,1)finite_sum->real^1) continuous_on K` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "K" THEN SIMP_TAC[COMPACT_PCROSS; COMPACT_INTERVAL] THEN
    SUBGOAL_THEN `(psi:real^(1,1)finite_sum->real^1) =
                  (\q:real^(1,2)finite_sum. lift(Re(G (fstcart q) (sndcart q)))) o
                  (\p:real^(1,1)finite_sum. pastecart (fstcart p) (Cx(drop(sndcart p))))`
    SUBST1_TAC THENL
     [EXPAND_TAC "psi" THEN REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART;
                                        SNDCART_PASTECART];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN MATCH_MP_TAC LINEAR_PASTECART THEN
      REWRITE_TAC[LINEAR_FSTCART] THEN
      REWRITE_TAC[linear; SNDCART_ADD; SNDCART_CMUL; DROP_ADD; DROP_CMUL; CX_ADD; CX_MUL;
                  COMPLEX_CMUL];
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `interval[vec 0:real^1,lift B] PCROSS (O:complex->bool)` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `(\q:real^(1,2)finite_sum.
                       lift(Re((G:real^1->complex->complex) (fstcart q) (sndcart q)))) =
                    (\z. lift(Re z)) o (\q. G (fstcart q) (sndcart q))` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
      RULE_ASSUM_TAC(REWRITE_RULE[p51_fcont]) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
      REWRITE_TAC[linear; RE_ADD; RE_MUL_CX; LIFT_ADD; LIFT_CMUL; COMPLEX_CMUL];
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_PCROSS; PASTECART_IN_PCROSS;
                  FSTCART_PASTECART; SNDCART_PASTECART; IN_INTERVAL_1; LIFT_DROP] THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:real^(1,1)finite_sum.
      --B <= drop(sndcart z) /\ drop(sndcart z) <= &0 /\ abs(drop(fstcart z)) <= rho1
      ==> pastecart (lift(--drop(sndcart z))) (fstcart z) IN K /\
          pastecart (vec 0) (fstcart z) IN K /\
          p51_ts G z = (psi:real^(1,1)finite_sum->real^1)
                         (pastecart (lift(--drop(sndcart z))) (fstcart z))`
  (LABEL_TAC "ZK") THENL
   [REPEAT STRIP_TAC THEN MAP_EVERY EXPAND_TAC ["K"; "psi"] THEN
    REWRITE_TAC[PASTECART_IN_PCROSS; IN_INTERVAL_1; LIFT_DROP; DROP_VEC; FSTCART_PASTECART;
                SNDCART_PASTECART; p51_ts; p51_sl; p51_tinv; VECTOR_2] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[p51_ulb] THEN CONJ_TAC THENL
   [EXISTS_TAC `\x:real^1. (psi:real^(1,1)finite_sum->real^1) (pastecart (vec 0) x)` THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`psi:real^(1,1)finite_sum->real^1`; `K:real^(1,1)finite_sum->bool`]
      COMPACT_UNIFORMLY_CONTINUOUS) THEN
    ASM_REWRITE_TAC[uniformly_continuous_on] THEN
    DISCH_THEN(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `min d B` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN REPEAT STRIP_TAC THEN
    USE_THEN "ZK" (MP_TAC o SPEC `z:real^(1,1)finite_sum`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM dist] THEN ONCE_REWRITE_TAC[DIST_SYM] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[DIST_PASTECART_CANCEL] THEN
    REWRITE_TAC[dist; GSYM LIFT_NUM; GSYM LIFT_SUB; NORM_LIFT] THEN ASM_REAL_ARITH_TAC;
    MP_TAC(ISPECL [`psi:real^(1,1)finite_sum->real^1`; `K:real^(1,1)finite_sum->bool`]
      COMPACT_CONTINUOUS_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
    DISCH_THEN(X_CHOOSE_THEN `M:real` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`M:real`; `B:real`] THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN USE_THEN "ZK" (MP_TAC o SPEC `z:real^(1,1)finite_sum`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN ASM_SIMP_TAC[]]);;
let NS_P55L51_ALPHA_SMOOTH = prove
 (`!(alpha:real^1->real^1) U.
     smooth_map_on (:real^1) alpha /\ open U
     ==> smooth_map_on U (\z:real^(1,1)finite_sum. alpha(fstcart z))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\z:real^(1,1)finite_sum. (alpha:real^1->real^1)(fstcart z)) = alpha o fstcart`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^1)` THEN
  ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^(1,1)finite_sum)` THEN
  REWRITE_TAC[SUBSET_UNIV; TEXT_SMOOTH_MAP_ON_FSTCART_SNDCART]);;

let NS_P55L51_ALPHA_PARTIAL = prove
 (`!(alpha:real^1->real^1) z i.
     smooth_map_on (:real^1) alpha /\ 1 <= i /\ i <= 2
     ==> partial_derivative i (\z:real^(1,1)finite_sum. alpha(fstcart z)) z =
         (if i = 1 then partial_derivative 1 alpha (fstcart z) else vec 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(alpha:real^1->real^1) differentiable (at (fstcart(z:real^(1,1)finite_sum)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^1)` THEN
    ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV]; ALL_TAC] THEN
  ASM_SIMP_TAC[TEXT_PARTIAL_DERIVATIVE_FSTCART_COMPOSE] THEN
  (SUBGOAL_THEN `i = 1 \/ i = 2` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC]) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ARITH] THENL
   [MP_TAC(INST_TYPE [`:1`,`:M`; `:1`,`:N`] (SPEC `1` TEXT_BASIS_LOW)) THEN
    REWRITE_TAC[DIMINDEX_1; LE_REFL] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[partial_derivative];
    MP_TAC(INST_TYPE [`:1`,`:M`; `:1`,`:N`] (SPEC `1` TEXT_BASIS_HIGH)) THEN
    REWRITE_TAC[DIMINDEX_1; LE_REFL; ARITH] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
    MP_TAC(ISPEC `frechet_derivative (alpha:real^1->real^1) (at (fstcart(z:real^(1,1)finite_sum)))`
      LINEAR_0) THEN
    ANTS_TAC THENL [MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[]; SIMP_TAC[]]]);;

let NS_P55L51_ALPHA_DERIV_CLASS = prove
 (`!(alpha:real^1->real^1) k i.
     compact k /\ smooth_map_on (:real^1) alpha /\ (!x. ~(x IN k) ==> alpha x = vec 0)
     ==> smooth_map_on (:real^1) (\x. if i = 1 then partial_derivative 1 alpha x else vec 0) /\
         (!x. ~(x IN k) ==> (if i = 1 then partial_derivative 1 alpha x else vec 0) = vec 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_CASES_TAC `i = 1` THEN
  ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST; ETA_AX] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_REWRITE_TAC[OPEN_UNIV];
    X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `partial_derivative 1 (\x:real^1. vec 0:real^1) x` THEN CONJ_TAC THENL
     [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
      EXISTS_TAC `(:real^1) DIFF k` THEN
      ASM_SIMP_TAC[GSYM closed; COMPACT_IMP_CLOSED; IN_DIFF; IN_UNIV];
      REWRITE_TAC[PARTIAL_DERIVATIVE_CONST]]]);;
let NS_P55L51_ULB_PROD = prove
 (`!n l k (alpha:real^1->real^1) (v:real^(1,1)finite_sum->real^1) U rho1 d0.
     LENGTH l = n /\ ALL (\i. 1 <= i /\ i <= dimindex(:(1,1)finite_sum)) l /\
     compact k /\ smooth_map_on (:real^1) alpha /\ (!x. ~(x IN k) ==> alpha x = vec 0) /\
     open U /\ &0 < d0 /\
     (!z. --d0 < drop(sndcart z) /\ drop(sndcart z) < &0 /\ abs(drop(fstcart z)) <= rho1
          ==> z IN U) /\
     smooth_map_on U v /\
     (!l'. ALL (\i. 1 <= i /\ i <= dimindex(:(1,1)finite_sum)) l'
           ==> p51_ulb rho1 (iterated_partial l' v))
     ==> p51_ulb rho1 (iterated_partial l (\z. drop(alpha(fstcart z)) % v z))`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[LENGTH_EQ_NIL] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[iterated_partial] THEN
    MP_TAC(ISPECL [`alpha:real^1->real^1`; `k:real^1->bool`] TEXT_BOUNDED_COMPACT_SUPPORT) THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON] THEN
    DISCH_THEN(X_CHOOSE_TAC `Ma:real`) THEN
    MATCH_MP_TAC NS_P55L51_ULB_MULA THEN EXISTS_TAC `Ma:real` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `[]:num list`) THEN REWRITE_TAC[ALL; iterated_partial];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `l:num list` NS_JET_LIST_CASES_SNOC) THEN STRIP_TAC THENL
   [UNDISCH_TAC `LENGTH(l:num list) = SUC n` THEN ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `LENGTH(l:num list) = SUC n` THEN
  UNDISCH_TAC `ALL (\i. 1 <= i /\ i <= dimindex(:(1,1)finite_sum)) l` THEN
  ASM_REWRITE_TAC[ALL_APPEND; ALL; LENGTH_APPEND; LENGTH; NS_P55L51_DIMINDEX_11] THEN
  REWRITE_TAC[ARITH_RULE `n + SUC 0 = SUC m <=> n = m`] THEN STRIP_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[NS_JET_ITERATED_PARTIAL_SNOC] THEN
  ABBREV_TAC `alpha1 = \x:real^1. if i = 1 then partial_derivative 1 (alpha:real^1->real^1) x else vec 0` THEN
  SUBGOAL_THEN `smooth_map_on (:real^1) (alpha1:real^1->real^1) /\
                (!x. ~(x IN k) ==> alpha1 x = vec 0)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "alpha1" THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_P55L51_ALPHA_DERIV_CLASS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:real^(1,1)finite_sum. z IN U
        ==> partial_derivative i (\z. drop((alpha:real^1->real^1)(fstcart z)) %
                                     (v:real^(1,1)finite_sum->real^1) z) z =
            (\z. drop(alpha(fstcart z)) % partial_derivative i v z +
                 drop((alpha1:real^1->real^1)(fstcart z)) % v z) z`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:real^(1,1)finite_sum` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`U:real^(1,1)finite_sum->bool`;
                   `\z:real^(1,1)finite_sum. (alpha:real^1->real^1)(fstcart z)`;
                   `v:real^(1,1)finite_sum->real^1`; `i:num`; `z:real^(1,1)finite_sum`]
      NS_JET_PARTIAL_MUL_OPEN) THEN
    ASM_SIMP_TAC[NS_P55L51_ALPHA_SMOOTH] THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "alpha1" THEN ASM_SIMP_TAC[NS_P55L51_ALPHA_PARTIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on U (\z. drop((alpha:real^1->real^1)(fstcart z)) %
                         partial_derivative i (v:real^(1,1)finite_sum->real^1) z) /\
    smooth_map_on U (\z. drop((alpha1:real^1->real^1)(fstcart z)) % v z)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
    ASM_SIMP_TAC[NS_P55L51_ALPHA_SMOOTH; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_P55L51_ULB_EQ THEN EXISTS_TAC `d0:real` THEN
  EXISTS_TAC `\z. iterated_partial l'
                    (\z. drop((alpha:real^1->real^1)(fstcart z)) %
                         partial_derivative i (v:real^(1,1)finite_sum->real^1) z) z +
                  iterated_partial l' (\z. drop((alpha1:real^1->real^1)(fstcart z)) % v z) z` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `z:real^(1,1)finite_sum` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(z:real^(1,1)finite_sum) IN U` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l':num list`; `U:real^(1,1)finite_sum->bool`;
                   `\z. drop((alpha:real^1->real^1)(fstcart z)) %
                        partial_derivative i (v:real^(1,1)finite_sum->real^1) z`;
                   `\z. drop((alpha1:real^1->real^1)(fstcart z)) %
                        (v:real^(1,1)finite_sum->real^1) z`]
      NS_JET_ITERATED_PARTIAL_ADD) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP th
      (ASSUME `(z:real^(1,1)finite_sum) IN U`))]) THEN
    CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`l':num list`; `U:real^(1,1)finite_sum->bool`;
                   `partial_derivative i (\z. drop((alpha:real^1->real^1)(fstcart z)) %
                                              (v:real^(1,1)finite_sum->real^1) z)`;
                   `\z. drop((alpha:real^1->real^1)(fstcart z)) %
                        partial_derivative i (v:real^(1,1)finite_sum->real^1) z +
                        drop((alpha1:real^1->real^1)(fstcart z)) % v z`]
      NS_JET_ITERATED_PARTIAL_LOCAL_OPEN) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC NS_P55L51_ULB_ADD THEN CONJ_TAC THEN REWRITE_TAC[ETA_AX] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THENL
     [MAP_EVERY EXISTS_TAC [`k:real^1->bool`; `U:real^(1,1)finite_sum->bool`; `d0:real`] THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX; NS_P55L51_DIMINDEX_11] THEN
      X_GEN_TAC `l'':num list` THEN DISCH_TAC THEN
      REWRITE_TAC[GSYM NS_JET_ITERATED_PARTIAL_SNOC] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[ALL_APPEND; ALL; NS_P55L51_DIMINDEX_11];
      MAP_EVERY EXISTS_TAC [`k:real^1->bool`; `U:real^(1,1)finite_sum->bool`; `d0:real`] THEN
      ASM_REWRITE_TAC[NS_P55L51_DIMINDEX_11]]]);;
let p51_alph = new_definition
 `p51_alph r = \x:real^1. lift(smooth_bump (&1 + r / &4) (&1 + r / &2) x)`;;

let p51_bet = new_definition
 `p51_bet B c = \s:real^1. lift(smooth_bump ((c + B) / &2) (((c + B) / &2 + B) / &2) s)`;;

let p51_gext = new_definition
 `p51_gext B r c (Fm:real^1->complex->complex) =
    \z:real^(1,1)finite_sum.
       drop(p51_bet B c (sndcart z)) % (drop(p51_alph r (fstcart z)) % p51_ts Fm z)`;;

let NS_P55L51_ALPH_PROPS = prove
 (`!r. &0 < r
       ==> smooth_map_on (:real^1) (p51_alph r) /\
           (!x. norm x <= &1 + r / &4 ==> p51_alph r x = lift(&1)) /\
           (!x. &1 + r / &2 <= norm x ==> p51_alph r x = vec 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_alph] THENL
   [MATCH_MP_TAC SMOOTH_BUMP_SMOOTH THEN ASM_REAL_ARITH_TAC;
    AP_TERM_TAC THEN MATCH_MP_TAC SMOOTH_BUMP_1 THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[GSYM LIFT_NUM] THEN AP_TERM_TAC THEN MATCH_MP_TAC SMOOTH_BUMP_0 THEN
    ASM_REAL_ARITH_TAC]);;

let NS_P55L51_BET_PROPS = prove
 (`!B c. &0 < c /\ c < B
         ==> smooth_map_on (:real^1) (p51_bet B c) /\
             (!s. norm s <= (c + B) / &2 ==> p51_bet B c s = lift(&1)) /\
             (!s. ((c + B) / &2 + B) / &2 <= norm s ==> p51_bet B c s = vec 0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_bet] THENL
   [MATCH_MP_TAC SMOOTH_BUMP_SMOOTH THEN ASM_REAL_ARITH_TAC;
    AP_TERM_TAC THEN MATCH_MP_TAC SMOOTH_BUMP_1 THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[GSYM LIFT_NUM] THEN AP_TERM_TAC THEN MATCH_MP_TAC SMOOTH_BUMP_0 THEN
    ASM_REAL_ARITH_TAC]);;

let NS_P55L51_OPEN_FST_GT = prove
 (`!a. open {z:real^(1,1)finite_sum | a < norm(fstcart z)}`,
  GEN_TAC THEN
  SUBGOAL_THEN `{z:real^(1,1)finite_sum | a < norm(fstcart z)} =
                {z | fstcart z IN (:real^1) DIFF cball(vec 0,a)}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DIFF; IN_UNIV; IN_CBALL_0; REAL_NOT_LE];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  SIMP_TAC[GSYM closed; CLOSED_CBALL; LINEAR_CONTINUOUS_AT; LINEAR_FSTCART]);;

let NS_P55L51_OPEN_REGION1 = prove
 (`!B rho. open {z:real^(1,1)finite_sum | --B < drop(sndcart z) /\ drop(sndcart z) < &0 /\
                                          norm(fstcart z) < rho}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `{z:real^(1,1)finite_sum | --B < drop(sndcart z) /\ drop(sndcart z) < &0 /\
                                          norm(fstcart z) < rho} =
                {z | (lift o drop o sndcart) z IN {x:real^1 | x$1 > --B}} INTER
                {z | (lift o drop o sndcart) z IN {x:real^1 | x$1 < &0}} INTER
                {z | fstcart z IN ball(vec 0,rho)}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; o_THM; GSYM drop; LIFT_DROP; IN_BALL_0;
                real_gt];
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT; OPEN_BALL] THEN
  GEN_TAC THEN MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN
  REWRITE_TAC[LINEAR_FSTCART] THEN
  REWRITE_TAC[linear; o_THM; SNDCART_ADD; SNDCART_CMUL; DROP_ADD; DROP_CMUL; LIFT_ADD;
              LIFT_CMUL; LIFT_DROP]);;

let NS_P55L51_GEXT_SMOOTH = prove
 (`!B r c (Fm:real^1->complex->complex).
     &0 < c /\ c < B /\ &0 < r /\ r < &1 /\ p51_fam B (p51_odom r) Fm
     ==> smooth_map_on {z:real^(1,1)finite_sum | drop(sndcart z) < &0} (p51_gext B r c Fm)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `r:real` NS_P55L51_ALPH_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`B:real`; `c:real`] NS_P55L51_BET_PROPS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (p51_tU B (p51_odom r)) (p51_ts (Fm:real^1->complex->complex))`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`B:real`; `p51_odom r`; `Fm:real^1->complex->complex`] NS_P55L51_TS_SMOOTH) THEN
    ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `[]:num list` o CONJUNCT1) THEN REWRITE_TAC[ALL; p51_TL];
    ALL_TAC] THEN
  REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
  SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_LOCAL_OPEN; TEXT_OPEN_TIME_LT] THEN
  X_GEN_TAC `z0:real^(1,1)finite_sum` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_CASES_TAC `drop(sndcart(z0:real^(1,1)finite_sum)) < --(((c + B) / &2 + B) / &2)` THENL
   [EXISTS_TAC `{z:real^(1,1)finite_sum | drop(sndcart z) < --(((c + B) / &2 + B) / &2)}` THEN
    ASM_REWRITE_TAC[TEXT_OPEN_TIME_LT; IN_ELIM_THM; SUBSET] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_EQ_OPEN THEN
    EXISTS_TAC `\z:real^(1,1)finite_sum. vec 0:real^1` THEN
    SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_CONST; TEXT_OPEN_TIME_LT] THEN
    REWRITE_TAC[IN_ELIM_THM; p51_gext] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `p51_bet B c (sndcart(x:real^(1,1)finite_sum)) = vec 0` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[NORM_1] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[DROP_VEC; VECTOR_MUL_LZERO]];
    ALL_TAC] THEN
  ASM_CASES_TAC `&1 + r / &2 < norm(fstcart(z0:real^(1,1)finite_sum))` THENL
   [EXISTS_TAC `{z:real^(1,1)finite_sum | drop(sndcart z) < &0} INTER
                {z | &1 + r / &2 < norm(fstcart z)}` THEN
    ASM_SIMP_TAC[OPEN_INTER; TEXT_OPEN_TIME_LT; NS_P55L51_OPEN_FST_GT; IN_INTER;
                 IN_ELIM_THM; INTER_SUBSET] THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_EQ_OPEN THEN
    EXISTS_TAC `\z:real^(1,1)finite_sum. vec 0:real^1` THEN
    SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_CONST; OPEN_INTER; TEXT_OPEN_TIME_LT;
             NS_P55L51_OPEN_FST_GT] THEN
    REWRITE_TAC[IN_INTER; IN_ELIM_THM; p51_gext] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `p51_alph r (fstcart(x:real^(1,1)finite_sum)) = vec 0` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[DROP_VEC; VECTOR_MUL_LZERO; VECTOR_MUL_RZERO]];
    ALL_TAC] THEN
  EXISTS_TAC `{z:real^(1,1)finite_sum | --B < drop(sndcart z) /\ drop(sndcart z) < &0 /\
                                        norm(fstcart z) < &1 + &3 * r / &4}` THEN
  REWRITE_TAC[NS_P55L51_OPEN_REGION1; IN_ELIM_THM; SUBSET] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {z:real^(1,1)finite_sum | --B < drop(sndcart z) /\
                     drop(sndcart z) < &0 /\ norm(fstcart z) < &1 + &3 * r / &4}
                  (p51_gext B r c (Fm:real^1->complex->complex))`
   (fun th -> MESON_TAC[th; smooth_map_on]) THEN
  REWRITE_TAC[p51_gext] THEN
  SUBGOAL_THEN `{z:real^(1,1)finite_sum | --B < drop(sndcart z) /\ drop(sndcart z) < &0 /\
                                          norm(fstcart z) < &1 + &3 * r / &4}
                SUBSET p51_tU B (p51_odom r)` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM; p51_tU] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[p51_odom; IN_ELIM_THM] THEN
    EXISTS_TAC `max (-- &1) (min (&1) (drop(fstcart(x:real^(1,1)finite_sum))))` THEN
    REWRITE_TAC[GSYM CX_SUB; COMPLEX_NORM_CX] THEN
    UNDISCH_TAC `norm(fstcart(x:real^(1,1)finite_sum)) < &1 + &3 * r / &4` THEN
    REWRITE_TAC[NORM_1] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
         REWRITE_TAC[NS_P55L51_OPEN_REGION1] THEN CONJ_TAC) THENL
   [SUBGOAL_THEN `(\z:real^(1,1)finite_sum. p51_bet B c (sndcart z)) = p51_bet B c o sndcart`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^1)` THEN
    ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV; NS_P55L51_OPEN_REGION1] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^(1,1)finite_sum)` THEN
    REWRITE_TAC[SUBSET_UNIV; TEXT_SMOOTH_MAP_ON_FSTCART_SNDCART];
    MATCH_MP_TAC NS_P55L51_ALPHA_SMOOTH THEN
    ASM_REWRITE_TAC[NS_P55L51_OPEN_REGION1; ETA_AX];
    REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `p51_tU B (p51_odom r)` THEN
    ASM_REWRITE_TAC[]]);;
let NS_P55L51_TU_REGION = prove
 (`!B r rho1 z. &0 < r /\ rho1 < &1 + r /\
                --B < drop(sndcart z) /\ drop(sndcart z) < &0 /\ abs(drop(fstcart z)) <= rho1
                ==> z IN p51_tU B (p51_odom r)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_tU; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[p51_odom; IN_ELIM_THM] THEN
  EXISTS_TAC `max (-- &1) (min (&1) (drop(fstcart(z:real^(1,1)finite_sum))))` THEN
  REWRITE_TAC[GSYM CX_SUB; COMPLEX_NORM_CX] THEN ASM_REAL_ARITH_TAC);;

let NS_P55L51_GEXT_LIMITS = prove
 (`!B r c (Fm:real^1->complex->complex).
     &0 < c /\ c < B /\ &0 < r /\ r < &1 /\ p51_fam B (p51_odom r) Fm
     ==> !l. ALL (\i. 1 <= i /\ i <= dimindex(:(1,1)finite_sum)) l
             ==> ?G:real^1->real^1.
                   !e. &0 < e
                       ==> ?d. &0 < d /\
                               !z. &0 - d < drop(sndcart z) /\ drop(sndcart z) < &0
                                   ==> norm(iterated_partial l (p51_gext B r c Fm) z -
                                            G(fstcart z)) < e`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < B` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `r:real` NS_P55L51_ALPH_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`B:real`; `c:real`] NS_P55L51_BET_PROPS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`B:real`; `p51_odom r`; `Fm:real^1->complex->complex`] NS_P55L51_TS_SMOOTH) THEN
  ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "TS1") (LABEL_TAC "TS2")) THEN
  ABBREV_TAC `au = \z:real^(1,1)finite_sum.
                     drop(p51_alph r (fstcart z)) % p51_ts (Fm:real^1->complex->complex) z` THEN
  SUBGOAL_THEN
   `!z. z IN {z:real^(1,1)finite_sum | --((c + B) / &2) < drop(sndcart z) /\
                                       drop(sndcart z) < &0}
        ==> iterated_partial l (p51_gext B r c (Fm:real^1->complex->complex)) z =
            iterated_partial l (au:real^(1,1)finite_sum->real^1) z`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`l:num list`;
                   `{z:real^(1,1)finite_sum | --((c + B) / &2) < drop(sndcart z) /\
                                              drop(sndcart z) < &0}`;
                   `p51_gext B r c (Fm:real^1->complex->complex)`;
                   `au:real^(1,1)finite_sum->real^1`] NS_JET_ITERATED_PARTIAL_LOCAL_OPEN) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `{z:real^(1,1)finite_sum | --((c + B) / &2) < drop(sndcart z) /\
                                              drop(sndcart z) < &0} =
                    {z | drop(sndcart z) < &0} DIFF {z | drop(sndcart z) <= --((c + B) / &2)}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_DIFF; IN_ELIM_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC OPEN_DIFF THEN REWRITE_TAC[TEXT_OPEN_TIME_LT] THEN
      SUBGOAL_THEN `{z:real^(1,1)finite_sum | drop(sndcart z) <= --((c + B) / &2)} =
                    {z | (lift o drop o sndcart) z IN {x:real^1 | x$1 <= --((c + B) / &2)}}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; o_THM; GSYM drop; LIFT_DROP]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_CLOSED_PREIMAGE_UNIV THEN
      REWRITE_TAC[CLOSED_HALFSPACE_COMPONENT_LE] THEN GEN_TAC THEN
      MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN
      REWRITE_TAC[linear; o_THM; SNDCART_ADD; SNDCART_CMUL; DROP_ADD; DROP_CMUL; LIFT_ADD;
                  LIFT_CMUL; LIFT_DROP];
      REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
      MAP_EVERY EXPAND_TAC ["au"] THEN REWRITE_TAC[p51_gext] THEN
      SUBGOAL_THEN `p51_bet B c (sndcart(y:real^(1,1)finite_sum)) = lift(&1)` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[NORM_1] THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[LIFT_DROP; VECTOR_MUL_LID]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `p51_ulb (&1 + &3 * r / &4) (iterated_partial l (au:real^(1,1)finite_sum->real^1))`
  MP_TAC THENL
   [EXPAND_TAC "au" THEN
    MATCH_MP_TAC NS_P55L51_ULB_PROD THEN
    MAP_EVERY EXISTS_TAC [`LENGTH(l:num list)`; `cball(vec 0:real^1,&1 + r / &2)`;
                          `p51_tU B (p51_odom r)`; `B:real`] THEN
    ASM_REWRITE_TAC[COMPACT_CBALL; IN_CBALL_0; REAL_NOT_LE; ETA_AX] THEN
    ASM_SIMP_TAC[NS_P55L51_TU_OPEN; NS_P55L51_ODOM_OPEN; REAL_LT_IMP_LE; ETA_AX] THEN
    REPEAT CONJ_TAC THEN
    FIRST
     [ASM_REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_TU_REGION THEN
      EXISTS_TAC `&1 + &3 * r / &4` THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      USE_THEN "TS1" (MP_TAC o SPEC `[]:num list`) THEN REWRITE_TAC[ALL; p51_TL] THEN NO_TAC;
      X_GEN_TAC `l':num list` THEN DISCH_TAC THEN MATCH_MP_TAC NS_P55L51_ULB_EQ THEN
      MAP_EVERY EXISTS_TAC [`B:real`; `p51_ts (p51_TL B l' (Fm:real^1->complex->complex))`] THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN USE_THEN "TS2" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_P55L51_TU_REGION THEN
        EXISTS_TAC `&1 + &3 * r / &4` THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC NS_P55L51_TS_ULB THEN
        MAP_EVERY EXISTS_TAC [`B:real`; `p51_odom r`] THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
         [MATCH_MP_TAC NS_P55L51_FAM_FCONT THEN MATCH_MP_TAC NS_P55L51_FAM_TL THEN
          ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN] THEN ASM_REAL_ARITH_TAC;
          REPEAT STRIP_TAC THEN REWRITE_TAC[p51_odom; IN_ELIM_THM] THEN
          EXISTS_TAC `max (-- &1) (min (&1) x)` THEN
          REWRITE_TAC[GSYM CX_SUB; COMPLEX_NORM_CX] THEN ASM_REAL_ARITH_TAC]]];
    ALL_TAC] THEN
  REWRITE_TAC[p51_ulb] THEN
  DISCH_THEN(X_CHOOSE_TAC `G1:real^1->real^1` o CONJUNCT1) THEN
  EXISTS_TAC `\x:real^1. if abs(drop x) <= &1 + &3 * r / &4 then (G1:real^1->real^1) x
                         else vec 0` THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min d1 ((c + B) / &2)` THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[REAL_LT_MIN] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `z:real^(1,1)finite_sum` THEN STRIP_TAC THEN
  SUBGOAL_THEN `iterated_partial l (p51_gext B r c (Fm:real^1->complex->complex)) z =
                iterated_partial l (au:real^(1,1)finite_sum->real^1) z` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[] THEN COND_CASES_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `iterated_partial l (au:real^(1,1)finite_sum->real^1) z = vec 0` SUBST1_TAC THENL
   [MATCH_MP_TAC TEXT_ITERATED_PARTIAL_ZERO_OPEN THEN
    EXISTS_TAC `{z:real^(1,1)finite_sum | &1 + r / &2 < norm(fstcart z)}` THEN
    REWRITE_TAC[NS_P55L51_OPEN_FST_GT; IN_ELIM_THM] THEN CONJ_TAC THENL
     [REWRITE_TAC[NORM_1] THEN ASM_REAL_ARITH_TAC;
      X_GEN_TAC `y:real^(1,1)finite_sum` THEN DISCH_TAC THEN EXPAND_TAC "au" THEN
      REWRITE_TAC[] THEN
      SUBGOAL_THEN `p51_alph r (fstcart(y:real^(1,1)finite_sum)) = vec 0` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[DROP_VEC; VECTOR_MUL_LZERO]]];
    REWRITE_TAC[VECTOR_SUB_REFL; NORM_0] THEN ASM_REWRITE_TAC[]]);;
let NS_P55L51_TMAP_LINEAR = prove
 (`linear (\w:real^2. pastecart (lift(w$2)) (lift(--(w$1))))`,
  MATCH_MP_TAC LINEAR_PASTECART THEN REWRITE_TAC[LINEAR_LIFT_COMPONENT] THEN
  REWRITE_TAC[linear] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM LIFT_ADD; GSYM LIFT_CMUL; LIFT_EQ; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_P55L51_EXT = prove
 (`!B r c (Fm:real^1->complex->complex).
     &0 < c /\ c < B /\ &0 < r /\ r < &1 /\ p51_fam B (p51_odom r) Fm
     ==> ?f:real^2->real^1.
           smooth_map_on (:real^2) f /\
           (!w. &0 < w$1 /\ w$1 < (c + B) / &2 /\ abs(w$2) < &1 ==> f w = p51_sl Fm w)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `r:real` NS_P55L51_ALPH_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`B:real`; `c:real`] NS_P55L51_BET_PROPS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`p51_gext B r c (Fm:real^1->complex->complex)`;
                 `cball(vec 0:real^1,&1 + r / &2)`; `&0`]
    SMOOTH_EXTENSION_PAST_HYPERPLANE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[COMPACT_CBALL] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_P55L51_GEXT_SMOOTH THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_CBALL_0; REAL_NOT_LE; p51_gext] THEN REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `p51_alph r (fstcart(z:real^(1,1)finite_sum)) = vec 0` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[DROP_VEC; VECTOR_MUL_LZERO; VECTOR_MUL_RZERO]];
      MATCH_MP_TAC NS_P55L51_GEXT_LIMITS THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `g':real^(1,1)finite_sum->real^1` STRIP_ASSUME_TAC)] THEN
  EXISTS_TAC `(g':real^(1,1)finite_sum->real^1) o
              (\w:real^2. pastecart (lift(w$2)) (lift(--(w$1))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^(1,1)finite_sum)` THEN
    ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN
    SUBGOAL_THEN `(\w:real^2. pastecart (lift(w$2)) (lift(--(w$1)))) =
                  (\w:real^2. pastecart (lift(w$2)) (lift(--(w$1)))) o (\w:real^2. w)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LINEAR_O THEN
    REWRITE_TAC[OPEN_UNIV; NS_P55L51_TMAP_LINEAR; SMOOTH_MAP_ON_ID];
    ALL_TAC] THEN
  X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN `(g':real^(1,1)finite_sum->real^1) (pastecart (lift((w:real^2)$2)) (lift(--(w$1)))) =
                p51_gext B r c Fm (pastecart (lift(w$2)) (lift(--(w$1))))` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[SNDCART_PASTECART; LIFT_DROP] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[p51_gext; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  SUBGOAL_THEN `p51_bet B c (lift(--((w:real^2)$1))) = lift(&1) /\
                p51_alph r (lift(w$2)) = lift(&1)` (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[NORM_LIFT] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[LIFT_DROP; VECTOR_MUL_LID; p51_ts; p51_tinv; FSTCART_PASTECART;
              SNDCART_PASTECART; LIFT_DROP; REAL_NEG_NEG; NS_P55L51_VEC2_ETA]);;
let NS_P55L51_EXT_REP = prove
 (`!B r c (Fm:real^1->complex->complex).
     &0 < c /\ c < B /\ &0 < r /\ r < &1 /\ p51_famr B (p51_odom r) Fm
     ==> ?f:real^2->real^1.
           smooth_map_on (:real^2) f /\ !V. p51_rep B (p51_odom r) c V f Fm`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `p51_fam B (p51_odom r) (Fm:real^1->complex->complex)` ASSUME_TAC THENL
   [ASM_MESON_TAC[p51_famr]; ALL_TAC] THEN
  MP_TAC(SPECL [`B:real`; `r:real`; `c:real`; `Fm:real^1->complex->complex`] NS_P55L51_EXT) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `f:real^2->real^1` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `V:real^2->bool` THEN MATCH_MP_TAC NS_P55L51_REP_FROM_LISTS THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^2)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_P55L51_STRIP_LISTS THEN
  MAP_EVERY EXISTS_TAC [`p51_odom r`; `(c + B) / &2`] THEN
  ASM_REWRITE_TAC[NS_P55L51_ODOM_OPEN] THEN REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN MP_TAC(SPECL [`r:real`; `t:real`] NS_P55L51_REAL_IN_DOM) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `(:real^2)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_ITERATED_PARTIAL THEN ASM_REWRITE_TAC[OPEN_UNIV]]);;

(* ------------------------------------------------------------------------- *)
(* Collar upgrade: from the uniform analytic collar of the leading profiles  *)
(* to families (Taylor transfer from the real segment, Cauchy estimates).    *)
(* ------------------------------------------------------------------------- *)

let NS_P55L51_CX_VDERIV = prove
 (`!(psi:real->real) psi' s.
     (psi has_real_derivative psi') (atreal s)
     ==> ((\x:real^1. Cx(psi(drop x))) has_vector_derivative Cx psi') (at (lift s))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_REAL_VECTOR_DERIVATIVE_AT; has_vector_derivative] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(\x:real^1. Cx(psi(drop x))) = (\v:real^1. Cx(drop v)) o (lift o psi o drop)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN `(\h:real^1. drop h % Cx psi') =
                (\v:real^1. Cx(drop v)) o (\h. drop h % lift psi')` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; DROP_CMUL; LIFT_DROP; COMPLEX_CMUL; CX_MUL]; ALL_TAC] THEN
  MATCH_MP_TAC DIFF_CHAIN_AT THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
  REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; CX_ADD; CX_MUL; COMPLEX_CMUL]);;

let NS_P55L51_TL0 = prove
 (`!(f:complex->complex) Om (psi:real->real) psi' s d.
     open Om /\ f holomorphic_on Om /\ Cx s IN Om /\ &0 < d /\
     (psi has_real_derivative psi') (atreal s) /\
     (!s'. abs(s' - s) < d ==> f(Cx s') = Cx(psi s'))
     ==> complex_derivative f (Cx s) = Cx psi'`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC VECTOR_DERIVATIVE_UNIQUE_AT THEN
  EXISTS_TAC `\x:real^1. (f:complex->complex)(Cx(drop x))` THEN EXISTS_TAC `lift s` THEN
  CONJ_TAC THENL
   [MP_TAC(INST [`complex_derivative (f:complex->complex) (Cx s)`,`f':complex`;
                 `lift s`,`a:real^1`] HAS_VECTOR_DERIVATIVE_REAL_COMPLEX) THEN
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[HAS_COMPLEX_DERIVATIVE_DIFFERENTIABLE] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_IMP_DIFFERENTIABLE_AT THEN
    EXISTS_TAC `Om:complex->bool` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_AT THEN
    MAP_EVERY EXISTS_TAC [`\x:real^1. Cx((psi:real->real)(drop x))`; `d:real`] THEN
    ASM_SIMP_TAC[NS_P55L51_CX_VDERIV] THEN X_GEN_TAC `y:real^1` THEN
    REWRITE_TAC[dist] THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `norm(y - lift s) < d` THEN
    REWRITE_TAC[NORM_1; DROP_SUB; LIFT_DROP]]);;

let NS_P55L51_PSI2_DERIV = prove
 (`!(H:real^2->real^1) X s.
     H differentiable (at (vector[X; s]))
     ==> ((\s'. drop(H(vector[X; s']))) has_real_derivative
          drop(partial_derivative 2 H (vector[X; s]))) (atreal s)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HAS_REAL_VECTOR_DERIVATIVE_AT; has_vector_derivative] THEN
  SUBGOAL_THEN `(lift o (\s'. drop((H:real^2->real^1)(vector[X; s']))) o drop) =
                H o (\x:real^1. vector[X; drop x])` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN `(\h:real^1. drop h % lift(drop(partial_derivative 2 (H:real^2->real^1)
                                                  (vector[X; s])))) =
                frechet_derivative H (at (vector[X; s])) o (\h:real^1. drop h % basis 2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP; partial_derivative] THEN GEN_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC LINEAR_CMUL THEN
    MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC DIFF_CHAIN_AT THEN CONJ_TAC THENL
   [SUBGOAL_THEN `(\x:real^1. vector[X; drop x]:real^2) =
                  (\x. vector[X; &0] + drop x % basis 2)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
                  VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
      SIMP_TAC[BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\x:real^1. vector[X; &0]:real^2`; `\h:real^1. vec 0:real^2`;
                   `\x:real^1. drop x % basis 2:real^2`; `\h:real^1. drop h % basis 2:real^2`;
                   `at(lift s)`] HAS_DERIVATIVE_ADD) THEN
    REWRITE_TAC[HAS_DERIVATIVE_CONST; VECTOR_ADD_LID] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
      REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; VECTOR_ADD_RDISTRIB; VECTOR_MUL_ASSOC];
      SIMP_TAC[ETA_AX]];
    REWRITE_TAC[VECTOR_2; drop; LIFT_DROP] THEN
    ASM_REWRITE_TAC[GSYM drop; GSYM FRECHET_DERIVATIVE_WORKS]]);;
let NS_P55L51_PSI1_DERIV = prove
 (`!(H:real^2->real^1) x s.
     H differentiable (at (vector[x; s]))
     ==> ((\x'. drop(H(vector[x'; s]))) has_real_derivative
          drop(partial_derivative 1 H (vector[x; s]))) (atreal x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HAS_REAL_VECTOR_DERIVATIVE_AT; has_vector_derivative] THEN
  SUBGOAL_THEN `(lift o (\x'. drop((H:real^2->real^1)(vector[x'; s]))) o drop) =
                H o (\y:real^1. vector[drop y; s])` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN `(\h:real^1. drop h % lift(drop(partial_derivative 1 (H:real^2->real^1)
                                                  (vector[x; s])))) =
                frechet_derivative H (at (vector[x; s])) o (\h:real^1. drop h % basis 1)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP; partial_derivative] THEN GEN_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC LINEAR_CMUL THEN
    MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC DIFF_CHAIN_AT THEN CONJ_TAC THENL
   [SUBGOAL_THEN `(\y:real^1. vector[drop y; s]:real^2) =
                  (\y. vector[&0; s] + drop y % basis 1)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
                  VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
      SIMP_TAC[BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\y:real^1. vector[&0; s]:real^2`; `\h:real^1. vec 0:real^2`;
                   `\y:real^1. drop y % basis 1:real^2`; `\h:real^1. drop h % basis 1:real^2`;
                   `at(lift x)`] HAS_DERIVATIVE_ADD) THEN
    REWRITE_TAC[HAS_DERIVATIVE_CONST; VECTOR_ADD_LID] THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
      REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; VECTOR_ADD_RDISTRIB; VECTOR_MUL_ASSOC];
      SIMP_TAC[ETA_AX]];
    REWRITE_TAC[VECTOR_2; drop; LIFT_DROP] THEN
    ASM_REWRITE_TAC[GSYM drop; GSYM FRECHET_DERIVATIVE_WORKS]]);;

let NS_P55L51_TL1 = prove
 (`!(f:complex->complex) Om (H:real^2->real^1) X V.
     open Om /\ f holomorphic_on Om /\ (!s. abs s < &1 ==> Cx s IN Om) /\
     open V /\ (!s. abs s < &1 ==> vector[X; s] IN V) /\ smooth_map_on V H /\
     (!s. abs s < &1 ==> f(Cx s) = Cx(drop(H(vector[X; s]))))
     ==> !k s. abs s < &1
               ==> higher_complex_derivative k f (Cx s) =
                   Cx(drop(iterated_partial (REPLICATE k 2) H (vector[X; s])))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[higher_complex_derivative; REPLICATE; iterated_partial] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `s:real` THEN DISCH_TAC THEN
  REWRITE_TAC[higher_complex_derivative; REPLICATE; iterated_partial] THEN
  MATCH_MP_TAC NS_P55L51_TL0 THEN
  MAP_EVERY EXISTS_TAC
   [`Om:complex->bool`;
    `\s'. drop(iterated_partial (REPLICATE k 2) (H:real^2->real^1) (vector[X; s']))`;
    `&1 - abs s`] THEN
  ASM_SIMP_TAC[HOLOMORPHIC_HIGHER_COMPLEX_DERIVATIVE; REAL_SUB_LT] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L51_PSI2_DERIV THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `V:real^2->bool` THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]);;

let NS_P55L51_HCD_CMUL = prove
 (`!(f:complex->complex) s n z c.
     open s /\ f holomorphic_on s /\ z IN s
     ==> higher_complex_derivative n (\w. c * f w) z = c * higher_complex_derivative n f z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\w:complex. c:complex`; `f:complex->complex`; `s:complex->bool`; `n:num`;
                 `z:complex`] HIGHER_COMPLEX_DERIVATIVE_MUL) THEN
  ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST; HIGHER_COMPLEX_DERIVATIVE_CONST] THEN
  DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0] THEN REWRITE_TAC[binom; SUB_0; COMPLEX_MUL_LID] THEN
  MATCH_MP_TAC(VECTOR_ARITH `b = vec 0 ==> a + b = a:complex`) THEN
  MATCH_MP_TAC VSUM_EQ_0 THEN REWRITE_TAC[IN_NUMSEG] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(i = 0)` (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; COMPLEX_VEC_0]);;

let NS_P55L51_TL2 = prove
 (`!(f:complex->complex) Om r M.
     &0 < r /\ r < &1 / &2 /\ open Om /\ p51_cdom (&4 * r) SUBSET Om /\
     f holomorphic_on Om /\
     (!k s. abs s < &1
            ==> norm(higher_complex_derivative k f (Cx s)) <= M * &(FACT k) / (&4 * r) pow k)
     ==> !z. z IN p51_odom r ==> norm(f z) <= &2 * M`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:complex` THEN
  REWRITE_TAC[p51_odom; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `s = t * (&1 - r)` THEN
  SUBGOAL_THEN `abs s < &1 /\ norm(z - Cx s) < &2 * r` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL] THEN
      TRANS_TAC REAL_LET_TRANS `&1 * abs(&1 - r)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]; ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC(NORM_ARITH
       `norm(z - Cx t) < r /\ norm(Cx t - Cx s) <= r ==> norm(z - Cx s) < &2 * r`) THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[GSYM CX_SUB; COMPLEX_NORM_CX] THEN
      REWRITE_TAC[REAL_ARITH `t - t * (&1 - r) = t * r`; REAL_ABS_MUL] THEN
      TRANS_TAC REAL_LE_TRANS `&1 * abs r` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]; ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ball(Cx s,&4 * r) SUBSET (Om:complex->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `p51_cdom (&4 * r)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_BALL; p51_cdom; IN_ELIM_THM] THEN X_GEN_TAC `w:complex` THEN
    DISCH_TAC THEN EXISTS_TAC `s:real` THEN
    ONCE_REWRITE_TAC[NORM_SUB] THEN REWRITE_TAC[GSYM dist] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= M` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `s:real`]) THEN
    ASM_REWRITE_TAC[real_pow; REAL_DIV_1; FACT; REAL_MUL_RID] THEN
    MESON_TAC[NORM_POS_LE; REAL_LE_TRANS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:complex->complex`; `Cx s`; `z:complex`; `&4 * r`]
    HOLOMORPHIC_POWER_SERIES) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[HOLOMORPHIC_ON_SUBSET]; ALL_TAC] THEN
    REWRITE_TAC[IN_BALL; dist] THEN ONCE_REWRITE_TAC[NORM_SUB] THEN ASM_REAL_ARITH_TAC;
    DISCH_TAC] THEN
  MATCH_MP_TAC SERIES_BOUND THEN
  MAP_EVERY EXISTS_TAC
   [`\n. higher_complex_derivative n f (Cx s) / Cx(&(FACT n)) * (z - Cx s) pow n`;
    `\n. M * (&1 / &2) pow n`; `from 0`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_SUMS] THEN
    MP_TAC(SPECL [`0`; `&1 / &2`] REAL_SUMS_GP) THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN
    DISCH_THEN(MP_TAC o MATCH_MP REAL_SERIES_LMUL) THEN
    DISCH_THEN(MP_TAC o SPEC `M:real`) THEN
    REWRITE_TAC[REAL_ARITH `M * &2 = &2 * M`];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_DIV] THEN
  REWRITE_TAC[COMPLEX_NORM_CX; COMPLEX_NORM_POW; REAL_ABS_NUM] THEN
  SUBGOAL_THEN `&0 < &(FACT n)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT; FACT_LT]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(M * &(FACT n) / (&4 * r) pow n) / &(FACT n) * (&2 * r) pow n` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_DIV; NORM_POS_LE; REAL_LT_IMP_LE];
      ASM_SIMP_TAC[REAL_LE_DIV2_EQ];
      SIMP_TAC[REAL_POW_LE; NORM_POS_LE];
      MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[NORM_POS_LE] THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    SUBGOAL_THEN `(&4 * r) pow n = &2 pow n * (&2 * r) pow n` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_POW_MUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~((&2 * r) pow n = &0) /\ ~(&2 pow n = &0)` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_POW_EQ_0] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_DIV; REAL_POW_ONE] THEN
    UNDISCH_TAC `&0 < &(FACT n)` THEN UNDISCH_TAC `~((&2 * r) pow n = &0)` THEN
    UNDISCH_TAC `~(&2 pow n = &0)` THEN CONV_TAC REAL_FIELD]);;
let NS_P55L51_QMVT = prove
 (`!(phi:real->real) phi1 phi2 a b M.
     (!y. y IN real_interval[a,b]
          ==> (phi has_real_derivative phi1 y) (atreal y) /\
              (phi1 has_real_derivative phi2 y) (atreal y) /\
              abs(phi2 y) <= M)
     ==> !x x'. x IN real_interval[a,b] /\ x' IN real_interval[a,b]
                ==> abs(phi x' - phi x - (x' - x) * phi1 x) <= M * (x' - x) pow 2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(!y. y IN real_interval[a,b] ==> ((phi:real->real) has_real_derivative phi1 y) (atreal y)) /\
    (!y. y IN real_interval[a,b] ==> ((phi1:real->real) has_real_derivative phi2 y) (atreal y)) /\
    (!y. y IN real_interval[a,b] ==> abs((phi2:real->real) y) <= M)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= M` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `abs((phi2:real->real) x)` THEN
    ASM_SIMP_TAC[REAL_ABS_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN real_interval[a,b] ==> abs((phi1:real->real) y - phi1 x) <= M * abs(y - x)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`phi1:real->real`; `phi2:real->real`; `real_interval[a,b]`; `M:real`]
      REAL_DIFFERENTIABLE_BOUND) THEN
    REWRITE_TAC[IS_REALINTERVAL_INTERVAL] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_ATREAL_WITHIN];
      DISCH_TAC THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `real_interval[min x x',max x x'] SUBSET real_interval[a,b]` ASSUME_TAC THENL
   [UNDISCH_TAC `x IN real_interval[a,b]` THEN UNDISCH_TAC `x' IN real_interval[a,b]` THEN
    REWRITE_TAC[SUBSET; IN_REAL_INTERVAL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`\y. (phi:real->real) y - y * phi1(x:real)`; `\y. (phi1:real->real) y - phi1 x`;
                 `real_interval[min x x',max x x']`; `M * abs(x' - x)`]
    REAL_DIFFERENTIABLE_BOUND) THEN
  REWRITE_TAC[IS_REALINTERVAL_INTERVAL] THEN
  ANTS_TAC THENL
   [X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `y IN real_interval[a,b]` ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        MP_TAC(ISPECL [`\y:real. y`; `&1`; `(phi1:real->real) x`; `y:real`]
          HAS_REAL_DERIVATIVE_RMUL_ATREAL) THEN
        REWRITE_TAC[HAS_REAL_DERIVATIVE_ID; REAL_MUL_LID]];
      TRANS_TAC REAL_LE_TRANS `M * abs(y - x)` THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[];
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `y IN real_interval[min x x',max x x']` THEN
        REWRITE_TAC[IN_REAL_INTERVAL] THEN REAL_ARITH_TAC]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`x':real`; `x:real`]) THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b /\ c = d ==> a <= c ==> b <= d`) THEN CONJ_TAC THENL
   [AP_TERM_TAC THEN REAL_ARITH_TAC;
    REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_POW_2; REAL_POW2_ABS]]);;

let NS_P55L51_CDOM_IN_OPEN = prove
 (`!Om. open Om /\ (!t. abs t <= &1 ==> Cx t IN Om) ==> ?e. &0 < e /\ p51_cdom e SUBSET Om`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`IMAGE (\t:real^1. Cx(drop t)) (interval[--vec 1,vec 1])`;
                 `(:complex) DIFF Om`] SEPARATE_COMPACT_CLOSED) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN REWRITE_TAC[COMPACT_INTERVAL] THEN
      MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
      REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; CX_ADD; CX_MUL; COMPLEX_CMUL];
      ASM_REWRITE_TAC[GSYM OPEN_CLOSED];
      REWRITE_TAC[EXTENSION; IN_INTER; IN_DIFF; IN_UNIV; NOT_IN_EMPTY; IN_IMAGE] THEN
      REWRITE_TAC[IN_INTERVAL_1; DROP_NEG; DROP_VEC] THEN
      ASM_MESON_TAC[REAL_ARITH `--(&1) <= x /\ x <= &1 ==> abs x <= &1`]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d / &2` THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  REWRITE_TAC[SUBSET; p51_cdom; IN_ELIM_THM] THEN X_GEN_TAC `w:complex` THEN
  DISCH_THEN(X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THEN
  GEN_REWRITE_TAC I [TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`Cx t`; `w:complex`]) THEN
  ASM_REWRITE_TAC[IN_DIFF; IN_UNIV; IN_IMAGE] THEN
  REWRITE_TAC[NOT_IMP] THEN CONJ_TAC THENL
   [EXISTS_TAC `lift t` THEN REWRITE_TAC[LIFT_DROP; IN_INTERVAL_1; DROP_NEG; DROP_VEC] THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[dist] THEN ONCE_REWRITE_TAC[NORM_SUB] THEN ASM_REAL_ARITH_TAC]);;

let NS_P55L51_QUAD_VDERIV = prove
 (`!(Fn:real^1->complex) D B X K.
     X IN interval[vec 0,lift B] /\ &0 <= K /\
     (!x. x IN interval[vec 0,lift B]
          ==> norm(Fn x - Fn X - drop(x - X) % D) <= K * drop(x - X) pow 2)
     ==> (Fn has_vector_derivative D) (at X within interval[vec 0,lift B])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[has_vector_derivative; HAS_DERIVATIVE_WITHIN_ALT] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN EXISTS_TAC `e / (K + &1)` THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 <= K ==> &0 < K + &1`] THEN
  X_GEN_TAC `y:real^1` THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `K * drop(y - X) pow 2` THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[NORM_1; REAL_POW_2; GSYM REAL_ABS_POW] THEN
  SUBGOAL_THEN `abs(drop(y - X)) * abs(drop(y - X)) = drop(y - X) * drop(y - X)`
   (fun th -> REWRITE_TAC[GSYM th]) THENL
   [REWRITE_TAC[GSYM REAL_ABS_MUL; REAL_ABS_REFL; REAL_LE_SQUARE]; ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  REWRITE_TAC[REAL_ABS_POS] THEN
  TRANS_TAC REAL_LE_TRANS `K * e / (K + &1)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `norm(y - X:real^1) < e / (K + &1)` THEN REWRITE_TAC[NORM_1] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN
    ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ; REAL_ARITH `&0 <= K ==> &0 < K + &1`] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= K /\ &0 < e ==> K * e <= e * (K + &1)`; REAL_LT_IMP_LE]]);;
let NS_P55L51_LIP_JOINT = prove
 (`!B O (Fm:real^1->complex->complex) L.
     &0 <= L /\
     (!X. X IN interval[vec 0,lift B] ==> (Fm X) continuous_on O) /\
     (!X X' z. X IN interval[vec 0,lift B] /\ X' IN interval[vec 0,lift B] /\ z IN O
               ==> norm(Fm X' z - Fm X z) <= L * norm(X' - X))
     ==> (\p:real^(1,2)finite_sum. Fm (fstcart p) (sndcart p)) continuous_on
         (interval[vec 0,lift B] PCROSS O)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "C") (LABEL_TAC "L"))) THEN
  REWRITE_TAC[continuous_on; FORALL_IN_PCROSS] THEN
  MAP_EVERY X_GEN_TAC [`X:real^1`; `z:complex`] THEN STRIP_TAC THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  USE_THEN "C" (MP_TAC o SPEC `X:real^1`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[continuous_on] THEN DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `e / &2`) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min d1 (e / (&2 * (L + &1)))` THEN
  ASM_SIMP_TAC[REAL_LT_MIN; REAL_LT_DIV; REAL_ARITH `&0 <= L ==> &0 < &2 * (L + &1)`] THEN
  REWRITE_TAC[FORALL_PASTECART; PASTECART_IN_PCROSS; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  MAP_EVERY X_GEN_TAC [`X':real^1`; `z':complex`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `dist(X':real^1,X) < e / (&2 * (L + &1)) /\ dist(z':complex,z) < d1`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`pastecart (X':real^1) (z':complex)`; `pastecart (X:real^1) (z:complex)`]
      DIST_FSTCART) THEN
    MP_TAC(ISPECL [`pastecart (X':real^1) (z':complex)`; `pastecart (X:real^1) (z:complex)`]
      DIST_SNDCART) THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[dist] THEN
  MATCH_MP_TAC(GEN_ALL(NORM_ARITH
   `norm(a - b:complex) <= x /\ norm(b - c) < e / &2 /\ x <= e / &2 ==> norm(a - c) < e`)) THEN
  MAP_EVERY EXISTS_TAC [`(Fm:real^1->complex->complex) X z'`; `L * norm(X' - X:real^1)`] THEN
  CONJ_TAC THENL
   [USE_THEN "L" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ONCE_REWRITE_TAC[GSYM dist] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
                  ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(L + &1) * norm(X' - X:real^1) < e / &2` ASSUME_TAC THENL
   [UNDISCH_TAC `dist(X':real^1,X) < e / (&2 * (L + &1))` THEN REWRITE_TAC[dist] THEN
    ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_ARITH `&0 <= L ==> &0 < &2 * (L + &1)`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `L * norm(X' - X:real^1) <= (L + &1) * norm(X' - X)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Collar upgrade, part 2: the collar data (one holomorphic extension G j X  *)
(* with sup bound Bd j for each radial derivative order j), the second      *)
(* order Taylor bound in X transferred by Cauchy estimates, and the smooth   *)
(* family on a fixed thin neighbourhood of the real segment.                *)
(* ------------------------------------------------------------------------- *)

let p51_collar = new_definition
 `p51_collar Om Xan (V0:real^2->bool) (g:real^2->real^1)
             (G:num->real->complex->complex) (Bd:num->real) <=>
    open Om /\ (!t. abs t <= &1 ==> Cx t IN Om) /\ &0 < Xan /\
    open V0 /\ (!w:real^2. &0 <= w$1 /\ w$1 <= Xan /\ abs(w$2) < &1 ==> w IN V0) /\
    smooth_map_on V0 g /\
    (!j X. &0 <= X /\ X <= Xan
           ==> G j X holomorphic_on Om /\ (!zz. zz IN Om ==> norm(G j X zz) <= Bd j) /\
               (!eta. abs eta < &1
                      ==> G j X (Cx eta) =
                          Cx(drop(iterated_partial (REPLICATE j 1) g (vector[X; eta])))))`;;

let NS_P55L51_SCHWARZ_STEP = prove
 (`!V0 (g:real^2->real^1) j k w.
     open V0 /\ smooth_map_on V0 g /\ w IN V0
     ==> partial_derivative 1
           (iterated_partial (REPLICATE k 2) (iterated_partial (REPLICATE j 1) g)) w =
         iterated_partial (REPLICATE k 2) (iterated_partial (REPLICATE (SUC j) 1) g) w`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V0:real^2->bool`; `iterated_partial (REPLICATE j 1) (g:real^2->real^1)`; `1`]
    TEXT_PARTIAL_COMMUTE_ITERATED) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL; DIMINDEX_2; ARITH] THEN
  DISCH_THEN(MP_TAC o SPEC `REPLICATE k 2`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC TEXT_ALL_REPLICATE THEN REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `w:real^2`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REPLICATE; iterated_partial]);;

let NS_P55L51_COL_ETA = prove
 (`!Om Xan V0 (g:real^2->real^1) G Bd r j k x s.
     p51_collar Om Xan V0 g G Bd /\ &0 < r /\ p51_cdom (&4 * r) SUBSET Om /\
     &0 <= x /\ x <= Xan /\ abs s < &1
     ==> higher_complex_derivative k (G j x) (Cx s) =
         Cx(drop(iterated_partial (REPLICATE k 2) (iterated_partial (REPLICATE j 1) g)
                                  (vector[x; s]))) /\
         norm(higher_complex_derivative k (G j x) (Cx s)) <= &(FACT k) * Bd j / (&4 * r) pow k`,
  REWRITE_TAC[p51_collar] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`j:num`; `x:real`]) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`(G:num->real->complex->complex) j x`; `Om:complex->bool`;
                   `iterated_partial (REPLICATE j 1) (g:real^2->real^1)`; `x:real`;
                   `V0:real^2->bool`] NS_P55L51_TL1) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL] THEN CONJ_TAC THEN REPEAT STRIP_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[VECTOR_2] THEN ASM_REAL_ARITH_TAC];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `cball(Cx s,&4 * r) SUBSET (Om:complex->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `p51_cdom (&4 * r)` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; IN_CBALL; p51_cdom; IN_ELIM_THM] THEN X_GEN_TAC `w:complex` THEN
    DISCH_TAC THEN EXISTS_TAC `s:real` THEN ONCE_REWRITE_TAC[NORM_SUB] THEN
    REWRITE_TAC[GSYM dist] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC CAUCHY_INEQUALITY THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `Om:complex->bool` THEN
    ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON];
    MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `Om:complex->bool` THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[BALL_SUBSET_CBALL; SUBSET_TRANS];
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `w:complex` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `cball(Cx s,&4 * r) SUBSET (Om:complex->bool)` THEN
    REWRITE_TAC[SUBSET; IN_CBALL; dist] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC]);;
let NS_P55L51_COL_K = prove
 (`!Om Xan V0 (g:real^2->real^1) G Bd r j k x x' s.
     p51_collar Om Xan V0 g G Bd /\ &0 < r /\ p51_cdom (&4 * r) SUBSET Om /\
     &0 <= x /\ x <= Xan /\ &0 <= x' /\ x' <= Xan /\ abs s < &1
     ==> norm(higher_complex_derivative k (G j x') (Cx s) -
              higher_complex_derivative k (G j x) (Cx s) -
              Cx(x' - x) * higher_complex_derivative k (G (SUC j) x) (Cx s))
         <= (&(FACT k) * Bd (SUC(SUC j)) / (&4 * r) pow k) * (x' - x) pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`Om:complex->bool`; `Xan:real`; `V0:real^2->bool`; `g:real^2->real^1`;
                 `G:num->real->complex->complex`; `Bd:num->real`; `r:real`; `j:num`; `k:num`;
                 `x':real`; `s:real`] NS_P55L51_COL_ETA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`Om:complex->bool`; `Xan:real`; `V0:real^2->bool`; `g:real^2->real^1`;
                 `G:num->real->complex->complex`; `Bd:num->real`; `r:real`; `j:num`; `k:num`;
                 `x:real`; `s:real`] NS_P55L51_COL_ETA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`Om:complex->bool`; `Xan:real`; `V0:real^2->bool`; `g:real^2->real^1`;
                 `G:num->real->complex->complex`; `Bd:num->real`; `r:real`; `SUC j`; `k:num`;
                 `x:real`; `s:real`] NS_P55L51_COL_ETA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[GSYM CX_MUL; GSYM CX_SUB; COMPLEX_NORM_CX] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p51_collar]) THEN
  SUBGOAL_THEN
   `!i. smooth_map_on V0 (iterated_partial (REPLICATE k 2)
                           (iterated_partial (REPLICATE i 1) (g:real^2->real^1)))`
   ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_ITERATED_PARTIAL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_ITERATED_PARTIAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i y. &0 <= y /\ y <= Xan
          ==> ((\y'. drop(iterated_partial (REPLICATE k 2)
                         (iterated_partial (REPLICATE i 1) (g:real^2->real^1)) (vector[y'; s])))
               has_real_derivative
               drop(iterated_partial (REPLICATE k 2)
                         (iterated_partial (REPLICATE (SUC i) 1) g) (vector[y; s]))) (atreal y)`
   ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `vector[y; s] IN (V0:real^2->bool)` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[VECTOR_2] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`V0:real^2->bool`; `g:real^2->real^1`; `i:num`; `k:num`; `vector[y; s]:real^2`]
      NS_P55L51_SCHWARZ_STEP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC NS_P55L51_PSI1_DERIV THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `V0:real^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\y'. drop(iterated_partial (REPLICATE k 2)
             (iterated_partial (REPLICATE j 1) (g:real^2->real^1)) (vector[y'; s]))`;
    `\y'. drop(iterated_partial (REPLICATE k 2)
             (iterated_partial (REPLICATE (SUC j) 1) (g:real^2->real^1)) (vector[y'; s]))`;
    `\y'. drop(iterated_partial (REPLICATE k 2)
             (iterated_partial (REPLICATE (SUC(SUC j)) 1) (g:real^2->real^1)) (vector[y'; s]))`;
    `&0`; `Xan:real`; `&(FACT k) * Bd (SUC(SUC j)) / (&4 * r) pow k`] NS_P55L51_QMVT) THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN ANTS_TAC THENL
   [X_GEN_TAC `y:real` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`Om:complex->bool`; `Xan:real`; `V0:real^2->bool`; `g:real^2->real^1`;
                   `G:num->real->complex->complex`; `Bd:num->real`; `r:real`; `SUC(SUC j)`;
                   `k:num`; `y:real`; `s:real`] NS_P55L51_COL_ETA) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> MP_TAC(CONJUNCT2 th) THEN REWRITE_TAC[CONJUNCT1 th]) THEN
    REWRITE_TAC[COMPLEX_NORM_CX];
    DISCH_THEN(MP_TAC o SPECL [`x:real`; `x':real`]) THEN ASM_REWRITE_TAC[]]);;

let NS_P55L51_COL_DIFF = prove
 (`!Om Xan V0 (g:real^2->real^1) G Bd r j x x' z.
     p51_collar Om Xan V0 g G Bd /\ &0 < r /\ r < &1 / &2 /\ p51_cdom (&4 * r) SUBSET Om /\
     &0 <= x /\ x <= Xan /\ &0 <= x' /\ x' <= Xan /\ z IN p51_odom r
     ==> norm(G j x' z - G j x z - Cx(x' - x) * G (SUC j) x z)
         <= &2 * (Bd (SUC(SUC j)) * (x' - x) pow 2)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p51_collar]) THEN
  SUBGOAL_THEN `!i y. &0 <= y /\ y <= Xan ==> (G:num->real->complex->complex) i y holomorphic_on Om`
    ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\w. (G:num->real->complex->complex) j x' w - G j x w - Cx(x' - x) * G (SUC j) x w`;
    `Om:complex->bool`; `r:real`; `Bd (SUC(SUC j)) * (x' - x) pow 2`] NS_P55L51_TL2) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN ASM_SIMP_TAC[ETA_AX];
        MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_SIMP_TAC[HOLOMORPHIC_ON_CONST; ETA_AX]];
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`k:num`; `s:real`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `Cx s IN Om` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\w. (G:num->real->complex->complex) j x' w - G j x w`;
      `\w. Cx(x' - x) * (G:num->real->complex->complex) (SUC j) x w`;
      `Om:complex->bool`; `k:num`; `Cx s`] HIGHER_COMPLEX_DERIVATIVE_SUB) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC HOLOMORPHIC_ON_SUB THEN ASM_SIMP_TAC[ETA_AX];
        MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_SIMP_TAC[HOLOMORPHIC_ON_CONST; ETA_AX]];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL
     [`(G:num->real->complex->complex) j x'`; `(G:num->real->complex->complex) j x`;
      `Om:complex->bool`; `k:num`; `Cx s`] HIGHER_COMPLEX_DERIVATIVE_SUB) THEN
    ASM_SIMP_TAC[ETA_AX] THEN DISCH_THEN(K ALL_TAC) THEN
    MP_TAC(ISPECL
     [`(G:num->real->complex->complex) (SUC j) x`; `Om:complex->bool`; `k:num`; `Cx s`;
      `Cx(x' - x)`] NS_P55L51_HCD_CMUL) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`Om:complex->bool`; `Xan:real`; `V0:real^2->bool`; `g:real^2->real^1`;
                   `G:num->real->complex->complex`; `Bd:num->real`; `r:real`; `j:num`; `k:num`;
                   `x:real`; `x':real`; `s:real`] NS_P55L51_COL_K) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `a = b ==> x <= a ==> x <= b`) THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    DISCH_THEN(MP_TAC o SPEC `z:complex`) THEN ASM_REWRITE_TAC[]]);;
let NS_P55L51_COL_BASIC = prove
 (`!Om Xan V0 (g:real^2->real^1) G Bd.
     p51_collar Om Xan V0 g G Bd
     ==> &0 < Xan /\ (!j. &0 <= Bd j) /\
         (!j X. &0 <= X /\ X <= Xan
                ==> G j X holomorphic_on Om /\ (!zz. zz IN Om ==> norm(G j X zz) <= Bd j))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p51_collar] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`j:num`; `&0`]) THEN
    ASM_SIMP_TAC[REAL_LE_REFL; REAL_LT_IMP_LE] THEN
    DISCH_THEN(MP_TAC o SPEC `Cx(&0)` o CONJUNCT1 o CONJUNCT2) THEN
    ANTS_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MESON_TAC[NORM_POS_LE; REAL_LE_TRANS];
    ASM_MESON_TAC[]]);;

let NS_P55L51_ODOM_SUB = prove
 (`!r Om. &0 < r /\ p51_cdom (&4 * r) SUBSET Om ==> p51_odom r SUBSET Om`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `p51_cdom (&4 * r)` THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; p51_odom; p51_cdom; IN_ELIM_THM] THEN
  GEN_TAC THEN DISCH_THEN(X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `t:real` THEN ASM_REAL_ARITH_TAC);;

let NS_P55L51_COL_VD = prove
 (`!Om Xan V0 (g:real^2->real^1) G Bd r j X z.
     p51_collar Om Xan V0 g G Bd /\ &0 < r /\ r < &1 / &2 /\ p51_cdom (&4 * r) SUBSET Om /\
     X IN interval[vec 0,lift Xan] /\ z IN p51_odom r
     ==> ((\x. G j (drop x) z) has_vector_derivative G (SUC j) (drop X) z)
         (at X within interval[vec 0,lift Xan])`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_QUAD_VDERIV THEN
  EXISTS_TAC `&2 * (Bd:num->real) (SUC(SUC j))` THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`Om:complex->bool`; `Xan:real`; `V0:real^2->bool`; `g:real^2->real^1`;
                 `G:num->real->complex->complex`; `Bd:num->real`] NS_P55L51_COL_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`Om:complex->bool`; `Xan:real`; `V0:real^2->bool`; `g:real^2->real^1`;
                 `G:num->real->complex->complex`; `Bd:num->real`; `r:real`; `j:num`;
                 `drop(X:real^1)`; `drop(x:real^1)`; `z:complex`] NS_P55L51_COL_DIFF) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[NS_P55L51_IN_IB]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[DROP_SUB; COMPLEX_CMUL] THEN REAL_ARITH_TAC);;

let NS_P55L51_COL_FCONT = prove
 (`!Om Xan V0 (g:real^2->real^1) G Bd r j.
     p51_collar Om Xan V0 g G Bd /\ &0 < r /\ r < &1 / &2 /\ p51_cdom (&4 * r) SUBSET Om
     ==> p51_fcont Xan (p51_odom r) (\X z. G j (drop X) z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`Om:complex->bool`; `Xan:real`; `V0:real^2->bool`; `g:real^2->real^1`;
                 `G:num->real->complex->complex`; `Bd:num->real`] NS_P55L51_COL_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`r:real`; `Om:complex->bool`] NS_P55L51_ODOM_SUB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!X. X IN interval[vec 0,lift Xan]
                    ==> (G:num->real->complex->complex) j (drop X) holomorphic_on p51_odom r`
    ASSUME_TAC THENL
   [REWRITE_TAC[NS_P55L51_IN_IB] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `Om:complex->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[p51_fcont] THEN ASM_SIMP_TAC[ETA_AX] THEN
  MP_TAC(ISPECL [`Xan:real`; `p51_odom r`;
                 `\X:real^1 z:complex. (G:num->real->complex->complex) j (drop X) z`;
                 `Bd (SUC j) + &2 * Bd (SUC(SUC j)) * Xan`] NS_P55L51_LIP_JOINT) THEN
  REWRITE_TAC[ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_ADD THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`X:real^1`; `X':real^1`; `z:complex`] THEN
  REWRITE_TAC[NS_P55L51_IN_IB] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Om:complex->bool`; `Xan:real`; `V0:real^2->bool`; `g:real^2->real^1`;
                 `G:num->real->complex->complex`; `Bd:num->real`; `r:real`; `j:num`;
                 `drop(X:real^1)`; `drop(X':real^1)`; `z:complex`] NS_P55L51_COL_DIFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `z IN (Om:complex->bool)` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `norm(Cx(drop X' - drop X) * (G:num->real->complex->complex) (SUC j) (drop X) z)
                <= abs(drop X' - drop X) * Bd (SUC j)` ASSUME_TAC THENL
   [REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[REAL_ABS_POS] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Bd:num->real) (SUC(SUC j)) * (drop X' - drop X) pow 2 <=
                Bd (SUC(SUC j)) * (abs(drop X' - drop X) * Xan)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN REWRITE_TAC[REAL_POW_2] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[NORM_1; DROP_SUB] THEN
  MATCH_MP_TAC(GEN_ALL(NORM_ARITH
   `norm(a - b - c:complex) <= e1 /\ norm(c) <= e2 /\ e1 + e2 <= e ==> norm(a - b) <= e`)) THEN
  MAP_EVERY EXISTS_TAC
   [`Cx(drop X' - drop X) * (G:num->real->complex->complex) (SUC j) (drop X) z`;
    `&2 * ((Bd:num->real) (SUC(SUC j)) * (drop X' - drop X) pow 2)`;
    `abs(drop X' - drop X) * (Bd:num->real) (SUC j)`] THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NS_P55L51_COL_FC = prove
 (`!Om Xan V0 (g:real^2->real^1) G Bd r.
     p51_collar Om Xan V0 g G Bd /\ &0 < r /\ r < &1 / &2 /\ p51_cdom (&4 * r) SUBSET Om
     ==> !k j. p51_fC k Xan (p51_odom r) (\X z. G j (drop X) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Om:complex->bool`; `Xan:real`; `V0:real^2->bool`; `g:real^2->real^1`;
                 `G:num->real->complex->complex`; `Bd:num->real`] NS_P55L51_COL_BASIC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `j:num` THEN REWRITE_TAC[p51_fC] THEN
    MATCH_MP_TAC NS_P55L51_COL_FCONT THEN
    MAP_EVERY EXISTS_TAC [`Om:complex->bool`; `V0:real^2->bool`; `g:real^2->real^1`;
                          `Bd:num->real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN MATCH_MP_TAC NS_P55L51_FC_SUC_INTRO THEN
  EXISTS_TAC `\X:real^1 z:complex. (G:num->real->complex->complex) (SUC j) (drop X) z` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L51_COL_FCONT THEN
    MAP_EVERY EXISTS_TAC [`Om:complex->bool`; `V0:real^2->bool`; `g:real^2->real^1`;
                          `Bd:num->real`] THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_COL_VD THEN
    MAP_EVERY EXISTS_TAC [`Om:complex->bool`; `V0:real^2->bool`; `g:real^2->real^1`;
                          `Bd:num->real`; `r:real`] THEN ASM_REWRITE_TAC[]]);;

let NS_P55L51_CU_R = prove
 (`!Om. open Om /\ (!t. abs t <= &1 ==> Cx t IN Om)
        ==> ?r. &0 < r /\ r < &1 / &2 /\ p51_cdom (&4 * r) SUBSET Om`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `Om:complex->bool` NS_P55L51_CDOM_IN_OPEN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min (e / &4) (&1 / &4)` THEN
  REPEAT CONJ_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `p51_cdom e` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[SUBSET; p51_cdom; IN_ELIM_THM] THEN GEN_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THEN EXISTS_TAC `t:real` THEN
  ASM_REAL_ARITH_TAC);;

let NS_P55L51_CU = prove
 (`!Om Xan V0 (g:real^2->real^1) G Bd r.
     p51_collar Om Xan V0 g G Bd /\ &0 < r /\ r < &1 / &2 /\ p51_cdom (&4 * r) SUBSET Om
     ==> p51_famr Xan (p51_odom r) (\X z. G 0 (drop X) z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_famr; p51_fam; p51_rr] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`Om:complex->bool`; `Xan:real`; `V0:real^2->bool`; `g:real^2->real^1`;
                   `G:num->real->complex->complex`; `Bd:num->real`; `r:real`] NS_P55L51_COL_FC) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[NS_P55L51_IN_IB] THEN
  MAP_EVERY X_GEN_TAC [`X:real^1`; `t:real`] THEN STRIP_TAC THEN
  UNDISCH_TAC `p51_collar Om Xan V0 (g:real^2->real^1) G Bd` THEN
  REWRITE_TAC[p51_collar] THEN
  DISCH_THEN(MP_TAC o SPECL [`0`; `drop(X:real^1)`] o last o CONJUNCTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `t:real` o CONJUNCT2 o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[REAL_CX]);;

(* ------------------------------------------------------------------------- *)
(* Final assembly of Lemma 5.1: the order-0 representations from the        *)
(* uniform collar, the uncut hierarchy from the family recursion and the    *)
(* smooth extensions, and the conversion to ns_p55_inner on [0, a^2] with   *)
(* a^2 the midpoint of (Xa, Xan).                                           *)
(* ------------------------------------------------------------------------- *)

let p51_vstar = new_definition
 `p51_vstar d0 = {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1}`;;

let NS_P55L51_VSTAR_OPEN = prove
 (`!d0. open(p51_vstar d0)`,
  GEN_TAC THEN REWRITE_TAC[p51_vstar] THEN
  SUBGOAL_THEN `{w:real^2 | --d0 < w$1 /\ abs(w$2) < &1} =
                {w | w$1 > --d0} INTER {w | w$2 > --(&1)} INTER {w | w$2 < &1}`
    SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
    REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT]]);;

let NS_P55L51_SETUP_VSTAR = prove
 (`!h B r c d0. &0 <= h /\ h < &1 / &100 /\ &0 < c /\ c < B /\ &0 < r /\ r < &1 /\ &0 < d0
                ==> p51_setup h B (p51_odom r) c (p51_vstar d0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `B:real`; `r:real`] NS_P55L51_ODOM_FSETUP) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REWRITE_TAC[p51_fsetup] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `p51_strip c SUBSET p51_vstar d0` ASSUME_TAC THENL
   [REWRITE_TAC[p51_vstar; p51_strip; SUBSET; IN_ELIM_THM] THEN
    GEN_TAC THEN STRIP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^2. w IN p51_vstar d0 ==> abs(w$2) < &1` ASSUME_TAC THENL
   [REWRITE_TAC[p51_vstar; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!(w:real^2) s. w IN p51_vstar d0 /\ s IN real_interval[&0,&1]
                               ==> vector[s * w$1; w$2] IN p51_vstar d0` ASSUME_TAC THENL
   [REWRITE_TAC[p51_vstar; IN_ELIM_THM; VECTOR_2; IN_REAL_INTERVAL] THEN
    MAP_EVERY X_GEN_TAC [`w:real^2`; `s:real`] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_CASES_TAC `&0 <= (w:real^2)$1` THENL
     [MATCH_MP_TAC(GEN_ALL(REAL_ARITH `&0 < d /\ &0 <= x ==> --d < x`)) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `&0 <= (&1 - s) * --((w:real^2)$1)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[p51_setup; NS_P55L51_VSTAR_OPEN]);;

let NS_P55L51_ODOM_REAL = prove
 (`!r t. &0 < r /\ abs t <= &1 ==> Cx t IN p51_odom r`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_odom; IN_ELIM_THM] THEN EXISTS_TAC `t:real` THEN
  ASM_REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_NORM_0]);;

let NS_P55L51_ODOM_MONO = prove
 (`!r r'. r <= r' ==> p51_odom r SUBSET p51_odom r'`,
  REWRITE_TAC[SUBSET; p51_odom; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `t:real` THEN ASM_REAL_ARITH_TAC);;

let NS_P55L51_SL_COLLAR = prove
 (`!Om Xan V0 (g:real^2->real^1) G Bd w.
     p51_collar Om Xan V0 g G Bd /\ &0 <= w$1 /\ w$1 <= Xan /\ abs(w$2) < &1
     ==> g w = p51_sl (\X z. G 0 (drop X) z) w`,
  REWRITE_TAC[p51_collar; p51_sl; LIFT_DROP] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `(w:real^2)$1`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `(w:real^2)$2` o CONJUNCT2 o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RE_CX; LIFT_DROP; REPLICATE; iterated_partial; NS_P55L51_VEC2_ETA]);;

let NS_P55L51_REP0 = prove
 (`!B O c V V1 (f:real^2->real^1) (Fm:real^1->complex->complex).
     &0 < B /\ open O /\ (!t. abs t < &1 ==> Cx t IN O) /\ p51_famr B O Fm /\
     &0 < c /\ c < B /\ open V1 /\ smooth_map_on V1 f /\
     (!w:real^2. &0 <= w$1 /\ w$1 <= B /\ abs(w$2) < &1 ==> w IN V1) /\
     V SUBSET V1 /\
     (!w:real^2. &0 < w$1 /\ w$1 < B /\ abs(w$2) < &1 ==> f w = p51_sl Fm w)
     ==> p51_rep B O c V f Fm`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_P55L51_REP_FROM_LISTS THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V1:real^2->bool` THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[p51_famr];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `c:real`; `B:real`;
                 `Fm:real^1->complex->complex`; `f:real^2->real^1`] NS_P55L51_STRIP_LISTS) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[REAL_LE_REFL] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `V1:real^2->bool` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS THEN MATCH_MP_TAC SMOOTH_MAP_ON_ITERATED_PARTIAL THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_MESON_TAC[]]);;

let NS_P55L51_EXT_SEQ = prove
 (`!B rc c (Fq:num->real^1->complex->complex).
     &0 < c /\ c < B /\ &0 < rc /\ rc < &1 /\
     (!n. p51_famr B (p51_odom(p51_rad rc n)) (Fq n))
     ==> ?fs:num->real^2->real^1.
           !n. smooth_map_on (:real^2) (fs n) /\
               !V. p51_rep B (p51_odom(p51_rad rc n)) c V (fs n) (Fq n)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SKOLEM_THM] THEN GEN_TAC THEN
  MATCH_MP_TAC NS_P55L51_EXT_REP THEN ASM_SIMP_TAC[NS_P55L51_RAD]);;

let NS_P55L51_REP_PT = prove
 (`!B O c V (f:real^2->real^1) (Fm:real^1->complex->complex) X eta.
     p51_rep B O c V f Fm /\ &0 <= X /\ X <= c /\ abs eta < &1
     ==> f(vector[X; eta]) = lift(Re(Fm (lift X) (Cx eta)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `c:real`; `V:real^2->bool`; `f:real^2->real^1`;
                 `Fm:real^1->complex->complex`; `vector[X; eta]:real^2`] NS_P55L51_REP_VAL) THEN
  ASM_REWRITE_TAC[p51_strip; IN_ELIM_THM; VECTOR_2] THEN SIMP_TAC[]);;

let NS_P55L51_INNER_HOL = prove
 (`!h B O c V (f:real^2->real^1) (Fm:real^1->complex->complex) j X.
     p51_setup h B O c V /\ p51_rep B O c V f Fm /\ &0 <= X /\ X <= c
     ==> ?G. G holomorphic_on O /\
             !eta. abs eta < &1
                   ==> G(Cx eta) = Cx(drop(iterated_partial (REPLICATE j 1) f (vector[X; eta])))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p51_setup]) THEN
  EXISTS_TAC `p51_DL B (REPLICATE j 1) (Fm:real^1->complex->complex) (lift X)` THEN
  MP_TAC(ISPECL [`REPLICATE j 1`; `h:real`; `B:real`; `O:complex->bool`; `c:real`;
                 `V:real^2->bool`; `f:real^2->real^1`; `Fm:real^1->complex->complex`]
    NS_P55L51_REP_DL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC TEXT_ALL_REPLICATE THEN REWRITE_TAC[]; DISCH_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `p51_fam B O (p51_DL B (REPLICATE j 1) (Fm:real^1->complex->complex))` MP_TAC THENL
     [MATCH_MP_TAC NS_P55L51_FAM_DL THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_MESON_TAC[p51_rep]];
      ALL_TAC] THEN
    REWRITE_TAC[p51_fam] THEN DISCH_THEN(MP_TAC o SPEC `0`) THEN
    REWRITE_TAC[p51_fC; p51_fcont] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN REWRITE_TAC[NS_P55L51_IN_IB; LIFT_DROP] THEN
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `eta:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `c:real`; `V:real^2->bool`;
                   `iterated_partial (REPLICATE j 1) (f:real^2->real^1)`;
                   `p51_DL B (REPLICATE j 1) (Fm:real^1->complex->complex)`;
                   `vector[X; eta]:real^2`] NS_P55L51_REP_VAL) THEN
    ASM_REWRITE_TAC[p51_strip; IN_ELIM_THM; VECTOR_2] THEN
    REWRITE_TAC[REAL] THEN STRIP_TAC THEN ASM_REWRITE_TAC[LIFT_DROP]]);;

let NS_P55L51_INNER_TRACE = prove
 (`!h B O c V (f:real^2->real^1) (Fm:real^1->complex->complex) eta.
     p51_setup h B O c V /\ p51_rep B O c V f Fm /\
     (!z. z IN O ==> Fm (vec 0) z = Cx(&0)) /\ abs eta < &1
     ==> ns_pv f (&0) eta = &0`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p51_setup]) THEN
  MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `c:real`; `V:real^2->bool`; `f:real^2->real^1`;
                 `Fm:real^1->complex->complex`; `&0`; `eta:real`] NS_P55L51_REP_PT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_pv; LIFT_NUM] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(Fm:real^1->complex->complex) (vec 0) (Cx eta) = Cx(&0)` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]; REWRITE_TAC[RE_CX; LIFT_DROP]]);;

let NS_P55L51_HIER = prove
 (`!h B c d0 rc (F0:real^1->complex->complex) U0 P0 (Fp:real^2->real^1) U Pi.
     &0 <= h /\ h < &1 / &100 /\ &0 < c /\ c < B /\ &0 < rc /\ rc < &1 /\
     p51_famr B (p51_odom rc) F0 /\ p51_famr B (p51_odom rc) U0 /\ p51_famr B (p51_odom rc) P0 /\
     p51_rep B (p51_odom rc) c (p51_vstar d0) Fp F0 /\
     p51_rep B (p51_odom rc) c (p51_vstar d0) U U0 /\
     p51_rep B (p51_odom rc) c (p51_vstar d0) Pi P0
     ==> ?Fs Us Ps:num->real^2->real^1.
           Fs 0 = Fp /\ Us 0 = U /\ Ps 0 = Pi /\
           (!n. 1 <= n ==> smooth_map_on (:real^2) (Fs n) /\ smooth_map_on (:real^2) (Us n) /\
                           smooth_map_on (:real^2) (Ps n)) /\
           (!n. p51_rep B (p51_odom(p51_rad rc n)) c (p51_vstar d0) (Fs n)
                        (p51_seqF B h rc F0 U0 P0 n) /\
                p51_rep B (p51_odom(p51_rad rc n)) c (p51_vstar d0) (Us n)
                        (p51_seqU B h rc F0 U0 P0 n) /\
                p51_rep B (p51_odom(p51_rad rc n)) c (p51_vstar d0) (Ps n)
                        (p51_seqP B h rc F0 U0 P0 n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `B:real`; `rc:real`; `F0:real^1->complex->complex`;
                `U0:real^1->complex->complex`; `P0:real^1->complex->complex`]
    NS_P55L51_FAMSEQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`B:real`; `rc:real`; `c:real`; `p51_seqF B h rc F0 U0 P0`] NS_P55L51_EXT_SEQ) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(X_CHOOSE_TAC `fF:num->real^2->real^1`)] THEN
  MP_TAC(ISPECL [`B:real`; `rc:real`; `c:real`; `p51_seqU B h rc F0 U0 P0`] NS_P55L51_EXT_SEQ) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(X_CHOOSE_TAC `fU:num->real^2->real^1`)] THEN
  MP_TAC(ISPECL [`B:real`; `rc:real`; `c:real`; `p51_seqP B h rc F0 U0 P0`] NS_P55L51_EXT_SEQ) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN(X_CHOOSE_TAC `fP:num->real^2->real^1`)] THEN
  EXISTS_TAC `\n. if n = 0 then (Fp:real^2->real^1) else fF n` THEN
  EXISTS_TAC `\n. if n = 0 then (U:real^2->real^1) else fU n` THEN
  EXISTS_TAC `\n. if n = 0 then (Pi:real^2->real^1) else fP n` THEN
  REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(n = 0)` (fun th -> REWRITE_TAC[th]) THENL [ASM_ARITH_TAC; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN ASM_CASES_TAC `n = 0` THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[NS_P55L51_RAD; NS_P55L51_SEQ_0]);;

let NS_P55L51_INNER_OF = prove
 (`!h Xa B c d0 rc (F0:real^1->complex->complex) U0 P0 (Fs:num->real^2->real^1) Us Ps.
     &0 <= h /\ h < &1 / &100 /\ &0 < c /\ c < B /\ Xa < c /\ &0 < d0 /\ &0 < rc /\ rc < &1 /\
     p51_famr B (p51_odom rc) F0 /\ p51_famr B (p51_odom rc) U0 /\ p51_famr B (p51_odom rc) P0 /\
     (!n. 1 <= n ==> smooth_map_on (:real^2) (Fs n) /\ smooth_map_on (:real^2) (Us n) /\
                     smooth_map_on (:real^2) (Ps n)) /\
     (!n. p51_rep B (p51_odom(p51_rad rc n)) c (p51_vstar d0) (Fs n)
                  (p51_seqF B h rc F0 U0 P0 n) /\
          p51_rep B (p51_odom(p51_rad rc n)) c (p51_vstar d0) (Us n)
                  (p51_seqU B h rc F0 U0 P0 n) /\
          p51_rep B (p51_odom(p51_rad rc n)) c (p51_vstar d0) (Ps n)
                  (p51_seqP B h rc F0 U0 P0 n))
     ==> ns_p55_inner h Xa B (sqrt c) Fs Us Ps`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `sqrt c pow 2 = c` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
  REWRITE_TAC[ns_p55_inner] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rc:real`; `n:num`] NS_P55L51_RAD) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `p51_setup h B (p51_odom(p51_rad rc n)) c (p51_vstar d0)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L51_SETUP_VSTAR THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. j <= n
        ==> p51_rep B (p51_odom(p51_rad rc n)) c (p51_vstar d0) (Fs j) (p51_seqF B h rc F0 U0 P0 j) /\
            p51_rep B (p51_odom(p51_rad rc n)) c (p51_vstar d0) (Us j) (p51_seqU B h rc F0 U0 P0 j) /\
            p51_rep B (p51_odom(p51_rad rc n)) c (p51_vstar d0) (Ps j) (p51_seqP B h rc F0 U0 P0 j)`
   (LABEL_TAC "RJ") THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `p51_odom(p51_rad rc n) SUBSET p51_odom(p51_rad rc j)` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_P55L51_ODOM_MONO THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPEC `j:num`) THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_P55L51_REP_OMONO THEN
    EXISTS_TAC `p51_odom(p51_rad rc j)` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `B:real`; `rc:real`; `F0:real^1->complex->complex`;
                `U0:real^1->complex->complex`; `P0:real^1->complex->complex`; `n:num`]
    NS_P55L51_FAMSEQ_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "TR") (LABEL_TAC "EQ")) THEN
  USE_THEN "RJ" (MP_TAC o SPEC `n:num`) THEN REWRITE_TAC[LE_REFL] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(p51_odom(p51_rad rc n)) /\ (!eta. abs eta <= &1 ==> Cx eta IN p51_odom(p51_rad rc n))` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_P55L51_ODOM_REAL] THEN
    MP_TAC(SPECL [`h:real`; `B:real`; `p51_rad rc n`] NS_P55L51_ODOM_FSETUP) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[p51_fsetup]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [EXISTS_TAC `(:real^2)` THEN REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN ASM_SIMP_TAC[];
    X_GEN_TAC `j:num` THEN EXISTS_TAC `p51_odom(p51_rad rc n)` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`X:real`; `g:real^2->real^1`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
    DISCH_THEN(DISJ_CASES_THEN2 SUBST1_TAC (DISJ_CASES_THEN2 SUBST1_TAC SUBST1_TAC)) THEN
    MATCH_MP_TAC NS_P55L51_INNER_HOL THEN
    MAP_EVERY EXISTS_TAC [`h:real`; `B:real`; `c:real`; `p51_vstar d0`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    X_GEN_TAC `eta:real` THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC NS_P55L51_INNER_TRACE THEN
    MAP_EVERY EXISTS_TAC [`h:real`; `B:real`; `p51_odom(p51_rad rc n)`; `c:real`; `p51_vstar d0`] THEN
    ASM_SIMP_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lift X IN interval[vec 0,lift B]` ASSUME_TAC THENL
   [REWRITE_TAC[NS_P55L51_IN_IB; LIFT_DROP] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `Cx eta IN p51_odom(p51_rad rc n)` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REMOVE_THEN "EQ" (MP_TAC o SPECL [`lift X`; `Cx eta`]) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`h:real`; `B:real`; `p51_odom(p51_rad rc n)`; `c:real`; `p51_vstar d0`]
      NS_P55L51_R_RTH) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`n:num`; `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                               `p51_seqF B h rc F0 U0 P0`; `p51_seqU B h rc F0 U0 P0`]) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`B:real`; `p51_odom(p51_rad rc n)`; `c:real`; `p51_vstar d0`;
                   `\w:real^2. lift(ns_p55_rth h Fs Us n (w$1) (w$2))`;
                   `p51_qrth B h (p51_seqF B h rc F0 U0 P0) (p51_seqU B h rc F0 U0 P0) n`;
                   `X:real`; `eta:real`] NS_P55L51_REP_PT) THEN
    ASM_REWRITE_TAC[VECTOR_2; RE_CX; GSYM LIFT_NUM; LIFT_EQ];
    MP_TAC(ISPECL [`h:real`; `B:real`; `p51_odom(p51_rad rc n)`; `c:real`; `p51_vstar d0`]
      NS_P55L51_R_RZ) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`n:num`; `Us:num->real^2->real^1`; `Ps:num->real^2->real^1`;
                               `p51_seqU B h rc F0 U0 P0`; `p51_seqP B h rc F0 U0 P0`]) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`B:real`; `p51_odom(p51_rad rc n)`; `c:real`; `p51_vstar d0`;
                   `\w:real^2. lift(ns_p55_rz h Us Ps n (w$1) (w$2))`;
                   `p51_qrz B h (p51_seqU B h rc F0 U0 P0) (p51_seqP B h rc F0 U0 P0) n`;
                   `X:real`; `eta:real`] NS_P55L51_REP_PT) THEN
    ASM_REWRITE_TAC[VECTOR_2; RE_CX; GSYM LIFT_NUM; LIFT_EQ];
    MP_TAC(ISPECL [`h:real`; `B:real`; `p51_odom(p51_rad rc n)`; `c:real`; `p51_vstar d0`]
      NS_P55L51_R_PRHS) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`n:num`; `Fs:num->real^2->real^1`; `Us:num->real^2->real^1`;
                               `p51_seqF B h rc F0 U0 P0`; `p51_seqU B h rc F0 U0 P0`]) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; DISCH_TAC] THEN
    MP_TAC(ISPECL [`h:real`; `B:real`; `p51_odom(p51_rad rc n)`; `c:real`; `p51_vstar d0`]
      NS_P55L51_R_PX) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`(Ps:num->real^2->real^1) n`; `p51_seqP B h rc F0 U0 P0 n`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`B:real`; `p51_odom(p51_rad rc n)`; `c:real`; `p51_vstar d0`;
                   `\w:real^2. lift(ns_pX ((Ps:num->real^2->real^1) n) (w$1) (w$2))`;
                   `p51_fD B (p51_seqP B h rc F0 U0 P0 n)`;
                   `X:real`; `eta:real`] NS_P55L51_REP_PT) THEN
    MP_TAC(ISPECL [`B:real`; `p51_odom(p51_rad rc n)`; `c:real`; `p51_vstar d0`;
                   `\w:real^2. lift(ns_p55_prhs h Fs Us n (w$1) (w$2))`;
                   `p51_qprhs B h (p51_seqF B h rc F0 U0 P0) (p51_seqU B h rc F0 U0 P0) n`;
                   `X:real`; `eta:real`] NS_P55L51_REP_PT) THEN
    ASM_REWRITE_TAC[VECTOR_2] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[LIFT_EQ]]);;

let NS_P55L51_LP_FACTS = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi
     ==> &0 < h /\ h < &1 / &100 /\ &0 < Xa /\ Xa < Xan /\
         ?d0 V. &0 < d0 /\ open V /\ {w:real^2 | --d0 < w$1 /\ abs(w$2) < &1} SUBSET V /\
                smooth_map_on V Fp /\ smooth_map_on V U /\ smooth_map_on V Pi`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_leading_profiles] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`d0:real`; `V:real^2->bool`] THEN ASM_REWRITE_TAC[]);;

let NS_P55L51_COLLAR_OF = prove
 (`!Om Xan V0 (g:real^2->real^1).
     open Om /\ (!t. abs t <= &1 ==> Cx t IN Om) /\ &0 < Xan /\ open V0 /\
     (!w:real^2. &0 <= w$1 /\ w$1 <= Xan /\ abs(w$2) < &1 ==> w IN V0) /\
     smooth_map_on V0 g /\
     (!j. ?(G:real->complex->complex) B.
            !X. &0 <= X /\ X <= Xan
                ==> G X holomorphic_on Om /\ (!zz. zz IN Om ==> norm(G X zz) <= B) /\
                    !eta. abs eta < &1
                          ==> G X (Cx eta) =
                              Cx(drop(iterated_partial (REPLICATE j 1) g (vector[X; eta]))))
     ==> ?G Bd. p51_collar Om Xan V0 g G Bd`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[SKOLEM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `G:num->real->complex->complex` (X_CHOOSE_TAC `Bd:num->real`)) THEN
  MAP_EVERY EXISTS_TAC [`G:num->real->complex->complex`; `Bd:num->real`] THEN
  ASM_REWRITE_TAC[p51_collar]);;

let NS_LEMMA_5_1 = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\
     ns_p55_uniform_collar h Xan Fp U Pi
     ==> ?a (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1).
           Fs 0 = Fp /\ Us 0 = U /\ Ps 0 = Pi /\ ns_p55_inner h Xa Xan a Fs Us Ps`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP NS_P55L51_LP_FACTS) MP_TAC) THEN
  REWRITE_TAC[ns_p55_uniform_collar] THEN
  DISCH_THEN(X_CHOOSE_THEN `Om:complex->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "UC")))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:real` (X_CHOOSE_THEN `V:real^2->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!w:real^2. &0 <= w$1 /\ w$1 <= Xan /\ abs(w$2) < &1 ==> w IN V`
    ASSUME_TAC THENL
   [UNDISCH_TAC `{w:real^2 | --d0 < w$1 /\ abs(w$2) < &1} SUBSET V` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(fun th -> REPEAT STRIP_TAC THEN MATCH_MP_TAC th) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Xan` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `?GF BF. p51_collar Om Xan V (Fp:real^2->real^1) GF BF` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L51_COLLAR_OF THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN USE_THEN "UC" MATCH_MP_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?GU BU. p51_collar Om Xan V (U:real^2->real^1) GU BU` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L51_COLLAR_OF THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN USE_THEN "UC" MATCH_MP_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?GP BP. p51_collar Om Xan V (Pi:real^2->real^1) GP BP` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L51_COLLAR_OF THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN USE_THEN "UC" MATCH_MP_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `Om:complex->bool` NS_P55L51_CU_R) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`Om:complex->bool`; `Xan:real`; `V:real^2->bool`; `Fp:real^2->real^1`;
                 `GF:num->real->complex->complex`; `BF:num->real`; `r:real`] NS_P55L51_CU) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`Om:complex->bool`; `Xan:real`; `V:real^2->bool`; `U:real^2->real^1`;
                 `GU:num->real->complex->complex`; `BU:num->real`; `r:real`] NS_P55L51_CU) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`Om:complex->bool`; `Xan:real`; `V:real^2->bool`; `Pi:real^2->real^1`;
                 `GP:num->real->complex->complex`; `BP:num->real`; `r:real`] NS_P55L51_CU) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `open(p51_odom r) /\ (!t. abs t < &1 ==> Cx t IN p51_odom r)`
    STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`h:real`; `Xan:real`; `r:real`] NS_P55L51_ODOM_FSETUP) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[p51_fsetup]];
    ALL_TAC] THEN
  SUBGOAL_THEN `p51_vstar d0 SUBSET V` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[p51_vstar]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (Xa + Xan) / &2 /\ (Xa + Xan) / &2 < Xan /\ Xa < (Xa + Xan) / &2`
    STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `p51_rep Xan (p51_odom r) ((Xa + Xan) / &2) (p51_vstar d0) Fp
            (\X z. (GF:num->real->complex->complex) 0 (drop X) z) /\
    p51_rep Xan (p51_odom r) ((Xa + Xan) / &2) (p51_vstar d0) U
            (\X z. (GU:num->real->complex->complex) 0 (drop X) z) /\
    p51_rep Xan (p51_odom r) ((Xa + Xan) / &2) (p51_vstar d0) Pi
            (\X z. (GP:num->real->complex->complex) 0 (drop X) z)`
    STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    (MATCH_MP_TAC NS_P55L51_REP0 THEN EXISTS_TAC `V:real^2->bool` THEN
     ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
     MATCH_MP_TAC NS_P55L51_SL_COLLAR THEN
     SUBGOAL_THEN `&0 <= (w:real^2)$1 /\ w$1 <= Xan` STRIP_ASSUME_TAC THENL
      [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
     ASM_MESON_TAC[]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Xan:real`; `(Xa + Xan) / &2`; `d0:real`; `r:real`;
                 `\X:real^1 z:complex. (GF:num->real->complex->complex) 0 (drop X) z`;
                 `\X:real^1 z:complex. (GU:num->real->complex->complex) 0 (drop X) z`;
                 `\X:real^1 z:complex. (GP:num->real->complex->complex) 0 (drop X) z`;
                 `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`]
    NS_P55L51_HIER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Fs:num->real^2->real^1` (X_CHOOSE_THEN `Us:num->real^2->real^1`
    (X_CHOOSE_THEN `Ps:num->real^2->real^1` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`sqrt((Xa + Xan) / &2)`; `Fs:num->real^2->real^1`;
                        `Us:num->real^2->real^1`; `Ps:num->real^2->real^1`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_P55L51_INNER_OF THEN
  MAP_EVERY EXISTS_TAC
   [`d0:real`; `r:real`;
    `\X:real^1 z:complex. (GF:num->real->complex->complex) 0 (drop X) z`;
    `\X:real^1 z:complex. (GU:num->real->complex->complex) 0 (drop X) z`;
    `\X:real^1 z:complex. (GP:num->real->complex->complex) 0 (drop X) z`] THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

