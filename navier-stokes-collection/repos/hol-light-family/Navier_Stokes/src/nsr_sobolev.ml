(* ========================================================================= *)
(* Unit nsr_sobolev, for the comparison lemma on R^3 (paper Lemma 10.5):     *)
(* Loomis-Whitney in three variables, the Gagliardo inequality with p = 1,  *)
(* the Sobolev inequality ||f||_6 <= 4 ||grad f||_2 for test functions and  *)
(* the cutoff form (4.1) B <= 4 (A + 4 C1 m / R).                            *)
(* Route: coordinate Fubini on boxes,                                        *)
(* Cauchy-Schwarz by the AM-GM inequality t a + b / t >= 2 sqrt(a b),       *)
(* the fundamental theorem of calculus on coordinate lines, then |f|^4.     *)
(* Fragment f0: header; coordinate Fubini and continuity of parametric      *)
(* integrals (adapted from earlier HOL Light work).                         *)
(* ========================================================================= *)

needs "src/ns_m6_base.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Coordinate Fubini on boxes of real^N.  Provenance: copied from            *)
(* earlier HOL Light work (DV_PERM_PERMUTES,                                *)
(* DV_PUSHIN_TWIZZLE, DV_TWIZZLE_LINEAR, DV_TWIZZLE_ENDPOINT,               *)
(* DV_TWIZZLE_INTERVAL_SUBSET, DV_FUBINI_COORD), renamed with the prefix    *)
(* NSR_SOB_ and the constant nsr_sob_perm; proofs unchanged.                 *)
(* ------------------------------------------------------------------------- *)

let nsr_sob_perm = new_definition
 `nsr_sob_perm k i = if 1 <= i /\ i < k then i + 1 else if i = k then 1 else i`;;

let NSR_SOB_PERM_PERMUTES = prove
 (`!k n. 1 <= k /\ k <= n ==> nsr_sob_perm k permutes 1..n`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC PERMUTES_BIJECTIONS THEN
  EXISTS_TAC `\j. if j = 1 then k else if 2 <= j /\ j <= k then j - 1 else j` THEN
  REWRITE_TAC[nsr_sob_perm; IN_NUMSEG] THEN REPEAT CONJ_TAC THEN X_GEN_TAC `x:num` THEN
  REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC);;

let NSR_SOB_PUSHIN_TWIZZLE = prove
 (`!k t y. dimindex(:M) + 1 = dimindex(:N) /\ 1 <= k /\ k <= dimindex(:N)
           ==> ((lambda i. (pastecart t y:real^(1,M)finite_sum)$(nsr_sob_perm k i)):real^N) =
               pushin k (drop t) y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `dimindex(:(1,M)finite_sum) = dimindex(:N)` ASSUME_TAC THENL
   [REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_1] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; pushin] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 <= nsr_sob_perm k i /\ nsr_sob_perm k i <= dimindex(:(1,M)finite_sum)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[nsr_sob_perm] THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[pastecart; LAMBDA_BETA; DIMINDEX_1; drop] THEN
  REWRITE_TAC[nsr_sob_perm] THEN
  ASM_CASES_TAC `(i:num) < k` THEN ASM_REWRITE_TAC[] THENL
   [ASM_SIMP_TAC[ARITH_RULE `1 <= (i:num) ==> ~(i + 1 <= 1) /\ (i + 1) - 1 = i`]; ALL_TAC] THEN
  ASM_CASES_TAC `(i:num) = k` THEN ASM_REWRITE_TAC[LE_REFL] THEN
  SUBGOAL_THEN `~((i:num) <= 1)` (fun th -> REWRITE_TAC[th]) THEN ASM_ARITH_TAC);;

let NSR_SOB_TWIZZLE_LINEAR = prove
 (`!k. linear ((\x. (lambda i. x$(nsr_sob_perm k i)):real^N):real^(1,M)finite_sum->real^N)`,
  GEN_TAC THEN SIMP_TAC[linear; CART_EQ; LAMBDA_BETA; VECTOR_ADD_COMPONENT;
                        VECTOR_MUL_COMPONENT]);;

let NSR_SOB_TWIZZLE_ENDPOINT = prove
 (`!k a:real^N.
        dimindex(:M) + 1 = dimindex(:N) /\ 1 <= k /\ k <= dimindex(:N)
        ==> ((lambda i. (pastecart (lift(a$k)) ((dropout k:real^N->real^M) a))$(nsr_sob_perm k i)):real^N) = a`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NSR_SOB_PUSHIN_TWIZZLE; LIFT_DROP; PUSHIN_DROPOUT]);;

let NSR_SOB_TWIZZLE_INTERVAL_SUBSET = prove
 (`!k a b:real^N x.
        dimindex(:M) + 1 = dimindex(:N) /\ 1 <= k /\ k <= dimindex(:N) /\
        x IN interval[pastecart (lift(a$k)) ((dropout k:real^N->real^M) a),
                      pastecart (lift(b$k)) ((dropout k:real^N->real^M) b)]
        ==> ((lambda i. x$(nsr_sob_perm k i)):real^N) IN interval[a,b]`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `dimindex(:(1,M)finite_sum) = dimindex(:N)` ASSUME_TAC THENL
   [REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_1] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num`; `a:real^N`] NSR_SOB_TWIZZLE_ENDPOINT) THEN
  MP_TAC(ISPECL [`k:num`; `b:real^N`] NSR_SOB_TWIZZLE_ENDPOINT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [SYM th]) THEN
  DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o ONCE_DEPTH_CONV) [SYM th]) THEN
  UNDISCH_TAC `x IN interval[pastecart (lift((a:real^N)$k)) ((dropout k:real^N->real^M) a),
                             pastecart (lift((b:real^N)$k)) ((dropout k:real^N->real^M) b)]` THEN
  REWRITE_TAC[IN_INTERVAL] THEN DISCH_TAC THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 <= nsr_sob_perm k i /\ nsr_sob_perm k i <= dimindex(:(1,M)finite_sum)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[nsr_sob_perm] THEN REPEAT COND_CASES_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[LAMBDA_BETA]);;

let NSR_SOB_FUBINI_COORD = prove
 (`!g:real^N->real^P a b k.
        dimindex(:M) + 1 = dimindex(:N) /\ 1 <= k /\ k <= dimindex(:N) /\
        g continuous_on interval[a,b]
        ==> integral (interval[a,b]) g =
            integral (interval[(dropout k:real^N->real^M) a,dropout k b])
              (\y. integral (interval[lift(a$k),lift(b$k)])
                     (\t. g(pushin k (drop t) y)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `dimindex(:(1,M)finite_sum) = dimindex(:N)` ASSUME_TAC THENL
   [REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_1] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:real^(1,M)finite_sum. (g:real^N->real^P) ((lambda i. x$(nsr_sob_perm k i)):real^N))
    continuous_on interval[pastecart (lift(a$k)) ((dropout k:real^N->real^M) a),
                           pastecart (lift(b$k)) ((dropout k:real^N->real^M) b)]`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM o_DEF] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN REWRITE_TAC[NSR_SOB_TWIZZLE_LINEAR];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `interval[a:real^N,b]` THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC NSR_SOB_TWIZZLE_INTERVAL_SUBSET THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(INST [`integral (interval[a,b]) (g:real^N->real^P)`,`y:real^P`]
   (ISPECL [`g:real^N->real^P`; `nsr_sob_perm k`;
            `pastecart (lift(a$k)) ((dropout k:real^N->real^M) a)`;
            `pastecart (lift(b$k)) ((dropout k:real^N->real^M) b)`]
         HAS_INTEGRAL_TWIZZLE_INTERVAL)) THEN
  ASM_SIMP_TAC[NSR_SOB_TWIZZLE_ENDPOINT; NSR_SOB_PERM_PERMUTES] THEN
  ASM_SIMP_TAC[INTEGRABLE_CONTINUOUS; GSYM HAS_INTEGRAL_INTEGRAL] THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP INTEGRAL_UNIQUE) THEN
  MP_TAC(ISPECL
   [`\x:real^(1,M)finite_sum. (g:real^N->real^P) ((lambda i. x$(nsr_sob_perm k i)):real^N)`;
    `lift((a:real^N)$k)`; `lift((b:real^N)$k)`;
    `(dropout k:real^N->real^M) a`; `(dropout k:real^N->real^M) b`]
   FUBINI_INTEGRAL_INTERVAL_ALT) THEN
  ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_CONTINUOUS] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[NSR_SOB_PUSHIN_TWIZZLE]);;

(* ------------------------------------------------------------------------- *)
(* Parametric integrals of jointly continuous functions on boxes are        *)
(* continuous.  Adapted from earlier HOL Light work                         *)
(* lines 197-252 (SLICE_CONTINUOUS, CONTINUOUS_PARAMETRIC_INTEGRAL),         *)
(* renamed with the prefix NSR_SOB_; proofs unchanged.                       *)
(* ------------------------------------------------------------------------- *)

let NSR_SOB_SLICE_CONTINUOUS = prove
 (`!(k:real^M->real^N->real^P) a b c d x.
     (\z. k (fstcart z) (sndcart z)) continuous_on interval[pastecart a c,pastecart b d] /\
     x IN interval[a,b]
     ==> (k x) continuous_on interval[c,d]`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(k:real^M->real^N->real^P) x =
                (\z. k (fstcart z) (sndcart z)) o (\y. pastecart x y)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
    REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `interval[pastecart (a:real^M) (c:real^N),pastecart b d]` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; GSYM PCROSS_INTERVAL; PASTECART_IN_PCROSS] THEN
    ASM_SIMP_TAC[]]);;

let NSR_SOB_CONTINUOUS_PARAMETRIC_INTEGRAL = prove
 (`!(k:real^M->real^N->real^P) a b c d.
     (\z. k (fstcart z) (sndcart z)) continuous_on interval[pastecart a c,pastecart b d]
     ==> (\x. integral (interval[c,d]) (k x)) continuous_on interval[a,b]`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z. (k:real^M->real^N->real^P) (fstcart z) (sndcart z)`;
                 `interval[pastecart (a:real^M) (c:real^N),pastecart b d]`]
    COMPACT_UNIFORMLY_CONTINUOUS) THEN
  ASM_REWRITE_TAC[COMPACT_INTERVAL; uniformly_continuous_on] THEN DISCH_TAC THEN
  REWRITE_TAC[continuous_on] THEN
  X_GEN_TAC `x0:real^M` THEN DISCH_TAC THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < content(interval[c:real^N,d]) + &1` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:real^N`; `d:real^N`] CONTENT_POS_LE) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / &2 / (content(interval[c:real^N,d]) + &1)`) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_HALF] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `del:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real^M` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(k:real^M->real^N->real^P) x integrable_on interval[c,d] /\
                k x0 integrable_on interval[c,d]` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC NSR_SOB_SLICE_CONTINUOUS THEN
    MAP_EVERY EXISTS_TAC [`a:real^M`; `b:real^M`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[dist] THEN ASM_SIMP_TAC[GSYM INTEGRAL_SUB] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `(e:real) / &2 / (content(interval[c:real^N,d]) + &1) * content(interval[c:real^N,d])` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HAS_INTEGRAL_BOUND THEN
    EXISTS_TAC `\y. (k:real^M->real^N->real^P) x y - k x0 y` THEN
    ASM_SIMP_TAC[INTEGRABLE_SUB; GSYM HAS_INTEGRAL_INTEGRAL; REAL_LT_IMP_LE;
                 REAL_LT_DIV; REAL_HALF] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRABLE_SUB THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
    X_GEN_TAC `y:real^N` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`pastecart (x0:real^M) (y:real^N)`;
                                  `pastecart (x:real^M) (y:real^N)`]) THEN
    ASM_REWRITE_TAC[GSYM PCROSS_INTERVAL; PASTECART_IN_PCROSS; DIST_PASTECART_CANCEL;
                    FSTCART_PASTECART; SNDCART_PASTECART; dist] THEN
    ANTS_TAC THENL [ASM_MESON_TAC[DIST_SYM; dist]; REAL_ARITH_TAC];
    ABBREV_TAC `C = content(interval[c:real^N,d])` THEN
    SUBGOAL_THEN `&0 <= C` ASSUME_TAC THENL
     [EXPAND_TAC "C" THEN REWRITE_TAC[CONTENT_POS_LE]; ALL_TAC] THEN
    SUBGOAL_THEN `e / &2 / (C + &1) * C = (e / &2 * C) / (C + &1)` SUBST1_TAC THENL
     [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `(e:real) * C` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ADD_LDISTRIB; REAL_MUL_RID] THEN ASM_REAL_ARITH_TAC]]);;


(* ========================================================================= *)
(* Fragment f1: Cauchy-Schwarz for integrals of nonnegative functions on an *)
(* arbitrary set, in the form int sqrt(f g) <= sqrt(int f int g), proved by *)
(* the pointwise AM-GM bound 2 sqrt(a b) <= t a + b / t (t > 0) and an      *)
(* optimisation over t.                                                      *)
(* ========================================================================= *)

let NSR_SOB_AMGM_POINT = prove
 (`!a b t. &0 <= a /\ &0 <= b /\ &0 < t ==> &2 * sqrt(a * b) <= t * a + b / t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `sqrt(a * b) = sqrt(t * a) * sqrt(b / t)` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM SQRT_MUL] THEN AP_TERM_TAC THEN
    UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(t * a) pow 2 = t * a /\ sqrt(b / t) pow 2 = b / t`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SQRT_POW_2 THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_DIV; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MP_TAC(SPEC `sqrt(t * a) - sqrt(b / t)` REAL_LE_POW_2) THEN
  POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  CONV_TAC REAL_ARITH);;

let NSR_SOB_AMGM_BOUND = prove
 (`!c A B. &0 <= A /\ &0 <= B /\ (!t. &0 < t ==> &2 * c <= t * A + B / t)
           ==> c <= sqrt(A * B)`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `c <= &0` THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&0` THEN
    ASM_SIMP_TAC[SQRT_POS_LE; REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < c` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `A = &0` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `(B + &1) / c`) THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 <= B ==> &0 < B + &1`] THEN
    REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_LID] THEN
    SUBGOAL_THEN `B / ((B + &1) / c) <= c` (fun th -> MP_TAC th THEN ASM_REAL_ARITH_TAC) THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LT_DIV; REAL_ARITH `&0 <= B ==> &0 < B + &1`] THEN
    ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_LT_IMP_NZ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_CASES_TAC `B = &0` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `c / (A + &1)`) THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 <= A ==> &0 < A + &1`] THEN
    REWRITE_TAC[real_div; REAL_MUL_LZERO; REAL_ADD_RID] THEN
    SUBGOAL_THEN `c * inv(A + &1) * A <= c` (fun th -> MP_TAC th THEN ASM_REAL_ARITH_TAC) THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM real_div] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&0 <= A ==> &0 < A + &1`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < A /\ &0 < B` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `sqrt B / sqrt A * A + B / (sqrt B / sqrt A) = &2 * sqrt(A * B)`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`sqrt A`; `sqrt B`] (REAL_FIELD
     `!a b. &0 < a /\ &0 < b ==> b / a * a pow 2 + b pow 2 / (b / a) = &2 * (a * b)`)) THEN
    ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE; SQRT_MUL];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `sqrt B / sqrt A`) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; SQRT_POS_LT] THEN REAL_ARITH_TAC);;

let NSR_SOB_CAUCHY_SCHWARZ = prove
 (`!(f:real^N->real) g s.
     (\x. lift(f x)) integrable_on s /\ (\x. lift(g x)) integrable_on s /\
     (\x. lift(sqrt(f x * g x))) integrable_on s /\
     (!x. x IN s ==> &0 <= f x /\ &0 <= g x)
     ==> drop(integral s (\x. lift(sqrt(f x * g x)))) <=
         sqrt(drop(integral s (\x. lift(f x))) * drop(integral s (\x. lift(g x))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_SOB_AMGM_BOUND THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DROP_POS THEN ASM_SIMP_TAC[LIFT_DROP];
    MATCH_MP_TAC INTEGRAL_DROP_POS THEN ASM_SIMP_TAC[LIFT_DROP];
    ALL_TAC] THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `((\x:real^N. lift(&2 * sqrt(f x * g x))) has_integral
     (&2 % integral s (\x:real^N. lift(sqrt(f x * g x))))) s /\
    ((\x:real^N. lift(t * f x + inv t * g x)) has_integral
     (t % integral s (\x:real^N. lift(f x)) +
      inv t % integral s (\x:real^N. lift(g x)))) s`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC HAS_INTEGRAL_CMUL THEN
      ASM_REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL];
      REWRITE_TAC[LIFT_ADD; LIFT_CMUL] THEN
      MATCH_MP_TAC HAS_INTEGRAL_ADD THEN CONJ_TAC THEN
      MATCH_MP_TAC HAS_INTEGRAL_CMUL THEN ASM_REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x:real^N. lift(&2 * sqrt(f x * g x))`;
    `\x:real^N. lift(t * f x + inv t * g x)`; `s:real^N->bool`;
    `&2 % integral s (\x:real^N. lift(sqrt(f x * g x)))`;
    `t % integral s (\x:real^N. lift(f x)) + inv t % integral s (\x:real^N. lift(g x))`]
   HAS_INTEGRAL_DROP_LE) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:real^N` THEN DISCH_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
    GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [REAL_MUL_SYM] THEN
    REWRITE_TAC[GSYM real_div] THEN
    MATCH_MP_TAC NSR_SOB_AMGM_POINT THEN ASM_SIMP_TAC[];
    REWRITE_TAC[DROP_ADD; DROP_CMUL; real_div] THEN REAL_ARITH_TAC]);;


(* ========================================================================= *)
(* Fragment f2: small tools for the Loomis-Whitney inequality: continuity   *)
(* of parametric integrals on the whole space, continuity of compositions   *)
(* g (p x) (q x) of a jointly continuous g, coordinates of pushin and       *)
(* dropout on the standard boxes [-L,L]^n.                                   *)
(* ========================================================================= *)

let NSR_SOB_CONTINUOUS_PARAMETRIC_INTEGRAL_UNIV = prove
 (`!(k:real^M->real^N->real^P) c d.
     (\z. k (fstcart z) (sndcart z)) continuous_on (:real^(M,N)finite_sum)
     ==> (\x. integral (interval[c,d]) (k x)) continuous_on (:real^M)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
  X_GEN_TAC `x0:real^M` THEN DISCH_TAC THEN
  MATCH_MP_TAC CONTINUOUS_ON_INTERIOR THEN
  EXISTS_TAC `interval[x0 - vec 1:real^M,x0 + vec 1]` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NSR_SOB_CONTINUOUS_PARAMETRIC_INTEGRAL THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `(:real^(M,N)finite_sum)` THEN ASM_REWRITE_TAC[SUBSET_UNIV];
    REWRITE_TAC[INTERIOR_CLOSED_INTERVAL; IN_INTERVAL] THEN
    SIMP_TAC[VECTOR_SUB_COMPONENT; VECTOR_ADD_COMPONENT; VEC_COMPONENT] THEN
    REAL_ARITH_TAC]);;

let NSR_SOB_CONT_MUL = prove
 (`!(a:real^M->real) b s.
     (\x. lift(a x)) continuous_on s /\ (\x. lift(b x)) continuous_on s
     ==> (\x. lift(a x * b x)) continuous_on s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_CMUL] THEN
  MATCH_MP_TAC CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[o_DEF]);;

let NSR_SOB_CONT_SQRT = prove
 (`!(a:real^M->real) s.
     (\x. lift(a x)) continuous_on s ==> (\x. lift(sqrt(a x))) continuous_on s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_LIFT_SQRT_COMPOSE THEN
  ASM_REWRITE_TAC[o_DEF]);;

let NSR_SOB_CONT_G2 = prove
 (`!(g:real->real->real) (p:real^M->real) (q:real^M->real) s.
     (\y:real^2. lift(g (y$1) (y$2))) continuous_on (:real^2) /\
     (\x. lift(p x)) continuous_on s /\ (\x. lift(q x)) continuous_on s
     ==> (\x. lift(g (p x) (q x))) continuous_on s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:real^M. lift(g (p x) (q x))) =
                (\y:real^2. lift(g (y$1) (y$2))) o (\x. vector[p x; q x])`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; VECTOR_2]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[CONTINUOUS_ON_COMPONENTWISE_LIFT] THEN
    REWRITE_TAC[DIMINDEX_2; FORALL_2; VECTOR_2] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^2)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV]]);;

let NSR_SOB_CONT_G2_CONST2 = prove
 (`!(g:real->real->real) (p:real^M->real) b s.
     (\y:real^2. lift(g (y$1) (y$2))) continuous_on (:real^2) /\
     (\x. lift(p x)) continuous_on s
     ==> (\x. lift(g (p x) b)) continuous_on s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`g:real->real->real`; `p:real^M->real`; `\x:real^M. b:real`;
                           `s:real^M->bool`] NSR_SOB_CONT_G2)) THEN
  ASM_REWRITE_TAC[CONTINUOUS_ON_CONST]);;

let NSR_SOB_CONT_G2_CONST1 = prove
 (`!(g:real->real->real) (p:real^M->real) b s.
     (\y:real^2. lift(g (y$1) (y$2))) continuous_on (:real^2) /\
     (\x. lift(p x)) continuous_on s
     ==> (\x. lift(g b (p x))) continuous_on s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`g:real->real->real`; `\x:real^M. b:real`; `p:real^M->real`;
                           `s:real^M->bool`] NSR_SOB_CONT_G2)) THEN
  ASM_REWRITE_TAC[CONTINUOUS_ON_CONST]);;

let NSR_SOB_CONT_COORDS = prove
 (`(!i s. 1 <= i /\ i <= dimindex(:N) ==> (\x:real^N. lift(x$i)) continuous_on s) /\
   (!s. (\t:real^1. lift(drop t)) continuous_on s) /\
   (!i s. 1 <= i /\ i <= dimindex(:M)
          ==> (\z:real^(M,N)finite_sum. lift(fstcart z$i)) continuous_on s) /\
   (!s. (\z:real^(M,1)finite_sum. lift(drop(sndcart z))) continuous_on s) /\
   (!s. (\z:real^(1,N)finite_sum. lift(drop(fstcart z))) continuous_on s) /\
   (!c s. (\x:real^M. lift c) continuous_on s)`,
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[CONTINUOUS_ON_LIFT_COMPONENT];
    REWRITE_TAC[LIFT_DROP; CONTINUOUS_ON_ID];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_LIFT_COMPONENT_COMPOSE THEN
    MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN REWRITE_TAC[LINEAR_FSTCART];
    GEN_TAC THEN REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
    MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN REWRITE_TAC[LINEAR_SNDCART];
    GEN_TAC THEN REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
    MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN REWRITE_TAC[LINEAR_FSTCART];
    REWRITE_TAC[CONTINUOUS_ON_CONST]]);;

let NSR_SOB_PUSHIN_3 = prove
 (`!t (y:real^2).
     (pushin 1 t y:real^3) = vector[t; y$1; y$2] /\
     (pushin 2 t y:real^3) = vector[y$1; t; y$2] /\
     (pushin 3 t y:real^3) = vector[y$1; y$2; t]`,
  SIMP_TAC[CART_EQ; pushin; LAMBDA_BETA; DIMINDEX_3; FORALL_3; VECTOR_3] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let NSR_SOB_PUSHIN_2 = prove
 (`!t (z:real^1).
     (pushin 1 t z:real^2) = vector[t; drop z] /\
     (pushin 2 t z:real^2) = vector[drop z; t]`,
  SIMP_TAC[CART_EQ; pushin; LAMBDA_BETA; DIMINDEX_2; FORALL_2; VECTOR_2; drop] THEN
  CONV_TAC NUM_REDUCE_CONV);;

let NSR_SOB_DROPOUT_VEC = prove
 (`!k c. dimindex(:M) + 1 = dimindex(:N)
         ==> (dropout k (c % vec 1:real^N):real^M) = c % vec 1 /\
             (dropout k (--(c % vec 1):real^N):real^M) = --(c % vec 1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM VECTOR_MUL_LNEG] THEN
  SIMP_TAC[CART_EQ; dropout; LAMBDA_BETA; VECTOR_MUL_COMPONENT; VEC_COMPONENT] THEN
  REPEAT STRIP_TAC THEN REPEAT COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

let NSR_SOB_BOX_COMPONENTS = prove
 (`!c i. (c % vec 1:real^N)$i = c /\ (--(c % vec 1):real^N)$i = --c /\
         (c % vec 1:real^1) = lift c /\ (--(c % vec 1):real^1) = lift(--c)`,
  REWRITE_TAC[VECTOR_NEG_COMPONENT; VECTOR_MUL_COMPONENT; VEC_COMPONENT; REAL_MUL_RID] THEN
  REWRITE_TAC[GSYM DROP_EQ; DROP_NEG; DROP_CMUL; DROP_VEC; LIFT_DROP; REAL_MUL_RID]);;

(* ------------------------------------------------------------------------- *)
(* Tactics for continuity goals (\x. lift(...)) continuous_on s built from  *)
(* products, square roots, jointly continuous g of two variables (in the    *)
(* assumptions), coordinates and constants.  They instantiate the lemmas    *)
(* above explicitly, since matching the patterns a x, p x against compound *)
(* terms fails.                                                              *)
(* ------------------------------------------------------------------------- *)

let NSR_SOB_MUL_TAC : tactic = fun (asl,w) ->
  let fn = lhand w and s = rand w in
  let x,bod = dest_abs fn in
  let ab = rand bod in
  let a = lhand ab and b = rand ab in
  MATCH_MP_TAC (BETA_RULE(ISPECL [mk_abs(x,a); mk_abs(x,b); s] NSR_SOB_CONT_MUL)) (asl,w);;

let NSR_SOB_SQRT_TAC : tactic = fun (asl,w) ->
  let fn = lhand w and s = rand w in
  let x,bod = dest_abs fn in
  let a = rand(rand bod) in
  MATCH_MP_TAC (BETA_RULE(ISPECL [mk_abs(x,a); s] NSR_SOB_CONT_SQRT)) (asl,w);;

let NSR_SOB_G2_TAC : tactic = fun (asl,w) ->
  let fn = lhand w and s = rand w in
  let x,bod = dest_abs fn in
  let gab = rand bod in
  let ga,b = dest_comb gab in
  let g,a = dest_comb ga in
  if not (is_var g) then failwith "NSR_SOB_G2_TAC" else
  MATCH_MP_TAC (BETA_RULE(ISPECL [g; mk_abs(x,a); mk_abs(x,b); s] NSR_SOB_CONT_G2)) (asl,w);;

let rec NSR_SOB_CONT_TAC : tactic = fun g ->
  (REPEAT CONJ_TAC THEN
   FIRST [ASM_SIMP_TAC[NSR_SOB_CONT_COORDS; CONTINUOUS_ON_CONST; DIMINDEX_1; DIMINDEX_2;
                       DIMINDEX_3; ARITH] THEN NO_TAC;
          NSR_SOB_MUL_TAC THEN NSR_SOB_CONT_TAC;
          NSR_SOB_SQRT_TAC THEN NSR_SOB_CONT_TAC;
          NSR_SOB_G2_TAC THEN NSR_SOB_CONT_TAC]) g;;


(* ========================================================================= *)
(* Fragment f3: the Loomis-Whitney inequality on the cube [-L,L]^3 for      *)
(* nonnegative continuous g1, g2, g3 of two variables (target                *)
(* NSR_LOOMIS_WHITNEY).  Route: Fubini along x1, Cauchy-Schwarz in x1 (the  *)
(* factor g1 does not depend on x1), Cauchy-Schwarz on the square in        *)
(* (x2,x3), separation of the product of the two marginals, Fubini back.    *)
(* ========================================================================= *)

let NSR_SOB_CONT_G1 = prove
 (`!(P:real->real) (p:real^M->real) s.
     (\z:real^1. lift(P(drop z))) continuous_on (:real^1) /\
     (\x. lift(p x)) continuous_on s
     ==> (\x. lift(P(p x))) continuous_on s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:real^M. lift(P(p x))) = (\z:real^1. lift(P(drop z))) o (\x. lift(p x))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
  ASM_REWRITE_TAC[SUBSET_UNIV]);;

let NSR_SOB_LW_INNER = prove
 (`!(g1:real->real->real) (g2:real->real->real) (g3:real->real->real) L a b.
     (!s t. &0 <= g1 s t /\ &0 <= g2 s t /\ &0 <= g3 s t) /\
     (\y:real^2. lift(g2 (y$1) (y$2))) continuous_on (:real^2) /\
     (\y:real^2. lift(g3 (y$1) (y$2))) continuous_on (:real^2)
     ==> drop(integral (interval[lift(--L),lift L])
                (\t. lift(sqrt(g1 a b * g2 (drop t) b * g3 (drop t) a)))) <=
         sqrt((g1 a b * drop(integral (interval[lift(--L),lift L])
                                (\t. lift(g2 (drop t) b)))) *
              drop(integral (interval[lift(--L),lift L]) (\t. lift(g3 (drop t) a))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\t:real^1. lift((g2:real->real->real) (drop t) b)) continuous_on interval[lift(--L),lift L] /\
                (\t:real^1. lift((g3:real->real->real) (drop t) a)) continuous_on interval[lift(--L),lift L]`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NSR_SOB_CONT_G2_CONST2 THEN
    ASM_REWRITE_TAC[NSR_SOB_CONT_COORDS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\t:real^1. lift((g1:real->real->real) a b * (g2:real->real->real) (drop t) b)) continuous_on interval[lift(--L),lift L]`
  ASSUME_TAC THENL
   [REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\t:real^1. lift(sqrt(((g1:real->real->real) a b * (g2:real->real->real) (drop t) b) * (g3:real->real->real) (drop t) a)))
    continuous_on interval[lift(--L),lift L]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NSR_SOB_CONT_SQRT THEN MATCH_MP_TAC NSR_SOB_CONT_MUL THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(g1:real->real->real) a b * drop(integral (interval[lift(--L),lift L]) (\t. lift((g2:real->real->real) (drop t) b))) =
    drop(integral (interval[lift(--L),lift L]) (\t. lift(g1 a b * g2 (drop t) b)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[LIFT_CMUL] THEN
    ASM_SIMP_TAC[INTEGRAL_CMUL; INTEGRABLE_CONTINUOUS; DROP_CMUL];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC NSR_SOB_CAUCHY_SCHWARZ THEN
  ASM_SIMP_TAC[INTEGRABLE_CONTINUOUS; REAL_LE_MUL]);;

let NSR_SOB_LW_MARGINAL = prove
 (`!(g:real->real->real) L.
     (\y:real^2. lift(g (y$1) (y$2))) continuous_on (:real^2)
     ==> integral (interval[--(L % vec 1),L % vec 1]) (\y:real^2. lift(g (y$1) (y$2))) =
         integral (interval[lift(--L),lift L])
           (\z. integral (interval[lift(--L),lift L]) (\t. lift(g (drop t) (drop z))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\y:real^2. lift(g (y$1) (y$2))`; `--(L % vec 1):real^2`;
                 `L % vec 1:real^2`; `1`]
    (INST_TYPE [`:1`,`:M`] NSR_SOB_FUBINI_COORD)) THEN
  REWRITE_TAC[DIMINDEX_1; DIMINDEX_2; ARITH] THEN ANTS_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^2)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[NSR_SOB_DROPOUT_VEC; DIMINDEX_1; DIMINDEX_2; ARITH] THEN
  REWRITE_TAC[NSR_SOB_BOX_COMPONENTS; NSR_SOB_PUSHIN_2; VECTOR_2]);;

let NSR_SOB_LW_SEPARATE = prove
 (`!(P:real->real) (Q:real->real) L.
     (\z:real^1. lift(P(drop z))) continuous_on (:real^1) /\
     (\z:real^1. lift(Q(drop z))) continuous_on (:real^1)
     ==> drop(integral (interval[--(L % vec 1),L % vec 1])
                       (\y:real^2. lift(P(y$1) * Q(y$2)))) =
         drop(integral (interval[lift(--L),lift L]) (\z. lift(P(drop z)))) *
         drop(integral (interval[lift(--L),lift L]) (\z. lift(Q(drop z))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\y:real^2. lift(P(y$1) * Q(y$2))`; `--(L % vec 1):real^2`;
                 `L % vec 1:real^2`; `1`]
    (INST_TYPE [`:1`,`:M`] NSR_SOB_FUBINI_COORD)) THEN
  REWRITE_TAC[DIMINDEX_1; DIMINDEX_2; ARITH] THEN ANTS_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^2)` THEN
    REWRITE_TAC[SUBSET_UNIV] THEN MATCH_MP_TAC NSR_SOB_CONT_MUL THEN
    CONJ_TAC THEN MATCH_MP_TAC NSR_SOB_CONT_G1 THEN
    ASM_SIMP_TAC[NSR_SOB_CONT_COORDS; DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[NSR_SOB_DROPOUT_VEC; DIMINDEX_1; DIMINDEX_2; ARITH] THEN
  REWRITE_TAC[NSR_SOB_BOX_COMPONENTS; NSR_SOB_PUSHIN_2; VECTOR_2] THEN
  SUBGOAL_THEN
   `(\z:real^1. lift(P(drop z))) integrable_on interval[lift(--L),lift L] /\
    (\z:real^1. lift(Q(drop z))) integrable_on interval[lift(--L),lift L]`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z:real^1. integral (interval[lift(--L),lift L]) (\t. lift(P(drop t) * Q(drop z))) =
               drop(integral (interval[lift(--L),lift L]) (\t. lift(P(drop t)))) %
               lift(Q(drop z))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[LIFT_CMUL] THEN
    ASM_SIMP_TAC[INTEGRAL_CMUL] THEN
    REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL; LIFT_DROP] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_CMUL; DROP_CMUL]);;


(* ========================================================================= *)
(* Fragment f4: continuity of the partial integrals, the outer              *)
(* Cauchy-Schwarz step, Fubini along x1, and NSR_LOOMIS_WHITNEY.             *)
(* ========================================================================= *)

let NSR_SOB_MARGINAL_CONT = prove
 (`!(g:real->real->real) L i.
     1 <= i /\ i <= dimindex(:M) /\
     (\y:real^2. lift(g (y$1) (y$2))) continuous_on (:real^2)
     ==> (\y:real^M. lift(drop(integral (interval[lift(--L),lift L])
                                (\t. lift(g (drop t) (y$i)))))) continuous_on (:real^M)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
  MP_TAC(ISPECL [`\(y:real^M) (t:real^1). lift(g (drop t) (y$i))`;
                 `lift(--L)`; `lift L`] NSR_SOB_CONTINUOUS_PARAMETRIC_INTEGRAL_UNIV) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN NSR_SOB_CONT_TAC);;

let NSR_SOB_MARGINAL_CONT_1 = prove
 (`!(g:real->real->real) L.
     (\y:real^2. lift(g (y$1) (y$2))) continuous_on (:real^2)
     ==> (\z:real^1. lift(drop(integral (interval[lift(--L),lift L])
                                (\t. lift(g (drop t) (drop z)))))) continuous_on (:real^1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real->real->real`; `L:real`; `1`]
    (INST_TYPE [`:1`,`:M`] NSR_SOB_MARGINAL_CONT)) THEN
  ASM_REWRITE_TAC[DIMINDEX_1; LE_REFL; GSYM drop]);;

let NSR_SOB_LW_INNER_CONT = prove
 (`!(g1:real->real->real) (g2:real->real->real) (g3:real->real->real) L.
     (\y:real^2. lift(g1 (y$1) (y$2))) continuous_on (:real^2) /\
     (\y:real^2. lift(g2 (y$1) (y$2))) continuous_on (:real^2) /\
     (\y:real^2. lift(g3 (y$1) (y$2))) continuous_on (:real^2)
     ==> (\y:real^2. integral (interval[lift(--L),lift L])
            (\t. lift(sqrt(g1 (y$1) (y$2) * g2 (drop t) (y$2) * g3 (drop t) (y$1)))))
         continuous_on (:real^2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\(y:real^2) (t:real^1).
                    lift(sqrt(g1 (y$1) (y$2) * g2 (drop t) (y$2) * g3 (drop t) (y$1)))`;
                 `lift(--L)`; `lift L`] NSR_SOB_CONTINUOUS_PARAMETRIC_INTEGRAL_UNIV) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN NSR_SOB_CONT_TAC);;

let NSR_SOB_LW_OUTER = prove
 (`!(g1:real->real->real) (P:real->real) (Q:real->real) L.
     (!s t. &0 <= g1 s t) /\ (!s. &0 <= P s /\ &0 <= Q s) /\
     (\y:real^2. lift(g1 (y$1) (y$2))) continuous_on (:real^2) /\
     (\z:real^1. lift(P(drop z))) continuous_on (:real^1) /\
     (\z:real^1. lift(Q(drop z))) continuous_on (:real^1)
     ==> drop(integral (interval[--(L % vec 1),L % vec 1])
                (\y:real^2. lift(sqrt(g1 (y$1) (y$2) * (P(y$1) * Q(y$2)))))) <=
         sqrt(drop(integral (interval[--(L % vec 1),L % vec 1])
                            (\y:real^2. lift(g1 (y$1) (y$2)))) *
              (drop(integral (interval[lift(--L),lift L]) (\z. lift(P(drop z)))) *
               drop(integral (interval[lift(--L),lift L]) (\z. lift(Q(drop z))))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`P:real->real`; `Q:real->real`; `L:real`] NSR_SOB_LW_SEPARATE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `(\y:real^2. lift((P:real->real)(y$1) * (Q:real->real)(y$2)))
                continuous_on (:real^2)` ASSUME_TAC THENL
   [MATCH_MP_TAC NSR_SOB_CONT_MUL THEN CONJ_TAC THEN
    MATCH_MP_TAC NSR_SOB_CONT_G1 THEN
    ASM_SIMP_TAC[NSR_SOB_CONT_COORDS; DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  MATCH_MP_TAC NSR_SOB_CAUCHY_SCHWARZ THEN
  ASM_SIMP_TAC[REAL_LE_MUL] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^2)` THEN
  REWRITE_TAC[SUBSET_UNIV] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NSR_SOB_CONT_SQRT THEN MATCH_MP_TAC NSR_SOB_CONT_MUL THEN
  ASM_REWRITE_TAC[]);;

let NSR_SOB_LW_FUBINI3 = prove
 (`!(ff:real^3->real^1) L.
     ff continuous_on (:real^3)
     ==> integral (interval[--(L % vec 1),L % vec 1]) ff =
         integral (interval[--(L % vec 1),L % vec 1])
           (\y:real^2. integral (interval[lift(--L),lift L])
                         (\t. ff(vector[drop t; y$1; y$2])))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ff:real^3->real^1`; `--(L % vec 1):real^3`;
                 `L % vec 1:real^3`; `1`]
    (INST_TYPE [`:2`,`:M`] NSR_SOB_FUBINI_COORD)) THEN
  REWRITE_TAC[DIMINDEX_2; DIMINDEX_3; ARITH] THEN ANTS_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^3)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[NSR_SOB_DROPOUT_VEC; DIMINDEX_2; DIMINDEX_3; ARITH] THEN
  REWRITE_TAC[NSR_SOB_BOX_COMPONENTS; NSR_SOB_PUSHIN_3]);;


(* ========================================================================= *)
(* Fragment f5: target NSR_LOOMIS_WHITNEY.                                   *)
(* ========================================================================= *)

let NSR_LOOMIS_WHITNEY = prove
 (`!(g1:real->real->real) (g2:real->real->real) (g3:real->real->real) L.
     &0 <= L /\ (!s t. &0 <= g1 s t /\ &0 <= g2 s t /\ &0 <= g3 s t) /\
     (\y:real^2. lift(g1 (y$1) (y$2))) continuous_on (:real^2) /\
     (\y:real^2. lift(g2 (y$1) (y$2))) continuous_on (:real^2) /\
     (\y:real^2. lift(g3 (y$1) (y$2))) continuous_on (:real^2)
     ==> drop(integral (interval[--(L % vec 1),L % vec 1])
                (\x:real^3. lift(sqrt(g1 (x$2) (x$3) * g2 (x$1) (x$3) * g3 (x$1) (x$2))))) <=
         sqrt(drop(integral (interval[--(L % vec 1),L % vec 1]) (\y:real^2. lift(g1 (y$1) (y$2)))) *
              drop(integral (interval[--(L % vec 1),L % vec 1]) (\y:real^2. lift(g2 (y$1) (y$2)))) *
              drop(integral (interval[--(L % vec 1),L % vec 1]) (\y:real^2. lift(g3 (y$1) (y$2)))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:real^3. lift(sqrt((g1:real->real->real) (x$2) (x$3) *
                          (g2:real->real->real) (x$1) (x$3) *
                          (g3:real->real->real) (x$1) (x$2)))) continuous_on (:real^3)`
  ASSUME_TAC THENL [NSR_SOB_CONT_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP NSR_SOB_LW_FUBINI3 th]) THEN
  REWRITE_TAC[VECTOR_3] THEN
  SUBGOAL_THEN
   `(\y:real^2. lift(drop(integral (interval[lift(--L),lift L])
        (\t. lift((g3:real->real->real) (drop t) (y$1)))))) continuous_on (:real^2) /\
    (\y:real^2. lift(drop(integral (interval[lift(--L),lift L])
        (\t. lift((g2:real->real->real) (drop t) (y$2)))))) continuous_on (:real^2)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NSR_SOB_MARGINAL_CONT THEN
    ASM_REWRITE_TAC[DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `drop(integral (interval[--(L % vec 1),L % vec 1])
     (\y:real^2. lift(sqrt((g1:real->real->real) (y$1) (y$2) *
        (drop(integral (interval[lift(--L),lift L])
               (\t. lift((g3:real->real->real) (drop t) (y$1)))) *
         drop(integral (interval[lift(--L),lift L])
               (\t. lift((g2:real->real->real) (drop t) (y$2)))))))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DROP_LE THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `(:real^2)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
      MATCH_MP_TAC NSR_SOB_LW_INNER_CONT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `(:real^2)` THEN REWRITE_TAC[SUBSET_UNIV] THEN NSR_SOB_CONT_TAC;
      X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
      MP_TAC(ISPECL [`g1:real->real->real`; `g2:real->real->real`; `g3:real->real->real`;
                     `L:real`; `(y:real^2)$1`; `(y:real^2)$2`] NSR_SOB_LW_INNER) THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `b = c ==> a <= b ==> a <= c`) THEN
      AP_TERM_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`g1:real->real->real`;
    `\s. drop(integral (interval[lift(--L),lift L])
                       (\t. lift((g3:real->real->real) (drop t) s)))`;
    `\s. drop(integral (interval[lift(--L),lift L])
                       (\t. lift((g2:real->real->real) (drop t) s)))`;
    `L:real`] NSR_SOB_LW_OUTER) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_MESON_TAC[];
      GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC INTEGRAL_DROP_POS THEN
      ASM_REWRITE_TAC[LIFT_DROP] THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
      NSR_SOB_CONT_TAC;
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC NSR_SOB_MARGINAL_CONT_1 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NSR_SOB_MARGINAL_CONT_1 THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(SPEC `L:real` (MATCH_MP NSR_SOB_LW_MARGINAL (ASSUME
   `(\y:real^2. lift((g2:real->real->real) (y$1) (y$2))) continuous_on (:real^2)`))) THEN
  MP_TAC(SPEC `L:real` (MATCH_MP NSR_SOB_LW_MARGINAL (ASSUME
   `(\y:real^2. lift((g3:real->real->real) (y$1) (y$2))) continuous_on (:real^2)`))) THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[LIFT_DROP] THEN
  MATCH_MP_TAC(REAL_ARITH `b = c ==> a <= b ==> a <= c`) THEN
  AP_TERM_TAC THEN REAL_ARITH_TAC);;


(* ========================================================================= *)
(* Fragment f6: tools for the Gagliardo inequality: |t|^(3/2) as a square   *)
(* root, the fundamental theorem of calculus along coordinate lines, the    *)
(* support of partial derivatives, whole-space integrals of functions that  *)
(* vanish off a box, continuity of line integrals, Fubini along x_k.        *)
(* ========================================================================= *)

let NSR_SOB_RPOW32 = prove
 (`!t. &0 <= t ==> t rpow (&3 / &2) = sqrt(t pow 3)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&3 / &2 = &3 * (&1 / &2)` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM RPOW_RPOW; RPOW_POW] THEN
  MATCH_MP_TAC RPOW_SQRT THEN ASM_SIMP_TAC[REAL_POW_LE]);;

(* Provenance: DV_PUSHIN_AFFINE and DV_AFFINE_LINE_DERIVATIVE of           *)
(* earlier HOL Light work, renamed; proofs                                  *)
(* unchanged.                                                                *)
let NSR_SOB_PUSHIN_AFFINE = prove
 (`!k t (y:real^M). 1 <= k /\ k <= dimindex(:N)
           ==> (pushin k t y:real^N) = pushin k (&0) y + t % basis k`,
  REPEAT STRIP_TAC THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; pushin; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN ASM_SIMP_TAC[BASIS_COMPONENT] THEN
  ASM_CASES_TAC `(i:num) < k` THEN ASM_REWRITE_TAC[] THENL
   [SUBGOAL_THEN `~((i:num) = k)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_ARITH_TAC; REAL_ARITH_TAC];
    COND_CASES_TAC THEN REAL_ARITH_TAC]);;

let NSR_SOB_AFFINE_LINE_DERIVATIVE = prove
 (`!(c:real^N) (v:real^N) (net:(real^1)net).
        ((\t. c + drop t % v) has_vector_derivative v) net`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`\t:real^1. c:real^N`; `vec 0:real^N`; `\t:real^1. drop t % v:real^N`;
                 `v:real^N`; `net:(real^1)net`] HAS_VECTOR_DERIVATIVE_ADD) THEN
  REWRITE_TAC[HAS_VECTOR_DERIVATIVE_CONST; VECTOR_ADD_LID] THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[has_vector_derivative] THEN
  MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
  MP_TAC(ISPECL [`\x:real^1. x`; `v:real^N`] LINEAR_VMUL_DROP) THEN
  REWRITE_TAC[LINEAR_ID]);;

let NSR_SOB_PUSHIN_HAS_DERIVATIVE = prove
 (`!k (y:real^M) t.
     1 <= k /\ k <= dimindex(:N)
     ==> ((\t. pushin k (drop t) y:real^N) has_derivative (\u. drop u % basis k)) (at t)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\t. pushin k (drop t) (y:real^M):real^N) =
                (\t. pushin k (&0) (y:real^M) + drop t % basis k)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SIMP_TAC[GSYM NSR_SOB_PUSHIN_AFFINE]; ALL_TAC] THEN
  REWRITE_TAC[GSYM has_vector_derivative; NSR_SOB_AFFINE_LINE_DERIVATIVE]);;

let NSR_SOB_PUSHIN_CONTINUOUS = prove
 (`!k (y:real^M) s.
     1 <= k /\ k <= dimindex(:N)
     ==> (\t. pushin k (drop t) y:real^N) continuous_on s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
  X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
  MATCH_MP_TAC DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN REWRITE_TAC[differentiable] THEN
  EXISTS_TAC `\u:real^1. drop u % basis k:real^N` THEN
  ASM_SIMP_TAC[NSR_SOB_PUSHIN_HAS_DERIVATIVE]);;

let NSR_SOB_LINE_DERIVATIVE = prove
 (`!(h:real^N->real^P) k (y:real^M) t.
     1 <= k /\ k <= dimindex(:N) /\ h differentiable (at (pushin k (drop t) y))
     ==> ((\t. h(pushin k (drop t) y)) has_vector_derivative
          partial_derivative k h (pushin k (drop t) y)) (at t)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num`; `y:real^M`; `t:real^1`]
    (INST_TYPE [`:N`,`:N`] NSR_SOB_PUSHIN_HAS_DERIVATIVE)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `linear(frechet_derivative (h:real^N->real^P) (at (pushin k (drop t) (y:real^M))))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[LINEAR_FRECHET_DERIVATIVE]; ALL_TAC] THEN
  UNDISCH_TAC `(h:real^N->real^P) differentiable at (pushin k (drop t) (y:real^M))` THEN
  REWRITE_TAC[FRECHET_DERIVATIVE_WORKS] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\t:real^1. pushin k (drop t) (y:real^M):real^N`; `h:real^N->real^P`;
                 `\u:real^1. drop u % basis k:real^N`;
                 `frechet_derivative (h:real^N->real^P) (at (pushin k (drop t) (y:real^M)))`;
                 `t:real^1`] DIFF_CHAIN_AT) THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[o_DEF; LINEAR_CMUL; has_vector_derivative; partial_derivative]);;

let NSR_SOB_LINE_BOUND = prove
 (`!(h:real^N->real^P) k (y:real^M) L s.
     1 <= k /\ k <= dimindex(:N) /\ smooth_map_on (:real^N) h /\
     h(pushin k (--L) y) = vec 0 /\ --L <= s /\ s <= L
     ==> norm(h(pushin k s y)) <=
         drop(integral (interval[lift(--L),lift L])
                (\r. lift(norm(partial_derivative k h (pushin k (drop r) y)))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!z:real^N. (h:real^N->real^P) differentiable (at z)` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `(:real^N)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\r. partial_derivative k (h:real^N->real^P) (pushin k (drop r) (y:real^M)))
    continuous_on (:real^1)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `(\r. partial_derivative k (h:real^N->real^P) (pushin k (drop r) (y:real^M))) =
      partial_derivative k h o (\r. pushin k (drop r) y)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
    ASM_SIMP_TAC[NSR_SOB_PUSHIN_CONTINUOUS] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^N)` THEN
    REWRITE_TAC[SUBSET_UNIV] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_REWRITE_TAC[OPEN_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\r. (h:real^N->real^P)(pushin k (drop r) (y:real^M))`;
    `\r. partial_derivative k (h:real^N->real^P) (pushin k (drop r) (y:real^M))`;
    `lift(--L)`; `lift s`] FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  ASM_REWRITE_TAC[LIFT_DROP; VECTOR_SUB_RZERO] THEN ANTS_TAC THENL
   [X_GEN_TAC `r:real^1` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
    MATCH_MP_TAC NSR_SOB_LINE_DERIVATIVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP INTEGRAL_UNIQUE) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `drop(integral (interval[lift(--L),lift s])
                (\r. lift(norm(partial_derivative k (h:real^N->real^P)
                                 (pushin k (drop r) (y:real^M))))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_NORM_BOUND_INTEGRAL THEN
    REWRITE_TAC[LIFT_DROP; REAL_LE_REFL] THEN CONJ_TAC THEN
    MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    TRY(MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE) THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_SUBSET_DROP_LE THEN
  REWRITE_TAC[LIFT_DROP; NORM_POS_LE; SUBSET_INTERVAL_1] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV];
    MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV]]);;

let NSR_SOB_PARTIAL_SUPPORT = prove
 (`!(h:real^N->real^P) B.
     (!x. ~(h x = vec 0) ==> norm x <= B)
     ==> !k x. B < norm x ==> partial_derivative k h x = vec 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num`; `h:real^N->real^P`; `\x:real^N. vec 0:real^P`;
                 `x:real^N`; `norm(x:real^N) - B`] PARTIAL_DERIVATIVE_LOCAL) THEN
  REWRITE_TAC[PARTIAL_DERIVATIVE_CONST] THEN DISCH_THEN MATCH_MP_TAC THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `z:real^N` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(h:real^N->real^P) z = vec 0` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `z:real^N`) THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `dist(z:real^N,x) < norm x - B` THEN CONV_TAC NORM_ARITH);;

let NSR_SOB_OUTSIDE_BOX = prove
 (`!(x:real^N) L. ~(x IN interval[--(L % vec 1),L % vec 1]) ==> L < norm x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_INTERVAL; NOT_FORALL_THM; NOT_IMP] THEN
  REWRITE_TAC[NSR_SOB_BOX_COMPONENTS] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`x:real^N`; `i:num`] COMPONENT_LE_NORM) THEN ASM_REAL_ARITH_TAC);;

let NSR_SOB_INTEGRAL_UNIV_BOX = prove
 (`!(f:real^N->real^P) a b.
     f continuous_on interval[a,b] /\ (!x. ~(x IN interval[a,b]) ==> f x = vec 0)
     ==> f integrable_on (:real^N) /\
         integral (:real^N) f = integral (interval[a,b]) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `((f:real^N->real^P) has_integral integral (interval[a,b]) f) (:real^N)`
  MP_TAC THENL
   [MATCH_MP_TAC HAS_INTEGRAL_ON_SUPERSET THEN EXISTS_TAC `interval[a:real^N,b]` THEN
    ASM_SIMP_TAC[SUBSET_UNIV; GSYM HAS_INTEGRAL_INTEGRAL; INTEGRABLE_CONTINUOUS];
    MESON_TAC[integrable_on; INTEGRAL_UNIQUE]]);;

let NSR_SOB_CONT_VEC3 = prove
 (`!(a:real^M->real) b c s.
     (\x. lift(a x)) continuous_on s /\ (\x. lift(b x)) continuous_on s /\
     (\x. lift(c x)) continuous_on s
     ==> (\x. vector[a x; b x; c x]:real^3) continuous_on s`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[CONTINUOUS_ON_COMPONENTWISE_LIFT] THEN
  REWRITE_TAC[DIMINDEX_3; FORALL_3; VECTOR_3] THEN ASM_REWRITE_TAC[]);;

let NSR_SOB_CONT_COMPOSE_UNIV = prove
 (`!(ff:real^N->real^P) (p:real^M->real^N) s.
     ff continuous_on (:real^N) /\ p continuous_on s
     ==> (\x. ff(p x)) continuous_on s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:real^M. (ff:real^N->real^P)(p x)) = ff o p` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^N)` THEN
  ASM_REWRITE_TAC[SUBSET_UNIV]);;

(* For a goal (\x. lift(ff ARG)) continuous_on s with ff : real^N->real: *)
(* reduce to (\v. lift(ff v)) continuous_on UNIV and (\x. ARG) continuous. *)
let NSR_SOB_LIFT_COMP_TAC : tactic = fun (asl,w) ->
  let fn = lhand w and s = rand w in
  let x,bod = dest_abs fn in
  let ffa = rand bod in
  let ff,arg = dest_comb ffa in
  let v = genvar(type_of arg) in
  let outer = mk_abs(v,mk_comb(rator bod,mk_comb(ff,v))) in
  MATCH_MP_TAC (BETA_RULE(ISPECL [outer; mk_abs(x,arg); s] NSR_SOB_CONT_COMPOSE_UNIV))
    (asl,w);;

let NSR_SOB_CONT_LIFT_NORM = prove
 (`!s. (\x:real^N. lift(norm x)) continuous_on s`,
  REWRITE_TAC[REWRITE_RULE[o_DEF] CONTINUOUS_ON_LIFT_NORM]);;

(* For a goal (\x. F ARG) continuous_on s: reduce to F continuous_on UNIV  *)
(* and (\x. ARG) continuous_on s.                                           *)
let NSR_SOB_COMP_TAC : tactic = fun (asl,w) ->
  let fn = lhand w and s = rand w in
  let x,bod = dest_abs fn in
  let ff,arg = dest_comb bod in
  MATCH_MP_TAC (BETA_RULE(ISPECL [ff; mk_abs(x,arg); s] NSR_SOB_CONT_COMPOSE_UNIV))
    (asl,w);;

let NSR_SOB_MARGINAL3_CONT = prove
 (`!(ff:real^3->real) L.
     (\x. lift(ff x)) continuous_on (:real^3)
     ==> (\y:real^2. lift(drop(integral (interval[lift(--L),lift L])
                 (\r. lift(ff(vector[drop r; y$1; y$2])))))) continuous_on (:real^2) /\
         (\y:real^2. lift(drop(integral (interval[lift(--L),lift L])
                 (\r. lift(ff(vector[y$1; drop r; y$2])))))) continuous_on (:real^2) /\
         (\y:real^2. lift(drop(integral (interval[lift(--L),lift L])
                 (\r. lift(ff(vector[y$1; y$2; drop r])))))) continuous_on (:real^2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_DROP] THENL
   [MP_TAC(ISPECL [`\(y:real^2) (r:real^1). lift(ff(vector[drop r; y$1; y$2]:real^3))`;
                   `lift(--L)`; `lift L`] NSR_SOB_CONTINUOUS_PARAMETRIC_INTEGRAL_UNIV);
    MP_TAC(ISPECL [`\(y:real^2) (r:real^1). lift(ff(vector[y$1; drop r; y$2]:real^3))`;
                   `lift(--L)`; `lift L`] NSR_SOB_CONTINUOUS_PARAMETRIC_INTEGRAL_UNIV);
    MP_TAC(ISPECL [`\(y:real^2) (r:real^1). lift(ff(vector[y$1; y$2; drop r]:real^3))`;
                   `lift(--L)`; `lift L`] NSR_SOB_CONTINUOUS_PARAMETRIC_INTEGRAL_UNIV)] THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  NSR_SOB_LIFT_COMP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NSR_SOB_CONT_VEC3 THEN
  SIMP_TAC[NSR_SOB_CONT_COORDS; DIMINDEX_2; ARITH]);;

let NSR_SOB_FUBINI3_K = prove
 (`!(ff:real^3->real^1) L.
     ff continuous_on (:real^3)
     ==> integral (interval[--(L % vec 1),L % vec 1]) ff =
         integral (interval[--(L % vec 1),L % vec 1])
           (\y:real^2. integral (interval[lift(--L),lift L])
                         (\t. ff(vector[drop t; y$1; y$2]))) /\
         integral (interval[--(L % vec 1),L % vec 1]) ff =
         integral (interval[--(L % vec 1),L % vec 1])
           (\y:real^2. integral (interval[lift(--L),lift L])
                         (\t. ff(vector[y$1; drop t; y$2]))) /\
         integral (interval[--(L % vec 1),L % vec 1]) ff =
         integral (interval[--(L % vec 1),L % vec 1])
           (\y:real^2. integral (interval[lift(--L),lift L])
                         (\t. ff(vector[y$1; y$2; drop t])))`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`ff:real^3->real^1`; `--(L % vec 1):real^3`; `L % vec 1:real^3`; `1`]
      (INST_TYPE [`:2`,`:M`] NSR_SOB_FUBINI_COORD));
    MP_TAC(ISPECL [`ff:real^3->real^1`; `--(L % vec 1):real^3`; `L % vec 1:real^3`; `2`]
      (INST_TYPE [`:2`,`:M`] NSR_SOB_FUBINI_COORD));
    MP_TAC(ISPECL [`ff:real^3->real^1`; `--(L % vec 1):real^3`; `L % vec 1:real^3`; `3`]
      (INST_TYPE [`:2`,`:M`] NSR_SOB_FUBINI_COORD))] THEN
  REWRITE_TAC[DIMINDEX_2; DIMINDEX_3; ARITH] THEN
  (ANTS_TAC THENL
    [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^3)` THEN
     ASM_REWRITE_TAC[SUBSET_UNIV];
     ALL_TAC]) THEN
  DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[NSR_SOB_DROPOUT_VEC; DIMINDEX_2; DIMINDEX_3; ARITH] THEN
  REWRITE_TAC[NSR_SOB_BOX_COMPONENTS; NSR_SOB_PUSHIN_3]);;


(* ========================================================================= *)
(* Fragment f7: target NSR_GAGLIARDO_L1 (Gagliardo with p = 1 in 3D):       *)
(* |h(x)| <= int |d_k h| along the k-th coordinate line through x, so       *)
(* |h|^(3/2) <= sqrt(g1 g2 g3) with g_k independent of x_k; then            *)
(* Loomis-Whitney and Fubini.                                                *)
(* ========================================================================= *)

let NSR_SOB_VECTOR3_ETA = prove
 (`!x:real^3. vector[x$1; x$2; x$3] = x`,
  SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3]);;

let NSR_SOB_GAG_LINES = prove
 (`!(h:real^3->real^1) B L x.
     smooth_map_on (:real^3) h /\ (!x. B < norm x ==> h x = vec 0) /\ B < L /\
     x IN interval[--(L % vec 1),L % vec 1]
     ==> norm(h x) <= drop(integral (interval[lift(--L),lift L])
                        (\r. lift(norm(partial_derivative 1 h (vector[drop r; x$2; x$3]))))) /\
         norm(h x) <= drop(integral (interval[lift(--L),lift L])
                        (\r. lift(norm(partial_derivative 2 h (vector[x$1; drop r; x$3]))))) /\
         norm(h x) <= drop(integral (interval[lift(--L),lift L])
                        (\r. lift(norm(partial_derivative 3 h (vector[x$1; x$2; drop r])))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[IN_INTERVAL; NSR_SOB_BOX_COMPONENTS]) THEN
  REWRITE_TAC[DIMINDEX_3; FORALL_3] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`h:real^3->real^1`; `1`; `vector[(x:real^3)$2; x$3]:real^2`;
                   `L:real`; `(x:real^3)$1`] NSR_SOB_LINE_BOUND);
    MP_TAC(ISPECL [`h:real^3->real^1`; `2`; `vector[(x:real^3)$1; x$3]:real^2`;
                   `L:real`; `(x:real^3)$2`] NSR_SOB_LINE_BOUND);
    MP_TAC(ISPECL [`h:real^3->real^1`; `3`; `vector[(x:real^3)$1; x$2]:real^2`;
                   `L:real`; `(x:real^3)$3`] NSR_SOB_LINE_BOUND)] THEN
  ASM_REWRITE_TAC[NSR_SOB_PUSHIN_3; VECTOR_2; NSR_SOB_VECTOR3_ETA; DIMINDEX_3; ARITH] THEN
  DISCH_THEN MATCH_MP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `L:real` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs(--L)` THEN
  (CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC]) THENL
   [MP_TAC(ISPECL [`vector[--L; (x:real^3)$2; x$3]:real^3`; `1`] COMPONENT_LE_NORM);
    MP_TAC(ISPECL [`vector[(x:real^3)$1; --L; x$3]:real^3`; `2`] COMPONENT_LE_NORM);
    MP_TAC(ISPECL [`vector[(x:real^3)$1; x$2; --L]:real^3`; `3`] COMPONENT_LE_NORM)] THEN
  REWRITE_TAC[VECTOR_3]);;

let NSR_SOB_GAG_LINE_CONT = prove
 (`!(h:real^3->real^1) L.
     smooth_map_on (:real^3) h
     ==> (\x:real^3. lift(drop(integral (interval[lift(--L),lift L])
            (\r. lift(norm(partial_derivative 1 h (vector[drop r; x$2; x$3]))))))) continuous_on (:real^3) /\
         (\x:real^3. lift(drop(integral (interval[lift(--L),lift L])
            (\r. lift(norm(partial_derivative 2 h (vector[x$1; drop r; x$3]))))))) continuous_on (:real^3) /\
         (\x:real^3. lift(drop(integral (interval[lift(--L),lift L])
            (\r. lift(norm(partial_derivative 3 h (vector[x$1; x$2; drop r]))))))) continuous_on (:real^3)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!k. partial_derivative k (h:real^3->real^1) continuous_on (:real^3)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_REWRITE_TAC[OPEN_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[LIFT_DROP] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`\(x:real^3) (r:real^1).
                     lift(norm(partial_derivative 1 (h:real^3->real^1) (vector[drop r; x$2; x$3])))`;
                   `lift(--L)`; `lift L`] NSR_SOB_CONTINUOUS_PARAMETRIC_INTEGRAL_UNIV);
    MP_TAC(ISPECL [`\(x:real^3) (r:real^1).
                     lift(norm(partial_derivative 2 (h:real^3->real^1) (vector[x$1; drop r; x$3])))`;
                   `lift(--L)`; `lift L`] NSR_SOB_CONTINUOUS_PARAMETRIC_INTEGRAL_UNIV);
    MP_TAC(ISPECL [`\(x:real^3) (r:real^1).
                     lift(norm(partial_derivative 3 (h:real^3->real^1) (vector[x$1; x$2; drop r])))`;
                   `lift(--L)`; `lift L`] NSR_SOB_CONTINUOUS_PARAMETRIC_INTEGRAL_UNIV)] THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  NSR_SOB_LIFT_COMP_TAC THEN REWRITE_TAC[NSR_SOB_CONT_LIFT_NORM] THEN
  NSR_SOB_COMP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NSR_SOB_CONT_VEC3 THEN
  SIMP_TAC[NSR_SOB_CONT_COORDS; DIMINDEX_1; DIMINDEX_3; ARITH]);;

let NSR_GAGLIARDO_L1 = prove
 (`!(h:real^3->real^1).
     nsr_test h
     ==> (\x. lift(norm(h x) rpow (&3 / &2))) integrable_on (:real^3) /\
         drop(integral (:real^3) (\x. lift(norm(h x) rpow (&3 / &2)))) <=
         sqrt(product(1..3) (\k. drop(integral (:real^3)
                                   (\x. lift(norm(partial_derivative k h x))))))`,
  GEN_TAC THEN REWRITE_TAC[nsr_test] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[BOUNDED_POS; IN_ELIM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(REAL_ARITH `B < B + &1`) THEN SPEC_TAC(`B + &1`,`L:real`) THEN
  X_GEN_TAC `L:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!x:real^3. B < norm x ==> (h:real^3->real^1) x = vec 0` ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_NOT_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `!k x:real^3. B < norm x ==> partial_derivative k (h:real^3->real^1) x = vec 0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NSR_SOB_PARTIAL_SUPPORT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!x:real^3. ~(x IN interval[--(L % vec 1),L % vec 1]) ==> B < norm x`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LT_TRANS THEN EXISTS_TAC `L:real` THEN
    ASM_SIMP_TAC[NSR_SOB_OUTSIDE_BOX];
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:real^3->real^1) continuous_on (:real^3)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON]; ALL_TAC] THEN
  SUBGOAL_THEN `!k. partial_derivative k (h:real^3->real^1) continuous_on (:real^3)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_REWRITE_TAC[OPEN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. (\x. lift(norm(partial_derivative k (h:real^3->real^1) x)))
                    continuous_on (:real^3)` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x:real^3. lift(norm((h:real^3->real^1) x) rpow (&3 / &2))) =
                (\x. lift(sqrt(norm(h x) pow 3)))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN SIMP_TAC[NSR_SOB_RPOW32; NORM_POS_LE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\x:real^3. lift(sqrt(norm((h:real^3->real^1) x) pow 3))`;
                 `--(L % vec 1):real^3`; `L % vec 1:real^3`] NSR_SOB_INTEGRAL_UNIV_BOX) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^3)` THEN
      REWRITE_TAC[SUBSET_UNIV] THEN MATCH_MP_TAC NSR_SOB_CONT_SQRT THEN
      MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN
      MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NORM_0] THEN
      REWRITE_TAC[REAL_POW_ZERO; ARITH; SQRT_0; LIFT_NUM]];
    STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `!k. integral (:real^3) (\x. lift(norm(partial_derivative k (h:real^3->real^1) x))) =
        integral (interval[--(L % vec 1),L % vec 1])
                 (\x. lift(norm(partial_derivative k h x)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`\x:real^3. lift(norm(partial_derivative k (h:real^3->real^1) x))`;
                   `--(L % vec 1):real^3`; `L % vec 1:real^3`] NSR_SOB_INTEGRAL_UNIV_BOX) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^3)` THEN
      ASM_REWRITE_TAC[SUBSET_UNIV];
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NORM_0; LIFT_NUM]];
    ALL_TAC] THEN
  REWRITE_TAC[PRODUCT_3] THEN
  MP_TAC(ISPECL [`\x:real^3. lift(norm(partial_derivative 1 (h:real^3->real^1) x))`; `L:real`]
    NSR_SOB_FUBINI3_K) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1 th]) THEN
  MP_TAC(ISPECL [`\x:real^3. lift(norm(partial_derivative 2 (h:real^3->real^1) x))`; `L:real`]
    NSR_SOB_FUBINI3_K) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT1(CONJUNCT2 th)]) THEN
  MP_TAC(ISPECL [`\x:real^3. lift(norm(partial_derivative 3 (h:real^3->real^1) x))`; `L:real`]
    NSR_SOB_FUBINI3_K) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[CONJUNCT2(CONJUNCT2 th)]) THEN
  MP_TAC(ISPECL [`\x:real^3. norm(partial_derivative 1 (h:real^3->real^1) x)`; `L:real`]
    NSR_SOB_MARGINAL3_CONT) THEN
  MP_TAC(ISPECL [`\x:real^3. norm(partial_derivative 2 (h:real^3->real^1) x)`; `L:real`]
    NSR_SOB_MARGINAL3_CONT) THEN
  MP_TAC(ISPECL [`\x:real^3. norm(partial_derivative 3 (h:real^3->real^1) x)`; `L:real`]
    NSR_SOB_MARGINAL3_CONT) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT2(CONJUNCT2 th))) THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1(CONJUNCT2 th))) THEN
  DISCH_THEN(fun th -> ASSUME_TAC(CONJUNCT1 th)) THEN
  MP_TAC(ISPECL
   [`\s t. drop(integral (interval[lift(--L),lift L])
      (\r. lift(norm(partial_derivative 1 (h:real^3->real^1) (vector[drop r; s; t])))))`;
    `\s t. drop(integral (interval[lift(--L),lift L])
      (\r. lift(norm(partial_derivative 2 (h:real^3->real^1) (vector[s; drop r; t])))))`;
    `\s t. drop(integral (interval[lift(--L),lift L])
      (\r. lift(norm(partial_derivative 3 (h:real^3->real^1) (vector[s; t; drop r])))))`;
    `L:real`] NSR_LOOMIS_WHITNEY) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT GEN_TAC THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC INTEGRAL_DROP_POS THEN
    REWRITE_TAC[LIFT_DROP; NORM_POS_LE] THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    NSR_SOB_LIFT_COMP_TAC THEN REWRITE_TAC[NSR_SOB_CONT_LIFT_NORM] THEN
    NSR_SOB_COMP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NSR_SOB_CONT_VEC3 THEN
    SIMP_TAC[NSR_SOB_CONT_COORDS; CONTINUOUS_ON_CONST; DIMINDEX_1; ARITH];
    ALL_TAC] THEN
  REWRITE_TAC[LIFT_DROP] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> b <= c ==> a <= c`) THEN
  MP_TAC(ISPECL [`h:real^3->real^1`; `L:real`] NSR_SOB_GAG_LINE_CONT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC INTEGRAL_DROP_LE THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^3)` THEN
    REWRITE_TAC[SUBSET_UNIV] THEN MATCH_MP_TAC NSR_SOB_CONT_SQRT THEN
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^3)` THEN
    REWRITE_TAC[SUBSET_UNIV] THEN NSR_SOB_CONT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
  MATCH_MP_TAC SQRT_MONO_LE THEN
  SUBGOAL_THEN `norm((h:real^3->real^1) x) pow 3 = norm(h x) * norm(h x) * norm(h x)`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real^3->real^1`; `B:real`; `L:real`; `x:real^3`] NSR_SOB_GAG_LINES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LE_MUL; NORM_POS_LE]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE]);;


(* ========================================================================= *)
(* Fragment f8: the |f|^4 trick for NSR_SOBOLEV_L6: derivatives of |f|^2    *)
(* and |f|^4, the bound |d_k |f|^4| <= 4 |f|^3 |d_k f|, integrability of    *)
(* the compactly supported integrands, and the final real-number step.      *)
(* ========================================================================= *)

let NSR_SOB_PD_DOT_SELF = prove
 (`!(f:real^M->real^N) k x.
     f differentiable (at x)
     ==> (\x. lift(f x dot f x)) differentiable (at x) /\
         partial_derivative k (\x. lift(f x dot f x)) x =
         lift(&2 * (f x dot partial_derivative k f x))`,
  REPEAT GEN_TAC THEN DISCH_THEN(ASSUME_TAC o REWRITE_RULE[FRECHET_DERIVATIVE_WORKS]) THEN
  MP_TAC(BETA_RULE(ISPECL [`\u:real^N v:real^N. lift(u dot v)`; `f:real^M->real^N`;
                 `f:real^M->real^N`;
                 `frechet_derivative (f:real^M->real^N) (at x)`;
                 `frechet_derivative (f:real^M->real^N) (at x)`; `x:real^M`]
    HAS_DERIVATIVE_BILINEAR_AT)) THEN
  ASM_REWRITE_TAC[BILINEAR_DOT] THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[differentiable] THEN
    EXISTS_TAC `\d. lift((f:real^M->real^N) x dot frechet_derivative f (at x) d) +
                    lift(frechet_derivative f (at x) d dot f x)` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:num` o MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE) THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[partial_derivative] THEN
  REWRITE_TAC[GSYM LIFT_ADD; LIFT_EQ] THEN REWRITE_TAC[DOT_SYM] THEN REAL_ARITH_TAC);;

let NSR_SOB_PD_NORM4 = prove
 (`!(f:real^M->real^N) k x.
     f differentiable (at x)
     ==> partial_derivative k (\x. lift(norm(f x) pow 4)) x =
         lift(&4 * (f x dot f x) * (f x dot partial_derivative k f x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:real^M. lift(norm((f:real^M->real^N) x) pow 4)) =
                (\x. drop(lift(f x dot f x)) % lift(f x dot f x))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; LIFT_DROP; GSYM LIFT_CMUL; LIFT_EQ; GSYM NORM_POW_2] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:real^M->real^N`; `k:num`; `x:real^M`] NSR_SOB_PD_DOT_SELF) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num`; `\x:real^M. lift((f:real^M->real^N) x dot f x)`;
                 `\x:real^M. lift((f:real^M->real^N) x dot f x)`; `x:real^M`]
    PARTIAL_DERIVATIVE_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM DROP_EQ; DROP_ADD; DROP_CMUL; LIFT_DROP] THEN REAL_ARITH_TAC);;

let NSR_SOB_PD_NORM4_BOUND = prove
 (`!(f:real^M->real^N) k x.
     f differentiable (at x)
     ==> norm(partial_derivative k (\x. lift(norm(f x) pow 4)) x) <=
         &4 * norm(f x) pow 3 * norm(partial_derivative k f x)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NSR_SOB_PD_NORM4; NORM_LIFT] THEN
  REWRITE_TAC[GSYM NORM_POW_2; REAL_ABS_MUL; REAL_ABS_POW; REAL_ABS_NORM;
              REAL_ABS_NUM] THEN
  MP_TAC(ISPECL [`(f:real^M->real^N) x`; `partial_derivative k (f:real^M->real^N) x`]
    NORM_CAUCHY_SCHWARZ_ABS) THEN
  ABBREV_TAC `n = norm((f:real^M->real^N) x)` THEN
  ABBREV_TAC `m = norm(partial_derivative k (f:real^M->real^N) x)` THEN
  ABBREV_TAC `c = abs((f:real^M->real^N) x dot partial_derivative k f x)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= n` ASSUME_TAC THENL [EXPAND_TAC "n" THEN REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&4 * n pow 3 * m = (&4 * n pow 2) * (n * m)` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POW_LE]);;

let NSR_SOB_SQRT_POW62 = prove
 (`!a b. &0 <= a /\ &0 <= b ==> sqrt(a pow 6 * b pow 2) = a pow 3 * b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `a pow 6 * b pow 2 = (a pow 3 * b) pow 2` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC POW_2_SQRT THEN ASM_SIMP_TAC[REAL_LE_MUL; REAL_POW_LE]);;

let NSR_SOB_POW6_RPOW = prove
 (`!x. &0 <= x ==> (x pow 6) rpow (inv(&6)) = x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM RPOW_POW] THEN
  ASM_SIMP_TAC[RPOW_RPOW] THEN
  SUBGOAL_THEN `&6 * inv(&6) = &1` SUBST1_TAC THENL
   [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[RPOW_POW; REAL_POW_1]);;

let NSR_SOB_INTEGRABLE_SUPPORT = prove
 (`!(g:real^N->real^P) B.
     g continuous_on (:real^N) /\ (!x. B < norm x ==> g x = vec 0)
     ==> g integrable_on (:real^N)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`g:real^N->real^P`; `--((abs B + &1) % vec 1):real^N`;
                 `(abs B + &1) % vec 1:real^N`] NSR_SOB_INTEGRAL_UNIV_BOX) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^N)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV];
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o MATCH_MP NSR_SOB_OUTSIDE_BOX) THEN REAL_ARITH_TAC]);;

(* Final real step: with I = int |f|^6, J_k = int |d_k f|^2, G = sum J_k,  *)
(* D_k = int |d_k |f|^4|: I <= sqrt(D1 D2 D3), D_k <= 4 sqrt(I J_k) give    *)
(* I <= (4 sqrt G)^6.                                                        *)
let NSR_SOB_SOBOLEV_ALG = prove
 (`!I6 G D1 D2 D3 J1 J2 J3.
     &0 <= I6 /\ &0 <= J1 /\ &0 <= J2 /\ &0 <= J3 /\ J1 + J2 + J3 = G /\
     &0 <= D1 /\ &0 <= D2 /\ &0 <= D3 /\
     I6 <= sqrt(D1 * D2 * D3) /\
     D1 <= &4 * sqrt(I6 * J1) /\ D2 <= &4 * sqrt(I6 * J2) /\ D3 <= &4 * sqrt(I6 * J3)
     ==> I6 <= (&4 * sqrt G) pow 6`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= G` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!J. &0 <= J /\ J <= G ==> sqrt(I6 * J) <= sqrt I6 * sqrt G` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[SQRT_MUL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[SQRT_POS_LE; SQRT_MONO_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `D1 <= &4 * sqrt I6 * sqrt G /\ D2 <= &4 * sqrt I6 * sqrt G /\
                D3 <= &4 * sqrt I6 * sqrt G` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THENL
     [EXISTS_TAC `&4 * sqrt(I6 * J1)`; EXISTS_TAC `&4 * sqrt(I6 * J2)`;
      EXISTS_TAC `&4 * sqrt(I6 * J3)`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    (CONJ_TAC THENL [REAL_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]);
    ALL_TAC] THEN
  UNDISCH_TAC `D1 <= &4 * sqrt I6 * sqrt G` THEN
  UNDISCH_TAC `D2 <= &4 * sqrt I6 * sqrt G` THEN
  UNDISCH_TAC `D3 <= &4 * sqrt I6 * sqrt G` THEN
  MP_TAC(SPEC `I6:real` SQRT_POS_LE) THEN MP_TAC(SPEC `G:real` SQRT_POS_LE) THEN
  MP_TAC(SPEC `I6:real` SQRT_POW_2) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`sqrt G`,`Q:real`) THEN SPEC_TAC(`sqrt I6`,`S:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `D1 * D2 * D3 <= (&4 * S * Q) pow 3` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ARITH `x pow 3 = x * x * x`] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LE_MUL] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `I6 pow 2 <= D1 * D2 * D3` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `sqrt(D1 * D2 * D3) pow 2` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[SQRT_POW_2; REAL_LE_MUL; REAL_LE_REFL]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o SYM o check (fun th -> rhs(concl th) = `I6:real`)) THEN
  ASM_CASES_TAC `S = &0` THENL
   [ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < S` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `S <= &64 * Q pow 3` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < S pow 3` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
    MATCH_MP_TAC(ISPEC `S pow 3` REAL_LE_LCANCEL_IMP) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `D1 * D2 * D3` THEN CONJ_TAC THENL
     [UNDISCH_TAC `(S pow 2) pow 2 <= D1 * D2 * D3` THEN REAL_ARITH_TAC;
      UNDISCH_TAC `D1 * D2 * D3 <= (&4 * S * Q) pow 3` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&4 * Q) pow 6 = (&64 * Q pow 3) pow 2` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[]);;


(* ========================================================================= *)
(* Fragment f9: target NSR_SOBOLEV_L6, ||f||_6 <= 4 ||grad f||_2 for test   *)
(* functions f : real^3 -> real^N, from NSR_GAGLIARDO_L1 applied to |f|^4.  *)
(* ========================================================================= *)

let NSR_SOB_NORM4_SMOOTH = prove
 (`!(f:real^M->real^N).
     smooth_map_on (:real^M) f ==> smooth_map_on (:real^M) (\x. lift(norm(f x) pow 4))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`(:real^M)`; `\x:real^M. lift(norm((f:real^M->real^N) x) pow 2)`;
                 `\x:real^M. lift(norm((f:real^M->real^N) x) pow 2)`]
    SMOOTH_MAP_ON_MUL_LIFT_OPEN) THEN
  ASM_SIMP_TAC[OPEN_UNIV; SMOOTH_MAP_ON_NORM_POW2_OPEN; LIFT_DROP] THEN
  REWRITE_TAC[GSYM REAL_POW_ADD; ARITH]);;

let NSR_SOB_NORM4_TEST = prove
 (`!(f:real^3->real^N).
     nsr_test f ==> nsr_test (\x. lift(norm(f x) pow 4))`,
  GEN_TAC THEN REWRITE_TAC[nsr_test] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NSR_SOB_NORM4_SMOOTH] THEN
  MATCH_MP_TAC BOUNDED_SUBSET THEN
  EXISTS_TAC `{x:real^3 | ~((f:real^3->real^N) x = vec 0)}` THEN
  ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `x:real^3` THEN
  ASM_CASES_TAC `(f:real^3->real^N) x = vec 0` THEN
  ASM_REWRITE_TAC[NORM_0; REAL_POW_ZERO; ARITH; LIFT_NUM]);;

let NSR_SOB_L6_INTEGRABLE = prove
 (`!(f:real^3->real^N) B.
     smooth_map_on (:real^3) f /\ (!x. B < norm x ==> f x = vec 0)
     ==> (\x. lift(norm(f x) pow 6)) integrable_on (:real^3) /\
         (!k. (\x. lift(norm(partial_derivative k f x) pow 2)) integrable_on (:real^3)) /\
         (!k. (\x. lift(norm(partial_derivative k (\x. lift(norm(f x) pow 4)) x)))
              integrable_on (:real^3)) /\
         (!k. (\x. lift(norm(f x) pow 3 * norm(partial_derivative k f x)))
              integrable_on (:real^3))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(f:real^3->real^N) continuous_on (:real^3)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON]; ALL_TAC] THEN
  SUBGOAL_THEN `!k. partial_derivative k (f:real^3->real^N) continuous_on (:real^3)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_REWRITE_TAC[OPEN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. partial_derivative k (\x. lift(norm((f:real^3->real^N) x) pow 4))
        continuous_on (:real^3)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN
    ASM_SIMP_TAC[OPEN_UNIV; NSR_SOB_NORM4_SMOOTH];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k x:real^3. B < norm x ==> partial_derivative k (f:real^3->real^N) x = vec 0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NSR_SOB_PARTIAL_SUPPORT THEN ASM_MESON_TAC[REAL_NOT_LE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k x:real^3. B < norm x
                 ==> partial_derivative k (\x. lift(norm((f:real^3->real^N) x) pow 4)) x = vec 0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NSR_SOB_PARTIAL_SUPPORT THEN X_GEN_TAC `x:real^3` THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[REAL_NOT_LE] THEN
    DISCH_TAC THEN ASM_SIMP_TAC[NORM_0; REAL_POW_ZERO; ARITH; LIFT_NUM];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY GEN_TAC THEN
  MATCH_MP_TAC NSR_SOB_INTEGRABLE_SUPPORT THEN EXISTS_TAC `B:real` THEN
  ASM_SIMP_TAC[NORM_0; REAL_POW_ZERO; ARITH; LIFT_NUM; REAL_MUL_LZERO; REAL_MUL_RZERO] THENL
   [MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN ASM_REWRITE_TAC[ETA_AX];
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN ASM_REWRITE_TAC[ETA_AX];
    MATCH_MP_TAC NSR_SOB_CONT_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN ASM_REWRITE_TAC[ETA_AX]]);;

let NSR_SOB_DK_BOUND = prove
 (`!(f:real^3->real^N) B k.
     smooth_map_on (:real^3) f /\ (!x. B < norm x ==> f x = vec 0)
     ==> drop(integral (:real^3)
           (\x. lift(norm(partial_derivative k (\x. lift(norm(f x) pow 4)) x)))) <=
         &4 * sqrt(drop(integral (:real^3) (\x. lift(norm(f x) pow 6))) *
                   drop(integral (:real^3) (\x. lift(norm(partial_derivative k f x) pow 2))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^3->real^N`; `B:real`] NSR_SOB_L6_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:real^3. lift(norm((f:real^3->real^N) x) pow 3 * norm(partial_derivative k f x))) =
    (\x. lift(sqrt(norm(f x) pow 6 * norm(partial_derivative k f x) pow 2)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN SIMP_TAC[NSR_SOB_SQRT_POW62; NORM_POS_LE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:real^3. lift(norm((f:real^3->real^N) x) pow 3 * norm(partial_derivative k f x)))
    integrable_on (:real^3)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `drop(integral (:real^3)
    (\x. lift(&4 * (norm((f:real^3->real^N) x) pow 3 * norm(partial_derivative k f x)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DROP_LE THEN ASM_REWRITE_TAC[LIFT_DROP] THEN CONJ_TAC THENL
     [ONCE_REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC INTEGRABLE_CMUL THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
      MATCH_MP_TAC NSR_SOB_PD_NORM4_BOUND THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `(:real^3)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV]];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[LIFT_CMUL] THEN ASM_SIMP_TAC[INTEGRAL_CMUL; DROP_CMUL] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(K ALL_TAC) THEN
  FIRST_X_ASSUM(SUBST1_TAC) THEN
  MATCH_MP_TAC NSR_SOB_CAUCHY_SCHWARZ THEN
  ASM_REWRITE_TAC[NORM_POS_LE; REAL_POW_LE] THEN
  SUBGOAL_THEN
   `(\x:real^3. lift(sqrt(norm((f:real^3->real^N) x) pow 6 *
                          norm(partial_derivative k f x) pow 2))) integrable_on (:real^3)`
  (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC
     `!k. (\x:real^3. lift(norm((f:real^3->real^N) x) pow 3 * norm(partial_derivative k f x)))
          integrable_on (:real^3)` THEN
    DISCH_THEN(MP_TAC o SPEC `k:num`) THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN SIMP_TAC[NSR_SOB_SQRT_POW62; NORM_POS_LE];
    SIMP_TAC[REAL_POW_LE; NORM_POS_LE]]);;

let NSR_SOB_GRADSQ_SPLIT = prove
 (`!(f:real^3->real^N).
     (!k. (\x. lift(norm(partial_derivative k f x) pow 2)) integrable_on (:real^3))
     ==> (\x. lift(nsr_gradsq f x)) integrable_on (:real^3) /\
         drop(integral (:real^3) (\x. lift(nsr_gradsq f x))) =
         drop(integral (:real^3) (\x. lift(norm(partial_derivative 1 f x) pow 2))) +
         drop(integral (:real^3) (\x. lift(norm(partial_derivative 2 f x) pow 2))) +
         drop(integral (:real^3) (\x. lift(norm(partial_derivative 3 f x) pow 2)))`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[nsr_gradsq; SUM_3; LIFT_ADD] THEN
  ASM_SIMP_TAC[INTEGRABLE_ADD; INTEGRAL_ADD; DROP_ADD]);;

let NSR_SOBOLEV_L6 = prove
 (`!(f:real^3->real^N).
     nsr_test f
     ==> f IN lspace (:real^3) (&6) /\ lnorm (:real^3) (&6) f <= &4 * nsr_l2grad f`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NSR_SOB_NORM4_TEST) THEN
  MP_TAC(REWRITE_RULE[nsr_test] (ASSUME `nsr_test (f:real^3->real^N)`)) THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[BOUNDED_POS; IN_ELIM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!x:real^3. B < norm x ==> (f:real^3->real^N) x = vec 0` ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_NOT_LE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:real^3->real^N`; `B:real`] NSR_SOB_L6_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [REWRITE_TAC[lspace; IN_ELIM_THM; RPOW_POW] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON];
    ALL_TAC] THEN
  MP_TAC(MATCH_MP NSR_GAGLIARDO_L1
    (ASSUME `nsr_test (\x:real^3. lift(norm((f:real^3->real^N) x) pow 4))`)) THEN
  REWRITE_TAC[NORM_LIFT; REAL_ABS_POW; REAL_ABS_NORM; PRODUCT_3] THEN
  SUBGOAL_THEN `!x:real^3. (norm((f:real^3->real^N) x) pow 4) rpow (&3 / &2) = norm(f x) pow 6`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN SIMP_TAC[NSR_SOB_RPOW32; REAL_POW_LE; NORM_POS_LE] THEN
    SUBGOAL_THEN `(norm((f:real^3->real^N) x) pow 4) pow 3 = (norm(f x) pow 6) pow 2`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[POW_2_SQRT; REAL_POW_LE; NORM_POS_LE];
    ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `f:real^3->real^N` NSR_SOB_GRADSQ_SPLIT) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^3->real^N`; `B:real`; `1`] NSR_SOB_DK_BOUND) THEN
  MP_TAC(ISPECL [`f:real^3->real^N`; `B:real`; `2`] NSR_SOB_DK_BOUND) THEN
  MP_TAC(ISPECL [`f:real^3->real^N`; `B:real`; `3`] NSR_SOB_DK_BOUND) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `&0 <= drop(integral (:real^3) (\x. lift(norm((f:real^3->real^N) x) pow 6))) /\
    (!k. &0 <= drop(integral (:real^3)
                     (\x. lift(norm(partial_derivative k (f:real^3->real^N) x) pow 2)))) /\
    (!k. &0 <= drop(integral (:real^3)
           (\x. lift(norm(partial_derivative k
                   (\x. lift(norm((f:real^3->real^N) x) pow 4)) x)))))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN TRY GEN_TAC THEN MATCH_MP_TAC INTEGRAL_DROP_POS THEN
    ASM_SIMP_TAC[LIFT_DROP; REAL_POW_LE; NORM_POS_LE];
    ALL_TAC] THEN
  REWRITE_TAC[lnorm; nsr_l2grad; RPOW_POW] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `((&4 * sqrt(drop(integral (:real^3)
                  (\x. lift(nsr_gradsq (f:real^3->real^N) x))))) pow 6) rpow inv(&6)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_LE2 THEN ASM_REWRITE_TAC[REAL_LE_INV_EQ; REAL_POS] THEN
    MATCH_MP_TAC NSR_SOB_SOBOLEV_ALG THEN
    MAP_EVERY EXISTS_TAC
     [`drop(integral (:real^3) (\x. lift(norm(partial_derivative 1
          (\x. lift(norm((f:real^3->real^N) x) pow 4)) x))))`;
      `drop(integral (:real^3) (\x. lift(norm(partial_derivative 2
          (\x. lift(norm((f:real^3->real^N) x) pow 4)) x))))`;
      `drop(integral (:real^3) (\x. lift(norm(partial_derivative 3
          (\x. lift(norm((f:real^3->real^N) x) pow 4)) x))))`;
      `drop(integral (:real^3) (\x. lift(norm(partial_derivative 1 (f:real^3->real^N) x) pow 2)))`;
      `drop(integral (:real^3) (\x. lift(norm(partial_derivative 2 (f:real^3->real^N) x) pow 2)))`;
      `drop(integral (:real^3) (\x. lift(norm(partial_derivative 3 (f:real^3->real^N) x) pow 2)))`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC NSR_SOB_POW6_RPOW THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC SQRT_POS_LE THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[REAL_LE_ADD]]);;


(* ========================================================================= *)
(* Fragment f10: the defining property of the chosen constant nsr_C1,       *)
(* |grad psi_R| <= nsr_C1 / R for psi_R = nsr_cut R = smooth_bump R (2R).   *)
(* Provenance: the route and most proofs are those of unit nsr_kernels      *)
(* (nsr_kernels.ml, fragment f3: NSR_KERN_PD_SCALE, NSR_CUT_FACTS,          *)
(* NSR_KERN_CUT_PD1, NSR_KERN_BOUNDED_SUPPORT, NSR_KERN_CUT_G1,             *)
(* NSR_KERN_C1_EXISTS, NSR_CUT_DERIV_BOUNDS), copied here with the prefix   *)
(* NSR_SOB_ and adapted (only the first-derivative part; continuity of      *)
(* |grad psi_1|^2 proved directly), so that this unit does not depend on    *)
(* nsr_kernels.  psi_R(x) = psi_1(x / R), so |grad psi_R|^2 (x) =            *)
(* R^-2 |grad psi_1|^2 (x / R), and |grad psi_1| is continuous and zero      *)
(* outside the ball of radius 2, hence bounded.                             *)
(* ========================================================================= *)

let NSR_SOB_PD_SCALE = prove
 (`!(f:real^3->real^N) a k (x:real^3).
     f differentiable (at (a % x))
     ==> partial_derivative k (\y. f(a % y)) x = a % partial_derivative k f (a % x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\y:real^3. a % y`; `f:real^3->real^N`; `\y:real^3. a % y`;
                 `frechet_derivative (f:real^3->real^N) (at (a % x))`; `x:real^3`]
    DIFF_CHAIN_AT) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN REWRITE_TAC[LINEAR_SCALING];
      ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `k:num` o MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[partial_derivative] THEN
  MATCH_MP_TAC LINEAR_CMUL THEN MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN
  ASM_REWRITE_TAC[]);;

let NSR_SOB_CUT_BASIC = prove
 (`!R. &0 < R
      ==> smooth_map_on (:real^3) (\x. lift(nsr_cut R x)) /\
          (!x. &0 <= nsr_cut R x /\ nsr_cut R x <= &1) /\
          (!x. &2 * R <= norm x ==> nsr_cut R x = &0) /\
          (!x. nsr_cut R x = nsr_cut (&1) (inv R % x))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= R /\ R < &2 * R` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[nsr_cut] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_BUMP_SMOOTH THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SMOOTH_BUMP_BOUNDS];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_BUMP_0 THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN REWRITE_TAC[smooth_bump; NORM_MUL; REAL_ABS_INV] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < R ==> abs R = R`] THEN AP_TERM_TAC THEN
    UNDISCH_TAC `&0 < R` THEN CONV_TAC REAL_FIELD]);;

let NSR_SOB_CUT_PD1 = prove
 (`!R k (x:real^3). &0 < R
     ==> partial_derivative k (\y. lift(nsr_cut R y)) x =
         inv R % partial_derivative k (\y. lift(nsr_cut (&1) y)) (inv R % x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\y:real^3. lift(nsr_cut R y)) = (\y. lift(nsr_cut (&1) (inv R % y)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[NSR_SOB_CUT_BASIC]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\y:real^3. lift(nsr_cut (&1) y)`; `inv R`; `k:num`; `x:real^3`]
    NSR_SOB_PD_SCALE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^3)` THEN
  REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN
  MP_TAC(SPEC `&1` NSR_SOB_CUT_BASIC) THEN REWRITE_TAC[REAL_LT_01] THEN SIMP_TAC[]);;

let NSR_SOB_BOUNDED_SUPPORT = prove
 (`!(f:real^3->real) r.
     (\x. lift(f x)) continuous_on (:real^3) /\ (!x. r < norm x ==> f x = &0)
     ==> ?B. &0 < B /\ !x. abs(f x) <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:real^3. lift(f x)`; `cball(vec 0:real^3,r)`]
    COMPACT_CONTINUOUS_IMAGE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[COMPACT_CBALL] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^3)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; IN_CBALL_0; NORM_LIFT] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `B:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real^3` THEN
  ASM_CASES_TAC `norm(x:real^3) <= r` THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `(f:real^3->real) x = &0` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]);;

let NSR_SOB_CUT_G1 = prove
 (`(\y. lift(nsr_gradsq (\y. lift(nsr_cut (&1) y)) y)) continuous_on (:real^3) /\
   (!y:real^3. &2 < norm y ==> nsr_gradsq (\y. lift(nsr_cut (&1) y)) y = &0) /\
   (!R x:real^3. &0 < R
      ==> nsr_gradsq (\y. lift(nsr_cut R y)) x =
          inv R pow 2 * nsr_gradsq (\y. lift(nsr_cut (&1) y)) (inv R % x))`,
  SUBGOAL_THEN `smooth_map_on (:real^3) (\y. lift(nsr_cut (&1) y))` ASSUME_TAC THENL
   [MP_TAC(SPEC `&1` NSR_SOB_CUT_BASIC) THEN REWRITE_TAC[REAL_LT_01] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. partial_derivative k (\y. lift(nsr_cut (&1) y)) continuous_on (:real^3)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_REWRITE_TAC[OPEN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k y:real^3. &2 < norm y
                  ==> partial_derivative k (\y. lift(nsr_cut (&1) y)) y = vec 0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NSR_SOB_PARTIAL_SUPPORT THEN X_GEN_TAC `x:real^3` THEN
    ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[REAL_NOT_LE] THEN
    DISCH_TAC THEN REWRITE_TAC[GSYM LIFT_NUM; LIFT_EQ] THEN
    MP_TAC(SPEC `&1` NSR_SOB_CUT_BASIC) THEN REWRITE_TAC[REAL_LT_01] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[nsr_gradsq] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[SUM_3; LIFT_ADD] THEN
    REPEAT(MATCH_MP_TAC CONTINUOUS_ON_ADD THEN CONJ_TAC) THEN
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN ASM_REWRITE_TAC[ETA_AX];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_EQ_0 THEN
    X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[NORM_0] THEN REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM SUM_LMUL] THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[NSR_SOB_CUT_PD1; NORM_MUL; REAL_POW_MUL; REAL_ABS_INV] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < R ==> abs R = R`]]);;

let NSR_SOB_C1_EXISTS = prove
 (`?C. &1 <= C /\
       !R x. &0 < R ==> sqrt(nsr_gradsq (\y. lift(nsr_cut R y)) x) <= C / R`,
  MP_TAC(ISPECL [`\y:real^3. nsr_gradsq (\y. lift(nsr_cut (&1) y)) y`; `&2`]
    NSR_SOB_BOUNDED_SUPPORT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [SIMP_TAC[NSR_SOB_CUT_G1]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `max (&1) (sqrt B)` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`R:real`; `x:real^3`] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[NSR_SOB_CUT_G1] THEN REWRITE_TAC[SQRT_MUL] THEN
  ASM_SIMP_TAC[POW_2_SQRT; REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
  REWRITE_TAC[real_div] THEN GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> x <= max (&1) y`) THEN
  MATCH_MP_TAC SQRT_MONO_LE THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `inv R % x:real^3`) THEN REAL_ARITH_TAC);;

let NSR_SOB_C1_BOUND = prove
 (`&1 <= nsr_C1 /\
   !R x. &0 < R ==> sqrt(nsr_gradsq (\y. lift(nsr_cut R y)) x) <= nsr_C1 / R`,
  MP_TAC(SELECT_RULE NSR_SOB_C1_EXISTS) THEN REWRITE_TAC[GSYM nsr_C1]);;


(* ========================================================================= *)
(* Fragment f11: NSR_CUTOFF_SOBOLEV, the step (4.1) of the proof:            *)
(* B = ||psi^4 W||_6 <= 4 (A + 4 C1 m / R).  Sobolev for f = psi^4 W, then  *)
(* d_j f = psi^4 d_j W + 4 psi^3 (d_j psi) W, the pointwise bound           *)
(* |a + b|^2 <= (1 + t)|a|^2 + (1 + 1/t)|b|^2 and optimisation over t        *)
(* (Minkowski in L2).                                                        *)
(* ========================================================================= *)

let NSR_SOB_CUT_PROPS = prove
 (`!R. &0 < R
      ==> smooth_map_on (:real^3) (\x. lift(nsr_cut R x)) /\
          (!x. &0 <= nsr_cut R x /\ nsr_cut R x <= &1) /\
          (!x. &2 * R <= norm x ==> nsr_cut R x = &0)`,
  GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP NSR_SOB_CUT_BASIC) THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM MATCH_ACCEPT_TAC);;

let NSR_SOB_CUTW_TEST = prove
 (`!R (W:real^3->real^N).
     &0 < R /\ smooth_map_on (:real^3) W ==> nsr_test (\x. nsr_cut R x pow 4 % W x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `R:real` NSR_SOB_CUT_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[nsr_test] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `(\x:real^3. nsr_cut R x pow 4 % (W:real^3->real^N) x) =
                  (\x. drop((\x. lift(norm(lift(nsr_cut R x)) pow 4)) x) % W x)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; LIFT_DROP; NORM_LIFT] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 <= a ==> abs a = a`];
      ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
    ASM_SIMP_TAC[OPEN_UNIV; NSR_SOB_NORM4_SMOOTH];
    MATCH_MP_TAC BOUNDED_SUBSET THEN EXISTS_TAC `cball(vec 0:real^3,&2 * R)` THEN
    REWRITE_TAC[BOUNDED_CBALL; SUBSET; IN_ELIM_THM; IN_CBALL_0] THEN
    X_GEN_TAC `x:real^3` THEN ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN
    REWRITE_TAC[REAL_NOT_LE] THEN DISCH_TAC THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_POW_ZERO; ARITH; VECTOR_MUL_LZERO]]);;

let NSR_SOB_CUTW_PD = prove
 (`!R (W:real^3->real^N) j x.
     &0 < R /\ smooth_map_on (:real^3) W
     ==> partial_derivative j (\x. nsr_cut R x pow 4 % W x) x =
         nsr_cut R x pow 4 % partial_derivative j W x +
         (&4 * nsr_cut R x pow 3 * drop(partial_derivative j (\y. lift(nsr_cut R y)) x)) %
         W x`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `R:real` NSR_SOB_CUT_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\x:real^3. nsr_cut R x pow 4 % (W:real^3->real^N) x) =
                (\x. drop((\x. lift(norm(lift(nsr_cut R x)) pow 4)) x) % W x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; LIFT_DROP; NORM_LIFT] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= a ==> abs a = a`];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\y:real^3. lift(nsr_cut R y)) differentiable (at x) /\
                (W:real^3->real^N) differentiable (at x)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `(:real^3)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`j:num`; `\x:real^3. lift(norm(lift(nsr_cut R x)) pow 4)`;
                 `W:real^3->real^N`; `x:real^3`] PARTIAL_DERIVATIVE_MUL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `(:real^3)` THEN ASM_SIMP_TAC[OPEN_UNIV; IN_UNIV; NSR_SOB_NORM4_SMOOTH];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(BETA_RULE(ISPECL [`\y:real^3. lift(nsr_cut R y)`; `j:num`; `x:real^3`]
    NSR_SOB_PD_NORM4)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[LIFT_DROP; NORM_LIFT; DOT_1; GSYM drop] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= a ==> abs a = a`] THEN
  AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

let NSR_SOB_NORM_ADD_SQ = prove
 (`!(a:real^N) b t.
     &0 < t ==> norm(a + b) pow 2 <= (&1 + t) * norm a pow 2 + (&1 + inv t) * norm b pow 2`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(norm(a:real^N) + norm(b:real^N)) pow 2` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[NORM_POS_LE; NORM_TRIANGLE]; ALL_TAC] THEN
  SUBGOAL_THEN `&2 * norm(a:real^N) * norm(b:real^N) <=
                t * norm a pow 2 + inv t * norm b pow 2` MP_TAC THENL
   [SUBGOAL_THEN `t * norm(a:real^N) pow 2 + inv t * norm(b:real^N) pow 2 -
                  &2 * norm a * norm b = inv t * (t * norm a - norm b) pow 2` MP_TAC THENL
     [UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= inv t * (t * norm(a:real^N) - norm(b:real^N)) pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE; REAL_LE_POW_2];
      REAL_ARITH_TAC];
    REAL_ARITH_TAC]);;

let NSR_SOB_MINKOWSKI_REAL = prove
 (`!X A B. &0 <= A /\ &0 <= B /\
           (!t. &0 < t ==> X <= (&1 + t) * A + (&1 + inv t) * B)
           ==> sqrt X <= sqrt A + sqrt B`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(X - A - B) / &2 <= sqrt(A * B)` ASSUME_TAC THENL
   [MATCH_MP_TAC NSR_SOB_AMGM_BOUND THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[real_div] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `sqrt((sqrt A + sqrt B) pow 2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SQRT_MONO_LE THEN
    SUBGOAL_THEN `(sqrt A + sqrt B) pow 2 = A + B + &2 * sqrt(A * B)` SUBST1_TAC THENL
     [REWRITE_TAC[SQRT_MUL] THEN
      MP_TAC(SPEC `A:real` SQRT_POW_2) THEN MP_TAC(SPEC `B:real` SQRT_POW_2) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC POW_2_SQRT THEN
    ASM_SIMP_TAC[REAL_LE_ADD; SQRT_POS_LE]]);;

let NSR_SOB_CUT_GRAD_TERM = prove
 (`!R (W:real^3->real^N) x.
     &0 < R
     ==> sum(1..3) (\j. norm((&4 * nsr_cut R x pow 3 *
                              drop(partial_derivative j (\y. lift(nsr_cut R y)) x)) % W x) pow 2)
         <= (&4 * nsr_C1 / R) pow 2 * norm(W x) pow 2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `R:real` NSR_SOB_CUT_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC NSR_SOB_C1_BOUND THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPECL [`R:real`; `x:real^3`])) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `nsr_gradsq (\y. lift(nsr_cut R y)) x =
    sum(1..3) (\j. drop(partial_derivative j (\y:real^3. lift(nsr_cut R y)) x) pow 2)`
  ASSUME_TAC THENL
   [REWRITE_TAC[nsr_gradsq; NORM_1; REAL_POW2_ABS]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= nsr_gradsq (\y. lift(nsr_cut R y)) (x:real^3)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN
    REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `nsr_gradsq (\y. lift(nsr_cut R y)) (x:real^3) <= (nsr_C1 / R) pow 2`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `sqrt(nsr_gradsq (\y. lift(nsr_cut R y)) (x:real^3)) pow 2` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[SQRT_POW_2; REAL_LE_REFL];
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[SQRT_POS_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `sum(1..3) (\j. norm((&4 * nsr_cut R x pow 3 *
                         drop(partial_derivative j (\y. lift(nsr_cut R y)) x)) %
                        (W:real^3->real^N) x) pow 2) =
    (&16 * norm(W x) pow 2) *
    (nsr_cut R x pow 6 * nsr_gradsq (\y. lift(nsr_cut R y)) x)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[SUM_3; NORM_MUL; REAL_POW_MUL; REAL_POW2_ABS] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&4 * nsr_C1 / R) pow 2 * norm((W:real^3->real^N) x) pow 2 =
                (&16 * norm(W x) pow 2) * (&1 * (nsr_C1 / R) pow 2)` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN
  SIMP_TAC[REAL_LE_MUL; REAL_POS; REAL_LE_POW_2] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_POW_1_LE]);;

let NSR_SOB_CUTW_GRADSQ_BOUND = prove
 (`!R (W:real^3->real^N) t x.
     &0 < R /\ smooth_map_on (:real^3) W /\ &0 < t
     ==> nsr_gradsq (\x. nsr_cut R x pow 4 % W x) x <=
         (&1 + t) * (nsr_cut R x pow 8 * nsr_gradsq W x) +
         (&1 + inv t) * ((&4 * nsr_C1 / R) pow 2 * norm(W x) pow 2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `R:real` NSR_SOB_CUT_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[nsr_gradsq] THEN ASM_SIMP_TAC[NSR_SOB_CUTW_PD] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sum(1..3) (\j. (&1 + t) * norm(nsr_cut R x pow 4 %
                                   partial_derivative j (W:real^3->real^N) x) pow 2 +
                   (&1 + inv t) *
                   norm((&4 * nsr_cut R x pow 3 *
                         drop(partial_derivative j (\y. lift(nsr_cut R y)) x)) % W x) pow 2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE_NUMSEG THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC NSR_SOB_NORM_ADD_SQ THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_ADD_NUMSEG; SUM_LMUL] THEN
  MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_EQ_IMP_LE THEN AP_TERM_TAC THEN REWRITE_TAC[GSYM SUM_LMUL] THEN
    MATCH_MP_TAC SUM_EQ_NUMSEG THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[NORM_MUL; REAL_ABS_POW] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= a ==> abs a = a`] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= &1 + x`) THEN
      ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
      ASM_SIMP_TAC[NSR_SOB_CUT_GRAD_TERM]]]);;

let NSR_SOB_INTEGRAL_LINCOMB = prove
 (`!(ff:real^N->real) gg s a b.
     (\x. lift(ff x)) integrable_on s /\ (\x. lift(gg x)) integrable_on s
     ==> (\x. lift(a * ff x + b * gg x)) integrable_on s /\
         drop(integral s (\x. lift(a * ff x + b * gg x))) =
         a * drop(integral s (\x. lift(ff x))) + b * drop(integral s (\x. lift(gg x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[LIFT_ADD; LIFT_CMUL] THEN
  ASM_SIMP_TAC[INTEGRABLE_ADD; INTEGRABLE_CMUL; INTEGRAL_ADD; INTEGRAL_CMUL;
               DROP_ADD; DROP_CMUL]);;

let NSR_CUTOFF_SOBOLEV = prove
 (`!R (W:real^3->real^3) m.
     &0 < R /\ smooth_map_on (:real^3) W /\ W IN lspace (:real^3) (&2) /\
     lnorm (:real^3) (&2) W <= m
     ==> nsr_bl6 R W <= &4 * (nsr_diss R W + &4 * nsr_C1 * m / R)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `R:real` NSR_SOB_CUT_PROPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= nsr_C1` ASSUME_TAC THENL [REWRITE_TAC[NSR_SOB_C1_BOUND]; ALL_TAC] THEN
  SUBGOAL_THEN `nsr_test (\x. nsr_cut R x pow 4 % (W:real^3->real^3) x)` ASSUME_TAC THENL
   [MATCH_MP_TAC NSR_SOB_CUTW_TEST THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NSR_SOBOLEV_L6) THEN STRIP_TAC THEN
  REWRITE_TAC[nsr_bl6] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&4 * nsr_l2grad (\x. nsr_cut R x pow 4 % (W:real^3->real^3) x)` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!x:real^3. &2 * R < norm x ==> nsr_cut R x pow 4 % (W:real^3->real^3) x = vec 0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_POW_ZERO; ARITH; VECTOR_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. lift(nsr_gradsq (\x. nsr_cut R x pow 4 % (W:real^3->real^3) x) x))
    integrable_on (:real^3)` ASSUME_TAC THENL
   [MP_TAC(ISPEC `\x:real^3. nsr_cut R x pow 4 % (W:real^3->real^3) x`
      NSR_SOB_GRADSQ_SPLIT) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    MP_TAC(ISPECL [`\x:real^3. nsr_cut R x pow 4 % (W:real^3->real^3) x`; `&2 * R`]
      NSR_SOB_L6_INTEGRABLE) THEN
    ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `nsr_test (\x. nsr_cut R x pow 4 % (W:real^3->real^3) x)` THEN
    SIMP_TAC[nsr_test];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. partial_derivative k (W:real^3->real^3) continuous_on (:real^3)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_REWRITE_TAC[OPEN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. lift(nsr_cut R x pow 8 * nsr_gradsq (W:real^3->real^3) x)) integrable_on (:real^3)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NSR_SOB_INTEGRABLE_SUPPORT THEN EXISTS_TAC `&2 * R` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NSR_SOB_CONT_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN
        MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[nsr_gradsq; SUM_3; LIFT_ADD] THEN
        REPEAT(MATCH_MP_TAC CONTINUOUS_ON_ADD THEN CONJ_TAC) THEN
        MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN
        MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN ASM_REWRITE_TAC[ETA_AX]];
      REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_POW_ZERO; ARITH; REAL_MUL_LZERO; LIFT_NUM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x. lift(norm((W:real^3->real^3) x) pow 2)) integrable_on (:real^3)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(W:real^3->real^3) IN lspace (:real^3) (&2)` THEN
    SIMP_TAC[lspace; IN_ELIM_THM; RPOW_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= drop(integral (:real^3) (\x. lift(nsr_cut R x pow 8 * nsr_gradsq (W:real^3->real^3) x))) /\
    &0 <= drop(integral (:real^3) (\x. lift(norm((W:real^3->real^3) x) pow 2)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC INTEGRAL_DROP_POS THEN
    ASM_REWRITE_TAC[LIFT_DROP] THEN
    SIMP_TAC[REAL_LE_POW_2] THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_POW_LE; nsr_gradsq; SUM_POS_LE_NUMSEG; REAL_LE_POW_2];
    ALL_TAC] THEN
  REWRITE_TAC[nsr_l2grad; nsr_diss] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC
   `sqrt(drop(integral (:real^3)
               (\x. lift(nsr_cut R x pow 8 * nsr_gradsq (W:real^3->real^3) x)))) +
    sqrt((&4 * nsr_C1 / R) pow 2 *
         drop(integral (:real^3) (\x. lift(norm((W:real^3->real^3) x) pow 2))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSR_SOB_MINKOWSKI_REAL THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_POW_2] THEN
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`\x:real^3. nsr_cut R x pow 8 * nsr_gradsq (W:real^3->real^3) x`;
                   `\x:real^3. (&4 * nsr_C1 / R) pow 2 * norm((W:real^3->real^3) x) pow 2`;
                   `(:real^3)`; `&1 + t`; `&1 + inv t`] NSR_SOB_INTEGRAL_LINCOMB) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REWRITE_TAC[LIFT_CMUL] THEN
      MATCH_MP_TAC INTEGRABLE_CMUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN
     `drop(integral (:real^3)
        (\x. lift((&4 * nsr_C1 / R) pow 2 * norm((W:real^3->real^3) x) pow 2))) =
      (&4 * nsr_C1 / R) pow 2 * drop(integral (:real^3) (\x. lift(norm(W x) pow 2)))`
    (SUBST1_TAC o SYM) THENL
     [REWRITE_TAC[LIFT_CMUL] THEN ASM_SIMP_TAC[INTEGRAL_CMUL; DROP_CMUL]; ALL_TAC] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC INTEGRAL_DROP_LE THEN ASM_REWRITE_TAC[LIFT_DROP] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_SOB_CUTW_GRADSQ_BOUND THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LADD_IMP THEN
  SUBGOAL_THEN `&0 <= &4 * nsr_C1 / R` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[SQRT_MUL; POW_2_SQRT] THEN
  SUBGOAL_THEN
   `sqrt(drop(integral (:real^3) (\x. lift(norm((W:real^3->real^3) x) pow 2)))) =
    lnorm (:real^3) (&2) W` SUBST1_TAC THENL
   [REWRITE_TAC[lnorm; RPOW_POW] THEN
    SUBGOAL_THEN `inv(&2) = &1 / &2` SUBST1_TAC THENL
     [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
    ASM_SIMP_TAC[RPOW_SQRT];
    ALL_TAC] THEN
  SUBGOAL_THEN `&4 * nsr_C1 * m / R = (&4 * nsr_C1 / R) * m` SUBST1_TAC THENL
   [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]);;

