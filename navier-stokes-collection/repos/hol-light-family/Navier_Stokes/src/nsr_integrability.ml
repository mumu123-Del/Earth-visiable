(* ========================================================================= *)
(* Unit nsr_integrability: integrability tools on R^3 for the comparison     *)
(* lemma (paper Lemma 10.5, real-variable route): linear changes of          *)
(* variables on the whole space (scaling, reflection with translation),      *)
(* absolute integrability from a majorant off the origin, radial powers near *)
(* the origin and at infinity (dyadic self-similarity plus monotone          *)
(* convergence, no polar coordinates), decaying functions, and the two       *)
(* kernels (1 + |z|^2)^(-5/2) and |z| (1 + |z|^2)^(-5/2).                    *)
(* Helper lemmas are prefixed NSR_INTEGR_.                                   *)
(* ========================================================================= *)

needs "src/ns_m6_base.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Linear changes of variables on the whole space.                           *)
(* ------------------------------------------------------------------------- *)

(* The affine image used by HAS_INTEGRAL_AFFINITY is the whole space.       *)
let NSR_INTEGR_IMAGE_AFFINE_UNIV = prove
 (`!m (c:real^N). ~(m = &0)
       ==> IMAGE (\x:real^N. inv m % x + --(inv m % c)) (:real^N) = (:real^N)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN
  X_GEN_TAC `y:real^N` THEN EXISTS_TAC `m % y + c:real^N` THEN
  ASM_SIMP_TAC[VECTOR_ADD_LDISTRIB; VECTOR_MUL_ASSOC; REAL_MUL_LINV;
               VECTOR_MUL_LID] THEN
  VECTOR_ARITH_TAC);;

(* Whole-space affine change of variables x -> m x + c, absolute form.      *)
let NSR_INTEGR_AFFINE_UNIV = prove
 (`!(f:real^3->real^N) m c.
     f absolutely_integrable_on (:real^3) /\ ~(m = &0)
     ==> (\x. f(m % x + c)) absolutely_integrable_on (:real^3) /\
         integral (:real^3) (\x. f(m % x + c)) =
         inv(abs m pow 3) % integral (:real^3) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^3->real^N`; `(:real^3)`; `m:real`; `c:real^3`]
    ABSOLUTELY_INTEGRABLE_AFFINITY) THEN
  MP_TAC(ISPECL [`f:real^3->real^N`; `integral (:real^3) (f:real^3->real^N)`;
                 `(:real^3)`; `m:real`; `c:real^3`] HAS_INTEGRAL_AFFINITY) THEN
  MP_TAC(ISPECL [`m:real`; `c:real^3`] NSR_INTEGR_IMAGE_AFFINE_UNIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[INTEGRABLE_INTEGRAL; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE;
               DIMINDEX_3] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP INTEGRAL_UNIQUE th]));;

let NSR_INTEGRAL_SCALING = prove
 (`!(f:real^3->real^N) e.
     &0 < e /\ f absolutely_integrable_on (:real^3)
     ==> (\z. f(inv e % z)) absolutely_integrable_on (:real^3) /\
         integral (:real^3) (\z. f(inv e % z)) = (e pow 3) % integral (:real^3) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^3->real^N`; `inv e`; `vec 0:real^3`]
    NSR_INTEGR_AFFINE_UNIV) THEN
  ASM_SIMP_TAC[REAL_INV_EQ_0; REAL_LT_IMP_NZ; VECTOR_ADD_RID] THEN
  ASM_SIMP_TAC[REAL_ABS_INV; REAL_ARITH `&0 < e ==> abs e = e`;
               REAL_POW_INV; REAL_INV_INV]);;

let NSR_INTEGRAL_REFLECT_TRANSLATE = prove
 (`!(f:real^3->real^N) y.
     f absolutely_integrable_on (:real^3)
     ==> (\x. f(y - x)) absolutely_integrable_on (:real^3) /\
         integral (:real^3) (\x. f(y - x)) = integral (:real^3) f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:real^3->real^N`; `--(&1)`; `y:real^3`]
    NSR_INTEGR_AFFINE_UNIV) THEN
  ASM_REWRITE_TAC[REAL_ARITH `~(--(&1) = &0)`] THEN
  REWRITE_TAC[VECTOR_ARITH `--(&1) % x + y:real^3 = y - x`; ETA_AX] THEN
  REWRITE_TAC[REAL_ABS_NEG; REAL_ABS_1; REAL_POW_ONE; REAL_INV_1;
              VECTOR_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* Absolute integrability from a majorant off the origin.                    *)
(* ------------------------------------------------------------------------- *)

let NSR_INTEGR_MEASURABLE_OFF0 = prove
 (`!(f:real^3->real^N).
     f continuous_on ((:real^3) DIFF {vec 0}) ==> f measurable_on (:real^3)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_IMP]
   (ISPECL [`f:real^3->real^N`; `(:real^3) DIFF {vec 0}`;
            `(:real^3)`] MEASURABLE_ON_SPIKE_SET)) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{vec 0:real^3}` THEN
    REWRITE_TAC[NEGLIGIBLE_SING] THEN SET_TAC[];
    MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON_LEBESGUE_MEASURABLE_SUBSET THEN
    ASM_SIMP_TAC[LEBESGUE_MEASURABLE_OPEN; OPEN_DIFF; OPEN_UNIV;
                 CLOSED_SING]]);;

let NSR_ABSINT_MAJORANT_OFF0 = prove
 (`!(f:real^3->real^N) (h:real^3->real).
     f continuous_on ((:real^3) DIFF {vec 0}) /\
     (\z. lift(h z)) absolutely_integrable_on (:real^3) /\
     (!z. ~(z = vec 0) ==> norm(f z) <= h z)
     ==> f absolutely_integrable_on (:real^3)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE_AE THEN
  MAP_EVERY EXISTS_TAC [`\z:real^3. lift(h z)`; `{vec 0:real^3}`] THEN
  ASM_SIMP_TAC[NSR_INTEGR_MEASURABLE_OFF0; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE;
               NEGLIGIBLE_SING; LIFT_DROP; IN_DIFF; IN_UNIV; IN_SING]);;

(* ------------------------------------------------------------------------- *)
(* Generic tools for radial integrability without polar coordinates.        *)
(* A nonnegative g is the eventual value of truncations u k defined by a     *)
(* self-similar recursion u (k+1) z = v z + mu u k (lam z) with u 0 = 0.     *)
(* Each u k is integrable, the integrals satisfy                             *)
(* I (k+1) = I v + (mu / lam^3) I k, hence stay below I v / (1 - mu/lam^3)   *)
(* when mu < lam^3, and monotone convergence gives g.                        *)
(* ------------------------------------------------------------------------- *)

(* Bounded measurable functions with bounded support are integrable.        *)
let NSR_INTEGR_BOUNDED_SUPPORT = prove
 (`!(g:real^3->real^N) M R.
     g measurable_on (:real^3) /\ (!z. norm(g z) <= M) /\
     (!z. R < norm z ==> g z = vec 0)
     ==> g absolutely_integrable_on (:real^3)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
  EXISTS_TAC `\z:real^3. if z IN cball(vec 0,R) then lift M else vec 0` THEN
  ASM_REWRITE_TAC[INTEGRABLE_RESTRICT_UNIV; INTEGRABLE_ON_CONST;
                  MEASURABLE_CBALL; IN_UNIV] THEN
  X_GEN_TAC `z:real^3` THEN REWRITE_TAC[IN_CBALL_0] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[LIFT_DROP; DROP_VEC] THEN
  ASM_MESON_TAC[REAL_NOT_LE; NORM_0; REAL_LE_REFL]);;

(* Monotone convergence for nonnegative truncations that eventually agree   *)
(* with g off a negligible set, with bounded integrals.                     *)
let NSR_INTEGR_MONO_LIMIT = prove
 (`!(u:num->real^3->real) (g:real^3->real) t B.
     negligible t /\
     (!k. (\z. lift(u k z)) integrable_on (:real^3)) /\
     (!k z. &0 <= u k z /\ u k z <= u (SUC k) z) /\
     (!z. ~(z IN t) ==> ?N. !k. N <= k ==> u k z = g z) /\
     (!k. drop(integral (:real^3) (\z. lift(u k z))) <= B) /\
     (!z. &0 <= g z)
     ==> (\z. lift(g z)) absolutely_integrable_on (:real^3)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_INTEGRABLE THEN
  REWRITE_TAC[DIMINDEX_1; ARITH_RULE `1 <= i /\ i <= 1 <=> i = 1`] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[LIFT_COMPONENT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\k (z:real^3). lift((u:num->real^3->real) k z)`;
                 `\z:real^3. lift((g:real^3->real) z)`;
                 `(:real^3)`; `t:real^3->bool`]
    MONOTONE_CONVERGENCE_INCREASING_AE) THEN
  ASM_REWRITE_TAC[LIFT_DROP; IN_UNIV; IN_DIFF] THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN CONJ_TAC THENL
   [X_GEN_TAC `z:real^3` THEN DISCH_TAC THEN MATCH_MP_TAC LIM_EVENTUALLY THEN
    REWRITE_TAC[EVENTUALLY_SEQUENTIALLY; LIFT_EQ] THEN ASM_MESON_TAC[];
    REWRITE_TAC[bounded; FORALL_IN_GSPEC; IN_UNIV] THEN
    EXISTS_TAC `B:real` THEN X_GEN_TAC `k:num` THEN
    REWRITE_TAC[NORM_REAL; GSYM drop] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ x <= B ==> abs x <= B`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INTEGRAL_DROP_POS THEN
    ASM_REWRITE_TAC[LIFT_DROP]]);;

(* A sequence with x 0 = 0 and x (k+1) <= c + q x k stays below c/(1-q).    *)
let NSR_INTEGR_GEOM_BOUND = prove
 (`!(x:num->real) c q.
     x 0 = &0 /\ &0 <= c /\ &0 <= q /\ q < &1 /\
     (!k. x(SUC k) <= c + q * x k)
     ==> !k. x k <= c / (&1 - q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &1 - q` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `c + q * c / (&1 - q) = c / (&1 - q)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ARITH `c + q * y = y <=> c = (&1 - q) * y`] THEN
    ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE];
    SUBGOAL_THEN `q * (x:num->real) k <= q * c / (&1 - q)` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_LMUL]; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN ASM_REAL_ARITH_TAC]);;

(* The self-similar truncations are absolutely integrable.                  *)
let NSR_INTEGR_SELFSIM_ABSINT = prove
 (`!(u:num->real^3->real) (v:real^3->real) lam mu.
     &0 < lam /\
     (\z. lift(v z)) absolutely_integrable_on (:real^3) /\
     (!z. u 0 z = &0) /\ (!k z. u (SUC k) z = v z + mu * u k (lam % z))
     ==> !k. (\z. lift(u k z)) absolutely_integrable_on (:real^3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [ASM_REWRITE_TAC[LIFT_NUM; ABSOLUTELY_INTEGRABLE_0]; ALL_TAC] THEN
  ASM_REWRITE_TAC[LIFT_ADD; LIFT_CMUL] THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_ADD THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CMUL THEN
  MP_TAC(ISPECL [`\z:real^3. lift(u (k:num) z)`; `inv lam`]
    NSR_INTEGRAL_SCALING) THEN
  ASM_SIMP_TAC[REAL_LT_INV_EQ; REAL_INV_INV]);;

(* They are nonnegative and increasing in k.                                *)
let NSR_INTEGR_SELFSIM_MONO = prove
 (`!(u:num->real^3->real) (v:real^3->real) lam mu.
     &0 <= mu /\ (!z. &0 <= v z) /\
     (!z. u 0 z = &0) /\ (!k z. u (SUC k) z = v z + mu * u k (lam % z))
     ==> !k z. &0 <= u k z /\ u k z <= u (SUC k) z`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "rec")))) THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `z:real^3` THEN
    ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID; REAL_LE_REFL];
    X_GEN_TAC `z:real^3` THEN
    USE_THEN "rec" (fun th -> ONCE_REWRITE_TAC[th]) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `lam % z:real^3`) THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_ADD THEN ASM_SIMP_TAC[REAL_LE_MUL];
      MATCH_MP_TAC(REAL_ARITH `y <= y' ==> x + y <= x + y'`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]]]);;

(* The integral recursion.                                                  *)
let NSR_INTEGR_SELFSIM_INTEGRAL = prove
 (`!(u:num->real^3->real) (v:real^3->real) lam mu k.
     &0 < lam /\
     (\z. lift(v z)) absolutely_integrable_on (:real^3) /\
     (\z. lift(u k z)) absolutely_integrable_on (:real^3) /\
     (!z. u (SUC k) z = v z + mu * u k (lam % z))
     ==> drop(integral (:real^3) (\z. lift(u (SUC k) z))) =
         drop(integral (:real^3) (\z. lift(v z))) +
         mu * inv(lam pow 3) * drop(integral (:real^3) (\z. lift(u k z)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\z:real^3. lift(u (k:num) z)`; `inv lam`]
    NSR_INTEGRAL_SCALING) THEN
  ASM_SIMP_TAC[REAL_LT_INV_EQ; REAL_INV_INV] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[LIFT_ADD; LIFT_CMUL] THEN
  ASM_SIMP_TAC[INTEGRAL_ADD; INTEGRAL_CMUL; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE;
               ABSOLUTELY_INTEGRABLE_CMUL] THEN
  REWRITE_TAC[DROP_ADD; DROP_CMUL; REAL_POW_INV] THEN REAL_ARITH_TAC);;

(* The combination: dyadic self-similarity gives absolute integrability.    *)
let NSR_INTEGR_DYADIC = prove
 (`!(u:num->real^3->real) (v:real^3->real) (g:real^3->real) t lam mu.
     &0 < lam /\ &0 <= mu /\ mu < lam pow 3 /\ negligible t /\
     (\z. lift(v z)) absolutely_integrable_on (:real^3) /\ (!z. &0 <= v z) /\
     (!z. u 0 z = &0) /\ (!k z. u (SUC k) z = v z + mu * u k (lam % z)) /\
     (!z. ~(z IN t) ==> ?N. !k. N <= k ==> u k z = g z) /\ (!z. &0 <= g z)
     ==> (\z. lift(g z)) absolutely_integrable_on (:real^3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`u:num->real^3->real`; `v:real^3->real`; `lam:real`;
                 `mu:real`] NSR_INTEGR_SELFSIM_ABSINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`u:num->real^3->real`; `v:real^3->real`; `lam:real`;
                 `mu:real`] NSR_INTEGR_SELFSIM_MONO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!k. drop(integral (:real^3) (\z. lift((u:num->real^3->real) k z))) <=
        drop(integral (:real^3) (\z. lift((v:real^3->real) z))) /
        (&1 - mu * inv(lam pow 3))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL
     [`\k. drop(integral (:real^3) (\z. lift((u:num->real^3->real) k z)))`;
      `drop(integral (:real^3) (\z. lift((v:real^3->real) z)))`;
      `mu * inv(lam pow 3)`] NSR_INTEGR_GEOM_BOUND) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[LIFT_NUM; INTEGRAL_0; DROP_VEC];
      MATCH_MP_TAC INTEGRAL_DROP_POS THEN
      ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; LIFT_DROP];
      MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_POW_LE; REAL_LT_IMP_LE];
      ASM_SIMP_TAC[GSYM real_div; REAL_LT_LDIV_EQ; REAL_POW_LT;
                   REAL_MUL_LID];
      X_GEN_TAC `k:num` THEN
      MP_TAC(ISPECL [`u:num->real^3->real`; `v:real^3->real`; `lam:real`;
                     `mu:real`; `k:num`] NSR_INTEGR_SELFSIM_INTEGRAL) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC NSR_INTEGR_MONO_LIMIT THEN
  MAP_EVERY EXISTS_TAC
   [`u:num->real^3->real`; `t:real^3->bool`;
    `drop(integral (:real^3) (\z. lift((v:real^3->real) z))) /
     (&1 - mu * inv(lam pow 3))`] THEN
  ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]);;

(* ------------------------------------------------------------------------- *)
(* Radial powers near the origin (exponent below 3) and at infinity          *)
(* (exponent above 3), by the self-similar truncations of NSR_INTEGR_DYADIC: *)
(* near 0 the shells r/2^k < |z| <= r with lam = 2, mu = 2^a; at infinity    *)
(* the shells r <= |z| < r 2^k with lam = 1/2, mu = 2^-b.                    *)
(* ------------------------------------------------------------------------- *)

let NSR_INTEGR_MEASURABLE_INV_RPOW = prove
 (`!a. &0 <= a
       ==> (\z:real^3. lift(inv(norm z rpow a))) measurable_on (:real^3)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC MEASURABLE_ON_LIFT_INV THEN
  CONJ_TAC THENL
   [ASM_CASES_TAC `a = &0` THENL
     [ASM_REWRITE_TAC[RPOW_0; MEASURABLE_ON_CONST];
      MATCH_MP_TAC MEASURABLE_ON_LIFT_RPOW THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON THEN
        REWRITE_TAC[REWRITE_RULE[o_DEF] CONTINUOUS_ON_LIFT_NORM];
        ASM_REAL_ARITH_TAC]];
    MATCH_MP_TAC NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{vec 0:real^3}` THEN
    REWRITE_TAC[NEGLIGIBLE_SING; SUBSET; IN_ELIM_THM; IN_SING; IN_UNIV;
                RPOW_EQ_0; NORM_EQ_0] THEN
    MESON_TAC[]]);;

let NSR_INTEGR_MEASURABLE_CASES = prove
 (`!a (P:real^3->bool).
     &0 <= a /\ lebesgue_measurable {z | P z}
     ==> (\z. lift(if P z then inv(norm z rpow a) else &0))
         measurable_on (:real^3)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[COND_RAND; LIFT_NUM] THEN
  MATCH_MP_TAC MEASURABLE_ON_CASES THEN
  ASM_SIMP_TAC[MEASURABLE_ON_CONST; NSR_INTEGR_MEASURABLE_INV_RPOW]);;

(* The shell recursion near the origin.                                     *)
let NSR_INTEGR_NEAR0_STEP = prove
 (`!a r k (z:real^3).
     &0 < r
     ==> (if r / &2 pow SUC k < norm z /\ norm z <= r then inv(norm z rpow a)
          else &0) =
         (if r / &2 < norm z /\ norm z <= r then inv(norm z rpow a) else &0) +
         &2 rpow a *
         (if r / &2 pow k < norm(&2 % z) /\ norm(&2 % z) <= r
          then inv(norm(&2 % z) rpow a) else &0)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[NORM_MUL; REAL_ABS_NUM; RPOW_MUL; REAL_INV_MUL] THEN
  SUBGOAL_THEN `~(&2 rpow a = &0)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC RPOW_POS_LT THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < r / &2 pow k /\ r / &2 pow k <= r` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_POW2; REAL_LE_LDIV_EQ] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_POW_LE_1; REAL_ARITH `&1 <= &2`];
    ALL_TAC] THEN
  SUBGOAL_THEN `r / &2 pow SUC k = (r / &2 pow k) / &2` SUBST1_TAC THENL
   [REWRITE_TAC[real_pow; real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT COND_CASES_TAC THEN
  ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_RINV; REAL_MUL_LID; REAL_MUL_RZERO;
               REAL_ADD_LID; REAL_ADD_RID] THEN
  ASM_REAL_ARITH_TAC);;

let NSR_RPOW_INTEGRABLE_NEAR0 = prove
 (`!a r. &0 <= a /\ a < &3 /\ &0 < r
        ==> (\z:real^3. lift(if norm z <= r then inv(norm z rpow a) else &0))
            absolutely_integrable_on (:real^3)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\k (z:real^3). if r / &2 pow k < norm z /\ norm z <= r
                    then inv(norm z rpow a) else &0`;
    `\z:real^3. if r / &2 < norm z /\ norm z <= r then inv(norm z rpow a)
                else &0`;
    `\z:real^3. if norm z <= r then inv(norm z rpow a) else &0`;
    `{vec 0:real^3}`; `&2`; `&2 rpow a`] NSR_INTEGR_DYADIC) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [REAL_ARITH_TAC;
    MATCH_MP_TAC RPOW_POS_LE THEN REAL_ARITH_TAC;
    REWRITE_TAC[GSYM RPOW_POW] THEN
    ASM_SIMP_TAC[RPOW_MONO_LT_EQ; REAL_ARITH `&1 < &2`];
    REWRITE_TAC[NEGLIGIBLE_SING];
    MATCH_MP_TAC NSR_INTEGR_BOUNDED_SUPPORT THEN
    MAP_EVERY EXISTS_TAC [`inv((r / &2) rpow a)`; `r:real`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NSR_INTEGR_MEASURABLE_CASES THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `{z:real^3 | r / &2 < norm z /\ norm z <= r} =
                    cball(vec 0,r) DIFF cball(vec 0,r / &2)` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DIFF; IN_CBALL_0] THEN
        GEN_TAC THEN REAL_ARITH_TAC;
        SIMP_TAC[LEBESGUE_MEASURABLE_DIFF; LEBESGUE_MEASURABLE_CBALL]];
      X_GEN_TAC `z:real^3` THEN REWRITE_TAC[NORM_LIFT] THEN
      COND_CASES_TAC THENL
       [SUBGOAL_THEN `&0 < (r / &2) rpow a /\
                      (r / &2) rpow a <= norm(z:real^3) rpow a`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THENL
           [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REAL_ARITH_TAC;
            MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC];
          ALL_TAC] THEN
        SUBGOAL_THEN `&0 < norm(z:real^3) rpow a` ASSUME_TAC THENL
         [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[REAL_ABS_INV; REAL_ARITH `&0 < x ==> abs x = x`;
                     REAL_LE_INV2];
        REWRITE_TAC[REAL_ABS_NUM] THEN MATCH_MP_TAC REAL_LE_INV THEN
        MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC];
      X_GEN_TAC `z:real^3` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(r / &2 < norm(z:real^3) /\ norm z <= r)`
        (fun th -> REWRITE_TAC[th; LIFT_NUM]) THEN
      ASM_REAL_ARITH_TAC];
    GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL] THEN
    MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC RPOW_POS_LE THEN
    REWRITE_TAC[NORM_POS_LE];
    GEN_TAC THEN REWRITE_TAC[real_pow; REAL_DIV_1] THEN
    COND_CASES_TAC THEN ASM_REAL_ARITH_TAC;
    REPEAT GEN_TAC THEN MATCH_MP_TAC NSR_INTEGR_NEAR0_STEP THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `z:real^3` THEN REWRITE_TAC[IN_SING; GSYM NORM_POS_LT] THEN
    DISCH_TAC THEN ASM_CASES_TAC `norm(z:real^3) <= r` THENL
     [ALL_TAC; EXISTS_TAC `0` THEN ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`&2`; `r / norm(z:real^3)`] REAL_ARCH_POW) THEN
    REWRITE_TAC[REAL_ARITH `&1 < &2`] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `N:num` THEN ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN
    DISCH_TAC THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `r / &2 pow k < norm(z:real^3)`
      (fun th -> ASM_REWRITE_TAC[th]) THEN
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_LT_POW2] THEN
    SUBGOAL_THEN `&2 pow N * norm(z:real^3) <= &2 pow k * norm z` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL] THEN
    MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC RPOW_POS_LE THEN
    REWRITE_TAC[NORM_POS_LE]]);;

(* The shell recursion at infinity.                                         *)
let NSR_INTEGR_INFTY_STEP = prove
 (`!b r k (z:real^3).
     &0 < r
     ==> (if r <= norm z /\ norm z < r * &2 pow SUC k then inv(norm z rpow b)
          else &0) =
         (if r <= norm z /\ norm z < r * &2 then inv(norm z rpow b) else &0) +
         inv(&2 rpow b) *
         (if r <= norm(inv(&2) % z) /\ norm(inv(&2) % z) < r * &2 pow k
          then inv(norm(inv(&2) % z) rpow b) else &0)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[NORM_MUL; REAL_ABS_INV; REAL_ABS_NUM; RPOW_MUL; RPOW_INV;
              REAL_INV_MUL; REAL_INV_INV] THEN
  SUBGOAL_THEN `~(&2 rpow b = &0)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC RPOW_POS_LT THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `r <= r * &2 pow k` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_POW_LE_1; REAL_ARITH `&1 <= &2`];
    ALL_TAC] THEN
  SUBGOAL_THEN `r * &2 pow SUC k = &2 * (r * &2 pow k)` SUBST1_TAC THENL
   [REWRITE_TAC[real_pow] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT COND_CASES_TAC THEN
  ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_MUL_LID; REAL_MUL_RZERO;
               REAL_ADD_LID; REAL_ADD_RID] THEN
  ASM_REAL_ARITH_TAC);;

let NSR_RPOW_INTEGRABLE_AT_INFINITY = prove
 (`!b r. &3 < b /\ &0 < r
        ==> (\z:real^3. lift(if r <= norm z then inv(norm z rpow b) else &0))
            absolutely_integrable_on (:real^3)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\k (z:real^3). if r <= norm z /\ norm z < r * &2 pow k
                    then inv(norm z rpow b) else &0`;
    `\z:real^3. if r <= norm z /\ norm z < r * &2 then inv(norm z rpow b)
                else &0`;
    `\z:real^3. if r <= norm z then inv(norm z rpow b) else &0`;
    `{}:real^3->bool`; `inv(&2)`; `inv(&2 rpow b)`] NSR_INTEGR_DYADIC) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC RPOW_POS_LE THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[REAL_POW_INV] THEN MATCH_MP_TAC REAL_LT_INV2 THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM RPOW_POW] THEN
    ASM_SIMP_TAC[RPOW_MONO_LT_EQ; REAL_ARITH `&1 < &2`];
    REWRITE_TAC[NEGLIGIBLE_EMPTY];
    MATCH_MP_TAC NSR_INTEGR_BOUNDED_SUPPORT THEN
    MAP_EVERY EXISTS_TAC [`inv(r rpow b)`; `r * &2`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NSR_INTEGR_MEASURABLE_CASES THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `{z:real^3 | r <= norm z /\ norm z < r * &2} =
                    ball(vec 0,r * &2) DIFF ball(vec 0,r)` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_DIFF; IN_BALL_0] THEN
        GEN_TAC THEN REAL_ARITH_TAC;
        SIMP_TAC[LEBESGUE_MEASURABLE_DIFF; LEBESGUE_MEASURABLE_BALL]];
      X_GEN_TAC `z:real^3` THEN REWRITE_TAC[NORM_LIFT] THEN
      COND_CASES_TAC THENL
       [SUBGOAL_THEN `&0 < r rpow b /\ r rpow b <= norm(z:real^3) rpow b`
        STRIP_ASSUME_TAC THENL
         [CONJ_TAC THENL
           [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REAL_ARITH_TAC;
            MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC];
          ALL_TAC] THEN
        SUBGOAL_THEN `&0 < norm(z:real^3) rpow b` ASSUME_TAC THENL
         [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[REAL_ABS_INV; REAL_ARITH `&0 < x ==> abs x = x`;
                     REAL_LE_INV2];
        REWRITE_TAC[REAL_ABS_NUM] THEN MATCH_MP_TAC REAL_LE_INV THEN
        MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC];
      X_GEN_TAC `z:real^3` THEN DISCH_TAC THEN
      SUBGOAL_THEN `~(r <= norm(z:real^3) /\ norm z < r * &2)`
        (fun th -> REWRITE_TAC[th; LIFT_NUM]) THEN
      ASM_REAL_ARITH_TAC];
    GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL] THEN
    MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC RPOW_POS_LE THEN
    REWRITE_TAC[NORM_POS_LE];
    GEN_TAC THEN REWRITE_TAC[real_pow; REAL_MUL_RID] THEN
    COND_CASES_TAC THEN ASM_REAL_ARITH_TAC;
    REPEAT GEN_TAC THEN MATCH_MP_TAC NSR_INTEGR_INFTY_STEP THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `z:real^3` THEN REWRITE_TAC[NOT_IN_EMPTY] THEN
    ASM_CASES_TAC `r <= norm(z:real^3)` THENL
     [ALL_TAC; EXISTS_TAC `0` THEN ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`&2`; `norm(z:real^3) / r`] REAL_ARCH_POW) THEN
    REWRITE_TAC[REAL_ARITH `&1 < &2`] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `N:num` THEN ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN
    DISCH_TAC THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN `norm(z:real^3) < r * &2 pow k`
      (fun th -> ASM_REWRITE_TAC[th]) THEN
    SUBGOAL_THEN `r * &2 pow N <= r * &2 pow k` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL] THEN
    MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC RPOW_POS_LE THEN
    REWRITE_TAC[NORM_POS_LE]]);;

(* ------------------------------------------------------------------------- *)
(* Decaying continuous functions and the kernels (1 + |z|^2)^(-5/2) and      *)
(* |z| (1 + |z|^2)^(-5/2), written as 1 / ((1+|z|^2)^2 sqrt(1+|z|^2)).       *)
(* ------------------------------------------------------------------------- *)

let NSR_INTEGR_BALL_INDICATOR = prove
 (`!R. (\z:real^3. lift(if norm z <= R then &1 else &0))
       absolutely_integrable_on (:real^3)`,
  GEN_TAC THEN MATCH_MP_TAC NSR_INTEGR_BOUNDED_SUPPORT THEN
  MAP_EVERY EXISTS_TAC [`&1`; `R:real`] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[COND_RAND] THEN MATCH_MP_TAC MEASURABLE_ON_CASES THEN
    REWRITE_TAC[MEASURABLE_ON_CONST; GSYM IN_CBALL_0;
                SET_RULE `{z:real^3 | z IN s} = s`; LEBESGUE_MEASURABLE_CBALL];
    GEN_TAC THEN REWRITE_TAC[NORM_LIFT] THEN COND_CASES_TAC THEN
    REAL_ARITH_TAC;
    X_GEN_TAC `z:real^3` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(norm(z:real^3) <= R)`
      (fun th -> REWRITE_TAC[th; LIFT_NUM]) THEN
    ASM_REAL_ARITH_TAC]);;

let NSR_DECAY_INTEGRABLE = prove
 (`!(f:real^3->real^N) C b.
     f continuous_on (:real^3) /\ &3 < b /\ (!z. norm(f z) * (&1 + norm z) rpow b <= C)
     ==> f absolutely_integrable_on (:real^3)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= C` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `vec 0:real^3`) THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> x <= C ==> &0 <= C`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    MATCH_MP_TAC RPOW_POS_LE THEN REWRITE_TAC[NORM_0] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
  EXISTS_TAC
   `\z:real^3. C % lift(if norm z <= &1 then &1 else &0) +
               C % lift(if &1 <= norm z then inv(norm z rpow b) else &0)` THEN
  ASM_SIMP_TAC[CONTINUOUS_IMP_MEASURABLE_ON; IN_UNIV] THEN CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRABLE_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC INTEGRABLE_CMUL THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    ASM_SIMP_TAC[NSR_INTEGR_BALL_INDICATOR; NSR_RPOW_INTEGRABLE_AT_INFINITY;
                 REAL_LT_01];
    ALL_TAC] THEN
  X_GEN_TAC `z:real^3` THEN REWRITE_TAC[DROP_ADD; DROP_CMUL; LIFT_DROP] THEN
  SUBGOAL_THEN `&0 < (&1 + norm(z:real^3)) rpow b` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN MP_TAC(ISPEC `z:real^3` NORM_POS_LE) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `norm((f:real^3->real^N) z) <= C * inv((&1 + norm z) rpow b)`
  MP_TAC THENL
   [ASM_SIMP_TAC[GSYM real_div; REAL_LE_RDIV_EQ]; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= y' ==> x <= y ==> x <= y'`) THEN
  ASM_CASES_TAC `norm(z:real^3) <= &1` THEN ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC(REAL_ARITH `y <= C * &1 /\ &0 <= w ==> y <= C * &1 + w`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_INV_LE_1 THEN
      MP_TAC(ISPECL [`&0`; `b:real`; `&1 + norm(z:real^3)`] RPOW_MONO_LE) THEN
      REWRITE_TAC[RPOW_0] THEN DISCH_THEN MATCH_MP_TAC THEN
      MP_TAC(ISPEC `z:real^3` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL] THEN
      MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC RPOW_POS_LE THEN
      REWRITE_TAC[NORM_POS_LE]];
    SUBGOAL_THEN `&1 <= norm(z:real^3)` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_LID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_LE2 THEN MP_TAC(ISPEC `z:real^3` NORM_POS_LE) THEN
      ASM_REAL_ARITH_TAC]]);;

(* Real facts behind the kernel bounds, with b = 4 and C = 4.               *)
let NSR_INTEGR_POW52_REAL = prove
 (`!t. &0 <= t
       ==> (&1 + t) pow 4 <= &4 * (&1 + t pow 2) pow 2 /\
           &1 <= sqrt(&1 + t pow 2) /\ t <= sqrt(&1 + t pow 2)`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH
     `&0 <= (&1 - t) pow 2 * (&2 * (&1 + t pow 2) + (&1 + t) pow 2)
      ==> (&1 + t) pow 4 <= &4 * (&1 + t pow 2) pow 2`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MP_TAC(SPEC `t:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_RSQRT THEN REWRITE_TAC[REAL_POW_ONE] THEN
    MP_TAC(SPEC `t:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_RSQRT THEN REAL_ARITH_TAC]);;

let NSR_INTEGR_POW52_ALG = prove
 (`!t A s. &0 <= t /\ &0 < A pow 2 * s /\
           (&1 + t) pow 4 <= &4 * A pow 2 /\ &1 <= s /\ t <= s
           ==> abs(&1 / (A pow 2 * s)) * (&1 + t) pow 4 <= &4 /\
               abs(t / (A pow 2 * s)) * (&1 + t) pow 4 <= &4`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ABS_NUM; REAL_ARITH `&0 < x ==> abs x = x`;
               REAL_ARITH `&0 <= t ==> abs t = t`] THEN
  REWRITE_TAC[REAL_ARITH `x / d * p = (x * p) / d`] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID] THEN
  SUBGOAL_THEN `A pow 2 <= A pow 2 * s` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `s * &4 * A pow 2` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC]]);;

let NSR_INTEGR_POW52_DEN = prove
 (`!z:real^3. &0 < (&1 + norm z pow 2) pow 2 * sqrt(&1 + norm z pow 2)`,
  GEN_TAC THEN
  SUBGOAL_THEN `&0 < &1 + norm(z:real^3) pow 2` ASSUME_TAC THENL
   [MP_TAC(SPEC `norm(z:real^3)` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_MUL; REAL_POW_LT; SQRT_POS_LT]);;

let NSR_INTEGR_POW52_CONTINUOUS = prove
 (`!(h:real^3->real).
     (\z. lift(h z)) continuous_on (:real^3)
     ==> (\z. lift(h z / ((&1 + norm z pow 2) pow 2 *
                          sqrt(&1 + norm z pow 2))))
         continuous_on (:real^3)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\z:real^3. lift(&1 + norm z pow 2)) continuous_on (:real^3)`
  ASSUME_TAC THENL
   [REWRITE_TAC[LIFT_ADD] THEN MATCH_MP_TAC CONTINUOUS_ON_ADD THEN
    REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN
    REWRITE_TAC[REWRITE_RULE[o_DEF] CONTINUOUS_ON_LIFT_NORM];
    ALL_TAC] THEN
  REWRITE_TAC[real_div; LIFT_CMUL] THEN
  MATCH_MP_TAC CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[o_DEF] THEN
  MP_TAC(ISPECL
   [`\z:real^3. (&1 + norm z pow 2) pow 2 * sqrt(&1 + norm z pow 2)`;
    `(:real^3)`] CONTINUOUS_ON_INV) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC CONTINUOUS_ON_MUL THEN
    REWRITE_TAC[o_DEF] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_LIFT_POW THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC CONTINUOUS_ON_LIFT_SQRT_COMPOSE THEN
      ASM_REWRITE_TAC[o_DEF]];
    SIMP_TAC[NSR_INTEGR_POW52_DEN; REAL_LT_IMP_NZ]]);;

let NSR_INTEGRABLE_POW52 = prove
 (`(\z:real^3. lift(&1 / ((&1 + norm z pow 2) pow 2 * sqrt(&1 + norm z pow 2))))
    absolutely_integrable_on (:real^3)`,
  MATCH_MP_TAC NSR_DECAY_INTEGRABLE THEN
  MAP_EVERY EXISTS_TAC [`&4`; `&4`] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPEC `\z:real^3. &1` NSR_INTEGR_POW52_CONTINUOUS) THEN
    REWRITE_TAC[CONTINUOUS_ON_CONST];
    REAL_ARITH_TAC;
    X_GEN_TAC `z:real^3` THEN
    MP_TAC(ISPECL [`norm(z:real^3)`; `&1 + norm(z:real^3) pow 2`;
                   `sqrt(&1 + norm(z:real^3) pow 2)`] NSR_INTEGR_POW52_ALG) THEN
    ASM_SIMP_TAC[NORM_POS_LE; NSR_INTEGR_POW52_DEN; NSR_INTEGR_POW52_REAL;
                 NORM_LIFT; RPOW_POW]]);;

let NSR_INTEGRABLE_NORM_POW52 = prove
 (`(\z:real^3. lift(norm z / ((&1 + norm z pow 2) pow 2 * sqrt(&1 + norm z pow 2))))
    absolutely_integrable_on (:real^3)`,
  MATCH_MP_TAC NSR_DECAY_INTEGRABLE THEN
  MAP_EVERY EXISTS_TAC [`&4`; `&4`] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NSR_INTEGR_POW52_CONTINUOUS THEN
    REWRITE_TAC[REWRITE_RULE[o_DEF] CONTINUOUS_ON_LIFT_NORM];
    REAL_ARITH_TAC;
    X_GEN_TAC `z:real^3` THEN
    MP_TAC(ISPECL [`norm(z:real^3)`; `&1 + norm(z:real^3) pow 2`;
                   `sqrt(&1 + norm(z:real^3) pow 2)`] NSR_INTEGR_POW52_ALG) THEN
    ASM_SIMP_TAC[NORM_POS_LE; NSR_INTEGR_POW52_DEN; NSR_INTEGR_POW52_REAL;
                 NORM_LIFT; RPOW_POW]]);;

