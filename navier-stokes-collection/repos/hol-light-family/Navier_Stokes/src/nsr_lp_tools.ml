(* ========================================================================= *)
(* File nsr_lp_tools.ml: L^p tools on R^3 for the comparison lemma (paper    *)
(* Lemma 10.5, real-variable route): Hoelder for nonnegative scalars, lspace *)
(* membership of compactly supported continuous fields, L1 x Linf pairing,   *)
(* L2 norm on a ball, Cauchy-Schwarz for vector fields, and three facts on   *)
(* nsr_conv (sup bound, support, approximation).  Independent of             *)
(* nsr_integrability.ml (both need ns_m6_base.ml only), so the few           *)
(* change-of-variables helpers used here are restated with the prefix        *)
(* NSR_LP_.                                                                  *)
(* ========================================================================= *)

needs "src/ns_m6_base.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Helpers.                                                                  *)
(* ------------------------------------------------------------------------- *)

(* Bounded measurable functions with bounded support are integrable (the     *)
(* same statement as NSR_INTEGR_BOUNDED_SUPPORT of nsr_integrability.ml).    *)
let NSR_LP_BOUNDED_SUPPORT = prove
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

(* A continuous field with bounded support is bounded.                      *)
let NSR_LP_CONTINUOUS_SUPPORT_BOUND = prove
 (`!(f:real^3->real^N) R.
     f continuous_on (:real^3) /\ (!x. ~(f x = vec 0) ==> norm x <= R)
     ==> ?M. &0 < M /\ !x. norm(f x) <= M`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^3->real^N`; `cball(vec 0:real^3,R)`]
    COMPACT_CONTINUOUS_IMAGE) THEN
  ANTS_TAC THENL
   [ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV; COMPACT_CBALL];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; IN_CBALL_0] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `M:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real^3` THEN
  ASM_CASES_TAC `(f:real^3->real^N) x = vec 0` THEN
  ASM_MESON_TAC[NORM_0; REAL_LT_IMP_LE]);;

(* Whole-space reflection with translation (as                               *)
(* NSR_INTEGRAL_REFLECT_TRANSLATE of nsr_integrability.ml, restated to keep  *)
(* the two files independent).                                               *)
let NSR_LP_IMAGE_AFFINE_UNIV = prove
 (`!m (c:real^N). ~(m = &0)
       ==> IMAGE (\x:real^N. inv m % x + --(inv m % c)) (:real^N) = (:real^N)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN
  X_GEN_TAC `y:real^N` THEN EXISTS_TAC `m % y + c:real^N` THEN
  ASM_SIMP_TAC[VECTOR_ADD_LDISTRIB; VECTOR_MUL_ASSOC; REAL_MUL_LINV;
               VECTOR_MUL_LID] THEN
  VECTOR_ARITH_TAC);;

let NSR_LP_REFLECT_TRANSLATE = prove
 (`!(f:real^3->real^N) y.
     f absolutely_integrable_on (:real^3)
     ==> (\x. f(y - x)) absolutely_integrable_on (:real^3) /\
         integral (:real^3) (\x. f(y - x)) = integral (:real^3) f`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`f:real^3->real^N`; `(:real^3)`; `--(&1)`; `y:real^3`]
    ABSOLUTELY_INTEGRABLE_AFFINITY) THEN
  MP_TAC(ISPECL [`f:real^3->real^N`; `integral (:real^3) (f:real^3->real^N)`;
                 `(:real^3)`; `--(&1)`; `y:real^3`] HAS_INTEGRAL_AFFINITY) THEN
  MP_TAC(ISPECL [`--(&1)`; `y:real^3`] NSR_LP_IMAGE_AFFINE_UNIV) THEN
  REWRITE_TAC[REAL_ARITH `~(--(&1) = &0)`] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[INTEGRABLE_INTEGRAL; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE;
               REAL_ARITH `~(--(&1) = &0)`] THEN
  REWRITE_TAC[VECTOR_ARITH `--(&1) % x + y:real^3 = y - x`; DIMINDEX_3;
              REAL_ABS_NEG; REAL_ABS_1; REAL_POW_ONE; REAL_INV_1;
              VECTOR_MUL_LID] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP INTEGRAL_UNIQUE th]) THEN
  SIMP_TAC[]);;

(* A scalar integrable function times a constant vector.                    *)
let NSR_LP_SCALAR_VMUL = prove
 (`!(c:real^3->real) (v:real^N).
     (\x. lift(c x)) absolutely_integrable_on (:real^3)
     ==> (\x. c x % v) absolutely_integrable_on (:real^3) /\
         integral (:real^3) (\x. c x % v) =
         drop(integral (:real^3) (\x. lift(c x))) % v`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `linear (\t:real^1. drop t % (v:real^N))` ASSUME_TAC THENL
   [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN REPEAT STRIP_TAC THEN
    VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x:real^3. c x % (v:real^N)) =
                (\t:real^1. drop t % v) o (\x. lift(c x))` SUBST1_TAC THENL
   [REWRITE_TAC[o_DEF; LIFT_DROP]; ALL_TAC] THEN
  ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_LINEAR; INTEGRAL_LINEAR;
               ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]);;

(* Continuity of the reflected translate of a continuous scalar kernel.     *)
let NSR_LP_CONTINUOUS_REFLECT = prove
 (`!(k:real^3->real) y.
     (\z. lift(k z)) continuous_on (:real^3)
     ==> (\x. lift(k(y - x))) continuous_on (:real^3)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:real^3. lift(k(y - x))) = (\z. lift(k z)) o (\x. y - x)`
  SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [SIMP_TAC[CONTINUOUS_ON_SUB; CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
    ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]]);;

(* ------------------------------------------------------------------------- *)
(* Hoelder for nonnegative scalars, lspace of compact support, L1 x Linf,   *)
(* L2 on a ball.                                                            *)
(* ------------------------------------------------------------------------- *)

let NSR_HOELDER_REAL = prove
 (`!(f:real^3->real) (g:real^3->real) p q.
     &1 < p /\ &1 < q /\ inv p + inv q = &1 /\
     (!x. &0 <= f x /\ &0 <= g x) /\
     (\x. lift(f x)) measurable_on (:real^3) /\ (\x. lift(g x)) measurable_on (:real^3) /\
     (\x. lift(f x rpow p)) integrable_on (:real^3) /\
     (\x. lift(g x rpow q)) integrable_on (:real^3)
     ==> (\x. lift(f x * g x)) integrable_on (:real^3) /\
         drop(integral (:real^3) (\x. lift(f x * g x))) <=
         drop(integral (:real^3) (\x. lift(f x rpow p))) rpow inv p *
         drop(integral (:real^3) (\x. lift(g x rpow q))) rpow inv q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!x:real^3. norm(lift(f x)) = f x /\ norm(lift(g x)) = g x`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[NORM_LIFT; REAL_ABS_REFL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`(:real^3)`; `p:real`; `q:real`; `\x:real^3. lift(f x)`;
                 `\x:real^3. lift(g x)`] HOELDER_INEQUALITY_FULL) THEN
  ASM_REWRITE_TAC[lspace; lnorm; IN_ELIM_THM] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]]);;

let NSR_LSPACE_COMPACT_SUPPORT = prove
 (`!(f:real^3->real^N) p.
     &0 < p /\ f continuous_on (:real^3) /\ bounded {x | ~(f x = vec 0)}
     ==> f IN lspace (:real^3) p`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[bounded; IN_ELIM_THM]) THEN
  DISCH_THEN(X_CHOOSE_TAC `R:real`) THEN
  MP_TAC(ISPECL [`f:real^3->real^N`; `R:real`]
    NSR_LP_CONTINUOUS_SUPPORT_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `M:real` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[lspace; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[CONTINUOUS_IMP_MEASURABLE_ON] THEN
  MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
  MATCH_MP_TAC NSR_LP_BOUNDED_SUPPORT THEN
  MAP_EVERY EXISTS_TAC [`M rpow p`; `R:real`] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC MEASURABLE_ON_LIFT_RPOW THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MEASURABLE_ON_NORM THEN
    ASM_SIMP_TAC[CONTINUOUS_IMP_MEASURABLE_ON];
    X_GEN_TAC `x:real^3` THEN REWRITE_TAC[NORM_LIFT] THEN
    ASM_SIMP_TAC[RPOW_POS_LE; NORM_POS_LE;
                 REAL_ARITH `&0 <= x ==> abs x = x`] THEN
    MATCH_MP_TAC RPOW_LE2 THEN ASM_SIMP_TAC[NORM_POS_LE; REAL_LT_IMP_LE];
    X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(f:real^3->real^N) x = vec 0` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_MESON_TAC[REAL_NOT_LE]; ALL_TAC] THEN
    ASM_SIMP_TAC[NORM_0; RPOW_ZERO; REAL_LT_IMP_NZ; LIFT_NUM]]);;

let NSR_L1_LINF_PAIRING = prove
 (`!(g:real^3->real) (h:real^3->real) B.
     (\x. lift(g x)) absolutely_integrable_on (:real^3) /\
     (\x. lift(h x)) continuous_on (:real^3) /\ (!x. abs(h x) <= B)
     ==> (\x. lift(g x * h x)) absolutely_integrable_on (:real^3) /\
         abs(drop(integral (:real^3) (\x. lift(g x * h x)))) <=
         B * drop(integral (:real^3) (\x. lift(abs(g x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\x:real^3. lift(abs(g x))) integrable_on (:real^3)`
  ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o CONJUNCT2 o REWRITE_RULE[absolutely_integrable_on]) THEN
    REWRITE_TAC[NORM_LIFT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x:real^3. norm(lift(g x * h x)) <= drop(B % lift(abs(g x)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[NORM_LIFT; DROP_CMUL; LIFT_DROP; REAL_ABS_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x:real^3. lift(g x * h x)) absolutely_integrable_on (:real^3)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
    EXISTS_TAC `\x:real^3. B % lift(abs(g x))` THEN
    ASM_SIMP_TAC[INTEGRABLE_CMUL; IN_UNIV] THEN
    MATCH_MP_TAC MEASURABLE_ON_LIFT_MUL THEN CONJ_TAC THENL
     [ASM_MESON_TAC[ABSOLUTELY_INTEGRABLE_MEASURABLE];
      ASM_SIMP_TAC[CONTINUOUS_IMP_MEASURABLE_ON]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `drop(integral (:real^3) (\x:real^3. B % lift(abs(g x))))` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM NORM_1] THEN MATCH_MP_TAC INTEGRAL_NORM_BOUND_INTEGRAL THEN
    ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; INTEGRABLE_CMUL;
                 IN_UNIV];
    ASM_SIMP_TAC[INTEGRAL_CMUL; DROP_CMUL; REAL_LE_REFL]]);;

let NSR_L2_BALL_SUP = prove
 (`!(f:real^3->real^N) B r.
     f continuous_on (:real^3) /\ &0 <= r /\ (!x. ~(f x = vec 0) ==> norm x <= r) /\
     (!x. norm(f x) <= B)
     ==> f IN lspace (:real^3) (&2) /\
         lnorm (:real^3) (&2) f <= B * sqrt((&2 * r) pow 3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [ASM_MESON_TAC[NORM_POS_LE; REAL_LE_TRANS]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:real^3->real^N) IN lspace (:real^3) (&2)` ASSUME_TAC THENL
   [MATCH_MP_TAC NSR_LSPACE_COMPACT_SUPPORT THEN
    ASM_REWRITE_TAC[REAL_ARITH `&0 < &2`] THEN
    MATCH_MP_TAC BOUNDED_SUBSET THEN EXISTS_TAC `cball(vec 0:real^3,r)` THEN
    REWRITE_TAC[BOUNDED_CBALL; SUBSET; IN_ELIM_THM; IN_CBALL_0] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[lnorm; RPOW_POW] THEN
  SUBGOAL_THEN
   `(\x:real^3. lift(norm((f:real^3->real^N) x) pow 2)) integrable_on (:real^3)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(f:real^3->real^N) IN lspace (:real^3) (&2)` THEN
    SIMP_TAC[lspace; IN_ELIM_THM; RPOW_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `drop(integral (:real^3) (\x:real^3. lift(norm((f:real^3->real^N) x) pow 2)))
    <= B pow 2 * (&2 * r) pow 3`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `drop(integral (:real^3) (\x:real^3. if x IN cball(vec 0,r)
                                          then lift(B pow 2) else vec 0))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRAL_DROP_LE THEN
      ASM_REWRITE_TAC[INTEGRABLE_RESTRICT_UNIV; INTEGRABLE_ON_CONST;
                      MEASURABLE_CBALL; IN_UNIV] THEN
      X_GEN_TAC `x:real^3` THEN COND_CASES_TAC THEN
      REWRITE_TAC[LIFT_DROP; DROP_VEC] THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[NORM_POS_LE];
        SUBGOAL_THEN `(f:real^3->real^N) x = vec 0` SUBST1_TAC THENL
         [ASM_MESON_TAC[IN_CBALL_0]; REWRITE_TAC[NORM_0] THEN REAL_ARITH_TAC]];
      REWRITE_TAC[INTEGRAL_RESTRICT_UNIV] THEN
      SIMP_TAC[INTEGRAL_CONST_GEN; MEASURABLE_CBALL; DROP_CMUL; LIFT_DROP] THEN
      MP_TAC(ISPECL [`vec 0:real^3`; `r:real`] MEASURE_CBALL_BOUND) THEN
      ASM_REWRITE_TAC[DIMINDEX_3] THEN DISCH_TAC THEN
      GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= drop(integral (:real^3) (\x:real^3. lift(norm((f:real^3->real^N) x) pow 2)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DROP_POS THEN
    ASM_REWRITE_TAC[LIFT_DROP; REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `inv(&2) = &1 / &2` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[RPOW_SQRT] THEN
  SUBGOAL_THEN `B * sqrt((&2 * r) pow 3) = sqrt(B pow 2 * (&2 * r) pow 3)`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[SQRT_MUL; POW_2_SQRT]; ALL_TAC] THEN
  MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Cauchy-Schwarz for vector fields and the convolution facts.              *)
(* ------------------------------------------------------------------------- *)

let NSR_CS_PAIRING = prove
 (`!(w:real^3->real^3) (P:real^3->real^3).
     w IN lspace (:real^3) (&2) /\ P IN lspace (:real^3) (&2)
     ==> (\x. lift(w x dot P x)) absolutely_integrable_on (:real^3) /\
         abs(drop(integral (:real^3) (\x. lift(w x dot P x)))) <=
         lnorm (:real^3) (&2) w * lnorm (:real^3) (&2) P`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`(:real^3)`; `&2`; `&2`; `w:real^3->real^3`;
                 `P:real^3->real^3`] HOELDER_INEQUALITY_FULL) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `(\x:real^3. lift((w:real^3->real^3) x dot (P:real^3->real^3) x))
                absolutely_integrable_on (:real^3)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
    EXISTS_TAC `\x:real^3. lift(norm((w:real^3->real^3) x) *
                                norm((P:real^3->real^3) x))` THEN
    ASM_REWRITE_TAC[LIFT_DROP; NORM_LIFT; NORM_CAUCHY_SCHWARZ_ABS] THEN
    MP_TAC(ISPECL [`\x y:real^3. lift(x dot y)`; `w:real^3->real^3`;
                   `P:real^3->real^3`; `(:real^3)`] MEASURABLE_ON_BILINEAR) THEN
    REWRITE_TAC[BILINEAR_DOT] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `(w:real^3->real^3) IN lspace (:real^3) (&2)` THEN
    UNDISCH_TAC `(P:real^3->real^3) IN lspace (:real^3) (&2)` THEN
    SIMP_TAC[lspace; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `drop(integral (:real^3)
                (\x. lift(norm((w:real^3->real^3) x) * norm((P:real^3->real^3) x))))` THEN
  ASM_REWRITE_TAC[GSYM NORM_1] THEN
  MATCH_MP_TAC INTEGRAL_NORM_BOUND_INTEGRAL THEN
  ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; LIFT_DROP; NORM_LIFT;
               NORM_CAUCHY_SCHWARZ_ABS]);;

(* The integrand of nsr_conv with a bounded continuous kernel.              *)
let NSR_LP_CONV_INTEGRAND = prove
 (`!(k:real^3->real) (f:real^3->real^N) B y.
     (\z. lift(k z)) continuous_on (:real^3) /\ (!z. abs(k z) <= B) /\
     f absolutely_integrable_on (:real^3)
     ==> (\x. k(y - x) % f x) absolutely_integrable_on (:real^3) /\
         (!x. norm(k(y - x) % f x) <= drop(B % lift(norm(f x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:real^3. norm(k(y - x) % (f:real^3->real^N) x) <= drop(B % lift(norm(f x)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[NORM_MUL; DROP_CMUL; LIFT_DROP] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(\x:real^3. lift(norm((f:real^3->real^N) x))) integrable_on (:real^3)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; ABSOLUTELY_INTEGRABLE_NORM];
    ALL_TAC] THEN
  MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
  EXISTS_TAC `\x:real^3. B % lift(norm((f:real^3->real^N) x))` THEN
  ASM_SIMP_TAC[INTEGRABLE_CMUL; IN_UNIV] THEN
  MATCH_MP_TAC MEASURABLE_ON_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_IMP_MEASURABLE_ON THEN
    MATCH_MP_TAC NSR_LP_CONTINUOUS_REFLECT THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[ABSOLUTELY_INTEGRABLE_MEASURABLE]]);;

let NSR_CONV_SUP = prove
 (`!(k:real^3->real) (f:real^3->real^N) B y.
     (\z. lift(k z)) continuous_on (:real^3) /\ (!z. abs(k z) <= B) /\
     f absolutely_integrable_on (:real^3)
     ==> norm(nsr_conv k f y) <= B * drop(integral (:real^3) (\x. lift(norm(f x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`k:real^3->real`; `f:real^3->real^N`; `B:real`; `y:real^3`]
    NSR_LP_CONV_INTEGRAND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\x:real^3. lift(norm((f:real^3->real^N) x))) integrable_on (:real^3)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; ABSOLUTELY_INTEGRABLE_NORM];
    ALL_TAC] THEN
  REWRITE_TAC[nsr_conv] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `drop(integral (:real^3) (\x. B % lift(norm((f:real^3->real^N) x))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_NORM_BOUND_INTEGRAL THEN
    ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; INTEGRABLE_CMUL; IN_UNIV];
    ASM_SIMP_TAC[INTEGRAL_CMUL; DROP_CMUL; REAL_LE_REFL]]);;

let NSR_CONV_SUPPORT = prove
 (`!(k:real^3->real) (f:real^3->real^N) a b y.
     (!z. ~(k z = &0) ==> norm z <= a) /\ (!x. ~(f x = vec 0) ==> norm x <= b) /\
     ~(nsr_conv k f y = vec 0)
     ==> norm y <= a + b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  UNDISCH_TAC `~(nsr_conv k (f:real^3->real^N) y = vec 0)` THEN
  REWRITE_TAC[nsr_conv] THEN
  SUBGOAL_THEN `(\x:real^3. (k:real^3->real)(y - x) % (f:real^3->real^N) x) =
                (\x. vec 0)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^3` THEN
    ASM_CASES_TAC `(f:real^3->real^N) x = vec 0` THEN
    ASM_REWRITE_TAC[VECTOR_MUL_RZERO] THEN
    SUBGOAL_THEN `(k:real^3->real)(y - x) = &0`
      (fun th -> REWRITE_TAC[th; VECTOR_MUL_LZERO]) THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `norm(y - x:real^3) <= a /\ norm(x:real^3) <= b` MP_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(NORM_ARITH `norm(y:real^3) <= norm(y - x) + norm(x:real^3)`) THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[INTEGRAL_0]]);;

let NSR_CONV_APPROX = prove
 (`!(k:real^3->real) (f:real^3->real^N) L y.
     (\z. lift(k z)) absolutely_integrable_on (:real^3) /\
     (\z. lift(norm z * k z)) absolutely_integrable_on (:real^3) /\
     drop(integral (:real^3) (\z. lift(k z))) = &1 /\
     f continuous_on (:real^3) /\ (!x x'. norm(f x - f x') <= L * norm(x - x'))
     ==> norm(nsr_conv k f y - f y) <=
         L * drop(integral (:real^3) (\z. lift(norm z * abs(k z))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (LABEL_TAC "lip"))))) THEN
  MP_TAC(ISPECL [`\z:real^3. lift(k z)`; `y:real^3`] NSR_LP_REFLECT_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\z:real^3. lift(norm z * abs(k z))) absolutely_integrable_on (:real^3)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\z:real^3. lift(norm z * k z)`; `(:real^3)`]
      ABSOLUTELY_INTEGRABLE_NORM) THEN
    ASM_REWRITE_TAC[NORM_LIFT; REAL_ABS_MUL; REAL_ABS_NORM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\z:real^3. lift(norm z * abs(k z))`; `y:real^3`]
    NSR_LP_REFLECT_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x:real^3. norm(k(y - x) % ((f:real^3->real^N) x - f y)) <=
               drop(L % lift(norm(y - x) * abs(k(y - x))))`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real^3` THEN REWRITE_TAC[NORM_MUL; DROP_CMUL; LIFT_DROP] THEN
    USE_THEN "lip" (MP_TAC o SPECL [`x:real^3`; `y:real^3`]) THEN
    SUBST1_TAC(ISPECL [`y:real^3`; `x:real^3`] NORM_SUB) THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs(k(y - x:real^3)) * (L * norm(x - y:real^3))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:real^3. k(y - x) % ((f:real^3->real^N) x - f y))
    absolutely_integrable_on (:real^3)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
    EXISTS_TAC `\x:real^3. L % lift(norm(y - x) * abs(k(y - x)))` THEN
    ASM_SIMP_TAC[INTEGRABLE_CMUL; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE;
                 IN_UNIV] THEN
    MATCH_MP_TAC MEASURABLE_ON_MUL THEN CONJ_TAC THENL
     [ASM_MESON_TAC[ABSOLUTELY_INTEGRABLE_MEASURABLE];
      MATCH_MP_TAC MEASURABLE_ON_SUB THEN
      ASM_SIMP_TAC[CONTINUOUS_IMP_MEASURABLE_ON; MEASURABLE_ON_CONST]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x:real^3. (k:real^3->real)(y - x)`; `(f:real^3->real^N) y`]
    NSR_LP_SCALAR_VMUL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `nsr_conv k (f:real^3->real^N) y - f y =
    integral (:real^3) (\x. k(y - x) % (f x - f y))`
  SUBST1_TAC THENL
   [REWRITE_TAC[nsr_conv] THEN
    SUBGOAL_THEN
     `(\x:real^3. k(y - x) % (f:real^3->real^N) x) =
      (\x. k(y - x) % (f x - f y) + k(y - x) % f y)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_ADD; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
    REWRITE_TAC[VECTOR_MUL_LID] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `drop(integral (:real^3)
                (\x:real^3. L % lift(norm(y - x) * abs(k(y - x)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_NORM_BOUND_INTEGRAL THEN
    ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; INTEGRABLE_CMUL;
                 IN_UNIV];
    ASM_SIMP_TAC[INTEGRAL_CMUL; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE;
                 DROP_CMUL; REAL_LE_REFL]]);;

