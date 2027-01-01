(* ========================================================================= *)
(* Unit nsr_riesz_l2: the L2 bound of the regularized Riesz operators R^e_ij *)
(* (convolution with the kernel K^e_ij) on tests, by the real-variable       *)
(* route: the Hessian identity for tests (two integrations by parts and      *)
(* symmetric third partials), the L2 contraction of the approximate identity *)
(* rho^e (weighted Cauchy-Schwarz and the double convolution integral of the *)
(* library), the decay of the Newtonian potential N_e conv phi and of its    *)
(* gradient, a cutoff argument for Phi = N_e conv phi, and a monotone        *)
(* convergence limit.                                                        *)
(* Helper lemmas are prefixed NSR_RL2_.                                      *)
(* ========================================================================= *)

needs "src/ns_m6_base.ml";;
needs "src/nsr_integrability.ml";;
needs "src/nsr_lp_tools.ml";;
needs "src/nsr_kernels.ml";;
needs "src/nsr_riesz.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* L2 membership and L2 norms through pow and sqrt.                         *)
(* ------------------------------------------------------------------------- *)

let NSR_RL2_LSPACE2 = prove
 (`!(f:real^3->real^N).
     f IN lspace (:real^3) (&2) <=>
     f measurable_on (:real^3) /\
     (\x. lift(norm(f x) pow 2)) integrable_on (:real^3)`,
  REWRITE_TAC[lspace; IN_ELIM_THM; RPOW_POW]);;

let NSR_RL2_LNORM2 = prove
 (`!(f:real^3->real^N).
     f IN lspace (:real^3) (&2)
     ==> &0 <= drop(integral (:real^3) (\x. lift(norm(f x) pow 2))) /\
         lnorm (:real^3) (&2) f =
         sqrt(drop(integral (:real^3) (\x. lift(norm(f x) pow 2))))`,
  GEN_TAC THEN REWRITE_TAC[NSR_RL2_LSPACE2] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 <= drop(integral (:real^3) (\x. lift(norm((f:real^3->real^N) x) pow 2)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DROP_POS THEN
    ASM_REWRITE_TAC[LIFT_DROP; REAL_LE_POW_2];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[lnorm; RPOW_POW] THEN
  REWRITE_TAC[REAL_ARITH `inv(&2) = &1 / &2`] THEN
  ASM_SIMP_TAC[RPOW_SQRT]);;

let NSR_RL2_LNORM2_POW = prove
 (`!(f:real^3->real^N).
     f IN lspace (:real^3) (&2)
     ==> lnorm (:real^3) (&2) f pow 2 =
         drop(integral (:real^3) (\x. lift(norm(f x) pow 2)))`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP NSR_RL2_LNORM2) THEN
  STRIP_TAC THEN ASM_SIMP_TAC[SQRT_POW_2]);;

(* Continuous fields with bounded support are in every lspace.             *)
let NSR_RL2_CS_LSPACE = prove
 (`!(f:real^3->real^N) r p.
     &0 < p /\ f continuous_on (:real^3) /\
     (!x. ~(f x = vec 0) ==> norm x <= r)
     ==> f IN lspace (:real^3) p`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_LSPACE_COMPACT_SUPPORT THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC BOUNDED_SUBSET THEN
  EXISTS_TAC `cball(vec 0:real^3,r)` THEN
  REWRITE_TAC[BOUNDED_CBALL; SUBSET; IN_ELIM_THM; IN_CBALL_0] THEN
  ASM_MESON_TAC[]);;

let NSR_RL2_CS_ABSINT = prove
 (`!(f:real^3->real^N) r.
     f continuous_on (:real^3) /\ (!x. ~(f x = vec 0) ==> norm x <= r)
     ==> f absolutely_integrable_on (:real^3)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM LSPACE_1] THEN
  MATCH_MP_TAC NSR_RL2_CS_LSPACE THEN EXISTS_TAC `r:real` THEN
  ASM_REWRITE_TAC[REAL_LT_01]);;

(* ------------------------------------------------------------------------- *)
(* Tests: support radius, partials, continuity, integrability.              *)
(* The next three lemmas are copied from unit nsr_energy_w (NSR_EW_VANISH_OPEN, *)
(* NSR_EW_VANISH_BALL, NSR_EW_TEST_SUPPORT), renamed.                        *)
(* ------------------------------------------------------------------------- *)

let NSR_RL2_VANISH_OPEN = prove
 (`!(g:real^3->real^N) w.
     open w /\ (!z. z IN w ==> g z = vec 0)
     ==> !z. z IN w
             ==> g z = vec 0 /\
                 (!j. partial_derivative j g z = vec 0) /\
                 (!j k. partial_derivative k (partial_derivative j g) z = vec 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:real^3` THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[];
    X_GEN_TAC `j:num` THEN
    MP_TAC(ISPECL [`[j:num]`; `g:real^3->real^N`; `w:real^3->bool`]
                  ITERATED_PARTIAL_VANISH_OPEN) THEN
    ASM_SIMP_TAC[iterated_partial];
    MAP_EVERY X_GEN_TAC [`j:num`; `k:num`] THEN
    MP_TAC(ISPECL [`[k:num; j]`; `g:real^3->real^N`; `w:real^3->bool`]
                  ITERATED_PARTIAL_VANISH_OPEN) THEN
    ASM_SIMP_TAC[iterated_partial]]);;

let NSR_RL2_VANISH_BALL = prove
 (`!(g:real^3->real^N) B.
     (!z. B < norm z ==> g z = vec 0)
     ==> !z. B < norm z
             ==> g z = vec 0 /\
                 (!j. partial_derivative j g z = vec 0) /\
                 (!j k. partial_derivative k (partial_derivative j g) z = vec 0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`g:real^3->real^N`; `(:real^3) DIFF cball(vec 0,B)`]
                NSR_RL2_VANISH_OPEN) THEN
  REWRITE_TAC[IN_DIFF; IN_UNIV; IN_CBALL_0; REAL_NOT_LE] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[OPEN_DIFF; OPEN_UNIV; CLOSED_CBALL]; SIMP_TAC[]]);;

let NSR_RL2_TEST_SUPPORT = prove
 (`!(phi:real^3->real^N).
     nsr_test phi
     ==> ?r. &0 < r /\
             !x. r <= norm x
                 ==> phi x = vec 0 /\
                     (!j. partial_derivative j phi x = vec 0) /\
                     (!j k. partial_derivative k (partial_derivative j phi) x = vec 0)`,
  GEN_TAC THEN REWRITE_TAC[nsr_test; bounded; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_TAC `B:real` o CONJUNCT2) THEN
  EXISTS_TAC `abs B + &1` THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`phi:real^3->real^N`; `abs B`] NSR_RL2_VANISH_BALL) THEN
  ANTS_TAC THENL
   [X_GEN_TAC `z:real^3` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:real^3`) THEN
    ASM_CASES_TAC `(phi:real^3->real^N) z = vec 0` THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    DISCH_TAC THEN X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]);;

let NSR_RL2_TEST_RADIUS = prove
 (`!(f:real^3->real^N).
     nsr_test f ==> ?r. &0 < r /\ !x. ~(f x = vec 0) ==> norm x <= r`,
  GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP NSR_RL2_TEST_SUPPORT) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `r:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real^3` THEN
  ASM_CASES_TAC `r <= norm(x:real^3)` THENL
   [ASM_MESON_TAC[]; ASM_REAL_ARITH_TAC]);;

let NSR_RL2_TEST_PARTIAL = prove
 (`!(f:real^3->real^N) j. nsr_test f ==> nsr_test (partial_derivative j f)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC o
              MATCH_MP NSR_RL2_TEST_SUPPORT) THEN
  REWRITE_TAC[nsr_test] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[nsr_test; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; OPEN_UNIV];
    MATCH_MP_TAC BOUNDED_SUBSET THEN EXISTS_TAC `cball(vec 0:real^3,r)` THEN
    REWRITE_TAC[BOUNDED_CBALL; SUBSET; IN_ELIM_THM; IN_CBALL_0] THEN
    X_GEN_TAC `x:real^3` THEN ASM_CASES_TAC `r <= norm(x:real^3)` THENL
     [ASM_MESON_TAC[]; ASM_REAL_ARITH_TAC]]);;

let NSR_RL2_TEST_SMOOTH = prove
 (`!(f:real^3->real^N). nsr_test f ==> smooth_map_on (:real^3) f`,
  SIMP_TAC[nsr_test]);;

let NSR_RL2_TEST_CONT = prove
 (`!(f:real^3->real^N). nsr_test f ==> f continuous_on (:real^3)`,
  SIMP_TAC[nsr_test; SMOOTH_MAP_ON_CONTINUOUS_ON]);;

let NSR_RL2_TEST_LSPACE = prove
 (`!(f:real^3->real^N) p. &0 < p /\ nsr_test f ==> f IN lspace (:real^3) p`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_LSPACE_COMPACT_SUPPORT THEN
  ASM_MESON_TAC[nsr_test; SMOOTH_MAP_ON_CONTINUOUS_ON]);;

let NSR_RL2_TEST_ABSINT = prove
 (`!(f:real^3->real^N). nsr_test f ==> f absolutely_integrable_on (:real^3)`,
  MESON_TAC[NSR_RL2_TEST_LSPACE; LSPACE_1; REAL_LT_01]);;

(* ------------------------------------------------------------------------- *)
(* Line derivatives, continuity, and integration by parts.  The next six    *)
(* lemmas are copied from unit nsr_energy_w (NSR_EW_SMOOTH_LINE,             *)
(* NSR_EW_SMOOTH_RCONT, NSR_EW_SMOOTH_LINE1, NSR_EW_SMOOTH_RCONT1,           *)
(* NSR_EW_OUTSIDE_BOX, NSR_EW_UNIV_BOX, NSR_EW_IBP_UNIV), renamed.           *)
(* ------------------------------------------------------------------------- *)

let NSR_RL2_SMOOTH_LINE = prove
 (`!(f:real^3->real^N) j k x.
     smooth_map_on (:real^3) f
     ==> ((\s. f(x + s % basis j)$k) has_real_derivative
          partial_derivative j f x$k) (atreal (&0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(f:real^3->real^N) differentiable (at x)` ASSUME_TAC THENL
   [ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE; OPEN_UNIV; IN_UNIV]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\y:real^3. lift((f:real^3->real^N) y$k)`;
                 `frechet_derivative (\y:real^3. lift((f:real^3->real^N) y$k)) (at x)`;
                 `x:real^3`; `basis j:real^3`; `&0`] HAS_REAL_DERIVATIVE_ALONG_LINE) THEN
  REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID; LIFT_DROP] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS] THEN
    MATCH_MP_TAC NSE_LIFT_COMPONENT_DIFFERENTIABLE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM partial_derivative] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_COMPONENT; LIFT_DROP]);;

let NSR_RL2_SMOOTH_RCONT = prove
 (`!(f:real^3->real^N) k x.
     smooth_map_on (:real^3) f ==> (\y. f y$k) real_continuous (at x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS1; o_DEF] THEN
  MATCH_MP_TAC CONTINUOUS_LIFT_COMPONENT_COMPOSE THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP SMOOTH_MAP_ON_CONTINUOUS_ON) THEN
  SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV; ETA_AX]);;

let NSR_RL2_SMOOTH_LINE1 = prove
 (`!(f:real^3->real^1) j x.
     smooth_map_on (:real^3) f
     ==> ((\s. drop(f(x + s % basis j))) has_real_derivative
          drop(partial_derivative j f x)) (atreal (&0))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[drop] THEN ASM_SIMP_TAC[NSR_RL2_SMOOTH_LINE]);;

let NSR_RL2_SMOOTH_RCONT1 = prove
 (`!(f:real^3->real^1) x.
     smooth_map_on (:real^3) f ==> (\y. drop(f y)) real_continuous (at x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[drop] THEN ASM_SIMP_TAC[NSR_RL2_SMOOTH_RCONT]);;

let NSR_RL2_OUTSIDE_BOX = prove
 (`!(x:real^3) r.
     ~(x IN interval[--(abs r + &1) % vec 1,(abs r + &1) % vec 1])
     ==> r <= norm x`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_INTERVAL; NOT_FORALL_THM; NOT_IMP; DIMINDEX_3] THEN
  REWRITE_TAC[VECTOR_MUL_COMPONENT; VECTOR_NEG_COMPONENT; VEC_COMPONENT;
              REAL_MUL_RID] THEN
  DISCH_THEN(X_CHOOSE_THEN `i:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`x:real^3`; `i:num`] COMPONENT_LE_NORM) THEN
  ASM_REWRITE_TAC[DIMINDEX_3] THEN ASM_REAL_ARITH_TAC);;

let NSR_RL2_UNIV_BOX = prove
 (`!(g:real^3->real) r.
     (!x. g real_continuous (at x)) /\ (!x. r <= norm x ==> g x = &0)
     ==> (\x. lift(g x)) integrable_on (:real^3) /\
         integral (:real^3) (\x. lift(g x)) =
         integral (interval[--(abs r + &1) % vec 1,(abs r + &1) % vec 1])
                  (\x. lift(g x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC NSE_INTEGRAL_UNIV_BOX THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC NSR_RL2_OUTSIDE_BOX THEN ASM_REWRITE_TAC[]);;

let NSR_RL2_IBP_UNIV = prove
 (`!(g:real^3->real) g' j r.
     1 <= j /\ j <= 3 /\
     (!x. g real_continuous (at x)) /\ (!x. g' real_continuous (at x)) /\
     (!x. ((\s. g(x + s % basis j)) has_real_derivative g' x) (atreal (&0))) /\
     (!x. r <= norm x ==> g x = &0 /\ g' x = &0)
     ==> (\x. lift(g' x)) integrable_on (:real^3) /\
         integral (:real^3) (\x. lift(g' x)) = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`g':real^3->real`; `r:real`] NSR_RL2_UNIV_BOX) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NSE_INTEGRAL_DERIVATIVE_COMPACT THEN
  EXISTS_TAC `g:real^3->real` THEN EXISTS_TAC `j:num` THEN
  ASM_REWRITE_TAC[DIMINDEX_3] THEN
  X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  MATCH_MP_TAC NSR_RL2_OUTSIDE_BOX THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Products of scalar smooth maps, one of them vanishing off a ball.        *)
(* ------------------------------------------------------------------------- *)

let NSR_RL2_PROD_ABSINT = prove
 (`!(p:real^3->real^1) (q:real^3->real^1) r.
     smooth_map_on (:real^3) p /\ smooth_map_on (:real^3) q /\
     (!x. r <= norm x ==> p x = vec 0)
     ==> (\x. lift(drop(p x) * drop(q x))) absolutely_integrable_on (:real^3)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NSR_RL2_CS_ABSINT THEN
  EXISTS_TAC `r:real` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_MUL_LIFT_OPEN THEN ASM_REWRITE_TAC[OPEN_UNIV];
    X_GEN_TAC `x:real^3` THEN ASM_CASES_TAC `r <= norm(x:real^3)` THENL
     [ASM_SIMP_TAC[DROP_VEC; REAL_MUL_LZERO; LIFT_NUM];
      ASM_REAL_ARITH_TAC]]);;

(* Integration by parts against a test: int p d_j q = - int (d_j p) q.     *)
let NSR_RL2_IBP = prove
 (`!(p:real^3->real^1) (q:real^3->real^1) j.
     1 <= j /\ j <= 3 /\ nsr_test p /\ smooth_map_on (:real^3) q
     ==> (\x. lift(drop(p x) * drop(partial_derivative j q x)))
           integrable_on (:real^3) /\
         (\x. lift(drop(partial_derivative j p x) * drop(q x)))
           integrable_on (:real^3) /\
         drop(integral (:real^3)
                (\x. lift(drop(p x) * drop(partial_derivative j q x)))) =
         --drop(integral (:real^3)
                  (\x. lift(drop(partial_derivative j p x) * drop(q x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC o
              MATCH_MP NSR_RL2_TEST_SUPPORT) THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (p:real^3->real^1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[nsr_test]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. smooth_map_on (:real^3) (partial_derivative j (p:real^3->real^1)) /\
        smooth_map_on (:real^3) (partial_derivative j (q:real^3->real^1))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; OPEN_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. lift(drop((p:real^3->real^1) x) *
              drop(partial_derivative j (q:real^3->real^1) x)))
      integrable_on (:real^3) /\
    (\x. lift(drop(partial_derivative j (p:real^3->real^1) x) *
              drop((q:real^3->real^1) x)))
      integrable_on (:real^3)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC NSR_RL2_PROD_ABSINT THEN EXISTS_TAC `r:real` THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL
   [`\x. drop((p:real^3->real^1) x) * drop((q:real^3->real^1) x)`;
    `\x. drop((p:real^3->real^1) x) *
         drop(partial_derivative j (q:real^3->real^1) x) +
         drop(partial_derivative j p x) * drop(q x)`;
    `j:num`; `r:real`] NSR_RL2_IBP_UNIV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN
      ASM_SIMP_TAC[NSR_RL2_SMOOTH_RCONT1; ETA_AX];
      GEN_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ADD THEN CONJ_TAC THEN
      MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN
      ASM_SIMP_TAC[NSR_RL2_SMOOTH_RCONT1; ETA_AX];
      X_GEN_TAC `x:real^3` THEN
      MP_TAC(ISPECL [`\x. drop((p:real^3->real^1) x) % (q:real^3->real^1) x`;
                     `j:num`; `x:real^3`] NSR_RL2_SMOOTH_LINE1) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[OPEN_UNIV];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `partial_derivative j
          (\x. drop((p:real^3->real^1) x) % (q:real^3->real^1) x) x =
        drop(p x) % partial_derivative j q x + drop(partial_derivative j p x) % q x`
      SUBST1_TAC THENL
       [MATCH_MP_TAC PARTIAL_DERIVATIVE_MUL THEN
        ASM_MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE; OPEN_UNIV; IN_UNIV];
        ALL_TAC] THEN
      REWRITE_TAC[DROP_ADD; DROP_CMUL] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_THM_TAC THEN
      AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; DROP_CMUL] THEN
      REAL_ARITH_TAC;
      X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:real^3`) THEN ASM_REWRITE_TAC[] THEN
      SIMP_TAC[DROP_VEC; REAL_MUL_LZERO; REAL_ADD_RID]];
    ALL_TAC] THEN
  REWRITE_TAC[LIFT_ADD] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\x. lift(drop((p:real^3->real^1) x) *
              drop(partial_derivative j (q:real^3->real^1) x))`;
    `\x. lift(drop(partial_derivative j (p:real^3->real^1) x) *
              drop((q:real^3->real^1) x))`;
    `(:real^3)`] INTEGRAL_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o AP_TERM `drop`) THEN
  REWRITE_TAC[DROP_ADD; DROP_VEC] THEN REAL_ARITH_TAC);;

(* Integral of a finite sum (copied from unit nsr_energy_w,                 *)
(* NSR_EW_INTEGRAL_SUM, renamed).                                           *)
let NSR_RL2_INTEGRAL_SUM = prove
 (`!(f:num->real^3->real) n.
     (!i. 1 <= i /\ i <= n ==> (\x. lift(f i x)) integrable_on (:real^3))
     ==> (\x. lift(sum(1..n) (\i. f i x))) integrable_on (:real^3) /\
         drop(integral (:real^3) (\x. lift(sum(1..n) (\i. f i x)))) =
         sum(1..n) (\i. drop(integral (:real^3) (\x. lift(f i x))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[LIFT_SUM; o_DEF] THEN
  SUBGOAL_THEN
   `!i. i IN 1..n ==> (\x. lift((f:num->real^3->real) i x)) integrable_on (:real^3)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[IN_NUMSEG]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`\i x. lift((f:num->real^3->real) i x)`; `(:real^3)`; `1..n`]
                  INTEGRABLE_VSUM) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `integral (:real^3) (\x. vsum(1..n) (\i. lift((f:num->real^3->real) i x))) =
    vsum(1..n) (\i. integral (:real^3) (\x. lift(f i x)))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`\i x. lift((f:num->real^3->real) i x)`; `(:real^3)`; `1..n`]
                  INTEGRAL_VSUM) THEN
    ASM_SIMP_TAC[FINITE_NUMSEG];
    REWRITE_TAC[DROP_VSUM; o_DEF]]);;

(* A test times a smooth scalar map is absolutely integrable.               *)
let NSR_RL2_TEST_PROD_ABSINT = prove
 (`!(p:real^3->real^1) (q:real^3->real^1).
     nsr_test p /\ smooth_map_on (:real^3) q
     ==> (\x. lift(drop(p x) * drop(q x))) absolutely_integrable_on (:real^3)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC o
              MATCH_MP NSR_RL2_TEST_SUPPORT) THEN
  MATCH_MP_TAC NSR_RL2_PROD_ABSINT THEN EXISTS_TAC `r:real` THEN
  ASM_SIMP_TAC[NSR_RL2_TEST_SMOOTH]);;

(* Commuting partials of smooth maps on the whole space, as functions.      *)
let NSR_RL2_PD_SYM = prove
 (`!(g:real^3->real^N) k l.
     smooth_map_on (:real^3) g /\ 1 <= k /\ k <= 3 /\ 1 <= l /\ l <= 3
     ==> partial_derivative k (partial_derivative l g) =
         partial_derivative l (partial_derivative k g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^3` THEN
  MATCH_MP_TAC PARTIAL_DERIVATIVE_SYM THEN EXISTS_TAC `(:real^3)` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[smooth_map_on]) THEN
  ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV; DIMINDEX_3]);;

(* ------------------------------------------------------------------------- *)
(* The Hessian identity for tests (NSR_HESSIAN_L2_IDENTITY):                 *)
(* int |d_i d_j f|^2 = int (d_j d_j f)(d_i d_i f) by two integrations by     *)
(* parts and the symmetry of third partials, then sum over i and j.         *)
(* ------------------------------------------------------------------------- *)

let NSR_RL2_HESS_TERM = prove
 (`!(f:real^3->real^1) i j.
     nsr_test f /\ 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
     ==> (\x. lift(norm(partial_derivative i (partial_derivative j f) x) pow 2))
           integrable_on (:real^3) /\
         (\x. lift(drop(partial_derivative j (partial_derivative j f) x) *
                   drop(partial_derivative i (partial_derivative i f) x)))
           integrable_on (:real^3) /\
         drop(integral (:real^3)
                (\x. lift(norm(partial_derivative i (partial_derivative j f) x)
                          pow 2))) =
         drop(integral (:real^3)
                (\x. lift(drop(partial_derivative j (partial_derivative j f) x) *
                          drop(partial_derivative i (partial_derivative i f) x))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (f:real^3->real^1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[nsr_test]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. nsr_test (partial_derivative k (f:real^3->real^1)) /\
        (!l. nsr_test (partial_derivative l (partial_derivative k f))) /\
        (!l m. smooth_map_on (:real^3)
                 (partial_derivative m (partial_derivative l (partial_derivative k f))))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[NSR_RL2_TEST_PARTIAL; NSR_RL2_TEST_SMOOTH]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. norm(partial_derivative i (partial_derivative j (f:real^3->real^1)) x) pow 2 =
        drop(partial_derivative i (partial_derivative j f) x) *
        drop(partial_derivative i (partial_derivative j f) x)`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[NORM_1; REAL_POW2_ABS] THEN REWRITE_TAC[REAL_POW_2]; ALL_TAC] THEN
  SUBGOAL_THEN
   `partial_derivative i (partial_derivative i
      (partial_derivative j (f:real^3->real^1))) =
    partial_derivative j (partial_derivative i (partial_derivative i f))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`f:real^3->real^1`; `i:num`; `j:num`] NSR_RL2_PD_SYM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC NSR_RL2_PD_SYM THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; OPEN_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`partial_derivative j (f:real^3->real^1)`;
                 `partial_derivative i (partial_derivative j (f:real^3->real^1))`;
                 `i:num`] NSR_RL2_IBP) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[NSR_RL2_TEST_SMOOTH]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`partial_derivative j (f:real^3->real^1)`;
                 `partial_derivative i (partial_derivative i (f:real^3->real^1))`;
                 `j:num`] NSR_RL2_IBP) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[NSR_RL2_TEST_SMOOTH]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NSR_HESSIAN_L2_IDENTITY = prove
 (`!(f:real^3->real^1).
     nsr_test f
     ==> sum(1..3) (\i. sum(1..3) (\j.
           drop(integral (:real^3)
                  (\x. lift(norm(partial_derivative i (partial_derivative j f) x) pow 2))))) =
         drop(integral (:real^3) (\x. lift(norm(nsr_lap f x) pow 2)))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!k l. nsr_test (partial_derivative l (partial_derivative k (f:real^3->real^1)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[NSR_RL2_TEST_PARTIAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `sum(1..3) (\i. sum(1..3) (\j.
       drop(integral (:real^3)
         (\x. lift(norm(partial_derivative i
                (partial_derivative j (f:real^3->real^1)) x) pow 2))))) =
    sum(1..3) (\i. sum(1..3) (\j.
       drop(integral (:real^3)
         (\x. lift(drop(partial_derivative j (partial_derivative j f) x) *
                   drop(partial_derivative i (partial_derivative i f) x))))))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `i:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN DISCH_TAC THEN
    MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `j:num` THEN
    REWRITE_TAC[IN_NUMSEG] THEN DISCH_TAC THEN BETA_TAC THEN
    MP_TAC(ISPECL [`f:real^3->real^1`; `i:num`; `j:num`] NSR_RL2_HESS_TERM) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. (\x. lift(drop(partial_derivative j
                  (partial_derivative j (f:real^3->real^1)) x) *
                    drop(partial_derivative i (partial_derivative i f) x)))
          integrable_on (:real^3)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC NSR_RL2_TEST_PROD_ABSINT THEN
    ASM_SIMP_TAC[NSR_RL2_TEST_SMOOTH; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. (\x. lift(sum(1..3) (\j.
               drop(partial_derivative j
                  (partial_derivative j (f:real^3->real^1)) x) *
               drop(partial_derivative i (partial_derivative i f) x))))
        integrable_on (:real^3) /\
        drop(integral (:real^3) (\x. lift(sum(1..3) (\j.
               drop(partial_derivative j (partial_derivative j f) x) *
               drop(partial_derivative i (partial_derivative i f) x))))) =
        sum(1..3) (\j. drop(integral (:real^3) (\x.
               lift(drop(partial_derivative j (partial_derivative j f) x) *
                    drop(partial_derivative i (partial_derivative i f) x)))))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL
     [`\j x. drop(partial_derivative j
                (partial_derivative j (f:real^3->real^1)) x) *
             drop(partial_derivative i (partial_derivative i f) x)`;
      `3`] NSR_RL2_INTEGRAL_SUM) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\i x. sum(1..3) (\j. drop(partial_derivative j
                (partial_derivative j (f:real^3->real^1)) x) *
             drop(partial_derivative i (partial_derivative i f) x))`;
    `3`] NSR_RL2_INTEGRAL_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `x:real^3` THEN AP_TERM_TAC THEN
  REWRITE_TAC[nsr_lap; NORM_1; REAL_POW2_ABS; DROP_VSUM; o_DEF; SUM_3] THEN
  CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* The L2 contraction of the approximate identity (NSR_MOLLIFY_L2):          *)
(* pointwise |rho^e conv phi|^2 <= rho^e conv |phi|^2 (weighted Cauchy-     *)
(* Schwarz, int rho^e = 1), then integrate with the double convolution      *)
(* integral DOUBLE_INTEGRAL_CONVOLUTION of the library.                     *)
(* ------------------------------------------------------------------------- *)

(* |u|^2 is continuous for a continuous scalar field u.                     *)
let NSR_RL2_NORM2_CONT = prove
 (`!(u:real^3->real^1).
     u continuous_on (:real^3)
     ==> (\y. lift(norm(u y) pow 2)) continuous_on (:real^3)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\y. lift(norm((u:real^3->real^1) y) pow 2)) = (\y. drop(u y) % u y)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; NORM_1; REAL_POW2_ABS] THEN
    GEN_TAC THEN REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL; LIFT_DROP] THEN
    REWRITE_TAC[REAL_POW_2];
    MATCH_MP_TAC CONTINUOUS_ON_MUL THEN
    ASM_REWRITE_TAC[o_DEF; LIFT_DROP; ETA_AX]]);;

(* |phi|^2 of a scalar test is absolutely integrable.                       *)
let NSR_RL2_TEST_NORM2_ABSINT = prove
 (`!(phi:real^3->real^1).
     nsr_test phi
     ==> (\x. lift(norm(phi x) pow 2)) absolutely_integrable_on (:real^3)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x. lift(norm((phi:real^3->real^1) x) pow 2)) =
                (\x. lift(drop(phi x) * drop(phi x)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; NORM_1; REAL_POW2_ABS] THEN REWRITE_TAC[REAL_POW_2];
    MATCH_MP_TAC NSR_RL2_TEST_PROD_ABSINT THEN
    ASM_SIMP_TAC[NSR_RL2_TEST_SMOOTH; ETA_AX]]);;

(* Weighted Cauchy-Schwarz for a probability density a.                    *)
let NSR_RL2_JENSEN = prove
 (`!(a:real^3->real) (b:real^3->real) B.
     (\x. lift(a x)) absolutely_integrable_on (:real^3) /\ (!x. &0 <= a x) /\
     drop(integral (:real^3) (\x. lift(a x))) = &1 /\
     (\x. lift(b x)) continuous_on (:real^3) /\ (!x. abs(b x) <= B)
     ==> (\x. lift(a x * b x)) absolutely_integrable_on (:real^3) /\
         (\x. lift(a x * b x pow 2)) absolutely_integrable_on (:real^3) /\
         drop(integral (:real^3) (\x. lift(a x * b x))) pow 2 <=
         drop(integral (:real^3) (\x. lift(a x * b x pow 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:real^3->real`; `b:real^3->real`; `B:real`]
                NSR_L1_LINF_PAIRING) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`a:real^3->real`; `\x. (b:real^3->real) x pow 2`; `B pow 2`]
                NSR_L1_LINF_PAIRING) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_POW_2; LIFT_CMUL] THEN
      MATCH_MP_TAC CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[o_DEF];
      GEN_TAC THEN REWRITE_TAC[REAL_ABS_POW] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
      ASM_REWRITE_TAC[REAL_ABS_POS]];
    ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `w = drop(integral (:real^3) (\x. lift((a:real^3->real) x * b x)))` THEN
  SUBGOAL_THEN
   `(\x. lift((a:real^3->real) x * (b x - w) pow 2)) =
    (\x. (lift(a x * b x pow 2) - (&2 * w) % lift(a x * b x)) + (w pow 2) % lift(a x))`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; GSYM LIFT_CMUL; GSYM LIFT_SUB; GSYM LIFT_ADD] THEN
    GEN_TAC THEN AP_TERM_TAC THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. (lift((a:real^3->real) x * b x pow 2) - (&2 * w) % lift(a x * b x)) +
         (w pow 2) % lift(a x)) integrable_on (:real^3)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRABLE_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRABLE_SUB THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE];
        MATCH_MP_TAC INTEGRABLE_CMUL THEN
        ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]];
      MATCH_MP_TAC INTEGRABLE_CMUL THEN
      ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= drop(integral (:real^3) (\x. lift((a:real^3->real) x * (b x - w) pow 2)))`
  MP_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DROP_POS THEN CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      REWRITE_TAC[LIFT_DROP; IN_UNIV] THEN GEN_TAC THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `integral (:real^3)
      (\x. (lift((a:real^3->real) x * b x pow 2) - (&2 * w) % lift(a x * b x)) +
           (w pow 2) % lift(a x)) =
    (integral (:real^3) (\x. lift(a x * b x pow 2)) -
     (&2 * w) % integral (:real^3) (\x. lift(a x * b x))) +
    (w pow 2) % integral (:real^3) (\x. lift(a x))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN
     `(\x. lift((a:real^3->real) x * b x pow 2)) integrable_on (:real^3) /\
      (\x. lift(a x * b x)) integrable_on (:real^3) /\
      (\x. lift(a x)) integrable_on (:real^3)`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]; ALL_TAC] THEN
    ASM_SIMP_TAC[INTEGRAL_ADD; INTEGRAL_SUB; INTEGRAL_CMUL; INTEGRABLE_CMUL;
                 INTEGRABLE_SUB];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[DROP_ADD; DROP_SUB; DROP_CMUL] THEN REAL_ARITH_TAC);;

(* The pointwise bound |rho^e conv phi (y)|^2 <= (rho^e conv |phi|^2)(y).  *)
let NSR_RL2_MOLLIFY_POINT = prove
 (`!e (phi:real^3->real^1) y.
     &0 < e /\ nsr_test phi
     ==> (\x. lift(nsr_rhoe e (y - x) * norm(phi x) pow 2))
           absolutely_integrable_on (:real^3) /\
         norm(nsr_conv (nsr_rhoe e) phi y) pow 2 <=
         drop(integral (:real^3) (\x. lift(nsr_rhoe e (y - x) * norm(phi x) pow 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `e:real` NSR_RHOE_INTEGRAL) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\z:real^3. lift(nsr_rhoe e z)`; `y:real^3`]
                NSR_INTEGRAL_REFLECT_TRANSLATE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC o
              MATCH_MP NSR_RL2_TEST_RADIUS) THEN
  MP_TAC(ISPECL [`phi:real^3->real^1`; `r:real`]
                NSR_LP_CONTINUOUS_SUPPORT_BOUND) THEN
  ASM_SIMP_TAC[NSR_RL2_TEST_CONT] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`\x:real^3. nsr_rhoe e (y - x)`;
                 `\x. drop((phi:real^3->real^1) x)`; `B:real`] NSR_RL2_JENSEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
    ASM_SIMP_TAC[NSR_RL2_TEST_CONT; GSYM NORM_1];
    ALL_TAC] THEN
  REWRITE_TAC[NORM_1; REAL_POW2_ABS] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `nsr_conv (nsr_rhoe e) (phi:real^3->real^1) y =
    integral (:real^3) (\x. lift(nsr_rhoe e (y - x) * drop(phi x)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[nsr_conv; LIFT_CMUL; LIFT_DROP]; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* The double integral of rho^e conv |phi|^2.                               *)
let NSR_RL2_MOLLIFY_DOUBLE = prove
 (`!e (phi:real^3->real^1).
     &0 < e /\ nsr_test phi
     ==> (\y. lift(drop(integral (:real^3)
                (\x. lift(nsr_rhoe e (y - x) * norm(phi x) pow 2)))))
           integrable_on (:real^3) /\
         drop(integral (:real^3)
            (\y. lift(drop(integral (:real^3)
                   (\x. lift(nsr_rhoe e (y - x) * norm(phi x) pow 2)))))) =
         drop(integral (:real^3) (\x. lift(norm(phi x) pow 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `e:real` NSR_RHOE_INTEGRAL) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `phi:real^3->real^1` NSR_RL2_TEST_NORM2_ABSINT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`\x:real^1 y:real^1. drop x % y`; `\z:real^3. lift(nsr_rhoe e z)`;
                 `\x. lift(norm((phi:real^3->real^1) x) pow 2)`]
                DOUBLE_INTEGRABLE_CONVOLUTION) THEN
  MP_TAC(ISPECL [`\x:real^1 y:real^1. drop x % y`; `\z:real^3. lift(nsr_rhoe e z)`;
                 `\x. lift(norm((phi:real^3->real^1) x) pow 2)`]
                DOUBLE_INTEGRAL_CONVOLUTION) THEN
  ASM_REWRITE_TAC[BILINEAR_DROP_MUL; LIFT_DROP; GSYM LIFT_CMUL; VECTOR_MUL_LID] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN SIMP_TAC[]);;

let NSR_MOLLIFY_L2 = prove
 (`!e (phi:real^3->real^1).
     &0 < e /\ nsr_test phi
     ==> nsr_conv (nsr_rhoe e) phi IN lspace (:real^3) (&2) /\
         lnorm (:real^3) (&2) (nsr_conv (nsr_rhoe e) phi) <= lnorm (:real^3) (&2) phi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `e:real` NSR_RHOE_INTEGRAL) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `nsr_conv (nsr_rhoe e) (phi:real^3->real^1) continuous_on (:real^3)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN
     `nsr_conv (nsr_rhoe e) (phi:real^3->real^1) =
      (\x. integral (:real^3) (\y. drop(lift(nsr_rhoe e (x - y))) % phi y))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; nsr_conv; LIFT_DROP]; ALL_TAC] THEN
    MP_TAC(ISPECL [`\x:real^1 y:real^1. drop x % y`; `\z:real^3. lift(nsr_rhoe e z)`;
                   `phi:real^3->real^1`] CONTINUOUS_ON_CONVOLUTION_L1_LINF) THEN
    ASM_REWRITE_TAC[BILINEAR_DROP_MUL] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[CONTINUOUS_IMP_MEASURABLE_ON; NSR_RL2_TEST_CONT] THEN
    FIRST_ASSUM(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC o
                MATCH_MP NSR_RL2_TEST_RADIUS) THEN
    MP_TAC(ISPECL [`phi:real^3->real^1`; `r:real`]
                  NSR_LP_CONTINUOUS_SUPPORT_BOUND) THEN
    ASM_SIMP_TAC[NSR_RL2_TEST_CONT] THEN
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; IN_UNIV] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\y. lift(norm(nsr_conv (nsr_rhoe e) (phi:real^3->real^1) y) pow 2))
      absolutely_integrable_on (:real^3)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_ABSOLUTELY_INTEGRABLE THEN
    EXISTS_TAC `\y. lift(drop(integral (:real^3)
                  (\x. lift(nsr_rhoe e (y - x) * norm((phi:real^3->real^1) x) pow 2))))` THEN
    ASM_SIMP_TAC[CONTINUOUS_IMP_MEASURABLE_ON; NSR_RL2_NORM2_CONT;
                 NSR_RL2_MOLLIFY_DOUBLE; ETA_AX] THEN
    REWRITE_TAC[IN_UNIV] THEN X_GEN_TAC `y:real^3` THEN
    REWRITE_TAC[LIFT_DROP; NORM_LIFT; REAL_ABS_POW; REAL_ABS_NORM] THEN
    ASM_SIMP_TAC[NSR_RL2_MOLLIFY_POINT];
    ALL_TAC] THEN
  SUBGOAL_THEN `nsr_conv (nsr_rhoe e) (phi:real^3->real^1) IN lspace (:real^3) (&2)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[NSR_RL2_LSPACE2; CONTINUOUS_IMP_MEASURABLE_ON;
                 ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(phi:real^3->real^1) IN lspace (:real^3) (&2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NSR_RL2_TEST_LSPACE; REAL_ARITH `&0 < &2`]; ALL_TAC] THEN
  ASM_SIMP_TAC[NSR_RL2_LNORM2] THEN MATCH_MP_TAC SQRT_MONO_LE THEN
  MP_TAC(SPECL [`e:real`; `phi:real^3->real^1`] NSR_RL2_MOLLIFY_DOUBLE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC INTEGRAL_DROP_LE THEN
  ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN
  REWRITE_TAC[IN_UNIV; LIFT_DROP] THEN X_GEN_TAC `y:real^3` THEN
  ASM_SIMP_TAC[NSR_RL2_MOLLIFY_POINT]);;

(* Decay of the Newtonian potential and of its gradient                      *)
(* (NSR_NEWTON_POTENTIAL_DECAY).                                             *)
(* NSR_NEWTON_POTENTIAL_DECAY).                                              *)
(* ------------------------------------------------------------------------- *)

let NSR_RL2_DIV_BOUND = prove
 (`!c a b m. &0 <= c /\ &0 < a /\ &0 < b /\ b <= m * a ==> c / a <= m * c / b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `m * c / b = (m * c) / b` SUBST1_TAC THENL
   [REWRITE_TAC[real_div; REAL_MUL_ASSOC]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  SUBGOAL_THEN `c / a * b = (c * b) / a` SUBST1_TAC THENL
   [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  SUBGOAL_THEN `c * b <= c * (m * a)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC]);;

let NSR_RL2_GEOM = prove
 (`!(x:real^3) y r.
     &0 < r /\ norm x <= r /\ &2 * r <= norm y
     ==> ~(y - x = vec 0) /\ &0 < norm(y - x) /\ &0 < norm y /\
         norm y <= &2 * norm(y - x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`y:real^3`; `x:real^3`] NORM_TRIANGLE_SUB) THEN
  DISCH_TAC THEN REWRITE_TAC[GSYM NORM_EQ_0] THEN ASM_REAL_ARITH_TAC);;

(* A convolution with a kernel bounded by B where the test lives.          *)
let NSR_RL2_CONV_BOUND = prove
 (`!(k:real^3->real) (phi:real^3->real^1) B y.
     (\z. lift(k z)) continuous_on (:real^3) /\ nsr_test phi /\
     (!x. ~(phi x = vec 0) ==> abs(k(y - x)) <= B)
     ==> norm(nsr_conv k phi y) <=
         B * drop(integral (:real^3) (\x. lift(norm(phi x))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC o
              MATCH_MP NSR_RL2_TEST_RADIUS) THEN
  SUBGOAL_THEN `(phi:real^3->real^1) absolutely_integrable_on (:real^3)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[NSR_RL2_TEST_ABSINT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. k(y - x) % (phi:real^3->real^1) x) absolutely_integrable_on (:real^3)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NSR_RL2_CS_ABSINT THEN EXISTS_TAC `r:real` THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_MUL THEN
      ASM_SIMP_TAC[NSR_RL2_TEST_CONT; o_DEF; NSR_LP_CONTINUOUS_REFLECT; ETA_AX];
      X_GEN_TAC `x:real^3` THEN ASM_CASES_TAC `(phi:real^3->real^1) x = vec 0` THEN
      ASM_SIMP_TAC[VECTOR_MUL_RZERO]];
    ALL_TAC] THEN
  REWRITE_TAC[nsr_conv] THEN
  SUBGOAL_THEN
   `B * drop(integral (:real^3) (\x. lift(norm((phi:real^3->real^1) x)))) =
    drop(integral (:real^3) (\x. lift(B * norm(phi x))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[LIFT_CMUL] THEN
    ASM_SIMP_TAC[INTEGRAL_CMUL; ABSOLUTELY_INTEGRABLE_IMP_LIFT_NORM_INTEGRABLE;
                 DROP_CMUL];
    ALL_TAC] THEN
  MATCH_MP_TAC INTEGRAL_NORM_BOUND_INTEGRAL THEN
  ASM_SIMP_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE; LIFT_CMUL; INTEGRABLE_CMUL;
               ABSOLUTELY_INTEGRABLE_IMP_LIFT_NORM_INTEGRABLE; IN_UNIV] THEN
  X_GEN_TAC `x:real^3` THEN REWRITE_TAC[DROP_CMUL; LIFT_DROP; NORM_MUL] THEN
  ASM_CASES_TAC `(phi:real^3->real^1) x = vec 0` THEN
  ASM_SIMP_TAC[NORM_0; REAL_MUL_RZERO; REAL_LE_REFL] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[NORM_POS_LE]);;

let NSR_NEWTON_POTENTIAL_DECAY = prove
 (`!e (phi:real^3->real^1) r.
     &0 < e /\ nsr_test phi /\ &0 < r /\ (!x. ~(phi x = vec 0) ==> norm x <= r)
     ==> !y. &2 * r <= norm y
             ==> norm(nsr_conv (nsr_N e) phi y) <=
                 &2 * nsr_c * drop(integral (:real^3) (\x. lift(norm(phi x)))) / norm y /\
                 !k. 1 <= k /\ k <= 3
                     ==> norm(nsr_conv (nsr_D e k) phi y) <=
                         &4 * nsr_c * drop(integral (:real^3) (\x. lift(norm(phi x)))) /
                         norm y pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN
  MP_TAC(SPEC `e:real` NSR_NEWTON_DERIVS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASSUME_TAC NSR_C_POS THEN
  SUBGOAL_THEN
   `!x:real^3. ~((phi:real^3->real^1) x = vec 0)
               ==> ~(y - x = vec 0) /\ &0 < norm(y - x) /\ &0 < norm y /\
                   norm y <= &2 * norm(y - x)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN MATCH_MP_TAC NSR_RL2_GEOM THEN
    EXISTS_TAC `r:real` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(&2 * nsr_c / norm(y:real^3)) *
                drop(integral (:real^3) (\x. lift(norm((phi:real^3->real^1) x))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NSR_RL2_CONV_BOUND THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON] THEN
      X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:real^3`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `nsr_c / norm(y - x:real^3)` THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`e:real`; `1`; `1`; `y - x:real^3`] NSR_KERNEL_BOUNDS) THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE; ARITH];
        MATCH_MP_TAC NSR_RL2_DIV_BOUND THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC];
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(&4 * nsr_c / norm(y:real^3) pow 2) *
                drop(integral (:real^3) (\x. lift(norm((phi:real^3->real^1) x))))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NSR_RL2_CONV_BOUND THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON] THEN
      X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:real^3`) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `nsr_c / norm(y - x:real^3) pow 2` THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`e:real`; `k:num`; `1`; `y - x:real^3`] NSR_KERNEL_BOUNDS) THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE; ARITH];
        MATCH_MP_TAC NSR_RL2_DIV_BOUND THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_POW_LT] THEN
        REWRITE_TAC[REAL_ARITH `&4 * a pow 2 = (&2 * a) pow 2`] THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[NORM_POS_LE]];
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Cutoff calculus for the L2 bound: second partials of a product, the      *)
(* cutoff psi_R = nsr_cut R is flat off the annulus R <= |y| <= 2R, its      *)
(* derivative bounds, and the L2 norm of the remainder                       *)
(*   r_ij = d_j psi d_i Phi + d_i psi d_j Phi + (d_j d_i psi) Phi             *)
(* for a smooth Phi with |Phi| <= a/|y|, |d_k Phi| <= b/|y|^2 far out.       *)
(* ------------------------------------------------------------------------- *)

let NSR_RL2_SMOOTH_DIFF = prove
 (`!(f:real^3->real^N) x. smooth_map_on (:real^3) f ==> f differentiable at x`,
  MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE; OPEN_UNIV; IN_UNIV]);;

let NSR_RL2_PD_MUL_FUN = prove
 (`!(a:real^3->real^1) (g:real^3->real^N) k.
     smooth_map_on (:real^3) a /\ smooth_map_on (:real^3) g
     ==> partial_derivative k (\y. drop(a y) % g y) =
         (\y. drop(a y) % partial_derivative k g y +
              drop(partial_derivative k a y) % g y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:real^3` THEN
  MATCH_MP_TAC PARTIAL_DERIVATIVE_MUL THEN ASM_SIMP_TAC[NSR_RL2_SMOOTH_DIFF]);;

let NSR_RL2_PD2_MUL = prove
 (`!(a:real^3->real^1) (g:real^3->real^N) k l y.
     smooth_map_on (:real^3) a /\ smooth_map_on (:real^3) g
     ==> partial_derivative l (partial_derivative k (\y. drop(a y) % g y)) y =
         drop(a y) % partial_derivative l (partial_derivative k g) y +
         drop(partial_derivative l a y) % partial_derivative k g y +
         drop(partial_derivative k a y) % partial_derivative l g y +
         drop(partial_derivative l (partial_derivative k a) y) % g y`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NSR_RL2_PD_MUL_FUN] THEN
  SUBGOAL_THEN
   `smooth_map_on (:real^3) (partial_derivative k (a:real^3->real^1)) /\
    smooth_map_on (:real^3) (partial_derivative k (g:real^3->real^N))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; OPEN_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (:real^3)
      (\y. drop((a:real^3->real^1) y) % partial_derivative k (g:real^3->real^N) y) /\
    smooth_map_on (:real^3)
      (\y. drop(partial_derivative k (a:real^3->real^1) y) % (g:real^3->real^N) y)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
    ASM_REWRITE_TAC[OPEN_UNIV; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`l:num`;
    `\y. drop((a:real^3->real^1) y) % partial_derivative k (g:real^3->real^N) y`;
    `\y. drop(partial_derivative k (a:real^3->real^1) y) % (g:real^3->real^N) y`;
    `y:real^3`] PARTIAL_DERIVATIVE_ADD) THEN
  ASM_SIMP_TAC[NSR_RL2_SMOOTH_DIFF] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`l:num`; `a:real^3->real^1`;
                 `partial_derivative k (g:real^3->real^N)`; `y:real^3`]
                PARTIAL_DERIVATIVE_MUL) THEN
  MP_TAC(ISPECL [`l:num`; `partial_derivative k (a:real^3->real^1)`;
                 `g:real^3->real^N`; `y:real^3`]
                PARTIAL_DERIVATIVE_MUL) THEN
  ASM_SIMP_TAC[NSR_RL2_SMOOTH_DIFF] THEN
  REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN VECTOR_ARITH_TAC);;

(* All partials up to order two vanish where a map is locally constant.    *)
let NSR_RL2_CONST_OPEN = prove
 (`!(g:real^3->real^N) c w.
     open w /\ (!z. z IN w ==> g z = c)
     ==> !z. z IN w
             ==> (!j. partial_derivative j g z = vec 0) /\
                 (!j k. partial_derivative k (partial_derivative j g) z = vec 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j z. z IN w ==> partial_derivative j (g:real^3->real^N) z = vec 0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`j:num`; `g:real^3->real^N`; `\x:real^3. (c:real^N)`;
                   `w:real^3->bool`; `z:real^3`] PARTIAL_DERIVATIVE_LOCAL_OPEN) THEN
    ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CONST];
    ALL_TAC] THEN
  X_GEN_TAC `z:real^3` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `k:num`] THEN
  MP_TAC(ISPECL [`k:num`; `partial_derivative j (g:real^3->real^N)`;
                 `\x:real^3. vec 0:real^N`; `w:real^3->bool`; `z:real^3`]
                PARTIAL_DERIVATIVE_LOCAL_OPEN) THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CONST]);;

(* The cutoff is flat off the annulus R <= |y| <= 2R.                       *)
let NSR_RL2_CUT_FLAT = prove
 (`!R (y:real^3).
     &0 < R /\ (norm y < R \/ &2 * R < norm y)
     ==> (!k. partial_derivative k (\x. lift(nsr_cut R x)) y = vec 0) /\
         (!k l. partial_derivative l (partial_derivative k (\x. lift(nsr_cut R x))) y =
                vec 0)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  MP_TAC(SPEC `R:real` NSR_KERN_CUT_BASIC) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN STRIP_TAC THENL
   [MP_TAC(ISPECL [`\x:real^3. lift(nsr_cut R x)`; `lift(&1)`;
                   `ball(vec 0:real^3,R)`] NSR_RL2_CONST_OPEN) THEN
    REWRITE_TAC[OPEN_BALL; IN_BALL_0] THEN ANTS_TAC THENL
     [X_GEN_TAC `z:real^3` THEN DISCH_TAC THEN AP_TERM_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL [`\x:real^3. lift(nsr_cut R x)`; `lift(&0)`;
                   `(:real^3) DIFF cball(vec 0,&2 * R)`] NSR_RL2_CONST_OPEN) THEN
    REWRITE_TAC[IN_DIFF; IN_UNIV; IN_CBALL_0; REAL_NOT_LE] THEN ANTS_TAC THENL
     [SIMP_TAC[OPEN_DIFF; OPEN_UNIV; CLOSED_CBALL] THEN
      X_GEN_TAC `z:real^3` THEN DISCH_TAC THEN AP_TERM_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]);;

let NSR_RL2_TERM_LE_SUM3 = prove
 (`!(f:num->real) k. (!i. &0 <= f i) /\ 1 <= k /\ k <= 3 ==> f k <= sum(1..3) f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `k = 1 \/ k = 2 \/ k = 3` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[SUM_3] THEN
  MP_TAC(SPEC `1` (ASSUME `!i. &0 <= (f:num->real) i`)) THEN
  MP_TAC(SPEC `2` (ASSUME `!i. &0 <= (f:num->real) i`)) THEN
  MP_TAC(SPEC `3` (ASSUME `!i. &0 <= (f:num->real) i`)) THEN
  REAL_ARITH_TAC);;

let NSR_RL2_TERM_LE_SUM33 = prove
 (`!(f:num->num->real) k l.
     (!i j. &0 <= f i j) /\ 1 <= k /\ k <= 3 /\ 1 <= l /\ l <= 3
     ==> f k l <= sum(1..3) (\i. sum(1..3) (\j. f i j))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum(1..3) (\j. (f:num->num->real) k j)` THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`\j. (f:num->num->real) k j`; `l:num`] NSR_RL2_TERM_LE_SUM3) THEN
    ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`\i. sum(1..3) (\j. (f:num->num->real) i j)`; `k:num`]
                  NSR_RL2_TERM_LE_SUM3) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN GEN_TAC THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN
      ASM_REWRITE_TAC[];
      SIMP_TAC[]]]);;

(* Pointwise bounds on the first and second partials of the cutoff.        *)
let NSR_RL2_CUT_BOUNDS = prove
 (`!R (y:real^3) k l.
     &0 < R /\ 1 <= k /\ k <= 3 /\ 1 <= l /\ l <= 3
     ==> norm(partial_derivative k (\x. lift(nsr_cut R x)) y) <= nsr_C1 / R /\
         norm(partial_derivative l (partial_derivative k (\x. lift(nsr_cut R x))) y)
         <= nsr_C2 / R pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(CONJUNCT2(CONJUNCT2 NSR_CUT_DERIV_BOUNDS)) THEN
  DISCH_THEN(MP_TAC o SPECL [`R:real`; `y:real^3`]) THEN
  ASM_REWRITE_TAC[nsr_gradsq] THEN STRIP_TAC THEN CONJ_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP
    (REAL_ARITH `a <= b ==> x <= a ==> x <= b`)) THEN
  MATCH_MP_TAC REAL_LE_RSQRT THENL
   [MP_TAC(ISPECL
     [`\j. norm(partial_derivative j (\x. lift(nsr_cut R x)) (y:real^3)) pow 2`;
      `k:num`] NSR_RL2_TERM_LE_SUM3);
    MP_TAC(ISPECL
     [`\k j. norm(partial_derivative j (partial_derivative k
                (\x. lift(nsr_cut R x))) (y:real^3)) pow 2`;
      `k:num`; `l:num`] NSR_RL2_TERM_LE_SUM33)] THEN
  ASM_REWRITE_TAC[REAL_LE_POW_2]);;

let NSR_RL2_SQRT_CUBE = prove
 (`!R K. &1 <= R /\ &0 <= K
         ==> K / R pow 3 * sqrt((&2 * (&2 * R)) pow 3) <= &8 * K / R`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `sqrt((&2 * (&2 * R)) pow 3) <= &8 * R pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LSQRT THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `R pow 3 <= R pow 4` MP_TAC THENL
       [MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
        REWRITE_TAC[REAL_RING `(&2 * (&2 * R)) pow 3 = &64 * R pow 3`;
                    REAL_RING `(&8 * R pow 2) pow 2 = &64 * R pow 4`] THEN
        REAL_ARITH_TAC]];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `K / R pow 3 * &8 * R pow 2` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    SUBGOAL_THEN `~(R = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD]]);;

let NSR_RL2_DIV_ANTIMONO = prove
 (`!c a b. &0 <= c /\ &0 < a /\ a <= b ==> c / b <= c / a`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[REAL_LE_INV2]);;

(* The arithmetic of the remainder bound on the annulus.                    *)
let NSR_RL2_REM_ARITH = prove
 (`!p1 q1 p2 q2 p3 q3 C1 C2 a b R n.
     &0 < R /\ R <= n /\ &0 <= a /\ &0 <= b /\
     &0 <= p1 /\ p1 <= C1 / R /\ &0 <= q1 /\ q1 <= b / n pow 2 /\
     &0 <= p2 /\ p2 <= C1 / R /\ &0 <= q2 /\ q2 <= b / n pow 2 /\
     &0 <= p3 /\ p3 <= C2 / R pow 2 /\ &0 <= q3 /\ q3 <= a / n
     ==> p1 * q1 + p2 * q2 + p3 * q3 <= (&2 * C1 * b + C2 * a) / R pow 3`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `b / n pow 2 <= b / R pow 2 /\ a / n <= a / R` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NSR_RL2_DIV_ANTIMONO THEN
    ASM_SIMP_TAC[REAL_POW_LT] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `C1 / R * b / R pow 2 + C1 / R * b / R pow 2 + C2 / R pow 2 * a / R` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    SUBGOAL_THEN `~(R = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD]]);;

(* ------------------------------------------------------------------------- *)
(* The cutoff argument at a fixed radius R: with F = psi_R Phi,              *)
(*   d_j d_i F = psi_R d_j d_i Phi + r_ij,   Lap F = psi_R Lap Phi + sum r_kk,  *)
(* ||r_ij||_2 <= 8 K / R, and by the Hessian identity for the test F         *)
(*   ||psi_R d_j d_i Phi||_2 <= ||Lap Phi||_2 + 32 K / R,                     *)
(* K = 2 C1 b + C2 a, for a smooth Phi with |Phi| <= a/|y| and               *)
(* |d_k Phi| <= b/|y|^2 for |y| >= r1, and Lap Phi in L2.                    *)
(* ------------------------------------------------------------------------- *)

let NSR_RL2_REMAINDER = prove
 (`!(Phi:real^3->real^1) a b r1 R i j.
     smooth_map_on (:real^3) Phi /\ &0 < r1 /\ &0 <= a /\ &0 <= b /\
     (!y. r1 <= norm y
          ==> norm(Phi y) <= a / norm y /\
              !k. 1 <= k /\ k <= 3
                  ==> norm(partial_derivative k Phi y) <= b / norm y pow 2) /\
     max r1 (&1) <= R /\ 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
     ==> (\y. drop(partial_derivative j (\x. lift(nsr_cut R x)) y) %
              partial_derivative i Phi y +
              drop(partial_derivative i (\x. lift(nsr_cut R x)) y) %
              partial_derivative j Phi y +
              drop(partial_derivative j (partial_derivative i
                     (\x. lift(nsr_cut R x))) y) % Phi y)
         IN lspace (:real^3) (&2) /\
         lnorm (:real^3) (&2)
           (\y. drop(partial_derivative j (\x. lift(nsr_cut R x)) y) %
                partial_derivative i Phi y +
                drop(partial_derivative i (\x. lift(nsr_cut R x)) y) %
                partial_derivative j Phi y +
                drop(partial_derivative j (partial_derivative i
                       (\x. lift(nsr_cut R x))) y) % Phi y)
         <= &8 * (&2 * nsr_C1 * b + nsr_C2 * a) / R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= R /\ r1 <= R /\ &0 < R` STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[REAL_MAX_LE]) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `R:real` NSR_KERN_CUT_BASIC) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(CONJUNCT1 NSR_CUT_DERIV_BOUNDS) THEN
  MP_TAC(CONJUNCT1(CONJUNCT2 NSR_CUT_DERIV_BOUNDS)) THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= &2 * nsr_C1 * b + nsr_C2 * a` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (:real^3) (partial_derivative i (\x:real^3. lift(nsr_cut R x))) /\
    smooth_map_on (:real^3) (partial_derivative j (\x:real^3. lift(nsr_cut R x))) /\
    smooth_map_on (:real^3)
      (partial_derivative j (partial_derivative i (\x:real^3. lift(nsr_cut R x)))) /\
    smooth_map_on (:real^3) (partial_derivative i (Phi:real^3->real^1)) /\
    smooth_map_on (:real^3) (partial_derivative j (Phi:real^3->real^1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; OPEN_UNIV]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\y. drop(partial_derivative j (\x. lift(nsr_cut R x)) y) %
         partial_derivative i (Phi:real^3->real^1) y +
         drop(partial_derivative i (\x. lift(nsr_cut R x)) y) %
         partial_derivative j Phi y +
         drop(partial_derivative j (partial_derivative i
                (\x. lift(nsr_cut R x))) y) % Phi y`;
    `(&2 * nsr_C1 * b + nsr_C2 * a) / R pow 3`; `&2 * R`] NSR_L2_BALL_SUP) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
      REPEAT(MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN REWRITE_TAC[OPEN_UNIV] THEN
             CONJ_TAC) THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
      ASM_REWRITE_TAC[OPEN_UNIV; ETA_AX];
      ASM_REAL_ARITH_TAC;
      X_GEN_TAC `y:real^3` THEN REWRITE_TAC[] THEN
      ASM_CASES_TAC `&2 * R < norm(y:real^3)` THENL
       [MP_TAC(SPECL [`R:real`; `y:real^3`] NSR_RL2_CUT_FLAT) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[DROP_VEC; VECTOR_MUL_LZERO; VECTOR_ADD_LID];
        ASM_REAL_ARITH_TAC];
      X_GEN_TAC `y:real^3` THEN REWRITE_TAC[] THEN
      ASM_CASES_TAC `norm(y:real^3) < R \/ &2 * R < norm y` THENL
       [MP_TAC(SPECL [`R:real`; `y:real^3`] NSR_RL2_CUT_FLAT) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        ASM_REWRITE_TAC[DROP_VEC; VECTOR_MUL_LZERO; VECTOR_ADD_LID; NORM_0] THEN
        MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE];
        ALL_TAC] THEN
      FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DE_MORGAN_THM; REAL_NOT_LT]) THEN
      SUBGOAL_THEN `r1 <= norm(y:real^3)` ASSUME_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN
       `norm((Phi:real^3->real^1) y) <= a / norm y /\
        norm(partial_derivative i Phi y) <= b / norm y pow 2 /\
        norm(partial_derivative j Phi y) <= b / norm y pow 2`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      MP_TAC(SPECL [`R:real`; `y:real^3`; `i:num`; `j:num`] NSR_RL2_CUT_BOUNDS) THEN
      MP_TAC(SPECL [`R:real`; `y:real^3`; `j:num`; `i:num`] NSR_RL2_CUT_BOUNDS) THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `norm(partial_derivative j (\x. lift(nsr_cut R x)) (y:real^3)) *
        norm(partial_derivative i (Phi:real^3->real^1) y) +
        norm(partial_derivative i (\x. lift(nsr_cut R x)) y) *
        norm(partial_derivative j Phi y) +
        norm(partial_derivative j (partial_derivative i (\x. lift(nsr_cut R x))) y) *
        norm(Phi y)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC(NORM_ARITH
         `norm(x:real^1) <= a /\ norm(y:real^1) <= b /\ norm(z:real^1) <= c
          ==> norm(x + y + z) <= a + b + c`) THEN
        REWRITE_TAC[NORM_MUL; NORM_1; REAL_LE_REFL];
        MATCH_MP_TAC NSR_RL2_REM_ARITH THEN EXISTS_TAC `norm(y:real^3)` THEN
        ASM_REWRITE_TAC[NORM_POS_LE]]];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&2 * nsr_C1 * b + nsr_C2 * a) / R pow 3 * sqrt((&2 * (&2 * R)) pow 3)` THEN
  ASM_SIMP_TAC[NSR_RL2_SQRT_CUBE]);;

(* F = psi_R Phi is a test, with support in the ball of radius 2R.          *)
let NSR_RL2_CUT_PHI_TEST = prove
 (`!(Phi:real^3->real^1) R.
     smooth_map_on (:real^3) Phi /\ &0 < R
     ==> nsr_test (\y. nsr_cut R y % Phi y) /\
         (!y. ~(nsr_cut R y % Phi y = vec 0) ==> norm y <= &2 * R)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `R:real` NSR_KERN_CUT_BASIC) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. ~(nsr_cut R y % (Phi:real^3->real^1) y = vec 0) ==> norm y <= &2 * R`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:real^3` THEN ASM_CASES_TAC `&2 * R <= norm(y:real^3)` THEN
    ASM_SIMP_TAC[VECTOR_MUL_LZERO] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[nsr_test] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\y. nsr_cut R y % (Phi:real^3->real^1) y) =
      (\y. drop((\x. lift(nsr_cut R x)) y) % Phi y)`
    SUBST1_TAC THENL [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[OPEN_UNIV];
    MATCH_MP_TAC BOUNDED_SUBSET THEN EXISTS_TAC `cball(vec 0:real^3,&2 * R)` THEN
    REWRITE_TAC[BOUNDED_CBALL; SUBSET; IN_ELIM_THM; IN_CBALL_0] THEN
    ASM_REWRITE_TAC[]]);;

(* Second partials of F = psi_R Phi.                                         *)
let NSR_RL2_CUT_PHI_PD2 = prove
 (`!(Phi:real^3->real^1) R k l y.
     smooth_map_on (:real^3) Phi /\ &0 < R
     ==> partial_derivative l (partial_derivative k (\y. nsr_cut R y % Phi y)) y =
         nsr_cut R y % partial_derivative l (partial_derivative k Phi) y +
         (drop(partial_derivative l (\x. lift(nsr_cut R x)) y) %
          partial_derivative k Phi y +
          drop(partial_derivative k (\x. lift(nsr_cut R x)) y) %
          partial_derivative l Phi y +
          drop(partial_derivative l (partial_derivative k
                 (\x. lift(nsr_cut R x))) y) % Phi y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\y. nsr_cut R y % (Phi:real^3->real^1) y) =
    (\y. drop((\x. lift(nsr_cut R x)) y) % Phi y)`
  SUBST1_TAC THENL [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\x:real^3. lift(nsr_cut R x)`; `Phi:real^3->real^1`;
                 `k:num`; `l:num`; `y:real^3`] NSR_RL2_PD2_MUL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[NSR_KERN_CUT_BASIC]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LIFT_DROP] THEN VECTOR_ARITH_TAC);;

(* Triangle inequalities in L2 in the forms used below.                      *)
let NSR_RL2_LNORM_ADD4 = prove
 (`!(f0:real^3->real^N) f1 f2 f3 B.
     f0 IN lspace (:real^3) (&2) /\ f1 IN lspace (:real^3) (&2) /\
     f2 IN lspace (:real^3) (&2) /\ f3 IN lspace (:real^3) (&2) /\
     lnorm (:real^3) (&2) f0 + lnorm (:real^3) (&2) f1 +
     lnorm (:real^3) (&2) f2 + lnorm (:real^3) (&2) f3 <= B
     ==> (\x. f0 x + f1 x + f2 x + f3 x) IN lspace (:real^3) (&2) /\
         lnorm (:real^3) (&2) (\x. f0 x + f1 x + f2 x + f3 x) <= B`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\x. (f2:real^3->real^N) x + f3 x) IN lspace (:real^3) (&2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC LSPACE_ADD THEN ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `(\x. (f1:real^3->real^N) x + f2 x + f3 x) IN lspace (:real^3) (&2)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(:real^3)`; `&2`; `f1:real^3->real^N`;
                   `\x. (f2:real^3->real^N) x + f3 x`] LSPACE_ADD) THEN
    ASM_REWRITE_TAC[REAL_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. (f0:real^3->real^N) x + f1 x + f2 x + f3 x) IN lspace (:real^3) (&2)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`(:real^3)`; `&2`; `f0:real^3->real^N`;
                   `\x. (f1:real^3->real^N) x + f2 x + f3 x`] LSPACE_ADD) THEN
    ASM_REWRITE_TAC[REAL_POS];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`(:real^3)`; `&2`; `f2:real^3->real^N`; `f3:real^3->real^N`]
                LNORM_TRIANGLE) THEN
  MP_TAC(ISPECL [`(:real^3)`; `&2`; `f1:real^3->real^N`;
                 `\x. (f2:real^3->real^N) x + f3 x`] LNORM_TRIANGLE) THEN
  MP_TAC(ISPECL [`(:real^3)`; `&2`; `f0:real^3->real^N`;
                 `\x. (f1:real^3->real^N) x + f2 x + f3 x`] LNORM_TRIANGLE) THEN
  ASM_REWRITE_TAC[REAL_OF_NUM_LE; ARITH] THEN ASM_REAL_ARITH_TAC);;

let NSR_RL2_LNORM_SUB2 = prove
 (`!(f:real^3->real^N) g B.
     f IN lspace (:real^3) (&2) /\ g IN lspace (:real^3) (&2) /\
     lnorm (:real^3) (&2) f + lnorm (:real^3) (&2) g <= B
     ==> (\x. f x - g x) IN lspace (:real^3) (&2) /\
         lnorm (:real^3) (&2) (\x. f x - g x) <= B`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\x. --((g:real^3->real^N) x)) IN lspace (:real^3) (&2)`
  ASSUME_TAC THENL [MATCH_MP_TAC LSPACE_NEG THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x. (f:real^3->real^N) x - g x) = (\x. f x + (\x. --(g x)) x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC LSPACE_ADD THEN ASM_REWRITE_TAC[REAL_POS];
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `lnorm (:real^3) (&2) (f:real^3->real^N) +
                lnorm (:real^3) (&2) (\x. --((g:real^3->real^N) x))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LNORM_TRIANGLE THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE; ARITH];
      ASM_REWRITE_TAC[LNORM_NEG]]]);;

let NSR_RL2_LAP_SMOOTH = prove
 (`!(f:real^3->real^N).
     smooth_map_on (:real^3) f ==> smooth_map_on (:real^3) (nsr_lap f)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `nsr_lap (f:real^3->real^N) =
    (\x. vsum(1..3) (\j. partial_derivative j (partial_derivative j f) x))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; nsr_lap]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN
  ASM_SIMP_TAC[OPEN_UNIV; FINITE_NUMSEG; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* The Laplacian of F = psi_R Phi, and the bound on psi_R d_j d_i Phi.       *)
(* ------------------------------------------------------------------------- *)

let NSR_RL2_LAP_BOUND = prove
 (`!(Phi:real^3->real^1) a b r1 A R.
     smooth_map_on (:real^3) Phi /\ &0 < r1 /\ &0 <= a /\ &0 <= b /\
     (!y. r1 <= norm y
          ==> norm(Phi y) <= a / norm y /\
              !k. 1 <= k /\ k <= 3
                  ==> norm(partial_derivative k Phi y) <= b / norm y pow 2) /\
     nsr_lap Phi IN lspace (:real^3) (&2) /\ lnorm (:real^3) (&2) (nsr_lap Phi) <= A /\
     max r1 (&1) <= R
     ==> nsr_lap (\y. nsr_cut R y % Phi y) IN lspace (:real^3) (&2) /\
         lnorm (:real^3) (&2) (nsr_lap (\y. nsr_cut R y % Phi y)) <=
         A + &24 * (&2 * nsr_C1 * b + nsr_C2 * a) / R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= R /\ r1 <= R /\ &0 < R` STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[REAL_MAX_LE]) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `R:real` NSR_KERN_CUT_BASIC) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `nsr_lap (\y. nsr_cut R y % (Phi:real^3->real^1) y) =
    (\y. nsr_cut R y % nsr_lap Phi y +
         (drop(partial_derivative 1 (\x. lift(nsr_cut R x)) y) %
          partial_derivative 1 Phi y +
          drop(partial_derivative 1 (\x. lift(nsr_cut R x)) y) %
          partial_derivative 1 Phi y +
          drop(partial_derivative 1 (partial_derivative 1
                 (\x. lift(nsr_cut R x))) y) % Phi y) +
         (drop(partial_derivative 2 (\x. lift(nsr_cut R x)) y) %
          partial_derivative 2 Phi y +
          drop(partial_derivative 2 (\x. lift(nsr_cut R x)) y) %
          partial_derivative 2 Phi y +
          drop(partial_derivative 2 (partial_derivative 2
                 (\x. lift(nsr_cut R x))) y) % Phi y) +
         (drop(partial_derivative 3 (\x. lift(nsr_cut R x)) y) %
          partial_derivative 3 Phi y +
          drop(partial_derivative 3 (\x. lift(nsr_cut R x)) y) %
          partial_derivative 3 Phi y +
          drop(partial_derivative 3 (partial_derivative 3
                 (\x. lift(nsr_cut R x))) y) % Phi y))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:real^3` THEN
    REWRITE_TAC[nsr_lap; VSUM_3] THEN
    ASM_SIMP_TAC[NSR_RL2_CUT_PHI_PD2] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`Phi:real^3->real^1`; `a:real`; `b:real`; `r1:real`; `R:real`;
                `1`; `1`] NSR_RL2_REMAINDER) THEN
  MP_TAC(SPECL [`Phi:real^3->real^1`; `a:real`; `b:real`; `r1:real`; `R:real`;
                `2`; `2`] NSR_RL2_REMAINDER) THEN
  MP_TAC(SPECL [`Phi:real^3->real^1`; `a:real`; `b:real`; `r1:real`; `R:real`;
                `3`; `3`] NSR_RL2_REMAINDER) THEN
  ASM_REWRITE_TAC[ARITH] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(\y. nsr_cut R y % nsr_lap (Phi:real^3->real^1) y) IN lspace (:real^3) (&2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NSR_RL2_CS_LSPACE THEN EXISTS_TAC `&2 * R` THEN
    REPEAT CONJ_TAC THENL
     [REAL_ARITH_TAC;
      MATCH_MP_TAC CONTINUOUS_ON_MUL THEN CONJ_TAC THENL
       [REWRITE_TAC[o_DEF] THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON];
        ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON; NSR_RL2_LAP_SMOOTH; ETA_AX]];
      X_GEN_TAC `y:real^3` THEN ASM_CASES_TAC `&2 * R <= norm(y:real^3)` THEN
      ASM_SIMP_TAC[VECTOR_MUL_LZERO] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `lnorm (:real^3) (&2) (\y. nsr_cut R y % nsr_lap (Phi:real^3->real^1) y) <= A`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `lnorm (:real^3) (&2) (nsr_lap (Phi:real^3->real^1))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC LNORM_MONO THEN
    EXISTS_TAC `{}:real^3->bool` THEN
    ASM_REWRITE_TAC[NEGLIGIBLE_EMPTY; REAL_POS; IN_DIFF; NOT_IN_EMPTY; IN_UNIV] THEN
    X_GEN_TAC `y:real^3` THEN REWRITE_TAC[NORM_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= x /\ x <= &1 ==> abs x <= &1`];
    ALL_TAC] THEN
  MATCH_MP_TAC NSR_RL2_LNORM_ADD4 THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NSR_RL2_CUTOFF_HESSIAN = prove
 (`!(Phi:real^3->real^1) a b r1 A i j.
     smooth_map_on (:real^3) Phi /\ &0 < r1 /\ &0 <= a /\ &0 <= b /\
     (!y. r1 <= norm y
          ==> norm(Phi y) <= a / norm y /\
              !k. 1 <= k /\ k <= 3
                  ==> norm(partial_derivative k Phi y) <= b / norm y pow 2) /\
     nsr_lap Phi IN lspace (:real^3) (&2) /\ lnorm (:real^3) (&2) (nsr_lap Phi) <= A /\
     1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
     ==> !R. max r1 (&1) <= R
             ==> (\y. nsr_cut R y % partial_derivative j (partial_derivative i Phi) y)
                   IN lspace (:real^3) (&2) /\
                 lnorm (:real^3) (&2)
                   (\y. nsr_cut R y % partial_derivative j (partial_derivative i Phi) y)
                 <= A + (&32 * (&2 * nsr_C1 * b + nsr_C2 * a)) / R`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `R:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= R /\ r1 <= R /\ &0 < R` STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[REAL_MAX_LE]) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`Phi:real^3->real^1`; `R:real`] NSR_RL2_CUT_PHI_TEST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Phi:real^3->real^1`; `a:real`; `b:real`; `r1:real`; `R:real`;
                `i:num`; `j:num`] NSR_RL2_REMAINDER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Phi:real^3->real^1`; `a:real`; `b:real`; `r1:real`; `A:real`;
                `R:real`] NSR_RL2_LAP_BOUND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `nsr_test (partial_derivative j (partial_derivative i
      (\y. nsr_cut R y % (Phi:real^3->real^1) y)))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[NSR_RL2_TEST_PARTIAL]; ALL_TAC] THEN
  SUBGOAL_THEN
   `partial_derivative j (partial_derivative i
      (\y. nsr_cut R y % (Phi:real^3->real^1) y)) IN lspace (:real^3) (&2)`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[NSR_RL2_TEST_LSPACE; REAL_ARITH `&0 < &2`]; ALL_TAC] THEN
  SUBGOAL_THEN
   `lnorm (:real^3) (&2) (partial_derivative j (partial_derivative i
      (\y. nsr_cut R y % (Phi:real^3->real^1) y))) <=
    lnorm (:real^3) (&2) (nsr_lap (\y. nsr_cut R y % Phi y))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[NSR_RL2_LNORM2] THEN MATCH_MP_TAC SQRT_MONO_LE THEN
    MP_TAC(ISPEC `\y. nsr_cut R y % (Phi:real^3->real^1) y`
                 NSR_HESSIAN_L2_IDENTITY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MP_TAC(ISPECL
     [`\k l. drop(integral (:real^3) (\x. lift(norm(partial_derivative k
               (partial_derivative l (\y. nsr_cut R y % (Phi:real^3->real^1) y)) x)
               pow 2)))`;
      `j:num`; `i:num`] NSR_RL2_TERM_LE_SUM33) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT GEN_TAC THEN MATCH_MP_TAC INTEGRAL_DROP_POS THEN
    REWRITE_TAC[LIFT_DROP; REAL_LE_POW_2] THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
    MATCH_MP_TAC NSR_RL2_TEST_NORM2_ABSINT THEN
    ASM_SIMP_TAC[NSR_RL2_TEST_PARTIAL; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\y. nsr_cut R y % partial_derivative j (partial_derivative i
           (Phi:real^3->real^1)) y) =
    (\y. partial_derivative j (partial_derivative i (\y. nsr_cut R y % Phi y)) y -
         (drop(partial_derivative j (\x. lift(nsr_cut R x)) y) %
          partial_derivative i Phi y +
          drop(partial_derivative i (\x. lift(nsr_cut R x)) y) %
          partial_derivative j Phi y +
          drop(partial_derivative j (partial_derivative i
                 (\x. lift(nsr_cut R x))) y) % Phi y))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:real^3` THEN
    ASM_SIMP_TAC[NSR_RL2_CUT_PHI_PD2] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NSR_RL2_LNORM_SUB2 THEN ASM_REWRITE_TAC[ETA_AX] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The limit R -> infinity (monotone convergence on cubes) and the theorem   *)
(* NSR_RIESZ_E_L2 for Phi = N_e conv phi, with d_j d_i Phi = R^e_ij phi and  *)
(* Lap Phi = - rho^e conv phi.                                               *)
(* ------------------------------------------------------------------------- *)

(* If X <= (A + C/R)^2 for all large R, then X <= A^2.                       *)
let NSR_RL2_REAL_LIMIT = prove
 (`!X A C R0. (!R. R0 <= R ==> X <= (A + C / R) pow 2) ==> X <= A pow 2`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(ISPECL [`sequentially`; `\n. (A + C * inv(&n)) pow 2`;
                       `A pow 2`; `X:real`] REALLIM_LBOUND) THEN
  REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REALLIM_POW THEN
    MP_TAC(ISPECL [`sequentially`; `\n:num. A:real`; `\n. C * inv(&n)`;
                   `A:real`; `&0`] REALLIM_ADD) THEN
    REWRITE_TAC[REALLIM_CONST; REAL_ADD_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC REALLIM_NULL_LMUL THEN REWRITE_TAC[REALLIM_1_OVER_N];
    REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
    MP_TAC(SPEC `R0:real` REAL_ARCH_SIMPLE) THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `N:num` THEN DISCH_TAC THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
    REWRITE_TAC[GSYM real_div] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&N` THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LE]]);;

let NSR_RL2_CUBE_NORM = prove
 (`!(y:real^3) n. y IN interval[--vec n,vec n] ==> norm y <= &3 * &n`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[IN_INTERVAL; DIMINDEX_3; VECTOR_NEG_COMPONENT; VEC_COMPONENT] THEN
  DISCH_TAC THEN MP_TAC(ISPEC `y:real^3` NORM_LE_L1) THEN
  REWRITE_TAC[DIMINDEX_3; SUM_3] THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th) THEN
                          MP_TAC(SPEC `3` th)) THEN
  REWRITE_TAC[ARITH] THEN REAL_ARITH_TAC);;

let NSR_RL2_LSPACE2_INT = prove
 (`!(f:real^3->real^N).
     f IN lspace (:real^3) (&2)
     ==> (\x. lift(norm(f x) pow 2)) integrable_on (:real^3)`,
  SIMP_TAC[NSR_RL2_LSPACE2]);;

(* The limit of the truncated L2 norms ||psi_R h||_2 as R -> infinity.       *)
let NSR_RL2_CUTOFF_LIMIT = prove
 (`!(h:real^3->real^1) A C R0.
     h continuous_on (:real^3) /\ &0 <= A /\ &1 <= R0 /\
     (!R. R0 <= R
          ==> (\y. nsr_cut R y % h y) IN lspace (:real^3) (&2) /\
              lnorm (:real^3) (&2) (\y. nsr_cut R y % h y) <= A + C / R)
     ==> h IN lspace (:real^3) (&2) /\ lnorm (:real^3) (&2) h <= A`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!R. R0 <= R
        ==> (\y. lift(norm(nsr_cut R y % (h:real^3->real^1) y) pow 2))
              integrable_on (:real^3) /\
            drop(integral (:real^3)
                   (\y. lift(norm(nsr_cut R y % h y) pow 2))) <=
            (A + C / R) pow 2`
  (LABEL_TAC "trunc") THENL
   [GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `R:real`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o MATCH_MP NSR_RL2_LSPACE2_INT) THEN REWRITE_TAC[];
      FIRST_ASSUM(fun th ->
        REWRITE_TAC[GSYM(BETA_RULE(MATCH_MP NSR_RL2_LNORM2_POW th))]) THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[LNORM_POS_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. (\y. if y IN interval[--vec n,vec n]
             then lift(norm((h:real^3->real^1) y) pow 2) else vec 0)
        integrable_on (:real^3)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[INTEGRABLE_RESTRICT_UNIV] THEN
    MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^3)` THEN
    ASM_SIMP_TAC[NSR_RL2_NORM2_CONT; SUBSET_UNIV; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n. &0 <= drop(integral (:real^3)
               (\y. if y IN interval[--vec n,vec n]
                    then lift(norm((h:real^3->real^1) y) pow 2) else vec 0)) /\
        drop(integral (:real^3)
               (\y. if y IN interval[--vec n,vec n]
                    then lift(norm(h y) pow 2) else vec 0)) <= A pow 2`
  (LABEL_TAC "bnd") THENL
   [GEN_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRAL_DROP_POS THEN ASM_REWRITE_TAC[IN_UNIV] THEN
      GEN_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[LIFT_DROP; DROP_VEC; REAL_LE_POW_2; REAL_LE_REFL];
      ALL_TAC] THEN
    MATCH_MP_TAC NSR_RL2_REAL_LIMIT THEN
    MAP_EVERY EXISTS_TAC [`C:real`; `max R0 (&3 * &n)`] THEN
    X_GEN_TAC `R:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `R0 <= R /\ &3 * &n <= R /\ &0 < R` STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[REAL_MAX_LE]) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "trunc" (MP_TAC o C MATCH_MP (ASSUME `R0 <= R`)) THEN
    STRIP_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `drop(integral (:real^3)
                  (\y. lift(norm(nsr_cut R y % (h:real^3->real^1) y) pow 2)))` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC INTEGRAL_DROP_LE THEN
    ASM_REWRITE_TAC[IN_UNIV] THEN X_GEN_TAC `y:real^3` THEN
    COND_CASES_TAC THEN REWRITE_TAC[LIFT_DROP; DROP_VEC; REAL_LE_POW_2] THEN
    SUBGOAL_THEN `nsr_cut R (y:real^3) = &1`
      (fun th -> REWRITE_TAC[th; VECTOR_MUL_LID; REAL_LE_REFL]) THEN
    MP_TAC(SPEC `R:real` NSR_KERN_CUT_BASIC) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&3 * &n` THEN
    ASM_SIMP_TAC[NSR_RL2_CUBE_NORM];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\n y. if y IN interval[--vec n,vec n]
           then lift(norm((h:real^3->real^1) y) pow 2) else vec 0`;
    `\y. lift(norm((h:real^3->real^1) y) pow 2)`; `(:real^3)`]
   MONOTONE_CONVERGENCE_INCREASING) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_UNIV] THEN REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`k:num`; `x:real^3`] THEN
      ASM_CASES_TAC `(x:real^3) IN interval[--vec k,vec k]` THENL
       [SUBGOAL_THEN `(x:real^3) IN interval[--vec(SUC k),vec(SUC k)]`
        ASSUME_TAC THENL
         [UNDISCH_TAC `(x:real^3) IN interval[--vec k,vec k]` THEN
          REWRITE_TAC[IN_INTERVAL; VECTOR_NEG_COMPONENT; VEC_COMPONENT;
                      GSYM REAL_OF_NUM_SUC] THEN
          MESON_TAC[REAL_ARITH
            `--a <= x /\ x <= a ==> --(a + &1) <= x /\ x <= a + &1`];
          ASM_REWRITE_TAC[REAL_LE_REFL]];
        ASM_REWRITE_TAC[DROP_VEC] THEN COND_CASES_TAC THEN
        REWRITE_TAC[DROP_VEC; LIFT_DROP; REAL_LE_POW_2; REAL_LE_REFL]];
      X_GEN_TAC `x:real^3` THEN MATCH_MP_TAC LIM_EVENTUALLY THEN
      REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
      MP_TAC(SPEC `norm(x:real^3)` REAL_ARCH_SIMPLE) THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
      X_GEN_TAC `k:num` THEN DISCH_TAC THEN
      SUBGOAL_THEN `(x:real^3) IN interval[--vec k,vec k]`
        (fun th -> REWRITE_TAC[th]) THEN
      REWRITE_TAC[IN_INTERVAL; VECTOR_NEG_COMPONENT; VEC_COMPONENT] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`x:real^3`; `i:num`] COMPONENT_LE_NORM) THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `&N <= &k` MP_TAC THENL
       [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
      ASM_REAL_ARITH_TAC;
      REWRITE_TAC[bounded; FORALL_IN_GSPEC; IN_UNIV] THEN
      EXISTS_TAC `A pow 2` THEN X_GEN_TAC `k:num` THEN
      GEN_REWRITE_TAC LAND_CONV [NORM_1] THEN
      USE_THEN "bnd" (MP_TAC o SPEC `k:num`) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(STRIP_ASSUME_TAC o BETA_RULE) THEN
  SUBGOAL_THEN
   `drop(integral (:real^3) (\y. lift(norm((h:real^3->real^1) y) pow 2))) <= A pow 2`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPEC `sequentially` LIM_DROP_UBOUND) THEN
    EXISTS_TAC `\k. integral (:real^3)
                  (\y. if y IN interval[--vec k,vec k]
                       then lift(norm((h:real^3->real^1) y) pow 2) else vec 0)` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY] THEN
    EXISTS_TAC `0` THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    USE_THEN "bnd" (MP_TAC o SPEC `k:num`) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(h:real^3->real^1) IN lspace (:real^3) (&2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NSR_RL2_LSPACE2; CONTINUOUS_IMP_MEASURABLE_ON]; ALL_TAC] THEN
  ASM_SIMP_TAC[NSR_RL2_LNORM2] THEN
  MATCH_MP_TAC REAL_LE_LSQRT THEN ASM_REWRITE_TAC[]);;

(* Convolutions of a test with continuous kernels, and their sums.          *)
let NSR_RL2_CONV_ABSINT = prove
 (`!(k:real^3->real) (phi:real^3->real^1) y.
     (\z. lift(k z)) continuous_on (:real^3) /\ nsr_test phi
     ==> (\x. k(y - x) % phi x) absolutely_integrable_on (:real^3)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC o
              MATCH_MP NSR_RL2_TEST_RADIUS) THEN
  MATCH_MP_TAC NSR_RL2_CS_ABSINT THEN EXISTS_TAC `r:real` THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_MUL THEN
    ASM_SIMP_TAC[NSR_RL2_TEST_CONT; o_DEF; NSR_LP_CONTINUOUS_REFLECT; ETA_AX];
    X_GEN_TAC `x:real^3` THEN ASM_CASES_TAC `(phi:real^3->real^1) x = vec 0` THEN
    ASM_SIMP_TAC[VECTOR_MUL_RZERO]]);;

let NSR_RL2_CONV_SUM3 = prove
 (`!(k1:real^3->real) k2 k3 (phi:real^3->real^1) y.
     (\z. lift(k1 z)) continuous_on (:real^3) /\
     (\z. lift(k2 z)) continuous_on (:real^3) /\
     (\z. lift(k3 z)) continuous_on (:real^3) /\ nsr_test phi
     ==> nsr_conv k1 phi y + nsr_conv k2 phi y + nsr_conv k3 phi y =
         nsr_conv (\z. k1 z + k2 z + k3 z) phi y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[nsr_conv; VECTOR_ADD_RDISTRIB] THEN
  MP_TAC(ISPECL [`k1:real^3->real`; `phi:real^3->real^1`; `y:real^3`]
                NSR_RL2_CONV_ABSINT) THEN
  MP_TAC(ISPECL [`k2:real^3->real`; `phi:real^3->real^1`; `y:real^3`]
                NSR_RL2_CONV_ABSINT) THEN
  MP_TAC(ISPECL [`k3:real^3->real`; `phi:real^3->real^1`; `y:real^3`]
                NSR_RL2_CONV_ABSINT) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  ASM_SIMP_TAC[INTEGRAL_ADD; INTEGRABLE_ADD; ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE]);;

(* The derivative formula of NSR_CONV_SMOOTH_KERNEL in conditional form.   *)
let NSR_RL2_CONV_PD = prove
 (`!(k:real^3->real) (phi:real^3->real^1) j y.
     smooth_map_on (:real^3) (\z. lift(k z)) /\ nsr_test phi /\ 1 <= j /\ j <= 3
     ==> partial_derivative j (nsr_conv k phi) y =
         nsr_conv (\z. drop(partial_derivative j (\z. lift(k z)) z)) phi y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:real^3->real`; `phi:real^3->real^1`] NSR_CONV_SMOOTH_KERNEL) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`j:num`; `y:real^3`] o CONJUNCT2) THEN
  ASM_SIMP_TAC[]);;

let NSR_RIESZ_E_L2 = prove
 (`!e i j (phi:real^3->real^1).
     &0 < e /\ 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 /\ nsr_test phi
     ==> nsr_riesz_e e i j phi IN lspace (:real^3) (&2) /\
         lnorm (:real^3) (&2) (nsr_riesz_e e i j phi) <= lnorm (:real^3) (&2) phi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC o
              MATCH_MP NSR_RL2_TEST_RADIUS) THEN
  MP_TAC(SPEC `e:real` NSR_NEWTON_DERIVS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASSUME_TAC NSR_C_POS THEN
  SUBGOAL_THEN `smooth_map_on (:real^3) (nsr_conv (nsr_N e) (phi:real^3->real^1))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`nsr_N e`; `phi:real^3->real^1`] NSR_CONV_SMOOTH_KERNEL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. 1 <= k /\ k <= 3
        ==> partial_derivative k (nsr_conv (nsr_N e) (phi:real^3->real^1)) =
            nsr_conv (nsr_D e k) phi`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:real^3` THEN
    ASM_SIMP_TAC[NSR_RL2_CONV_PD; LIFT_DROP; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k l. 1 <= k /\ k <= 3 /\ 1 <= l /\ l <= 3
          ==> partial_derivative l (nsr_conv (nsr_D e k) (phi:real^3->real^1)) =
              nsr_conv (nsr_K e k l) phi`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:real^3` THEN
    ASM_SIMP_TAC[NSR_RL2_CONV_PD; LIFT_DROP; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `partial_derivative j (partial_derivative i
      (nsr_conv (nsr_N e) (phi:real^3->real^1))) = nsr_riesz_e e i j phi`
  ASSUME_TAC THENL [ASM_SIMP_TAC[nsr_riesz_e]; ALL_TAC] THEN
  ABBREV_TAC `M = drop(integral (:real^3) (\x. lift(norm((phi:real^3->real^1) x))))` THEN
  SUBGOAL_THEN `&0 <= M` ASSUME_TAC THENL
   [EXPAND_TAC "M" THEN MATCH_MP_TAC INTEGRAL_DROP_POS THEN
    REWRITE_TAC[LIFT_DROP; NORM_POS_LE] THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_LIFT_NORM_INTEGRABLE THEN
    ASM_SIMP_TAC[NSR_RL2_TEST_ABSINT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. &2 * r <= norm y
        ==> norm(nsr_conv (nsr_N e) (phi:real^3->real^1) y) <=
            (&2 * nsr_c * M) / norm y /\
            !k. 1 <= k /\ k <= 3
                ==> norm(partial_derivative k (nsr_conv (nsr_N e) phi) y) <=
                    (&4 * nsr_c * M) / norm y pow 2`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`e:real`; `phi:real^3->real^1`; `r:real`]
                 NSR_NEWTON_POTENTIAL_DECAY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `y:real^3`) THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[real_div; REAL_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(phi:real^3->real^1) IN lspace (:real^3) (&2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NSR_RL2_TEST_LSPACE; REAL_ARITH `&0 < &2`]; ALL_TAC] THEN
  SUBGOAL_THEN
   `nsr_lap (nsr_conv (nsr_N e) (phi:real^3->real^1)) IN lspace (:real^3) (&2) /\
    lnorm (:real^3) (&2) (nsr_lap (nsr_conv (nsr_N e) phi)) <=
    lnorm (:real^3) (&2) phi`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `nsr_lap (nsr_conv (nsr_N e) (phi:real^3->real^1)) =
      (\y. --(nsr_conv (nsr_rhoe e) phi y))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; nsr_lap; VSUM_3] THEN X_GEN_TAC `y:real^3` THEN
      ASM_SIMP_TAC[ARITH] THEN
      MP_TAC(ISPECL [`nsr_K e 1 1`; `nsr_K e 2 2`; `nsr_K e 3 3`;
                     `phi:real^3->real^1`; `y:real^3`] NSR_RL2_CONV_SUM3) THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON] THEN DISCH_THEN SUBST1_TAC THEN
      SUBGOAL_THEN
       `(\z. nsr_K e 1 1 z + nsr_K e 2 2 z + nsr_K e 3 3 z) =
        (\z:real^3. --(nsr_rhoe e z))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:real^3` THEN
        MP_TAC(SPEC `z:real^3` (ASSUME
          `!z:real^3. sum(1..3) (\i. nsr_K e i i z) = --(nsr_rhoe e z)`)) THEN
        REWRITE_TAC[SUM_3];
        ALL_TAC] THEN
      REWRITE_TAC[nsr_conv; VECTOR_MUL_LNEG] THEN
      MATCH_MP_TAC INTEGRAL_NEG THEN
      MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE THEN
      MATCH_MP_TAC NSR_RL2_CONV_ABSINT THEN
      ASM_SIMP_TAC[NSR_KERN_RHOE_SMOOTH; SMOOTH_MAP_ON_CONTINUOUS_ON];
      ALL_TAC] THEN
    MP_TAC(SPECL [`e:real`; `phi:real^3->real^1`] NSR_MOLLIFY_L2) THEN
    ASM_REWRITE_TAC[LNORM_NEG; ETA_AX] THEN SIMP_TAC[LSPACE_NEG; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 * r /\ &0 <= &2 * nsr_c * M /\ &0 <= &4 * nsr_c * M`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`nsr_conv (nsr_N e) (phi:real^3->real^1)`; `&2 * nsr_c * M`;
                `&4 * nsr_c * M`; `&2 * r`; `lnorm (:real^3) (&2) (phi:real^3->real^1)`;
                `i:num`; `j:num`] NSR_RL2_CUTOFF_HESSIAN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `nsr_riesz_e e i j (phi:real^3->real^1) continuous_on (:real^3)`
  ASSUME_TAC THENL
   [REWRITE_TAC[nsr_riesz_e] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    MP_TAC(ISPECL [`nsr_K e i j`; `phi:real^3->real^1`] NSR_CONV_SMOOTH_KERNEL) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= lnorm (:real^3) (&2) (phi:real^3->real^1) /\
                &1 <= max (&2 * r) (&1)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[LNORM_POS_LE] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`nsr_riesz_e e i j (phi:real^3->real^1)`;
    `lnorm (:real^3) (&2) (phi:real^3->real^1)`;
    `&32 * (&2 * nsr_C1 * (&4 * nsr_c * M) + nsr_C2 * (&2 * nsr_c * M))`;
    `max (&2 * r) (&1)`] NSR_RL2_CUTOFF_LIMIT) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

