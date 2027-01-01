(* ========================================================================= *)
(* Smooth parameter integrals.  The radial average                          *)
(*   A_X(U)(X, eta) = int_0^1 U(s X, eta) ds        (ns_avg of ns_profiles)  *)
(* and the oriented moment integrals X A_X(U) = int_0^X U(x, eta) dx are    *)
(* smooth in (X, eta), including across the axis X = 0, and their partial   *)
(* derivatives are integrals of partial derivatives.                         *)
(*                                                                           *)
(* Part 0: differentiation under the integral sign for a parameter w in     *)
(* real^M and an integrand G jointly C^1 on an open set W of                *)
(* real^(M,P)finite_sum containing (cball w0 r) x [a,b]  (a tube argument,  *)
(* the mean value inequality and uniform continuity of the Jacobian).       *)
(* ========================================================================= *)

needs "src/ns_profiles.ml";;

prioritize_real();;

type_invention_error := true;;

(* A compact fibre over w0 inside an open set W has a tube around it.       *)
let NSPA_TUBE = prove
 (`!(W:real^(M,P)finite_sum->bool) (w0:real^M) (k:real^P->bool).
     open W /\ compact k /\ (!t. t IN k ==> pastecart w0 t IN W)
     ==> ?r. &0 < r /\
             !w t. w IN cball(w0,r) /\ t IN k ==> pastecart w t IN W`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`IMAGE (\t:real^P. pastecart (w0:real^M) t) k`;
                 `(:real^(M,P)finite_sum) DIFF W`] SEPARATE_COMPACT_CLOSED) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
      REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
      ASM_REWRITE_TAC[GSYM OPEN_CLOSED];
      REWRITE_TAC[EXTENSION; IN_INTER; IN_DIFF; IN_UNIV; NOT_IN_EMPTY;
                  IN_IMAGE] THEN
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d / &2` THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  MAP_EVERY X_GEN_TAC [`w:real^M`; `t:real^P`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`pastecart (w0:real^M) (t:real^P)`;
                                `pastecart (w:real^M) (t:real^P)`]) THEN
  REWRITE_TAC[IN_DIFF; IN_UNIV; DIST_PASTECART_CANCEL; IN_IMAGE] THEN
  SUBGOAL_THEN `dist(w0:real^M,w) < d` MP_TAC THENL
   [UNDISCH_TAC `(w:real^M) IN cball(w0,d / &2)` THEN
    REWRITE_TAC[IN_CBALL] THEN ASM_REAL_ARITH_TAC;
    ASM_MESON_TAC[REAL_NOT_LT]]);;

(* Continuity of the slices t |-> H(w, t).                                  *)
let NSPA_SLICE_CONTINUOUS_ON = prove
 (`!(H:real^(M,P)finite_sum->real^N) W (w:real^M) k.
     H continuous_on W /\ (!t. t IN k ==> pastecart w t IN W)
     ==> (\t. H(pastecart w t)) continuous_on k`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\t:real^P. (H:real^(M,P)finite_sum->real^N)(pastecart w t)) =
                H o (\t. pastecart w t)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
    REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `W:real^(M,P)finite_sum->bool` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]]);;

(* The derivative of a slice w |-> G(w, t) in the parameter w.              *)
let NSPA_SLICE_HAS_DERIVATIVE = prove
 (`!(G:real^(M,P)finite_sum->real^N) G' (x:real^M) (t:real^P).
     (G has_derivative G') (at (pastecart x t))
     ==> ((\x. G(pastecart x t)) has_derivative
          (\h. G'(pastecart h (vec 0)))) (at x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:real^M. (G:real^(M,P)finite_sum->real^N)(pastecart x t)) =
                G o (\x. pastecart x t)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(\h:real^M. (G':real^(M,P)finite_sum->real^N)
                               (pastecart h (vec 0))) =
                G' o (\h. pastecart h (vec 0))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC DIFF_CHAIN_AT THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC HAS_DERIVATIVE_PASTECART THEN
  REWRITE_TAC[HAS_DERIVATIVE_ID; HAS_DERIVATIVE_CONST]);;

let NSPA_LINEAR_PASTECART_0 = prove
 (`!(A:real^(M,P)finite_sum->real^N).
     linear A ==> linear (\h:real^M. A(pastecart h (vec 0)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\h:real^M. (A:real^(M,P)finite_sum->real^N)(pastecart h (vec 0))) =
                A o (\h. pastecart h (vec 0))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC LINEAR_COMPOSE THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LINEAR_PASTECART THEN REWRITE_TAC[LINEAR_ID; LINEAR_ZERO]);;

(* Operator bound through the vectorized matrices.                          *)
let NSPA_VECTORIZE_BOUND = prove
 (`!(A:real^(M,P)finite_sum->real^N) B (h:real^M).
     linear A /\ linear B
     ==> norm(A(pastecart h (vec 0)) - B(pastecart h (vec 0))) <=
         norm(vectorize(matrix A) - vectorize(matrix B)) * norm h`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`matrix(A:real^(M,P)finite_sum->real^N) -
                  matrix(B:real^(M,P)finite_sum->real^N)`;
                 `pastecart (h:real^M) (vec 0:real^P)`]
         COMPATIBLE_NORM_VECTORIZE) THEN
  ASM_SIMP_TAC[MATRIX_VECTOR_MUL_SUB_RDISTRIB; MATRIX_WORKS; VECTORIZE_SUB;
               NORM_PASTECART_0]);;

(* Mean value step for one slice.                                            *)
let NSPA_MVT_STEP = prove
 (`!(G:real^(M,P)finite_sum->real^N) G' (w0:real^M) y (t:real^P) e.
     (!x. x IN segment[w0,y]
          ==> (G has_derivative G'(pastecart x t)) (at (pastecart x t))) /\
     (!x h. x IN segment[w0,y]
            ==> norm(G'(pastecart x t) (pastecart h (vec 0)) -
                     G'(pastecart w0 t) (pastecart h (vec 0))) <= e * norm h)
     ==> norm(G(pastecart y t) - G(pastecart w0 t) -
              G'(pastecart w0 t) (pastecart (y - w0) (vec 0)))
         <= e * norm(y - w0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. x IN segment[w0:real^M,y]
        ==> linear((G':real^(M,P)finite_sum->real^(M,P)finite_sum->real^N)
                   (pastecart x t))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[has_derivative]; ALL_TAC] THEN
  SUBGOAL_THEN
   `linear((G':real^(M,P)finite_sum->real^(M,P)finite_sum->real^N)
           (pastecart w0 t))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[ENDS_IN_SEGMENT]; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\x:real^M. (G:real^(M,P)finite_sum->real^N)(pastecart x t) -
                (G':real^(M,P)finite_sum->real^(M,P)finite_sum->real^N)
                (pastecart w0 t) (pastecart x (vec 0))`;
    `\x:real^M h:real^M.
        (G':real^(M,P)finite_sum->real^(M,P)finite_sum->real^N)
        (pastecart x t) (pastecart h (vec 0)) -
        G'(pastecart w0 t) (pastecart h (vec 0))`;
    `segment[w0:real^M,y]`; `e:real`] DIFFERENTIABLE_BOUND) THEN
  REWRITE_TAC[CONVEX_SEGMENT] THEN ANTS_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `x:real^M` THEN DISCH_TAC THENL
     [MATCH_MP_TAC HAS_DERIVATIVE_AT_WITHIN THEN
      MATCH_MP_TAC HAS_DERIVATIVE_SUB THEN CONJ_TAC THENL
       [MATCH_MP_TAC NSPA_SLICE_HAS_DERIVATIVE THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
        MATCH_MP_TAC NSPA_LINEAR_PASTECART_0 THEN ASM_REWRITE_TAC[ETA_AX]];
      MP_TAC(ISPEC
       `\h:real^M. (G':real^(M,P)finite_sum->real^(M,P)finite_sum->real^N)
                   (pastecart x t) (pastecart h (vec 0)) -
                   G'(pastecart w0 t) (pastecart h (vec 0))` ONORM) THEN
      ANTS_TAC THENL
       [MATCH_MP_TAC LINEAR_COMPOSE_SUB THEN CONJ_TAC THEN
        MATCH_MP_TAC NSPA_LINEAR_PASTECART_0 THEN ASM_SIMP_TAC[ETA_AX];
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
        X_GEN_TAC `h:real^M` THEN BETA_TAC THEN ASM_SIMP_TAC[]]];
    DISCH_THEN(MP_TAC o SPECL [`y:real^M`; `w0:real^M`]) THEN
    REWRITE_TAC[ENDS_IN_SEGMENT] THEN
    SUBGOAL_THEN `pastecart (y - w0:real^M) (vec 0:real^P) =
                  pastecart y (vec 0) - pastecart w0 (vec 0)` SUBST1_TAC THENL
     [REWRITE_TAC[PASTECART_SUB; VECTOR_SUB_REFL]; ALL_TAC] THEN
    ASM_SIMP_TAC[LINEAR_SUB] THEN
    MATCH_MP_TAC(REAL_ARITH `a = b ==> a <= c ==> b <= c`) THEN
    AP_TERM_TAC THEN VECTOR_ARITH_TAC]);;

(* Linearity of an integral of linear maps.                                 *)
let NSPA_LINEAR_INTEGRAL = prove
 (`!(A:real^P->real^M->real^N) s.
     (!t. t IN s ==> linear(A t)) /\ (!h. (\t. A t h) integrable_on s)
     ==> linear (\h. integral s (\t. A t h))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[linear] THEN CONJ_TAC THEN
  REPEAT GEN_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `integral s (\t. (A:real^P->real^M->real^N) t x + A t y)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRAL_EQ THEN ASM_SIMP_TAC[LINEAR_ADD];
      MATCH_MP_TAC INTEGRAL_ADD THEN ASM_REWRITE_TAC[]];
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `integral s (\t. c % (A:real^P->real^M->real^N) t x)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRAL_EQ THEN ASM_SIMP_TAC[LINEAR_CMUL];
      MATCH_MP_TAC INTEGRAL_CMUL THEN ASM_REWRITE_TAC[]]]);;

(* Provenance: LEIBNIZ_ARITH of ns_periodic_uniq.ml.                        *)
let NSPA_ARITH = prove
 (`!e n C. &0 < e /\ &0 <= n /\ &0 <= C ==> (e / (C + &1) * n) * C <= e * n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(e / (C + &1) * n) * C = e * n - (e * n) / (C + &1)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `&0 <= C` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= y ==> x - y <= x`) THEN
  MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]);;


(* ------------------------------------------------------------------------- *)
(* Differentiation under the integral sign, parameter w in real^M:          *)
(* d/dw int_[a,b] G(w, t) dt = int_[a,b] G'(w, t)(h, 0) dt.                  *)
(* ------------------------------------------------------------------------- *)

let NSPA_HAS_DERIVATIVE_PARAM_INTEGRAL = prove
 (`!(G:real^(M,P)finite_sum->real^N) G' W (w0:real^M) a b.
     open W /\
     (!z. z IN W ==> (G has_derivative G' z) (at z)) /\
     (!k. (\z. G' z k) continuous_on W) /\
     (!t. t IN interval[a,b] ==> pastecart w0 t IN W)
     ==> ((\w. integral (interval[a,b]) (\t. G(pastecart w t))) has_derivative
          (\h. integral (interval[a,b])
                 (\t. G' (pastecart w0 t) (pastecart h (vec 0))))) (at w0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`W:real^(M,P)finite_sum->bool`; `w0:real^M`;
                 `interval[a:real^P,b]`] NSPA_TUBE) THEN
  ASM_REWRITE_TAC[COMPACT_INTERVAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!z. z IN W
        ==> linear((G':real^(M,P)finite_sum->real^(M,P)finite_sum->real^N) z)`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[has_derivative]; ALL_TAC] THEN
  SUBGOAL_THEN `(G:real^(M,P)finite_sum->real^N) continuous_on W`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
    ASM_MESON_TAC[differentiable; DIFFERENTIABLE_IMP_CONTINUOUS_AT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN cball(w0,r)
        ==> (\t. (G:real^(M,P)finite_sum->real^N)(pastecart w t))
            integrable_on interval[a,b]`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC NSPA_SLICE_CONTINUOUS_ON THEN
    EXISTS_TAC `W:real^(M,P)finite_sum->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. (\t. (G':real^(M,P)finite_sum->real^(M,P)finite_sum->real^N)
              (pastecart w0 t) k) integrable_on interval[a,b]`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MP_TAC(ISPECL
     [`\z. (G':real^(M,P)finite_sum->real^(M,P)finite_sum->real^N) z k`;
      `W:real^(M,P)finite_sum->bool`; `w0:real^M`;
      `interval[a:real^P,b]`] NSPA_SLICE_CONTINUOUS_ON) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. vectorize(matrix
           ((G':real^(M,P)finite_sum->real^(M,P)finite_sum->real^N) z)))
    continuous_on W`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM CONTINUOUS_ON_MATRIX_VECTORIZE] THEN
    X_GEN_TAC `v:real^(M,P)finite_sum` THEN
    MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
    EXISTS_TAC
     `\z. (G':real^(M,P)finite_sum->real^(M,P)finite_sum->real^N) z v` THEN
    ASM_SIMP_TAC[MATRIX_WORKS];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\z. vectorize(matrix
           ((G':real^(M,P)finite_sum->real^(M,P)finite_sum->real^N) z))`;
    `cball(w0:real^M,r) PCROSS interval[a:real^P,b]`]
   COMPACT_UNIFORMLY_CONTINUOUS) THEN
  ANTS_TAC THENL
   [SIMP_TAC[COMPACT_PCROSS; COMPACT_CBALL; COMPACT_INTERVAL] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `W:real^(M,P)finite_sum->bool` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_PASTECART; PASTECART_IN_PCROSS] THEN
    ASM_MESON_TAC[];
    REWRITE_TAC[uniformly_continuous_on] THEN DISCH_THEN(LABEL_TAC "uc")] THEN
  REWRITE_TAC[HAS_DERIVATIVE_AT_ALT] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL
     [`\t:real^P h:real^M.
         (G':real^(M,P)finite_sum->real^(M,P)finite_sum->real^N)
         (pastecart w0 t) (pastecart h (vec 0))`;
      `interval[a:real^P,b]`] NSPA_LINEAR_INTEGRAL) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NSPA_LINEAR_PASTECART_0 THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  ABBREV_TAC `C = content(interval[a:real^P,b])` THEN
  SUBGOAL_THEN `&0 <= C` ASSUME_TAC THENL
   [EXPAND_TAC "C" THEN REWRITE_TAC[CONTENT_POS_LE]; ALL_TAC] THEN
  REMOVE_THEN "uc" (MP_TAC o SPEC `e / (C + &1)`) THEN
  ANTS_TAC THENL [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ucd"))) THEN
  EXISTS_TAC `min d r` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  X_GEN_TAC `y:real^M` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(y:real^M) IN cball(w0,r) /\ w0 IN cball(w0,r)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_CBALL; dist] THEN
    UNDISCH_TAC `norm(y - w0:real^M) < r` THEN CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN segment[w0:real^M,y] ==> dist(x,w0) < d /\ x IN cball(w0,r)`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`w0:real^M`; `y:real^M`; `x:real^M`]
      DIST_IN_CLOSED_SEGMENT) THEN
    ASM_REWRITE_TAC[IN_CBALL] THEN
    UNDISCH_TAC `norm(y - w0:real^M) < d` THEN
    UNDISCH_TAC `norm(y - w0:real^M) < r` THEN
    REWRITE_TAC[dist] THEN CONV_TAC NORM_ARITH;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. t IN interval[a,b]
        ==> norm((G:real^(M,P)finite_sum->real^N)(pastecart y t) -
                 G(pastecart w0 t) -
                 (G':real^(M,P)finite_sum->real^(M,P)finite_sum->real^N)
                 (pastecart w0 t) (pastecart (y - w0) (vec 0)))
            <= e / (C + &1) * norm(y - w0:real^M)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real^P` THEN DISCH_TAC THEN
    MATCH_MP_TAC NSPA_MVT_STEP THEN CONJ_TAC THENL
     [X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
      SUBGOAL_THEN `pastecart (x:real^M) (t:real^P) IN W` ASSUME_TAC THENL
       [ASM_MESON_TAC[]; ASM_SIMP_TAC[]];
      MAP_EVERY X_GEN_TAC [`x:real^M`; `h:real^M`] THEN DISCH_TAC THEN
      SUBGOAL_THEN `dist(x:real^M,w0) < d /\ x IN cball(w0,r)`
      STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `pastecart (x:real^M) (t:real^P) IN W /\
                    pastecart (w0:real^M) (t:real^P) IN W`
      STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC
       `norm(vectorize(matrix
               ((G':real^(M,P)finite_sum->real^(M,P)finite_sum->real^N)
                (pastecart x t))) -
             vectorize(matrix(G'(pastecart w0 t)))) * norm(h:real^M)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NSPA_VECTORIZE_BOUND THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
        MATCH_MP_TAC REAL_LT_IMP_LE THEN REWRITE_TAC[GSYM dist] THEN
        USE_THEN "ucd" (MP_TAC o SPECL [`pastecart (w0:real^M) (t:real^P)`;
                                         `pastecart (x:real^M) (t:real^P)`]) THEN
        REWRITE_TAC[PASTECART_IN_PCROSS; DIST_PASTECART_CANCEL] THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\t. (G:real^(M,P)finite_sum->real^N)(pastecart y t) - G(pastecart w0 t) -
         (G':real^(M,P)finite_sum->real^(M,P)finite_sum->real^N)
         (pastecart w0 t) (pastecart (y - w0:real^M) (vec 0))`;
    `a:real^P`; `b:real^P`;
    `integral (interval[a,b])
       (\t. (G:real^(M,P)finite_sum->real^N)(pastecart y t)) -
     integral (interval[a,b]) (\t. G(pastecart w0 t)) -
     integral (interval[a,b])
       (\t. (G':real^(M,P)finite_sum->real^(M,P)finite_sum->real^N)
            (pastecart w0 t) (pastecart (y - w0:real^M) (vec 0)))`;
    `e / (C + &1) * norm(y - w0:real^M)`] HAS_INTEGRAL_BOUND) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC HAS_INTEGRAL_SUB THEN CONJ_TAC THENL
       [MATCH_MP_TAC HAS_INTEGRAL_SUB THEN CONJ_TAC THEN
        MATCH_MP_TAC INTEGRABLE_INTEGRAL THEN ASM_SIMP_TAC[];
        MATCH_MP_TAC INTEGRABLE_INTEGRAL THEN ASM_REWRITE_TAC[]];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  MATCH_MP_TAC NSPA_ARITH THEN ASM_REWRITE_TAC[NORM_POS_LE]);;


(* ------------------------------------------------------------------------- *)
(* Smoothness of parameter integrals of smooth integrands (all orders), and  *)
(* partial derivatives as integrals of the partials of the slices.          *)
(* ------------------------------------------------------------------------- *)

let NSPA_SMOOTH_HAS_DERIVATIVE_PARAM = prove
 (`!V W (a:real^P) b (G:real^(M,P)finite_sum->real^N) (w0:real^M).
     open W /\ smooth_map_on W G /\
     (!w t. w IN V /\ t IN interval[a,b] ==> pastecart w t IN W) /\ w0 IN V
     ==> ((\w. integral (interval[a,b]) (\t. G(pastecart w t))) has_derivative
          (\h. integral (interval[a,b])
                 (\t. frechet_derivative G (at (pastecart w0 t))
                        (pastecart h (vec 0)))))
         (at w0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`G:real^(M,P)finite_sum->real^N`;
                 `\z. frechet_derivative (G:real^(M,P)finite_sum->real^N) (at z)`;
                 `W:real^(M,P)finite_sum->bool`; `w0:real^M`;
                 `a:real^P`; `b:real^P`]
         NSPA_HAS_DERIVATIVE_PARAM_INTEGRAL) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_HAS_DERIVATIVE THEN ASM_REWRITE_TAC[];
    GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[]]);;

let NSPA_PARAM_INTEGRAL_CD = prove
 (`!n (V:real^M->bool) (W:real^(M,P)finite_sum->bool) (a:real^P) b
     (G:real^(M,P)finite_sum->real^N).
     open V /\ open W /\ smooth_map_on W G /\
     (!w t. w IN V /\ t IN interval[a,b] ==> pastecart w t IN W)
     ==> continuously_differentiable n V
           (\w. integral (interval[a,b]) (\t. G(pastecart w t)))`,
  INDUCT_TAC THEN REPEAT STRIP_TAC THENL
   [REWRITE_TAC[CONTINUOUSLY_DIFFERENTIABLE_0] THEN
    MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
    X_GEN_TAC `w0:real^M` THEN DISCH_TAC THEN
    MATCH_MP_TAC DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
    REWRITE_TAC[differentiable] THEN
    EXISTS_TAC `\h. integral (interval[a:real^P,b])
                 (\t. frechet_derivative (G:real^(M,P)finite_sum->real^N)
                        (at (pastecart w0 t)) (pastecart (h:real^M) (vec 0)))` THEN
    MATCH_MP_TAC NSPA_SMOOTH_HAS_DERIVATIVE_PARAM THEN
    EXISTS_TAC `V:real^M->bool` THEN
    EXISTS_TAC `W:real^(M,P)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_WITHIN_OPEN] THEN
    EXISTS_TAC `\w:real^M h:real^M. integral (interval[a:real^P,b])
                 (\t. frechet_derivative (G:real^(M,P)finite_sum->real^N)
                        (at (pastecart w t)) (pastecart h (vec 0)))` THEN
    CONJ_TAC THENL
     [X_GEN_TAC `w0:real^M` THEN DISCH_TAC THEN BETA_TAC THEN
      MATCH_MP_TAC NSPA_SMOOTH_HAS_DERIVATIVE_PARAM THEN
      EXISTS_TAC `V:real^M->bool` THEN
      EXISTS_TAC `W:real^(M,P)finite_sum->bool` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `h:real^M` THEN BETA_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL
        [`V:real^M->bool`; `W:real^(M,P)finite_sum->bool`;
         `a:real^P`; `b:real^P`;
         `\z. frechet_derivative (G:real^(M,P)finite_sum->real^N) (at z)
                (pastecart (h:real^M) (vec 0:real^P))`]) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_FRECHET_DERIVATIVE]]]);;

let NSPA_SLICE_FRECHET = prove
 (`!W (G:real^(M,P)finite_sum->real^N) (w:real^M) (t:real^P).
     open W /\ smooth_map_on W G /\ pastecart w t IN W
     ==> frechet_derivative (\w. G(pastecart w t)) (at w) =
         (\h. frechet_derivative G (at (pastecart w t)) (pastecart h (vec 0)))`,
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC FRECHET_DERIVATIVE_AT THEN
  MATCH_MP_TAC NSPA_SLICE_HAS_DERIVATIVE THEN
  ASM_MESON_TAC[SMOOTH_MAP_ON_HAS_DERIVATIVE]);;

(* Generic target: smooth parameter integrals over a box [a,b] in real^P.   *)
let NS_PARAM_INTEGRAL_SMOOTH = prove
 (`!V W (a:real^P) b (G:real^(M,P)finite_sum->real^N).
     open V /\ open W /\ smooth_map_on W G /\
     (!w t. w IN V /\ t IN interval[a,b] ==> pastecart w t IN W)
     ==> smooth_map_on V (\w. integral (interval[a,b]) (\t. G(pastecart w t))) /\
         !w i. w IN V
               ==> partial_derivative i
                     (\w. integral (interval[a,b]) (\t. G(pastecart w t))) w =
                   integral (interval[a,b])
                     (\t. partial_derivative i (\w. G(pastecart w t)) w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
    MATCH_MP_TAC NSPA_PARAM_INTEGRAL_CD THEN
    EXISTS_TAC `W:real^(M,P)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`w:real^M`; `i:num`] THEN DISCH_TAC THEN
    REWRITE_TAC[partial_derivative] THEN
    MP_TAC(ISPECL [`V:real^M->bool`; `W:real^(M,P)finite_sum->bool`;
                   `a:real^P`; `b:real^P`;
                   `G:real^(M,P)finite_sum->real^N`; `w:real^M`]
           NSPA_SMOOTH_HAS_DERIVATIVE_PARAM) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT) THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `t:real^P` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`W:real^(M,P)finite_sum->bool`;
                   `G:real^(M,P)finite_sum->real^N`;
                   `w:real^M`; `t:real^P`] NSPA_SLICE_FRECHET) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]]);;

(* real_integral over real_interval[a,b] versus integral over interval.    *)
let NSPA_REAL_INTEGRAL_LIFT = prove
 (`!(g:real^1->real^1) a b.
     g continuous_on interval[lift a,lift b]
     ==> lift(real_integral (real_interval[a,b]) (\s. drop(g(lift s)))) =
         integral (interval[lift a,lift b]) g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\s. drop((g:real^1->real^1)(lift s))) real_integrable_on real_interval[a,b]`
  ASSUME_TAC THENL
   [REWRITE_TAC[REAL_INTEGRABLE_ON; IMAGE_LIFT_REAL_INTERVAL; o_DEF;
                LIFT_DROP; ETA_AX] THEN
    MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[REAL_INTEGRAL; LIFT_DROP; IMAGE_LIFT_REAL_INTERVAL; o_DEF;
                 ETA_AX]]);;

(* The real-valued form, integration variable s in real_interval[a,b].     *)
let NS_PARAM_REAL_INTEGRAL_SMOOTH = prove
 (`!V W a b (G:real^(M,1)finite_sum->real^1).
     open V /\ open W /\ smooth_map_on W G /\
     (!w s. w IN V /\ s IN real_interval[a,b] ==> pastecart w (lift s) IN W)
     ==> smooth_map_on V
           (\w. lift(real_integral (real_interval[a,b])
                       (\s. drop(G(pastecart w (lift s)))))) /\
         !w i. w IN V
               ==> partial_derivative i
                     (\w. lift(real_integral (real_interval[a,b])
                                (\s. drop(G(pastecart w (lift s)))))) w =
                   lift(real_integral (real_interval[a,b])
                          (\s. drop(partial_derivative i
                                      (\w. G(pastecart w (lift s))) w)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!w t. w IN V /\ t IN interval[lift a,lift b]
          ==> pastecart (w:real^M) t IN (W:real^(M,1)finite_sum->bool)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FORALL_LIFT; IN_INTERVAL_1; LIFT_DROP] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_REAL_INTERVAL]) THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`V:real^M->bool`; `W:real^(M,1)finite_sum->bool`;
                 `lift a`; `lift b`; `G:real^(M,1)finite_sum->real^1`]
         NS_PARAM_INTEGRAL_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(G:real^(M,1)finite_sum->real^1) continuous_on W` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN V
        ==> lift(real_integral (real_interval[a,b])
                   (\s. drop((G:real^(M,1)finite_sum->real^1)
                               (pastecart (w:real^M) (lift s))))) =
            integral (interval[lift a,lift b]) (\t. G(pastecart w t))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\t. (G:real^(M,1)finite_sum->real^1) (pastecart (w:real^M) t)`;
                   `a:real`; `b:real`] NSPA_REAL_INTEGRAL_LIFT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC NSPA_SLICE_CONTINUOUS_ON THEN
    EXISTS_TAC `W:real^(M,1)finite_sum->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `\w. integral (interval[lift a,lift b])
                      (\t. (G:real^(M,1)finite_sum->real^1)
                             (pastecart (w:real^M) t))` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`w:real^M`; `i:num`] THEN DISCH_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC
   `partial_derivative i
      (\w. integral (interval[lift a,lift b])
             (\t. (G:real^(M,1)finite_sum->real^1)
                    (pastecart (w:real^M) t))) w` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `V:real^M->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`\t. partial_derivative i
                        (\w. (G:real^(M,1)finite_sum->real^1)
                               (pastecart (w:real^M) t)) w`;
                 `a:real`; `b:real`] NSPA_REAL_INTEGRAL_LIFT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
  EXISTS_TAC `\t. frechet_derivative (G:real^(M,1)finite_sum->real^1)
                    (at (pastecart (w:real^M) t)) (pastecart (basis i) (vec 0))` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
    REWRITE_TAC[partial_derivative] THEN
    MP_TAC(ISPECL [`W:real^(M,1)finite_sum->bool`;
                   `G:real^(M,1)finite_sum->real^1`;
                   `w:real^M`; `t:real^1`] NSPA_SLICE_FRECHET) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    MP_TAC(ISPECL [`\z. frechet_derivative (G:real^(M,1)finite_sum->real^1) (at z)
                          (pastecart (basis i) (vec 0))`;
                   `W:real^(M,1)finite_sum->bool`; `w:real^M`;
                   `interval[lift a,lift b]`] NSPA_SLICE_CONTINUOUS_ON) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* Application: weighted radial averages int_0^1 s^k U(s X, eta) ds, the     *)
(* radial average ns_avg (k = 0) and its partial derivatives.               *)
(* ------------------------------------------------------------------------- *)

let NSPA_SMOOTH_LINEAR = prove
 (`!s (f:real^M->real^N). open s /\ linear f ==> smooth_map_on s f`,
  SIMP_TAC[smooth_map_on; CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN]);;

(* The radial map (w, s) |-> (s w1, w2) on real^(2,1)finite_sum.            *)
let NSPA_RADIAL_MAP_SMOOTH = prove
 (`smooth_map_on (:real^(2,1)finite_sum)
     (\z. vector[drop(sndcart z) * fstcart z$1; fstcart z$2]:real^2)`,
  MP_TAC(ISPECL [`(:real^(2,1)finite_sum)`;
                 `\z:real^(2,1)finite_sum.
                    vector[drop(sndcart z) * fstcart z$1; fstcart z$2]:real^2`]
         SMOOTH_MAP_ON_COMPONENTWISE) THEN
  REWRITE_TAC[OPEN_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIMINDEX_2; FORALL_2; VECTOR_2] THEN
  SUBGOAL_THEN
   `smooth_map_on (:real^(2,1)finite_sum) (\z. lift(fstcart z$1)) /\
    smooth_map_on (:real^(2,1)finite_sum) (\z. lift(fstcart z$2))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN
    SIMP_TAC[OPEN_UNIV; NSPA_SMOOTH_LINEAR; LINEAR_FSTCART];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN
   `(\z:real^(2,1)finite_sum. lift(drop(sndcart z) * fstcart z$1)) =
    (\z. lift(drop(sndcart z) * drop(lift(fstcart z$1))))`
  SUBST1_TAC THENL [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_MUL THEN
  ASM_SIMP_TAC[OPEN_UNIV; NSPA_SMOOTH_LINEAR; LINEAR_SNDCART]);;

(* The integrand (w, s) |-> s^k U(s w1, w2) and its open domain.            *)
let NSPA_AVG_POW_PARAM = prove
 (`!V (U:real^2->real^1) k.
     open V /\ smooth_map_on V U
     ==> open {z:real^(2,1)finite_sum |
               vector[drop(sndcart z) * fstcart z$1; fstcart z$2]:real^2 IN V} /\
         smooth_map_on
           {z:real^(2,1)finite_sum |
            vector[drop(sndcart z) * fstcart z$1; fstcart z$2]:real^2 IN V}
           (\z. lift(drop(sndcart z) pow k *
                     drop(U(vector[drop(sndcart z) * fstcart z$1; fstcart z$2]))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `p /\ (p ==> q) ==> p /\ q`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`\z:real^(2,1)finite_sum.
                      vector[drop(sndcart z) * fstcart z$1; fstcart z$2]:real^2`;
                   `V:real^2->bool`] CONTINUOUS_OPEN_PREIMAGE_UNIV) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(MATCH_MP SMOOTH_MAP_ON_CONTINUOUS_ON NSPA_RADIAL_MAP_SMOOTH) THEN
    SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV];
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `(\z:real^(2,1)finite_sum.
       lift(drop(sndcart z) pow k *
            drop((U:real^2->real^1)
                   (vector[drop(sndcart z) * fstcart z$1; fstcart z$2])))) =
    (\z. lift(drop(lift(drop(sndcart z) pow k)) *
              drop((U o (\z:real^(2,1)finite_sum.
                            vector[drop(sndcart z) * fstcart z$1;
                                   fstcart z$2]:real^2)) z)))`
  SUBST1_TAC THENL [REWRITE_TAC[LIFT_DROP; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_POW THEN
    ASM_SIMP_TAC[NSPA_SMOOTH_LINEAR; LINEAR_SNDCART];
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
    EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
      EXISTS_TAC `(:real^(2,1)finite_sum)` THEN
      REWRITE_TAC[SUBSET_UNIV; NSPA_RADIAL_MAP_SMOOTH]]]);;

(* Partials of a slice w |-> c U(s w1, w2).                                  *)
let NSPA_SCALED_SLICE_PARTIALS = prove
 (`!(U:real^2->real^1) c s (w:real^2).
     U differentiable at (vector[s * w$1; w$2])
     ==> drop(partial_derivative 1
                (\w. lift(c * drop(U(vector[s * w$1; w$2])))) w) =
         c * s * drop(partial_derivative 1 U (vector[s * w$1; w$2])) /\
         drop(partial_derivative 2
                (\w. lift(c * drop(U(vector[s * w$1; w$2])))) w) =
         c * drop(partial_derivative 2 U (vector[s * w$1; w$2]))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `linear (\w:real^2. vector[s * w$1; w$2]:real^2)` ASSUME_TAC THENL
   [REWRITE_TAC[linear; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
                VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `linear(frechet_derivative (U:real^2->real^1)
             (at (vector[s * (w:real^2)$1; w$2])))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[FRECHET_DERIVATIVE_WORKS; has_derivative]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\w:real^2. lift(c * drop((U:real^2->real^1)(vector[s * w$1; w$2])))) =
    (\w. c % (U o (\w:real^2. vector[s * w$1; w$2]:real^2)) w)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_CMUL; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((U:real^2->real^1) o (\w:real^2. vector[s * w$1; w$2]:real^2)) differentiable at w`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN
    ASM_SIMP_TAC[DIFFERENTIABLE_LINEAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. partial_derivative i
          (\w. c % (U o (\w:real^2. vector[s * w$1; w$2]:real^2)) w) w =
        c % frechet_derivative (U:real^2->real^1) (at (vector[s * w$1; w$2]))
              (vector[s * (basis i:real^2)$1; (basis i:real^2)$2])`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CMUL; ETA_AX] THEN
    AP_TERM_TAC THEN
    MP_TAC(ISPECL [`i:num`; `\w:real^2. vector[s * w$1; w$2]:real^2`;
                   `U:real^2->real^1`; `w:real^2`] PARTIAL_DERIVATIVE_CHAIN) THEN
    ASM_SIMP_TAC[DIFFERENTIABLE_LINEAR; PARTIAL_DERIVATIVE_LINEAR];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `vector[s * (basis 1:real^2)$1; (basis 1:real^2)$2]:real^2 = s % basis 1 /\
    vector[s * (basis 2:real^2)$1; (basis 2:real^2)$2]:real^2 = basis 2`
  (fun th -> REWRITE_TAC[th]) THENL
   [SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_MUL_COMPONENT;
             BASIS_COMPONENT; ARITH] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[LINEAR_CMUL; DROP_CMUL; partial_derivative]);;

(* Weighted radial averages: smooth, partials are averages of partials.     *)
let NS_AVG_POW_SMOOTH = prove
 (`!V (U:real^2->real^1) k.
     open V /\ smooth_map_on V U /\
     (!w s. w IN V /\ s IN real_interval[&0,&1]
            ==> vector[s * w$1; w$2]:real^2 IN V)
     ==> smooth_map_on V
           (\w. lift(real_integral (real_interval[&0,&1])
                       (\s. s pow k * ns_pv U (s * w$1) (w$2)))) /\
         !w. w IN V
             ==> drop(partial_derivative 1
                   (\w. lift(real_integral (real_interval[&0,&1])
                              (\s. s pow k * ns_pv U (s * w$1) (w$2)))) w) =
                 real_integral (real_interval[&0,&1])
                   (\s. s pow (k + 1) * ns_pX U (s * w$1) (w$2)) /\
                 drop(partial_derivative 2
                   (\w. lift(real_integral (real_interval[&0,&1])
                              (\s. s pow k * ns_pv U (s * w$1) (w$2)))) w) =
                 real_integral (real_interval[&0,&1])
                   (\s. s pow k * ns_peta U (s * w$1) (w$2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `U:real^2->real^1`; `k:num`]
         NSPA_AVG_POW_PARAM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`V:real^2->bool`;
    `{z:real^(2,1)finite_sum |
      vector[drop(sndcart z) * fstcart z$1; fstcart z$2]:real^2 IN V}`;
    `&0`; `&1`;
    `\z:real^(2,1)finite_sum.
       lift(drop(sndcart z) pow k *
            drop((U:real^2->real^1)
                   (vector[drop(sndcart z) * fstcart z$1; fstcart z$2])))`]
   NS_PARAM_REAL_INTEGRAL_SMOOTH) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART; SNDCART_PASTECART;
                  LIFT_DROP] THEN
  REWRITE_TAC[ns_pv; ns_pX; ns_peta] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pd")) THEN
  ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[LIFT_DROP] THEN
  CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_EQ THEN
  X_GEN_TAC `s:real` THEN DISCH_TAC THEN BETA_TAC THEN
  MP_TAC(ISPECL [`U:real^2->real^1`; `(s:real) pow k`; `s:real`; `w:real^2`]
         NSPA_SCALED_SLICE_PARTIALS) THEN
  (ANTS_TAC THENL
    [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
     EXISTS_TAC `V:real^2->bool` THEN ASM_SIMP_TAC[];
     DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
     REWRITE_TAC[REAL_POW_ADD; REAL_POW_1; REAL_MUL_ASSOC]]));;

(* Target: the radial average is smooth across the axis.                    *)
let NS_AVG_SMOOTH = prove
 (`!V (U:real^2->real^1).
     open V /\ smooth_map_on V U /\
     (!w s. w IN V /\ s IN real_interval[&0,&1]
            ==> vector[s * w$1; w$2]:real^2 IN V)
     ==> smooth_map_on V (\w. lift(ns_avg U (w$1) (w$2)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `U:real^2->real^1`; `0`]
         NS_AVG_POW_SMOOTH) THEN
  ASM_REWRITE_TAC[real_pow; REAL_MUL_LID; GSYM ns_avg] THEN SIMP_TAC[]);;

(* Target: its partial derivatives.                                         *)
let NS_AVG_PARTIALS = prove
 (`!V (U:real^2->real^1) w.
     open V /\ smooth_map_on V U /\
     (!w s. w IN V /\ s IN real_interval[&0,&1]
            ==> vector[s * w$1; w$2]:real^2 IN V) /\
     w IN V
     ==> drop(partial_derivative 2 (\w. lift(ns_avg U (w$1) (w$2))) w) =
           ns_avg_eta U (w$1) (w$2) /\
         drop(partial_derivative 1 (\w. lift(ns_avg U (w$1) (w$2))) w) =
           real_integral (real_interval[&0,&1])
             (\s. s * ns_pX U (s * w$1) (w$2))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `U:real^2->real^1`; `0`]
         NS_AVG_POW_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `w:real^2` o CONJUNCT2) THEN
  ASM_REWRITE_TAC[real_pow; REAL_MUL_LID; ADD_CLAUSES; REAL_POW_1;
                  GSYM ns_avg; GSYM ns_avg_eta] THEN
  SIMP_TAC[]);;

(* The eta-average is the average of the eta-partial, hence smooth too.     *)
let NS_AVG_ETA_EQ = prove
 (`!(U:real^2->real^1) X eta.
     ns_avg_eta U X eta = ns_avg (partial_derivative 2 U) X eta`,
  REWRITE_TAC[ns_avg_eta; ns_avg; ns_peta; ns_pv]);;

let NS_AVG_ETA_SMOOTH = prove
 (`!V (U:real^2->real^1).
     open V /\ smooth_map_on V U /\
     (!w s. w IN V /\ s IN real_interval[&0,&1]
            ==> vector[s * w$1; w$2]:real^2 IN V)
     ==> smooth_map_on V (\w. lift(ns_avg_eta U (w$1) (w$2)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_AVG_ETA_EQ] THEN
  MATCH_MP_TAC NS_AVG_SMOOTH THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]);;


(* ------------------------------------------------------------------------- *)
(* Moments: the oriented primitive X A_X(g) = int_0^X g(x, eta) dx is smooth *)
(* on V (across X = 0), d_X of it is g, d_eta of it is X A_X(g_eta), and for *)
(* X >= 0 it is the integral over [0, X] used by ns_momM ... ns_momCp.      *)
(* ------------------------------------------------------------------------- *)

(* Derivative along the ray s |-> (s a, b).                                 *)
let NSPA_RAY_DERIV = prove
 (`!(g:real^2->real^1) a b s.
     g differentiable at (vector[s * a; b])
     ==> ((\s. drop(g(vector[s * a; b]))) has_real_derivative
          (a * drop(partial_derivative 1 g (vector[s * a; b])))) (atreal s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `linear(frechet_derivative (g:real^2->real^1) (at (vector[s * a; b])))`
  ASSUME_TAC THENL
   [ASM_MESON_TAC[FRECHET_DERIVATIVE_WORKS; has_derivative]; ALL_TAC] THEN
  REWRITE_TAC[HAS_REAL_VECTOR_DERIVATIVE_AT; has_vector_derivative] THEN
  SUBGOAL_THEN
   `(lift o (\s. drop((g:real^2->real^1)(vector[s * a; b]))) o drop) =
    g o (\t:real^1. vector[&0; b] + drop t % vector[a; &0]:real^2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP] THEN X_GEN_TAC `t:real^1` THEN
    AP_TERM_TAC THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\h:real^1. drop h %
        lift(a * drop(partial_derivative 1 (g:real^2->real^1)
                        (vector[s * a; b])))) =
    frechet_derivative g (at (vector[s * a; b])) o
    (\d:real^1. drop d % (vector[a; &0]:real^2))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `vector[a; &0]:real^2 = a % basis 1` SUBST1_TAC THENL
     [SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_MUL_COMPONENT;
               BASIS_COMPONENT; ARITH] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[FUN_EQ_THM; o_THM; LINEAR_CMUL; partial_derivative; LIFT_CMUL;
                 LIFT_DROP];
    ALL_TAC] THEN
  MATCH_MP_TAC DIFF_CHAIN_AT THEN
  REWRITE_TAC[HAS_DERIVATIVE_LINE_PARAM; LIFT_DROP] THEN
  SUBGOAL_THEN `vector[&0; b] + s % vector[a; &0]:real^2 = vector[s * a; b]`
  SUBST1_TAC THENL
   [REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT] THEN REAL_ARITH_TAC;
    ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS]]);;

(* Fundamental theorem of calculus for s |-> s g(s a, b) on [0,1].          *)
let NSPA_RAY_FTC = prove
 (`!(g:real^2->real^1) a b.
     (!s. s IN real_interval[&0,&1] ==> g differentiable at (vector[s * a; b]))
     ==> ((\s. a * (s * drop(partial_derivative 1 g (vector[s * a; b]))) +
               drop(g(vector[s * a; b])))
          has_real_integral drop(g(vector[a; b]))) (real_interval[&0,&1])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\s. s * drop((g:real^2->real^1)(vector[s * a; b]))`;
    `\s. a * (s * drop(partial_derivative 1 (g:real^2->real^1)
                         (vector[s * a; b]))) +
         drop(g(vector[s * a; b]))`;
    `&0`; `&1`] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  REWRITE_TAC[REAL_POS] THEN ANTS_TAC THENL
   [X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    SUBGOAL_THEN
     `a * (s * drop(partial_derivative 1 (g:real^2->real^1)
                      (vector[s * a; b]))) +
      drop(g(vector[s * a; b])) =
      s * (a * drop(partial_derivative 1 g (vector[s * a; b]))) +
      &1 * drop(g(vector[s * a; b]))` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\s:real. s`; `&1`; `\s. drop((g:real^2->real^1)(vector[s * a; b]))`;
      `a * drop(partial_derivative 1 (g:real^2->real^1) (vector[s * a; b]))`;
      `s:real`] HAS_REAL_DERIVATIVE_MUL_ATREAL) THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_ID] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC NSPA_RAY_DERIV THEN ASM_SIMP_TAC[];
    REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_LID; REAL_SUB_RZERO]]);;

(* Continuity and integrability along the ray.                              *)
let NSPA_RAY_CONTINUOUS = prove
 (`!V (U:real^2->real^1) a b.
     U continuous_on V /\
     (!s. s IN real_interval[&0,&1] ==> vector[s * a; b]:real^2 IN V)
     ==> (\s. drop(U(vector[s * a; b]))) real_continuous_on real_interval[&0,&1]`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[REAL_CONTINUOUS_ON; IMAGE_LIFT_REAL_INTERVAL] THEN
  SUBGOAL_THEN
   `(lift o (\s. drop((U:real^2->real^1)(vector[s * a; b]))) o drop) =
    U o (\t:real^1. vector[&0; b] + drop t % vector[a; &0]:real^2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP] THEN X_GEN_TAC `t:real^1` THEN
    AP_TERM_TAC THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_ADD THEN REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
    MATCH_MP_TAC CONTINUOUS_ON_VMUL THEN
    REWRITE_TAC[o_DEF; LIFT_DROP; CONTINUOUS_ON_ID];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_LIFT; IN_INTERVAL_1;
                    LIFT_DROP] THEN
    X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `vector[&0; b] + s % vector[a; &0]:real^2 = vector[s * a; b]`
    SUBST1_TAC THENL
     [REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
                  VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
      REAL_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL]]]);;

let NSPA_RAY_INTEGRABLE = prove
 (`!V (U:real^2->real^1) a b.
     U continuous_on V /\
     (!s. s IN real_interval[&0,&1] ==> vector[s * a; b]:real^2 IN V)
     ==> (\s. ns_pv U (s * a) b) real_integrable_on real_interval[&0,&1]`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pv] THEN
  MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
  MATCH_MP_TAC NSPA_RAY_CONTINUOUS THEN
  EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[]);;

(* a int_0^1 s g_X(s a, b) ds + int_0^1 g(s a, b) ds = g(a, b).            *)
let NSPA_RAY_IDENTITY = prove
 (`!V (g:real^2->real^1) a b.
     open V /\ smooth_map_on V g /\
     (!s. s IN real_interval[&0,&1] ==> vector[s * a; b]:real^2 IN V)
     ==> a * real_integral (real_interval[&0,&1])
               (\s. s * ns_pX g (s * a) b) +
         real_integral (real_interval[&0,&1]) (\s. ns_pv g (s * a) b) =
         ns_pv g a b`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\s. ns_pv (g:real^2->real^1) (s * a) b)
      real_integrable_on real_interval[&0,&1] /\
    (\s. s * ns_pX (g:real^2->real^1) (s * a) b)
      real_integrable_on real_interval[&0,&1]`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NSPA_RAY_INTEGRABLE THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON];
      MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN
      REWRITE_TAC[REAL_CONTINUOUS_ON_ID; ns_pX] THEN
      MATCH_MP_TAC NSPA_RAY_CONTINUOUS THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON;
                   SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_UNIQUE THEN
  EXISTS_TAC `\s. a * (s * ns_pX (g:real^2->real^1) (s * a) b) +
                  ns_pv g (s * a) b` THEN
  EXISTS_TAC `real_interval[&0,&1]` THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_REAL_INTEGRAL_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_REAL_INTEGRAL_LMUL THEN
      MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[ns_pv; ns_pX] THEN MATCH_MP_TAC NSPA_RAY_FTC THEN
    X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `V:real^2->bool` THEN ASM_SIMP_TAC[]]);;

(* Change of variables x = s X for X >= 0.                                  *)
let NSPA_AVG_STRETCH = prove
 (`!(g:real^2->real^1) X eta.
     &0 <= X /\
     (\s. ns_pv g (s * X) eta) real_integrable_on real_interval[&0,&1]
     ==> real_integral (real_interval[&0,X]) (\x. ns_pv g x eta) =
         X * ns_avg g X eta`,
  REPEAT STRIP_TAC THEN
  ASM_CASES_TAC `X = &0` THENL
   [ASM_REWRITE_TAC[REAL_INTEGRAL_REFL; REAL_MUL_LZERO]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
  MP_TAC(ISPECL [`\s. ns_pv (g:real^2->real^1) (s * X) eta`;
                 `ns_avg (g:real^2->real^1) X eta`; `&0`; `&1`; `inv X`]
         HAS_REAL_INTEGRAL_STRETCH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_INV_EQ_0; ns_avg] THEN
    MATCH_MP_TAC REAL_INTEGRABLE_INTEGRAL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\x. inv(inv X) * x) (real_interval[&0,&1]) = real_interval[&0,X] /\
    inv(abs(inv X)) = X`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[REAL_INV_INV; IMAGE_STRETCH_REAL_INTERVAL;
                REAL_INTERVAL_EQ_EMPTY; REAL_ABS_INV] THEN
    ASM_REWRITE_TAC[REAL_ARITH `~(&1 < &0)`; REAL_MUL_RZERO; REAL_MUL_RID;
                    REAL_ABS_REFL];
    ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN
  EXISTS_TAC `\x. ns_pv (g:real^2->real^1) ((inv X * x) * X) eta` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `~(X = &0)` THEN CONV_TAC REAL_FIELD);;

(* Target: the oriented moment integral.                                    *)
let NS_MOM_SMOOTH = prove
 (`!V (g:real^2->real^1).
     open V /\ smooth_map_on V g /\
     (!w s. w IN V /\ s IN real_interval[&0,&1]
            ==> vector[s * w$1; w$2]:real^2 IN V)
     ==> smooth_map_on V (\w. lift(w$1 * ns_avg g (w$1) (w$2))) /\
         (!w. w IN V
              ==> drop(partial_derivative 1
                         (\w. lift(w$1 * ns_avg g (w$1) (w$2))) w) =
                  ns_pv g (w$1) (w$2) /\
                  drop(partial_derivative 2
                         (\w. lift(w$1 * ns_avg g (w$1) (w$2))) w) =
                  w$1 * ns_avg_eta g (w$1) (w$2)) /\
         (!w. w IN V /\ &0 <= w$1
              ==> real_integral (real_interval[&0,w$1]) (\x. ns_pv g x (w$2)) =
                  w$1 * ns_avg g (w$1) (w$2) /\
                  real_integral (real_interval[&0,w$1])
                    (\x. ns_peta g x (w$2)) =
                  w$1 * ns_avg_eta g (w$1) (w$2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `smooth_map_on (V:real^2->bool)
      (\w:real^2. lift(ns_avg (g:real^2->real^1) (w$1) (w$2)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_AVG_SMOOTH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\w:real^2. lift(w$1 * ns_avg (g:real^2->real^1) (w$1) (w$2))) =
    (\w. drop(lift(w$1)) % lift(ns_avg g (w$1) (w$2)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; LIFT_DROP; LIFT_CMUL]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE];
    X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `g:real^2->real^1`; `w:real^2`]
           NS_AVG_PARTIALS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(\w:real^2. lift(ns_avg (g:real^2->real^1) (w$1) (w$2)))
      differentiable at w`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!i. partial_derivative i
            (\w:real^2. drop(lift(w$1)) %
                        lift(ns_avg (g:real^2->real^1) (w$1) (w$2))) w =
          w$1 % partial_derivative i (\w. lift(ns_avg g (w$1) (w$2))) w +
          (basis i:real^2)$1 % lift(ns_avg g (w$1) (w$2))`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`i:num`; `\w:real^2. lift(w$1)`;
                     `\w:real^2. lift(ns_avg (g:real^2->real^1) (w$1) (w$2))`;
                     `w:real^2`] PARTIAL_DERIVATIVE_MUL) THEN
      ASM_SIMP_TAC[DIFFERENTIABLE_LINEAR; LINEAR_LIFT_COMPONENT;
                   PARTIAL_DERIVATIVE_LINEAR; LIFT_DROP; ETA_AX];
      ALL_TAC] THEN
    SIMP_TAC[DROP_ADD; DROP_CMUL; LIFT_DROP; BASIS_COMPONENT; DIMINDEX_2;
             ARITH] THEN
    ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID; REAL_MUL_LID] THEN
    REWRITE_TAC[ns_avg] THEN MATCH_MP_TAC NSPA_RAY_IDENTITY THEN
    EXISTS_TAC `V:real^2->bool` THEN ASM_SIMP_TAC[];
    X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC NSPA_AVG_STRETCH THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NSPA_RAY_INTEGRABLE THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON];
      REWRITE_TAC[NS_AVG_ETA_EQ] THEN
      SUBGOAL_THEN
       `!x. ns_peta (g:real^2->real^1) x ((w:real^2)$2) =
            ns_pv (partial_derivative 2 g) x (w$2)`
      (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[ns_peta; ns_pv]; ALL_TAC] THEN
      MATCH_MP_TAC NSPA_AVG_STRETCH THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NSPA_RAY_INTEGRABLE THEN EXISTS_TAC `V:real^2->bool` THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON;
                   SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]]]);;


(* ------------------------------------------------------------------------- *)
(* The five moments of ns_profiles (4.15).  For X >= 0 each ns_momK equals  *)
(* X A_X(g_K) for an integrand g_K smooth on V, so by NS_MOM_SMOOTH it has   *)
(* the smooth extension w |-> w$1 ns_avg g_K (w$1) (w$2) across X = 0, with *)
(* d_X = ns_pv g_K and d_eta = X ns_avg_eta g_K.  The integrands:            *)
(*   M: U,  I: 2 X Fp,  J: 2 X U Fp,  S: U^2 - X Fp^2,  Cp: Fp^2.            *)
(* ------------------------------------------------------------------------- *)

let NSPA_SMOOTH_RMUL = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x * g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`;
                 `\x:real^M. lift(g x)`] SMOOTH_MAP_ON_LIFT_MUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NSPA_SMOOTH_RSUB = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x - g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`;
                 `\x:real^M. lift(g x)`] SMOOTH_MAP_ON_LIFT_SUB) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NSPA_SMOOTH_RPOW = prove
 (`!s (f:real^M->real) n.
     open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(f x pow n))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `n:num`]
         SMOOTH_MAP_ON_LIFT_POW) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_MOM_INTEGRANDS_SMOOTH = prove
 (`!V (Fp:real^2->real^1) (U:real^2->real^1).
     open V /\ smooth_map_on V Fp /\ smooth_map_on V U
     ==> smooth_map_on V (\y. lift(&2 * y$1 * drop(Fp y))) /\
         smooth_map_on V (\y. lift(drop(U y) * &2 * y$1 * drop(Fp y))) /\
         smooth_map_on V (\y. lift(drop(U y) pow 2 - y$1 * drop(Fp y) pow 2)) /\
         smooth_map_on V (\y. lift(drop(Fp y) pow 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `smooth_map_on V (\y:real^2. lift(&2)) /\
    smooth_map_on V (\y:real^2. lift(y$1)) /\
    smooth_map_on V (\y:real^2. lift(drop((Fp:real^2->real^1) y))) /\
    smooth_map_on V (\y:real^2. lift(drop((U:real^2->real^1) y)))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_CONST; SMOOTH_MAP_ON_LIFT_COORDINATE; LIFT_DROP;
                 ETA_AX];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  REPEAT((MATCH_MP_TAC NSPA_SMOOTH_RMUL ORELSE
          MATCH_MP_TAC NSPA_SMOOTH_RSUB ORELSE
          MATCH_MP_TAC NSPA_SMOOTH_RPOW) THEN
         ASM_REWRITE_TAC[] THEN TRY CONJ_TAC));;

(* For X >= 0 the moments are oriented primitives X A_X(g_K).               *)
let NS_MOMS_AVG = prove
 (`!V (Fp:real^2->real^1) (U:real^2->real^1) w.
     open V /\ smooth_map_on V Fp /\ smooth_map_on V U /\
     (!w s. w IN V /\ s IN real_interval[&0,&1]
            ==> vector[s * w$1; w$2]:real^2 IN V) /\
     w IN V /\ &0 <= w$1
     ==> ns_momM U (w$1) (w$2) = w$1 * ns_avg U (w$1) (w$2) /\
         ns_momI Fp (w$1) (w$2) =
           w$1 * ns_avg (\y. lift(&2 * y$1 * drop(Fp y))) (w$1) (w$2) /\
         ns_momJ Fp U (w$1) (w$2) =
           w$1 * ns_avg (\y. lift(drop(U y) * &2 * y$1 * drop(Fp y)))
                   (w$1) (w$2) /\
         ns_momS Fp U (w$1) (w$2) =
           w$1 * ns_avg (\y. lift(drop(U y) pow 2 - y$1 * drop(Fp y) pow 2))
                   (w$1) (w$2) /\
         ns_momCp Fp (w$1) (w$2) =
           w$1 * ns_avg (\y. lift(drop(Fp y) pow 2)) (w$1) (w$2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `Fp:real^2->real^1`; `U:real^2->real^1`]
         NS_MOM_INTEGRANDS_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!g:real^2->real^1.
      smooth_map_on V g
      ==> real_integral (real_interval[&0,(w:real^2)$1]) (\x. ns_pv g x (w$2)) =
          w$1 * ns_avg g (w$1) (w$2)`
  (LABEL_TAC "mom") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`V:real^2->bool`; `g:real^2->real^1`] NS_MOM_SMOOTH) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_momM; ns_momI; ns_momJ; ns_momS; ns_momCp] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "mom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ns_profH] THEN
    SUBGOAL_THEN
     `!x. &2 * x * ns_pv (Fp:real^2->real^1) x ((w:real^2)$2) =
          ns_pv (\y. lift(&2 * y$1 * drop(Fp y))) x (w$2)`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[ns_pv; VECTOR_2; LIFT_DROP]; ALL_TAC] THEN
    USE_THEN "mom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ns_profH] THEN
    SUBGOAL_THEN
     `!x. ns_pv (U:real^2->real^1) x ((w:real^2)$2) *
          &2 * x * ns_pv (Fp:real^2->real^1) x (w$2) =
          ns_pv (\y. lift(drop(U y) * &2 * y$1 * drop(Fp y))) x (w$2)`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[ns_pv; VECTOR_2; LIFT_DROP]; ALL_TAC] THEN
    USE_THEN "mom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `real_integral (real_interval[&0,(w:real^2)$1])
        (\x. ns_pv (\y. lift(drop((U:real^2->real^1) y) pow 2 -
                             y$1 * drop((Fp:real^2->real^1) y) pow 2))
                   x (w$2))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `x:real` THEN
      REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
      REWRITE_TAC[ns_pv; ns_profE; VECTOR_2; LIFT_DROP; REAL_POW_MUL] THEN
      SUBGOAL_THEN `sqrt(&2 * x) pow 2 = &2 * x` SUBST1_TAC THENL
       [MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REAL_ARITH_TAC;
      USE_THEN "mom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    SUBGOAL_THEN
     `!x. ns_pv (Fp:real^2->real^1) x ((w:real^2)$2) pow 2 =
          ns_pv (\y. lift(drop(Fp y) pow 2)) x (w$2)`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[ns_pv; VECTOR_2; LIFT_DROP]; ALL_TAC] THEN
    USE_THEN "mom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

(* The integral X |-> int_0^X g(x, eta) dx itself, on the part X > 0 of V.  *)
let NS_MOM_SMOOTH_POS = prove
 (`!V (g:real^2->real^1).
     open V /\ smooth_map_on V g /\
     (!w s. w IN V /\ s IN real_interval[&0,&1]
            ==> vector[s * w$1; w$2]:real^2 IN V)
     ==> smooth_map_on (V INTER {w | &0 < w$1})
           (\w. lift(real_integral (real_interval[&0,w$1])
                       (\x. ns_pv g x (w$2)))) /\
         !w. w IN V /\ &0 < w$1
             ==> drop(partial_derivative 1
                        (\w. lift(real_integral (real_interval[&0,w$1])
                                    (\x. ns_pv g x (w$2)))) w) =
                 ns_pv g (w$1) (w$2) /\
                 drop(partial_derivative 2
                        (\w. lift(real_integral (real_interval[&0,w$1])
                                    (\x. ns_pv g x (w$2)))) w) =
                 real_integral (real_interval[&0,w$1]) (\x. ns_peta g x (w$2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `g:real^2->real^1`] NS_MOM_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open (V INTER {w:real^2 | &0 < w$1})` ASSUME_TAC THENL
   [MATCH_MP_TAC OPEN_INTER THEN
    ASM_REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!w. w IN V INTER {w:real^2 | &0 < w$1}
        ==> lift(real_integral (real_interval[&0,w$1])
                   (\x. ns_pv (g:real^2->real^1) x (w$2))) =
            lift(w$1 * ns_avg g (w$1) (w$2))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    AP_TERM_TAC THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `\w:real^2. lift(w$1 * ns_avg (g:real^2->real^1) (w$1) (w$2))` THEN
    ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[INTER_SUBSET];
    X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!i. partial_derivative i
            (\w:real^2. lift(real_integral (real_interval[&0,w$1])
                               (\x. ns_pv (g:real^2->real^1) x (w$2)))) w =
          partial_derivative i (\w. lift(w$1 * ns_avg g (w$1) (w$2))) w`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
      EXISTS_TAC `V INTER {w:real^2 | &0 < w$1}` THEN
      ASM_SIMP_TAC[IN_INTER; IN_ELIM_THM];
      ASM_SIMP_TAC[REAL_LT_IMP_LE]]]);;


(* ------------------------------------------------------------------------- *)
(* Weighted primitives: d_X [X^(k+1) int_0^1 s^k g(s X, eta) ds] =          *)
(* X^k g(X, eta) on V, and for X >= 0 this is int_0^X x^k g(x, eta) dx      *)
(* (for k = 1 and g = Fp Sq this is the FTC behind ns_profQs).              *)
(* ------------------------------------------------------------------------- *)

let NS_AVG_POW_PRIMITIVE = prove
 (`!V (g:real^2->real^1) k w.
     open V /\ smooth_map_on V g /\
     (!w s. w IN V /\ s IN real_interval[&0,&1]
            ==> vector[s * w$1; w$2]:real^2 IN V) /\
     w IN V
     ==> drop(partial_derivative 1
                (\w. lift(w$1 pow (k + 1) *
                          real_integral (real_interval[&0,&1])
                            (\s. s pow k * ns_pv g (s * w$1) (w$2)))) w) =
         w$1 pow k * ns_pv g (w$1) (w$2) /\
         (&0 <= w$1
          ==> w$1 pow (k + 1) *
              real_integral (real_interval[&0,&1])
                (\s. s pow k * ns_pv g (s * w$1) (w$2)) =
              real_integral (real_interval[&0,w$1])
                (\x. x pow k * ns_pv g x (w$2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `smooth_map_on V (\y:real^2. lift(y$1 pow k * drop((g:real^2->real^1) y)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NSPA_SMOOTH_RMUL THEN ASM_REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
    MATCH_MP_TAC NSPA_SMOOTH_RPOW THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`V:real^2->bool`;
                 `\y:real^2. lift(y$1 pow k * drop((g:real^2->real^1) y))`]
         NS_MOM_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_pv; VECTOR_2; LIFT_DROP] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (LABEL_TAC "d") (LABEL_TAC "i"))) THEN
  SUBGOAL_THEN
   `!v:real^2. v IN (V:real^2->bool)
        ==> v$1 pow (k + 1) *
            real_integral (real_interval[&0,&1])
              (\s. s pow k * drop((g:real^2->real^1) (vector[s * v$1; v$2]))) =
            v$1 * ns_avg (\y:real^2. lift(y$1 pow k * drop(g y))) (v$1) (v$2)`
  (LABEL_TAC "k") THENL
   [X_GEN_TAC `v:real^2` THEN DISCH_TAC THEN
    REWRITE_TAC[ns_avg; ns_pv; VECTOR_2; LIFT_DROP] THEN
    SUBGOAL_THEN
     `!s. (s * (v:real^2)$1) pow k * drop((g:real^2->real^1)(vector[s * v$1; v$2])) =
          v$1 pow k * (s pow k * drop(g(vector[s * v$1; v$2])))`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[REAL_POW_MUL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `(\s. s pow k * drop((g:real^2->real^1)(vector[s * (v:real^2)$1; v$2])))
      real_integrable_on real_interval[&0,&1]`
    ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_CONTINUOUS_ON_POW THEN
        REWRITE_TAC[REAL_CONTINUOUS_ON_ID];
        MATCH_MP_TAC NSPA_RAY_CONTINUOUS THEN EXISTS_TAC `V:real^2->bool` THEN
        ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON]];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_INTEGRAL_LMUL] THEN
    REWRITE_TAC[REAL_POW_ADD; REAL_POW_1] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_pv] THEN CONJ_TAC THENL
   [MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC
     `drop(partial_derivative 1
             (\w:real^2. lift(w$1 * ns_avg
                (\y:real^2. lift(y$1 pow k * drop((g:real^2->real^1) y)))
                (w$1) (w$2))) w)` THEN
    CONJ_TAC THENL
     [AP_TERM_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
      EXISTS_TAC `V:real^2->bool` THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    DISCH_TAC THEN ASM_SIMP_TAC[]]);;

