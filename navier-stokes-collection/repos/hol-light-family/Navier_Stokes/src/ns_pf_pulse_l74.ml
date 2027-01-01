(* ========================================================================= *)
(* File ns_pf_pulse_l74.ml: Lemma 7.4, Corollary 7.3 and the projected       *)
(* tangent ODE, with the generic layers used by ns_pf_pulse.ml               *)
(* (Proposition 7.2), which needs this file.                                 *)
(*                                                                           *)
(* Contents: NS_PF_PULSE_HPULSE (the strengthened Lemma 7.4, which provides  *)
(* ns_pf_cov_hpulse), NS_LEMMA_7_4, NS_COR_7_3 and NS_PF_PULSE_P72_CONJ2     *)
(* (the second conjunct of NS_PROP_7_2, the projected tangent ODE).          *)
(*                                                                           *)
(* Generic layers: linear ODE systems on compact intervals (log-norm bound,  *)
(* uniqueness in both time directions, existence by the Picard series),      *)
(* parameter smoothness of solutions on time-star-shaped open sets, jet      *)
(* bounds of all orders along time lines (ODE_JETS), first-exit barriers.    *)
(* Pulse layers: the pulse coordinates phi, psi of the label domain, the     *)
(* explicit frame of the strong Lemma 7.1 (ns_pf_phase.ml), the frame        *)
(* system z' = M2 z, the pulses th = Bf (z o psi) and their bounds.          *)
(* Helper names NS_PF_PULSE_, constants ns_pf_pulse_.                        *)
(* ========================================================================= *)

needs "src/ns_sec69_base.ml";;
needs "src/ns_pf_cov_defs.ml";;
needs "src/ns_pf_phase.ml";;
needs "src/ns_pf_classes.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Generic layer 1: scalar comparison and the log-norm (dissipative) bound.  *)
(* ------------------------------------------------------------------------- *)

(* A real function with nonpositive derivative on an interval decreases.    *)
let NS_PF_PULSE_DECR_REAL = prove
 (`!(f:real->real) f' a b.
     a <= b /\
     (!x. x IN real_interval[a,b]
          ==> (f has_real_derivative f' x) (atreal x within real_interval[a,b]) /\
              f' x <= &0)
     ==> f b <= f a`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:real. --((f:real->real) x)`; `\x:real. --((f':real->real) x)`;
                 `real_interval[a:real,b]`; `a:real`; `b:real`]
         HAS_REAL_DERIVATIVE_INCREASING_IMP) THEN
  REWRITE_TAC[IS_REALINTERVAL_INTERVAL; IN_REAL_INTERVAL; REAL_LE_REFL; REAL_LE_NEG2] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[IN_REAL_INTERVAL]) THEN
  REWRITE_TAC[REAL_ARITH `&0 <= --x <=> x <= &0`] THEN
  ASM_MESON_TAC[HAS_REAL_DERIVATIVE_NEG]);;

(* Chain rules for exp and sqrt of a function with a one-sided derivative. *)
let NS_PF_PULSE_EXP_CHAIN = prove
 (`!(f:real->real) f' x s.
     (f has_real_derivative f') (atreal x within s)
     ==> ((\x. exp(f x)) has_real_derivative (f' * exp(f x))) (atreal x within s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(INST [`exp:real->real`,`g':real->real`]
    (ISPECL [`f:real->real`; `exp`] HAS_REAL_DERIVATIVE_CHAIN_UNIV)) THEN
  REWRITE_TAC[HAS_REAL_DERIVATIVE_EXP] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]);;

let NS_PF_PULSE_SQRT_CHAIN = prove
 (`!(f:real->real) f' x s.
     (f has_real_derivative f') (atreal x within s) /\ &0 < f x
     ==> ((\x. sqrt(f x)) has_real_derivative (f' * inv(&2 * sqrt(f x))))
         (atreal x within s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(INST [`\y:real. inv(&2 * sqrt y)`,`g':real->real`]
    (ISPECL [`\y:real. &0 < y`; `f:real->real`; `sqrt`] HAS_REAL_DERIVATIVE_CHAIN)) THEN
  REWRITE_TAC[HAS_REAL_DERIVATIVE_SQRT] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[]);;

(* The scalar core of the log-norm bound (regularized by e > 0):            *)
(* if q' <= 2 (mu q + sqrt(q) g) with M' = mu, G' = exp(-M) g, g >= 0, then  *)
(* exp(-M) sqrt(q) grows by at most G plus e.                                *)
let NS_PF_PULSE_LOGNORM_REAL = prove
 (`!(q:real->real) q' (M:real->real) mu (G:real->real) gg a b e.
     a <= b /\ &0 < e /\
     (!x. x IN real_interval[a,b]
          ==> (q has_real_derivative q' x) (atreal x within real_interval[a,b]) /\
              (M has_real_derivative mu x) (atreal x within real_interval[a,b]) /\
              (G has_real_derivative (exp(--M x) * gg x))
                (atreal x within real_interval[a,b]) /\
              &0 <= q x /\ &0 <= gg x /\
              q' x <= &2 * (mu x * q x + sqrt(q x) * gg x))
     ==> exp(--M b) * sqrt(q b) <= exp(--M a) * sqrt(q a) + e + (G b - G a)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `Q = \x:real. q x + e pow 2 * exp(&2 * M x)` THEN
  SUBGOAL_THEN `!x:real. x IN real_interval[a,b] ==> &0 < (Q:real->real) x`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real` THEN DISCH_TAC THEN EXPAND_TAC "Q" THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ &0 < b ==> &0 < a + b`) THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
    MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x:real. x IN real_interval[a,b]
             ==> ((Q:real->real) has_real_derivative
                  (q' x + e pow 2 * ((&2 * mu x) * exp(&2 * M x))))
                 (atreal x within real_interval[a,b])`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real` THEN DISCH_TAC THEN EXPAND_TAC "Q" THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN
    CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_WITHIN THEN
    MATCH_MP_TAC NS_PF_PULSE_EXP_CHAIN THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_WITHIN THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `Fn = \x:real. exp(--M x) * sqrt((Q:real->real) x) - G x` THEN
  SUBGOAL_THEN
   `!x:real. x IN real_interval[a,b]
             ==> ((Fn:real->real) has_real_derivative
                  ((exp(--M x) * ((q' x + e pow 2 * ((&2 * mu x) * exp(&2 * M x))) *
                                  inv(&2 * sqrt((Q:real->real) x))) +
                    (--(mu x) * exp(--M x)) * sqrt(Q x)) -
                   exp(--M x) * gg x))
                 (atreal x within real_interval[a,b])`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real` THEN DISCH_TAC THEN EXPAND_TAC "Fn" THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN
    CONJ_TAC THENL [ALL_TAC; ASM_MESON_TAC[]] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_MUL_WITHIN THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_PULSE_EXP_CHAIN THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_NEG THEN ASM_MESON_TAC[];
      MATCH_MP_TAC NS_PF_PULSE_SQRT_CHAIN THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Fn:real->real) b <= Fn a` MP_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_DECR_REAL THEN
    EXISTS_TAC
     `\x:real. (exp(--M x) * ((q' x + e pow 2 * ((&2 * mu x) * exp(&2 * M x))) *
                              inv(&2 * sqrt((Q:real->real) x))) +
                (--(mu x) * exp(--M x)) * sqrt(Q x)) -
               exp(--M x) * gg x` THEN
    ASM_SIMP_TAC[] THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `&0 <= (q:real->real) x /\ &0 <= (gg:real->real) x /\
      (q':real->real) x <= &2 * (mu x * q x + sqrt(q x) * gg x)`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < sqrt((Q:real->real) x)` ASSUME_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `sqrt((Q:real->real) x) pow 2 = q x + e pow 2 * exp(&2 * M x)`
    ASSUME_TAC THENL
     [ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE] THEN EXPAND_TAC "Q" THEN REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `sqrt((q:real->real) x) <= sqrt((Q:real->real) x)` ASSUME_TAC THENL
     [MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "Q" THEN
      REWRITE_TAC[REAL_LE_ADDR] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      REWRITE_TAC[REAL_EXP_POS_LE; REAL_LE_POW_2];
      ALL_TAC] THEN
    ABBREV_TAC `r = sqrt((Q:real->real) x)` THEN
    ABBREV_TAC `E = exp(--(M:real->real) x)` THEN
    SUBGOAL_THEN `&0 < E` ASSUME_TAC THENL
     [EXPAND_TAC "E" THEN REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
    SUBGOAL_THEN `sqrt((q:real->real) x) * (gg:real->real) x <= r * gg x` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `((q':real->real) x + e pow 2 * ((&2 * mu x) * exp(&2 * (M:real->real) x))) *
      inv(&2 * r) - mu x * r - (gg:real->real) x =
      inv(&2 * r) * ((q' x + e pow 2 * ((&2 * mu x) * exp(&2 * M x))) -
                     &2 * mu x * r pow 2 - &2 * r * gg x)`
    ASSUME_TAC THENL
     [UNDISCH_TAC `&0 < r` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN
     `((q':real->real) x + e pow 2 * ((&2 * mu x) * exp(&2 * (M:real->real) x))) *
      inv(&2 * r) - mu x * r - (gg:real->real) x <= &0`
    MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= i * --c ==> i * c <= &0`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH
     `E * (A - m * r - g) <= &0 ==> (E * A + (--m * E) * r) - E * g <= &0`) THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= E * --c ==> E * c <= &0`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXPAND_TAC "Fn" THEN
  SUBGOAL_THEN `a IN real_interval[a,b] /\ b IN real_interval[a,b]` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (q:real->real) a /\ &0 <= q b` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (Q:real->real) a /\ &0 <= Q b` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `exp(--M b) * sqrt((q:real->real) b) <= exp(--M b) * sqrt((Q:real->real) b)`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "Q" THEN
    REWRITE_TAC[REAL_LE_ADDR] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    REWRITE_TAC[REAL_EXP_POS_LE; REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(--M a) * sqrt((Q:real->real) a) <= exp(--M a) * sqrt((q:real->real) a) + e`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2_REV THEN EXISTS_TAC `2` THEN REWRITE_TAC[ARITH_EQ] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ &0 < e ==> &0 <= x + e`) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_EXP_POS_LE; SQRT_POS_LE];
      ALL_TAC] THEN
    SUBGOAL_THEN `exp(--(M:real->real) a) pow 2 * exp(&2 * M a) = &1` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_POW_2; GSYM REAL_EXP_ADD] THEN
      MATCH_MP_TAC(MESON[REAL_EXP_0] `x = &0 ==> exp x = &1`) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `sqrt((Q:real->real) a) pow 2 = q a + e pow 2 * exp(&2 * M a)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[SQRT_POW_2] THEN EXPAND_TAC "Q" THEN REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `sqrt((q:real->real) a) pow 2 = q a` ASSUME_TAC THENL
     [ASM_SIMP_TAC[SQRT_POW_2]; ALL_TAC] THEN
    SUBGOAL_THEN
     `(exp(--M a) * sqrt((q:real->real) a) + e) pow 2 -
      (exp(--M a) * sqrt((Q:real->real) a)) pow 2 =
      &2 * e * exp(--M a) * sqrt(q a)`
    MP_TAC THENL
     [UNDISCH_TAC `sqrt((q:real->real) a) pow 2 = q a` THEN
      UNDISCH_TAC `sqrt((Q:real->real) a) pow 2 = q a + e pow 2 * exp(&2 * M a)` THEN
      UNDISCH_TAC `exp(--(M:real->real) a) pow 2 * exp(&2 * M a) = &1` THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= y ==> a - b = y ==> b <= a`) THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_EXP_POS_LE; SQRT_POS_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REAL_ARITH_TAC);;

(* Continuity helpers on real^1 (and general) domains.                      *)
let NS_PF_PULSE_VDERIV_CONTINUOUS_ON = prove
 (`!(f:real^1->real^N) f' s.
     (!x. x IN s ==> (f has_vector_derivative f' x) (at x within s))
     ==> f continuous_on s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN
  X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
  MATCH_MP_TAC DIFFERENTIABLE_IMP_CONTINUOUS_WITHIN THEN
  REWRITE_TAC[differentiable] THEN
  EXISTS_TAC `\h:real^1. drop h % (f':real^1->real^N) x` THEN
  REWRITE_TAC[GSYM has_vector_derivative] THEN ASM_SIMP_TAC[]);;

let NS_PF_PULSE_CONTINUOUS_ON_EXP = prove
 (`!(f:real^M->real) s.
     (lift o f) continuous_on s ==> (lift o (\x. exp(f x))) continuous_on s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `lift o (\x. exp((f:real^M->real) x)) = (lift o exp o drop) o (lift o f)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
  REWRITE_TAC[SUBSET_UNIV] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS THEN
  REWRITE_TAC[SMOOTH_MAP_ON_EXP_1D]);;

(* From a real^1 derivative to a real derivative of the lifted function.    *)
let NS_PF_PULSE_VDERIV_TO_REAL = prove
 (`!(f:real^1->real) f' a v x.
     x IN real_interval[drop a,drop v] /\
     ((lift o f) has_vector_derivative lift(f' (lift x))) (at (lift x) within interval[a,v])
     ==> ((\x. f(lift x)) has_real_derivative f'(lift x))
         (atreal x within real_interval[drop a,drop v])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[HAS_REAL_VECTOR_DERIVATIVE_WITHIN] THEN
  REWRITE_TAC[IMAGE_LIFT_REAL_INTERVAL; LIFT_DROP] THEN
  SUBGOAL_THEN `(lift o (\x. (f:real^1->real)(lift x)) o drop) = lift o f`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;

(* An epsilon of room.                                                       *)
let NS_PF_PULSE_LE_EPS = prove
 (`!x y. (!e. &0 < e ==> x <= y + e) ==> x <= y`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `(x - y) / &2`) THEN ASM_REAL_ARITH_TAC);;

(* The log-norm bound: if u . u' <= mu |u|^2 + |u| g with M' = mu and g >= 0 *)
(* continuous, then exp(-M v) |u v| <= exp(-M a) |u a| + int_a^v exp(-M) g. *)
let NS_PF_PULSE_LOGNORM = prove
 (`!(u:real^1->real^N) u' (M:real^1->real) mu (gg:real^1->real) a b.
     drop a <= drop b /\
     (!v. v IN interval[a,b]
          ==> (u has_vector_derivative u' v) (at v within interval[a,b]) /\
              ((lift o M) has_vector_derivative lift(mu v)) (at v within interval[a,b])) /\
     (lift o gg) continuous_on interval[a,b] /\
     (!v. v IN interval[a,b]
          ==> &0 <= gg v /\ u v dot u' v <= mu v * norm(u v) pow 2 + norm(u v) * gg v)
     ==> !v. v IN interval[a,b]
             ==> exp(--M v) * norm(u v) <=
                 exp(--M a) * norm(u a) +
                 drop(integral (interval[a,v]) (\w. lift(exp(--M w) * gg w)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `v:real^1` THEN DISCH_TAC THEN
  SUBGOAL_THEN `interval[a:real^1,v] SUBSET interval[a,b]` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET_INTERVAL_1] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_INTERVAL_1]) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `drop a <= drop v` ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[IN_INTERVAL_1]) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `h = \w:real^1. lift(exp(--(M:real^1->real) w) * gg w)` THEN
  SUBGOAL_THEN `(h:real^1->real^1) continuous_on interval[a,b]` ASSUME_TAC THENL
   [EXPAND_TAC "h" THEN REWRITE_TAC[LIFT_CMUL] THEN
    MATCH_MP_TAC CONTINUOUS_ON_MUL THEN
    SUBGOAL_THEN `(\w:real^1. lift((gg:real^1->real) w)) = lift o gg` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`\x:real^1. --((M:real^1->real) x)`; `interval[a:real^1,b]`]
      NS_PF_PULSE_CONTINUOUS_ON_EXP) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[o_DEF; LIFT_NEG] THEN MATCH_MP_TAC CONTINUOUS_ON_NEG THEN
    REWRITE_TAC[GSYM o_DEF] THEN MATCH_MP_TAC NS_PF_PULSE_VDERIV_CONTINUOUS_ON THEN
    EXISTS_TAC `\v:real^1. lift(mu v)` THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_PULSE_LE_EPS THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\x. (u:real^1->real^N)(lift x) dot u(lift x)`;
    `\x. &2 * ((u:real^1->real^N)(lift x) dot u'(lift x))`;
    `\x. (M:real^1->real)(lift x)`; `\x. (mu:real^1->real)(lift x)`;
    `\x. drop(integral (interval[a:real^1,lift x]) (h:real^1->real^1))`;
    `\x. (gg:real^1->real)(lift x)`; `drop a`; `drop v`; `e:real`]
   NS_PF_PULSE_LOGNORM_REAL) THEN
  ASM_REWRITE_TAC[LIFT_DROP] THEN ANTS_TAC THENL
   [X_GEN_TAC `x:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `lift x IN interval[a:real^1,v] /\ lift x IN interval[a,b]`
    STRIP_ASSUME_TAC THENL
     [RULE_ASSUM_TAC(REWRITE_RULE[IN_INTERVAL_1; IN_REAL_INTERVAL]) THEN
      REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`\w. (u:real^1->real^N) w dot u w`;
                     `\w. &2 * ((u:real^1->real^N) w dot u' w)`;
                     `a:real^1`; `v:real^1`; `x:real`] NS_PF_PULSE_VDERIV_TO_REAL) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[o_DEF] THEN
      MP_TAC(ISPECL [`\x y:real^N. lift(x dot y)`; `u:real^1->real^N`; `u:real^1->real^N`;
                     `(u':real^1->real^N) (lift x)`; `(u':real^1->real^N) (lift x)`;
                     `lift x`; `interval[a:real^1,v]`]
             HAS_VECTOR_DERIVATIVE_BILINEAR_WITHIN) THEN
      REWRITE_TAC[BILINEAR_DOT] THEN ANTS_TAC THENL
       [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_WITHIN_SUBSET THEN
        EXISTS_TAC `interval[a:real^1,b]` THEN ASM_MESON_TAC[];
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
        REWRITE_TAC[GSYM LIFT_ADD; LIFT_EQ] THEN REWRITE_TAC[DOT_SYM] THEN
        REAL_ARITH_TAC];
      MP_TAC(ISPECL [`M:real^1->real`; `mu:real^1->real`;
                     `a:real^1`; `v:real^1`; `x:real`] NS_PF_PULSE_VDERIV_TO_REAL) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_WITHIN_SUBSET THEN
      EXISTS_TAC `interval[a:real^1,b]` THEN ASM_MESON_TAC[];
      MP_TAC(ISPECL [`\w. drop(integral (interval[a:real^1,w]) (h:real^1->real^1))`;
                     `\w:real^1. exp(--(M:real^1->real) w) * gg w`;
                     `a:real^1`; `v:real^1`; `x:real`] NS_PF_PULSE_VDERIV_TO_REAL) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[o_DEF; LIFT_DROP] THEN
      SUBGOAL_THEN `lift(exp(--(M:real^1->real)(lift x)) * gg(lift x)) = h(lift x)`
      SUBST1_TAC THENL [EXPAND_TAC "h" THEN REWRITE_TAC[]; ALL_TAC] THEN
      MP_TAC(ISPECL [`h:real^1->real^1`; `a:real^1`; `v:real^1`]
        INTEGRAL_HAS_VECTOR_DERIVATIVE) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[CONTINUOUS_ON_SUBSET]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `lift x`) THEN ASM_REWRITE_TAC[ETA_AX];
      REWRITE_TAC[DOT_POS_LE];
      ASM_MESON_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPEC `lift x` o check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) = "dot")) (concl th))) THEN
      ASM_REWRITE_TAC[GSYM vector_norm; NORM_POW_2] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM vector_norm; INTEGRAL_REFL; DROP_VEC] THEN
  EXPAND_TAC "h" THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Generic layer 2: linear systems u' = A(v) u + g(v) on interval[a,b] with  *)
(* continuous matrix entries and continuous source: operator bound,          *)
(* uniqueness, and existence by the Picard iteration with geometric bounds. *)
(* ------------------------------------------------------------------------- *)

(* A uniform operator bound for a matrix with continuous entries.          *)
let NS_PF_PULSE_MATRIX_BOUND = prove
 (`!(A:real^M->real^N^N) s.
     compact s /\ (!i j. (\v. lift(A v$i$j)) continuous_on s)
     ==> ?K. &0 <= K /\ !v x. v IN s ==> norm(A v ** x) <= K * norm x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i j. ?B. !v. v IN s ==> abs((A:real^M->real^N^N) v$i$j) <= B`
  MP_TAC THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`\v. lift((A:real^M->real^N^N) v$i$j)`; `s:real^M->bool`]
      COMPACT_CONTINUOUS_IMAGE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE; NORM_LIFT] THEN MESON_TAC[];
    REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `B:num->num->real`)] THEN
  EXISTS_TAC `sum(1..dimindex(:N)) (\i. sum(1..dimindex(:N)) (\j. abs(B i j)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `onorm(\x. (A:real^M->real^N^N) v ** x) * norm(x:real^N)` THEN
  REWRITE_TAC[REWRITE_RULE[MATRIX_VECTOR_MUL_LINEAR] (ISPEC `\x. (A:real^M->real^N^N) v ** x` ONORM)] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum(1..dimindex(:N)) (\i. sum(1..dimindex(:N)) (\j. abs((A:real^M->real^N^N) v$i$j)))` THEN
  REWRITE_TAC[ONORM_LE_MATRIX_COMPONENT_SUM] THEN
  MATCH_MP_TAC SUM_LE_NUMSEG THEN REPEAT STRIP_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC SUM_LE_NUMSEG THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= b ==> x <= abs b`) THEN ASM_SIMP_TAC[]);;

(* Continuity of the matrix-vector product of A(v) and x(v).               *)
let NS_PF_PULSE_MATVEC_CONTINUOUS = prove
 (`!(A:real^M->real^N^N) (x:real^M->real^N) s.
     (!i j. (\v. lift(A v$i$j)) continuous_on s) /\ x continuous_on s
     ==> (\v. A v ** x v) continuous_on s`,
  REPEAT STRIP_TAC THEN
  ONCE_REWRITE_TAC[CONTINUOUS_ON_COMPONENTWISE_LIFT] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[MATRIX_VECTOR_MUL_COMPONENT; dot; LIFT_SUM; o_DEF] THEN
  MATCH_MP_TAC CONTINUOUS_ON_VSUM THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN REWRITE_TAC[LIFT_CMUL] THEN
  MATCH_MP_TAC CONTINUOUS_ON_MUL THEN CONJ_TAC THENL
   [REWRITE_TAC[o_DEF] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC CONTINUOUS_ON_LIFT_COMPONENT_COMPOSE THEN ASM_REWRITE_TAC[]]);;

(* Uniqueness: two solutions with the same initial value agree.            *)
let NS_PF_PULSE_LINODE_UNIQUE = prove
 (`!(A:real^1->real^N^N) (g:real^1->real^N) a b u w.
     drop a <= drop b /\ (!i j. (\v. lift(A v$i$j)) continuous_on interval[a,b]) /\
     (!v. v IN interval[a,b]
          ==> (u has_vector_derivative (A v ** u v + g v)) (at v within interval[a,b]) /\
              (w has_vector_derivative (A v ** w v + g v)) (at v within interval[a,b])) /\
     u a = w a
     ==> !v. v IN interval[a,b] ==> u v = w v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`A:real^1->real^N^N`; `interval[a:real^1,b]`] NS_PF_PULSE_MATRIX_BOUND) THEN
  ASM_REWRITE_TAC[COMPACT_INTERVAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`\v. (u:real^1->real^N) v - w v`;
                 `\v. (A:real^1->real^N^N) v ** ((u:real^1->real^N) v - w v)`;
                 `\v:real^1. K * drop v`; `\v:real^1. (K:real)`; `\v:real^1. &0`;
                 `a:real^1`; `b:real^1`] NS_PF_PULSE_LOGNORM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LE_REFL; REAL_MUL_RZERO; REAL_ADD_RID] THEN REPEAT CONJ_TAC THENL
     [X_GEN_TAC `v:real^1` THEN DISCH_TAC THEN CONJ_TAC THENL
       [SUBGOAL_THEN
         `(A:real^1->real^N^N) v ** ((u:real^1->real^N) v - w v) =
          (A v ** u v + g v) - (A v ** w v + g v)`
        SUBST1_TAC THENL
         [REWRITE_TAC[MATRIX_VECTOR_MUL_SUB_LDISTRIB] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_SUB THEN ASM_SIMP_TAC[];
        REWRITE_TAC[o_DEF; LIFT_CMUL; LIFT_DROP] THEN
        SUBGOAL_THEN `lift K = K % vec 1` SUBST1_TAC THENL
         [REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL; LIFT_DROP; DROP_VEC] THEN REAL_ARITH_TAC;
          ALL_TAC] THEN
        MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_CMUL THEN REWRITE_TAC[HAS_VECTOR_DERIVATIVE_ID]];
      REWRITE_TAC[o_DEF; LIFT_NUM; CONTINUOUS_ON_CONST];
      X_GEN_TAC `v:real^1` THEN DISCH_TAC THEN
      TRANS_TAC REAL_LE_TRANS
       `norm((u:real^1->real^N) v - w v) *
        norm((A:real^1->real^N^N) v ** (u v - w v))` THEN
      REWRITE_TAC[NORM_CAUCHY_SCHWARZ] THEN REWRITE_TAC[REAL_POW_2] THEN
      ONCE_REWRITE_TAC[REAL_ARITH `K * x * x = x * (K * x)`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[NORM_POS_LE]];
    ALL_TAC] THEN
  DISCH_TAC THEN X_GEN_TAC `v:real^1` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:real^1`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[VECTOR_SUB_REFL; NORM_0; REAL_MUL_RZERO; LIFT_NUM; INTEGRAL_0;
              DROP_VEC; REAL_ADD_LID] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `norm((u:real^1->real^N) v - w v) = &0` MP_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ x <= &0 ==> x = &0`) THEN
    REWRITE_TAC[NORM_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_LCANCEL_IMP THEN EXISTS_TAC `exp(--(K * drop(v:real^1)))` THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LT; REAL_MUL_RZERO];
    REWRITE_TAC[NORM_EQ_0; VECTOR_SUB_EQ]]);;

(* The derivative of the primitive x0 + int_a^v h.                          *)
let NS_PF_PULSE_PRIMITIVE_VDERIV = prove
 (`!(h:real^1->real^N) x0 a b.
     h continuous_on interval[a,b]
     ==> !v. v IN interval[a,b]
             ==> ((\v. x0 + integral (interval[a,v]) h) has_vector_derivative h v)
                 (at v within interval[a,b])`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(h:real^1->real^N) v = vec 0 + h v` SUBST1_TAC THENL
   [REWRITE_TAC[VECTOR_ADD_LID]; ALL_TAC] THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_ADD THEN REWRITE_TAC[HAS_VECTOR_DERIVATIVE_CONST] THEN
  MP_TAC(ISPECL [`h:real^1->real^N`; `a:real^1`; `b:real^1`] INTEGRAL_HAS_VECTOR_DERIVATIVE) THEN
  ASM_SIMP_TAC[]);;

(* The real^1 derivative of c exp(L (s - a0)) / L.                          *)
let NS_PF_PULSE_EXP_LIFT_VDERIV = prove
 (`!c L a0 (s:real^1).
     &0 < L
     ==> ((\s:real^1. lift(c * exp(L * (drop s - a0)) / L)) has_vector_derivative
          lift(c * exp(L * (drop s - a0)))) (at s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(INST [`\x. c * exp(L * (x - a0)) / L`,`f:real->real`;
               `c * exp(L * (drop s - a0))`,`f':real`;
               `drop(s:real^1)`,`x:real`] HAS_REAL_VECTOR_DERIVATIVE_AT) THEN
  REWRITE_TAC[o_DEF; LIFT_DROP] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  REAL_DIFF_TAC THEN UNDISCH_TAC `&0 < L` THEN CONV_TAC REAL_FIELD);;

(* Integral of a function bounded by c exp(L (s - a)).                       *)
let NS_PF_PULSE_INTEGRAL_EXP_BOUND = prove
 (`!(h:real^1->real^N) a v c L.
     drop a <= drop v /\ &0 < L /\ h continuous_on interval[a,v] /\
     (!s. s IN interval[a,v] ==> norm(h s) <= c * exp(L * (drop s - drop a)))
     ==> norm(integral (interval[a,v]) h) <= c * exp(L * (drop v - drop a)) / L`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= c` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `a:real^1`) THEN
    ASM_REWRITE_TAC[IN_INTERVAL_1; REAL_LE_REFL; REAL_SUB_REFL; REAL_MUL_RZERO;
                    REAL_EXP_0; REAL_MUL_RID] THEN
    MP_TAC(ISPEC `(h:real^1->real^N) a` NORM_POS_LE) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\s:real^1. lift(c * exp(L * (drop s - drop a)))) has_integral
     (lift(c * exp(L * (drop v - drop a)) / L) - lift(c * exp(L * (drop a - drop a)) / L)))
    (interval[a,v])`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\s:real^1. lift(c * exp(L * (drop s - drop a)) / L)`;
                   `\s:real^1. lift(c * exp(L * (drop s - drop a)))`;
                   `a:real^1`; `v:real^1`] FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
    MATCH_MP_TAC NS_PF_PULSE_EXP_LIFT_VDERIV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `drop(integral (interval[a,v]) (\s:real^1. lift(c * exp(L * (drop s - drop a)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_NORM_BOUND_INTEGRAL THEN ASM_REWRITE_TAC[LIFT_DROP] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN ASM_REWRITE_TAC[];
      ASM_MESON_TAC[integrable_on]];
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
    REWRITE_TAC[DROP_SUB; LIFT_DROP; REAL_SUB_REFL; REAL_MUL_RZERO; REAL_EXP_0;
                REAL_MUL_RID] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= y ==> x - y <= x`) THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_LE_DIV; REAL_POS; REAL_LT_IMP_LE]]);;

(* A sequence with a geometric Cauchy bound has a limit with the same bound.*)
let NS_PF_PULSE_GEOM_LIMIT = prove
 (`!(f:num->A->real^N) s C.
     (!m n x. n <= m /\ x IN s ==> norm(f m x - f n x) <= C * inv(&2) pow n)
     ==> ?l. !n x. x IN s ==> norm(f n x - l x) <= C * inv(&2) pow n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!x. ?y. x IN s ==> (((\m. (f:num->A->real^N) m x) --> y) sequentially)`
  MP_TAC THENL
   [X_GEN_TAC `x:A` THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC THEN
    REWRITE_TAC[CONVERGENT_EQ_CAUCHY; cauchy] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`inv(&2)`; `e / (abs C + &1)`] REAL_ARCH_POW_INV) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `!m n. N <= n /\ n <= m ==> dist((f:num->A->real^N) m x,f n x) < e`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[dist] THEN
      TRANS_TAC REAL_LET_TRANS `C * inv(&2) pow n` THEN ASM_SIMP_TAC[] THEN
      TRANS_TAC REAL_LET_TRANS `abs C * inv(&2) pow N` THEN CONJ_TAC THENL
       [TRANS_TAC REAL_LE_TRANS `abs C * inv(&2) pow n` THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
          MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
          MATCH_MP_TAC REAL_POW_MONO_INV THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
        TRANS_TAC REAL_LET_TRANS `(abs C + &1) * inv(&2) pow N` THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
           [REAL_ARITH_TAC; MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC];
          FIRST_X_ASSUM(MP_TAC o check (is_binary "real_lt" o concl)) THEN
          SIMP_TAC[REAL_LT_RDIV_EQ; REAL_ARITH `&0 < abs C + &1`] THEN REAL_ARITH_TAC]];
      ALL_TAC] THEN
    REWRITE_TAC[GE] THEN MAP_EVERY X_GEN_TAC [`m:num`; `n:num`] THEN STRIP_TAC THEN
    DISJ_CASES_TAC(ARITH_RULE `n <= m \/ m <= n:num`) THENL
     [ASM_SIMP_TAC[]; ONCE_REWRITE_TAC[DIST_SYM] THEN ASM_SIMP_TAC[]];
    REWRITE_TAC[SKOLEM_THM] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `l:A->real^N` THEN DISCH_TAC THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `x:A`] THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[NORM_SUB] THEN
    MATCH_MP_TAC(ISPEC `sequentially` LIM_NORM_UBOUND) THEN
    EXISTS_TAC `\m. (f:num->A->real^N) m x - f n x` THEN
    REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
     [MATCH_MP_TAC LIM_SUB THEN REWRITE_TAC[LIM_CONST] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN EXISTS_TAC `n:num` THEN
      ASM_SIMP_TAC[]]]);;

(* One Picard step halves an exponentially weighted bound (K <= L).         *)
let NS_PF_PULSE_PICARD_STEP = prove
 (`!(A:real^1->real^N^N) a b v (p1:real^1->real^N) p0 K B L.
     drop a <= drop v /\ interval[a,v] SUBSET interval[a,b] /\
     (!i j. (\v. lift(A v$i$j)) continuous_on interval[a,b]) /\
     p1 continuous_on interval[a,b] /\ p0 continuous_on interval[a,b] /\
     &0 <= K /\ (!v x. v IN interval[a,b] ==> norm(A v ** x) <= K * norm x) /\
     &0 < L /\ K <= L /\ &0 <= B /\
     (!s. s IN interval[a,b] ==> norm(p1 s - p0 s) <= B * exp((&2 * L) * (drop s - drop a)))
     ==> norm(integral (interval[a,v]) (\s. A s ** (p1 s - p0 s))) <=
         (B / &2) * exp((&2 * L) * (drop v - drop a))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\s. (A:real^1->real^N^N) s ** ((p1:real^1->real^N) s - p0 s)`;
                 `a:real^1`; `v:real^1`; `K * B`; `&2 * L`]
         NS_PF_PULSE_INTEGRAL_EXP_BOUND) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_ARITH `&0 < &2 * L <=> &0 < L`] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `interval[a:real^1,b]` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_PULSE_MATVEC_CONTINUOUS THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_ON_SUB THEN
      ASM_REWRITE_TAC[ETA_AX];
      X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN
      SUBGOAL_THEN `s IN interval[a:real^1,b]` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `K * norm((p1:real^1->real^N) s - p0 s)` THEN
      ASM_SIMP_TAC[] THEN ONCE_REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> n <= y ==> n <= z`) THEN
  ABBREV_TAC `E = exp((&2 * L) * (drop v - drop a))` THEN
  SUBGOAL_THEN `&0 <= E` ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN REWRITE_TAC[REAL_EXP_POS_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `(B / &2) * E - (K * B) * E / (&2 * L) = ((L - K) / (&2 * L)) * B * E`
  MP_TAC THENL [UNDISCH_TAC `&0 < L` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= y ==> a - b = y ==> b <= a`) THEN
  REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC);;

(* The Picard iterates: continuity and the geometric difference bounds.     *)
let NS_PF_PULSE_PICARD_BOUNDS = prove
 (`!(A:real^1->real^N^N) (g:real^1->real^N) a b x0 (phi:num->real^1->real^N) K G0 L.
     drop a <= drop b /\ (!i j. (\v. lift(A v$i$j)) continuous_on interval[a,b]) /\
     g continuous_on interval[a,b] /\
     (!v x. v IN interval[a,b] ==> norm(A v ** x) <= K * norm x) /\
     (!s. s IN interval[a,b] ==> norm(A s ** x0 + g s) <= G0) /\
     &0 < L /\ K <= L /\
     (!v. phi 0 v = x0) /\
     (!n v. phi (SUC n) v = x0 + integral (interval[a,v]) (\s. A s ** phi n s + g s))
     ==> (!n. phi n continuous_on interval[a,b]) /\
         (!n v. v IN interval[a,b]
                ==> norm(phi (SUC n) v - phi n v) <=
                    (G0 / (&2 * L)) * inv(&2) pow n * exp((&2 * L) * (drop v - drop a)))`,
  REPEAT GEN_TAC THEN
  INTRO_TAC "ab Acont gcont Kb G0b L0 KL phi0 rec" THEN
  SUBGOAL_THEN `&0 <= K` ASSUME_TAC THENL
   [USE_THEN "Kb" (MP_TAC o SPECL [`a:real^1`; `basis 1:real^N`]) THEN
    SIMP_TAC[IN_INTERVAL_1; REAL_LE_REFL; NORM_BASIS; DIMINDEX_GE_1; LE_REFL;
             ASSUME `drop a <= drop b`; REAL_MUL_RID] THEN
    MP_TAC(ISPEC `(A:real^1->real^N^N) a ** basis 1` NORM_POS_LE) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= G0` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `norm((A:real^1->real^N^N) a ** x0 + g a)` THEN
    REWRITE_TAC[NORM_POS_LE] THEN USE_THEN "G0b" MATCH_MP_TAC THEN
    REWRITE_TAC[IN_INTERVAL_1] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. (phi:num->real^1->real^N) n continuous_on interval[a,b]` ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [SUBGOAL_THEN `(phi:num->real^1->real^N) 0 = \v. x0` SUBST1_TAC THENL
       [ASM_REWRITE_TAC[FUN_EQ_THM]; REWRITE_TAC[CONTINUOUS_ON_CONST]];
      SUBGOAL_THEN
       `(phi:num->real^1->real^N) (SUC n) =
        \v. x0 + integral (interval[a,v]) (\s. (A:real^1->real^N^N) s ** phi n s + g s)`
      SUBST1_TAC THENL [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
      MATCH_MP_TAC NS_PF_PULSE_VDERIV_CONTINUOUS_ON THEN
      EXISTS_TAC `\v. (A:real^1->real^N^N) v ** (phi:num->real^1->real^N) n v + g v` THEN
      MATCH_MP_TAC NS_PF_PULSE_PRIMITIVE_VDERIV THEN
      MATCH_MP_TAC CONTINUOUS_ON_ADD THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_PF_PULSE_MATVEC_CONTINUOUS THEN ASM_REWRITE_TAC[ETA_AX]];
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC]] THEN
  INDUCT_TAC THEN X_GEN_TAC `v:real^1` THEN DISCH_TAC THEN
  (SUBGOAL_THEN `interval[a:real^1,v] SUBSET interval[a,b] /\ drop a <= drop v`
   STRIP_ASSUME_TAC THENL
    [RULE_ASSUM_TAC(REWRITE_RULE[IN_INTERVAL_1]) THEN REWRITE_TAC[SUBSET_INTERVAL_1] THEN
     ASM_REAL_ARITH_TAC;
     ALL_TAC]) THENL
   [USE_THEN "rec" (fun th -> SUBST1_TAC(SPECL [`0`; `v:real^1`] th)) THEN
    REMOVE_THEN "rec" (K ALL_TAC) THEN
    ASM_REWRITE_TAC[real_pow; REAL_MUL_LID] THEN
    REWRITE_TAC[VECTOR_ARITH `(x0 + i) - x0:real^N = i`] THEN
    MP_TAC(ISPECL [`\s. (A:real^1->real^N^N) s ** x0 + g s`; `a:real^1`; `v:real^1`;
                   `G0:real`; `&2 * L`] NS_PF_PULSE_INTEGRAL_EXP_BOUND) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[REAL_ARITH `&0 < &2 * L <=> &0 < L`] THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `interval[a:real^1,b]` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_ON_ADD THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`A:real^1->real^N^N`; `\s:real^1. (x0:real^N)`;
                       `interval[a:real^1,b]`] NS_PF_PULSE_MATVEC_CONTINUOUS) THEN
        ASM_REWRITE_TAC[CONTINUOUS_ON_CONST];
        X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN
        TRANS_TAC REAL_LE_TRANS `G0:real` THEN CONJ_TAC THENL
         [USE_THEN "G0b" MATCH_MP_TAC THEN ASM SET_TAC[]; ALL_TAC] THEN
        GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_REWRITE_TAC[] THEN
        MP_TAC(SPEC `(&2 * L) * (drop s - drop a)` REAL_EXP_LE_X) THEN
        MATCH_MP_TAC(REAL_ARITH `&0 <= y ==> &1 + y <= e ==> &1 <= e`) THEN
        MATCH_MP_TAC REAL_LE_MUL THEN
        RULE_ASSUM_TAC(REWRITE_RULE[IN_INTERVAL_1]) THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC(REAL_ARITH `x = y ==> n <= x ==> n <= y`) THEN
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC];
    SUBGOAL_THEN
     `(phi:num->real^1->real^N) (SUC(SUC n)) v - phi (SUC n) v =
      integral (interval[a,v]) (\s. (A:real^1->real^N^N) s ** (phi (SUC n) s - phi n s))`
    SUBST1_TAC THENL
     [USE_THEN "rec" (fun th -> SUBST1_TAC(SPECL [`SUC n`; `v:real^1`] th) THEN
                                 SUBST1_TAC(SPECL [`n:num`; `v:real^1`] th)) THEN
      REMOVE_THEN "rec" (K ALL_TAC) THEN
      REWRITE_TAC[VECTOR_ARITH `(x0 + i) - (x0 + j):real^N = i - j`] THEN
      MP_TAC(ISPECL
       [`\s. (A:real^1->real^N^N) s ** (phi:num->real^1->real^N) (SUC n) s + g s`;
        `\s. (A:real^1->real^N^N) s ** (phi:num->real^1->real^N) n s + g s`;
        `interval[a:real^1,v]`] INTEGRAL_SUB) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
        MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `interval[a:real^1,b]` THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_ON_ADD THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC NS_PF_PULSE_MATVEC_CONTINUOUS THEN REWRITE_TAC[ETA_AX] THEN
        ASM_REWRITE_TAC[];
        DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
        GEN_TAC THEN REWRITE_TAC[MATRIX_VECTOR_MUL_SUB_LDISTRIB] THEN VECTOR_ARITH_TAC];
      ALL_TAC] THEN
    REMOVE_THEN "rec" (K ALL_TAC) THEN
    MP_TAC(ISPECL [`A:real^1->real^N^N`; `a:real^1`; `b:real^1`; `v:real^1`;
                   `(phi:num->real^1->real^N) (SUC n)`; `(phi:num->real^1->real^N) n`;
                   `K:real`; `(G0 / (&2 * L)) * inv(&2) pow n`; `L:real`]
           NS_PF_PULSE_PICARD_STEP) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC];
        ONCE_REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC(REAL_ARITH `x = y ==> n <= x ==> n <= y`) THEN
      REWRITE_TAC[real_pow] THEN REAL_ARITH_TAC]]);;

(* Telescoping a geometric difference bound.                                 *)
let NS_PF_PULSE_TELESCOPE = prove
 (`!(f:num->A->real^N) s B.
     (!n x. x IN s ==> norm(f (SUC n) x - f n x) <= B * inv(&2) pow n)
     ==> !m n x. n <= m /\ x IN s ==> norm(f m x - f n x) <= (&2 * B) * inv(&2) pow n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!d n x. x IN s
            ==> norm((f:num->A->real^N) (n + d) x - f n x) <=
                (&2 * B) * (inv(&2) pow n - inv(&2) pow (n + d))`
  ASSUME_TAC THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[ADD_CLAUSES; VECTOR_SUB_REFL; NORM_0; REAL_SUB_REFL; REAL_MUL_RZERO;
                  REAL_LE_REFL];
      REPEAT STRIP_TAC THEN REWRITE_TAC[ADD_CLAUSES] THEN
      TRANS_TAC REAL_LE_TRANS
       `norm((f:num->A->real^N) (SUC(n + d)) x - f (n + d) x) +
        norm((f:num->A->real^N) (n + d) x - f n x)` THEN
      CONJ_TAC THENL [CONV_TAC NORM_ARITH; ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS
       `B * inv(&2) pow (n + d) + (&2 * B) * (inv(&2) pow n - inv(&2) pow (n + d))` THEN
      CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_ADD2 THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[real_pow] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m - n:num`; `n:num`; `x:A`]) THEN
  ASM_SIMP_TAC[ARITH_RULE `n <= m ==> n + m - n = m:num`] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= b * c ==> x <= b * (a - c) ==> x <= b * a`) THEN
  MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `x:A`]) THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPEC `(f:num->A->real^N) (SUC n) x - f n x` NORM_POS_LE) THEN
    MP_TAC(SPECL [`inv(&2)`; `n:num`] REAL_POW_LT) THEN
    REWRITE_TAC[REAL_ARITH `&0 < inv(&2)`] THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= B * inv(&2) pow n` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_MUL_EQ] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC]);;

(* The limit of the Picard iterates solves the integral equation.           *)
let NS_PF_PULSE_PICARD_LIMIT_EQ = prove
 (`!(A:real^1->real^N^N) (g:real^1->real^N) a b x0 (phi:num->real^1->real^N) l K C.
     drop a <= drop b /\ (!i j. (\v. lift(A v$i$j)) continuous_on interval[a,b]) /\
     g continuous_on interval[a,b] /\ &0 <= K /\
     (!v x. v IN interval[a,b] ==> norm(A v ** x) <= K * norm x) /\
     (!n. phi n continuous_on interval[a,b]) /\ l continuous_on interval[a,b] /\
     (!n v. phi (SUC n) v = x0 + integral (interval[a,v]) (\s. A s ** phi n s + g s)) /\
     (!n v. v IN interval[a,b] ==> norm(phi n v - l v) <= C * inv(&2) pow n)
     ==> !v. v IN interval[a,b]
             ==> l v = x0 + integral (interval[a,v]) (\s. A s ** l s + g s)`,
  REPEAT GEN_TAC THEN INTRO_TAC "ab Acont gcont K0 Kb phic lc rec lim" THEN
  X_GEN_TAC `v:real^1` THEN DISCH_TAC THEN
  SUBGOAL_THEN `interval[a:real^1,v] SUBSET interval[a,b] /\ drop a <= drop v /\ drop v <= drop b`
  STRIP_ASSUME_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[IN_INTERVAL_1]) THEN REWRITE_TAC[SUBSET_INTERVAL_1] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= C` ASSUME_TAC THENL
   [USE_THEN "lim" (MP_TAC o SPECL [`0`; `v:real^1`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; REWRITE_TAC[real_pow; REAL_MUL_RID]] THEN
    MP_TAC(ISPEC `(phi:num->real^1->real^N) 0 v - l v` NORM_POS_LE) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM VECTOR_SUB_EQ] THEN REWRITE_TAC[GSYM NORM_EQ_0] THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ x <= &0 ==> x = &0`) THEN REWRITE_TAC[NORM_POS_LE] THEN
  MATCH_MP_TAC NS_PF_PULSE_LE_EPS THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  REWRITE_TAC[REAL_ADD_LID] THEN
  ABBREV_TAC `D = C * (&1 + K * (drop b - drop a))` THEN
  SUBGOAL_THEN `&0 <= D` ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= &1 + x`) THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`inv(&2)`; `e / (D + &1)`] REAL_ARCH_POW_INV) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    DISCH_THEN(X_CHOOSE_TAC `n:num`)] THEN
  SUBGOAL_THEN
   `(phi:num->real^1->real^N) (SUC n) v - (x0 + integral (interval[a,v]) (\s. A s ** l s + g s)) =
    integral (interval[a,v]) (\s. (A:real^1->real^N^N) s ** (phi n s - l s))`
  ASSUME_TAC THENL
   [USE_THEN "rec" (fun th -> SUBST1_TAC(SPECL [`n:num`; `v:real^1`] th)) THEN
    REWRITE_TAC[VECTOR_ARITH `(x0 + i) - (x0 + j):real^N = i - j`] THEN
    MP_TAC(ISPECL
     [`\s. (A:real^1->real^N^N) s ** (phi:num->real^1->real^N) n s + g s`;
      `\s. (A:real^1->real^N^N) s ** (l:real^1->real^N) s + g s`;
      `interval[a:real^1,v]`] INTEGRAL_SUB) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `interval[a:real^1,b]` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_ON_ADD THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_PF_PULSE_MATVEC_CONTINUOUS THEN REWRITE_TAC[ETA_AX] THEN
      ASM_REWRITE_TAC[];
      DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
      GEN_TAC THEN REWRITE_TAC[MATRIX_VECTOR_MUL_SUB_LDISTRIB] THEN VECTOR_ARITH_TAC];
    ALL_TAC] THEN
  REMOVE_THEN "rec" (K ALL_TAC) THEN
  SUBGOAL_THEN
   `norm(integral (interval[a,v]) (\s. (A:real^1->real^N^N) s ** ((phi:num->real^1->real^N) n s - l s)))
    <= (K * C * inv(&2) pow n) * (drop v - drop a)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\s. (A:real^1->real^N^N) s ** ((phi:num->real^1->real^N) n s - l s)`;
                   `a:real^1`; `v:real^1`;
                   `integral (interval[a,v]) (\s. (A:real^1->real^N^N) s ** ((phi:num->real^1->real^N) n s - l s))`;
                   `K * C * inv(&2) pow n`] HAS_INTEGRAL_BOUND) THEN
    ASM_SIMP_TAC[CONTENT_1] THEN DISCH_THEN MATCH_MP_TAC THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
      REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL] THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `interval[a:real^1,b]` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_PULSE_MATVEC_CONTINUOUS THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_ON_SUB THEN ASM_REWRITE_TAC[ETA_AX];
      X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN
      SUBGOAL_THEN `s IN interval[a:real^1,b]` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
      TRANS_TAC REAL_LE_TRANS `K * norm((phi:num->real^1->real^N) n s - l s)` THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `norm((l:real^1->real^N) v - phi (SUC n) v) +
    norm((phi:num->real^1->real^N) (SUC n) v - (x0 + integral (interval[a,v]) (\s. A s ** l s + g s)))` THEN
  CONJ_TAC THENL [CONV_TAC NORM_ARITH; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS `C * inv(&2) pow (SUC n) + (K * C * inv(&2) pow n) * (drop v - drop a)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_ADD2 THEN ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[NORM_SUB] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `D * inv(&2) pow n` THEN CONJ_TAC THENL
   [EXPAND_TAC "D" THEN REWRITE_TAC[real_pow] THEN
    SUBGOAL_THEN `&0 <= C * inv(&2) pow n /\ &0 <= K * C * inv(&2) pow n` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[REAL_POW_LE; REAL_ARITH `&0 <= inv(&2)`];
      ALL_TAC] THEN
    SUBGOAL_THEN `(K * C * inv(&2) pow n) * (drop v - drop a) <=
                  (K * C * inv(&2) pow n) * (drop b - drop a)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `&0 <= C * inv(&2) pow n` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LT_IMP_LE THEN
  TRANS_TAC REAL_LET_TRANS `(D + &1) * inv(&2) pow n` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN SIMP_TAC[REAL_POW_LE; REAL_ARITH `&0 <= inv(&2)`] THEN
    REAL_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o check (is_binary "real_lt" o concl)) THEN
    SIMP_TAC[REAL_LT_RDIV_EQ; REAL_ARITH `&0 <= D ==> &0 < D + &1`; ASSUME `&0 <= D`] THEN
    REAL_ARITH_TAC]);;

(* Existence for linear systems with continuous coefficients (Picard).      *)
let NS_PF_PULSE_LINODE_EXISTS = prove
 (`!(A:real^1->real^N^N) (g:real^1->real^N) a b x0.
     drop a <= drop b /\ (!i j. (\v. lift(A v$i$j)) continuous_on interval[a,b]) /\
     g continuous_on interval[a,b]
     ==> ?u. u a = x0 /\ u continuous_on interval[a,b] /\
             (!v. v IN interval[a,b]
                  ==> (u has_vector_derivative (A v ** u v + g v)) (at v within interval[a,b]))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`A:real^1->real^N^N`; `interval[a:real^1,b]`] NS_PF_PULSE_MATRIX_BOUND) THEN
  ASM_REWRITE_TAC[COMPACT_INTERVAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `(\s. (A:real^1->real^N^N) s ** x0 + g s) continuous_on interval[a,b]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_ADD THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`A:real^1->real^N^N`; `\s:real^1. (x0:real^N)`; `interval[a:real^1,b]`]
      NS_PF_PULSE_MATVEC_CONTINUOUS) THEN ASM_REWRITE_TAC[CONTINUOUS_ON_CONST];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?G0. !s. s IN interval[a,b] ==> norm((A:real^1->real^N^N) s ** x0 + g s) <= G0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\s. (A:real^1->real^N^N) s ** x0 + g s`; `interval[a:real^1,b]`]
      COMPACT_CONTINUOUS_IMAGE) THEN
    ASM_REWRITE_TAC[COMPACT_INTERVAL] THEN
    DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= G0` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `norm((A:real^1->real^N^N) a ** x0 + g a)` THEN
    REWRITE_TAC[NORM_POS_LE] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[IN_INTERVAL_1] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `L = K + &1` THEN
  SUBGOAL_THEN `&0 < L /\ K <= L` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\v:real^1. (x0:real^N)`;
    `\(p:real^1->real^N) (n:num).
       \v. x0 + integral (interval[a,v]) (\s. (A:real^1->real^N^N) s ** p s + g s)`]
   num_RECURSION) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `phi:num->real^1->real^N` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `(!v. (phi:num->real^1->real^N) 0 v = x0) /\
    (!n v. phi (SUC n) v =
           x0 + integral (interval[a,v]) (\s. (A:real^1->real^N^N) s ** phi n s + g s))`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`A:real^1->real^N^N`; `g:real^1->real^N`; `a:real^1`; `b:real^1`;
                 `x0:real^N`; `phi:num->real^1->real^N`; `K:real`; `G0:real`; `L:real`]
         NS_PF_PULSE_PICARD_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "diff")) THEN
  ABBREV_TAC `B = (G0 / (&2 * L)) * exp((&2 * L) * (drop b - drop a))` THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [EXPAND_TAC "B" THEN MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n v. v IN interval[a,b]
          ==> norm((phi:num->real^1->real^N) (SUC n) v - phi n v) <= B * inv(&2) pow n`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "diff" (MP_TAC o SPECL [`n:num`; `v:real^1`]) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN EXPAND_TAC "B" THEN
    MATCH_MP_TAC(REAL_ARITH `c * i * e1 <= c * i * e2 ==> c * i * e1 <= (c * e2) * i`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    RULE_ASSUM_TAC(REWRITE_RULE[IN_INTERVAL_1]) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`phi:num->real^1->real^N`; `interval[a:real^1,b]`; `B:real`]
         NS_PF_PULSE_TELESCOPE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`phi:num->real^1->real^N`; `interval[a:real^1,b]`; `&2 * B`]
         NS_PF_PULSE_GEOM_LIMIT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `l:real^1->real^N`) THEN
  SUBGOAL_THEN `(l:real^1->real^N) continuous_on interval[a,b]` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPEC `sequentially` CONTINUOUS_UNIFORM_LIMIT) THEN
    EXISTS_TAC `phi:num->real^1->real^N` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_TRUE] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN REWRITE_TAC[EVENTUALLY_SEQUENTIALLY] THEN
    MP_TAC(ISPECL [`inv(&2)`; `e / (&2 * B + &1)`] REAL_ARCH_POW_INV) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
    X_GEN_TAC `n:num` THEN DISCH_TAC THEN X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
    TRANS_TAC REAL_LET_TRANS `(&2 * B) * inv(&2) pow n` THEN ASM_SIMP_TAC[] THEN
    TRANS_TAC REAL_LET_TRANS `(&2 * B + &1) * inv(&2) pow N` THEN CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `(&2 * B) * inv(&2) pow N` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_POW_MONO_INV THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC];
      FIRST_X_ASSUM(MP_TAC o check (is_binary "real_lt" o concl)) THEN
      SIMP_TAC[REAL_LT_RDIV_EQ; ASSUME `&0 <= B`;
               REAL_ARITH `&0 <= B ==> &0 < &2 * B + &1`] THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`A:real^1->real^N^N`; `g:real^1->real^N`; `a:real^1`; `b:real^1`;
                 `x0:real^N`; `phi:num->real^1->real^N`; `l:real^1->real^N`; `K:real`;
                 `&2 * B`] NS_PF_PULSE_PICARD_LIMIT_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  EXISTS_TAC `\v. x0 + integral (interval[a,v]) (\s. (A:real^1->real^N^N) s ** l s + g s)` THEN
  SUBGOAL_THEN
   `!v. v IN interval[a,b]
        ==> ((\v. x0 + integral (interval[a,v]) (\s. (A:real^1->real^N^N) s ** l s + g s))
             has_vector_derivative (A v ** l v + g v)) (at v within interval[a,b])`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_PRIMITIVE_VDERIV THEN
    MATCH_MP_TAC CONTINUOUS_ON_ADD THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_PULSE_MATVEC_CONTINUOUS THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[INTEGRAL_REFL; VECTOR_ADD_RID];
    MATCH_MP_TAC NS_PF_PULSE_VDERIV_CONTINUOUS_ON THEN
    EXISTS_TAC `\v. (A:real^1->real^N^N) v ** l v + g v` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `v:real^1` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:real^1` o check (fun th ->
      can (find_term (fun t -> is_const t && fst(dest_const t) = "has_vector_derivative"))
          (concl th))) THEN
    ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:real^1` o check (fun th ->
      is_forall(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "integral")) (concl th) &&
      not(can (find_term (fun t -> is_const t && fst(dest_const t) = "has_vector_derivative"))
              (concl th)))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Generic layer 3: continuity of lifted real expressions, the projected     *)
(* operator A_Phi of (7.6), and the generic projected tangent ODE (the       *)
(* second conjunct of Proposition 7.2, Lean TangentODE): existence and       *)
(* uniqueness on interval[a,b], with n . u = 0 preserved.                    *)
(* ------------------------------------------------------------------------- *)

(* Continuity of lifted real-valued expressions (on any set).              *)
let NS_PF_PULSE_LCONT_ADD = prove
 (`!(f:real^M->real) g s.
     (\x. lift(f x)) continuous_on s /\ (\x. lift(g x)) continuous_on s
     ==> (\x. lift(f x + g x)) continuous_on s`,
  SIMP_TAC[LIFT_ADD; CONTINUOUS_ON_ADD]);;

let NS_PF_PULSE_LCONT_SUB = prove
 (`!(f:real^M->real) g s.
     (\x. lift(f x)) continuous_on s /\ (\x. lift(g x)) continuous_on s
     ==> (\x. lift(f x - g x)) continuous_on s`,
  SIMP_TAC[LIFT_SUB; CONTINUOUS_ON_SUB]);;

let NS_PF_PULSE_LCONT_NEG = prove
 (`!(f:real^M->real) s.
     (\x. lift(f x)) continuous_on s ==> (\x. lift(--(f x))) continuous_on s`,
  SIMP_TAC[LIFT_NEG; CONTINUOUS_ON_NEG]);;

let NS_PF_PULSE_LCONT_MUL = prove
 (`!(f:real^M->real) g s.
     (\x. lift(f x)) continuous_on s /\ (\x. lift(g x)) continuous_on s
     ==> (\x. lift(f x * g x)) continuous_on s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_CMUL] THEN
  MATCH_MP_TAC CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[o_DEF]);;

let NS_PF_PULSE_LCONT_INV = prove
 (`!(f:real^M->real) s.
     (\x. lift(f x)) continuous_on s /\ (!x. x IN s ==> ~(f x = &0))
     ==> (\x. lift(inv(f x))) continuous_on s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^M->real`; `s:real^M->bool`] CONTINUOUS_ON_INV) THEN
  ASM_REWRITE_TAC[o_DEF]);;

let NS_PF_PULSE_LCONT_DIV = prove
 (`!(f:real^M->real) g s.
     (\x. lift(f x)) continuous_on s /\ (\x. lift(g x)) continuous_on s /\
     (!x. x IN s ==> ~(g x = &0))
     ==> (\x. lift(f x / g x)) continuous_on s`,
  SIMP_TAC[real_div; NS_PF_PULSE_LCONT_MUL; NS_PF_PULSE_LCONT_INV]);;

let NS_PF_PULSE_LCONT_CONST = prove
 (`!(c:real) (s:real^M->bool). (\x. lift c) continuous_on s`,
  REWRITE_TAC[CONTINUOUS_ON_CONST]);;

(* A small recursive tactic for goals (\x. lift(expr)) continuous_on s.     *)
let NS_PF_PULSE_LCONT_TAC =
  let rec tac g =
    (FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE
     MATCH_ACCEPT_TAC NS_PF_PULSE_LCONT_CONST ORELSE
     (MATCH_MP_TAC NS_PF_PULSE_LCONT_NEG THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_PULSE_LCONT_ADD THEN CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_PULSE_LCONT_SUB THEN CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_PULSE_LCONT_MUL THEN CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_PULSE_LCONT_DIV THEN REPEAT CONJ_TAC THEN tac)) g in
  tac;;

(* Entry continuity for all indices from the in-range ones.                 *)
let NS_PF_PULSE_ENTRIES_ALL = prove
 (`!(A:real^P->real^M^N) s.
     (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:M)
            ==> (\v. lift(A v$i$j)) continuous_on s)
     ==> !i j. (\v. lift(A v$i$j)) continuous_on s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `i:num` (INST_TYPE [`:real^M`,`:A`] FINITE_INDEX_INRANGE)) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `j:num` (INST_TYPE [`:real`,`:A`; `:M`,`:N`] FINITE_INDEX_INRANGE)) THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[]);;

(* The matrix A_Phi of (7.6) acts as the operator ns_Aphi.                  *)
let NS_PF_PULSE_AMAT_APHI = prove
 (`!(K:real^3^3) (n:real^3) (n':real^3) (t:real^3).
     ns_Amat K n n' ** t = ns_Aphi K n n' t`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; ns_Amat; ns_Aphi; matrix_vector_mul; transp;
           LAMBDA_BETA; ARITH; SUM_3; DOT_3; VECTOR_ADD_COMPONENT; VECTOR_NEG_COMPONENT;
           VECTOR_MUL_COMPONENT] THEN
  REWRITE_TAC[real_div] THEN CONV_TAC REAL_RING);;

(* The normal component of A_Phi t is - n' . t (moving-plane identity).     *)
let NS_PF_PULSE_AMAT_NORMAL = prove
 (`!(K:real^3^3) (n:real^3) (n':real^3) (t:real^3).
     ~(n dot n = &0) ==> n dot (ns_Amat K n n' ** t) = --(n' dot t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_PULSE_AMAT_APHI; ns_Aphi] THEN
  REWRITE_TAC[DOT_RADD; DOT_RNEG; DOT_RMUL] THEN
  UNDISCH_TAC `~((n:real^3) dot n = &0)` THEN CONV_TAC REAL_FIELD);;

(* The projection onto the plane orthogonal to n.                           *)
let NS_PF_PULSE_PROJ_NORMAL = prove
 (`!(n:real^N) (f:real^N).
     ~(n dot n = &0) ==> n dot (f - ((n dot f) / (n dot n)) % n) = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[DOT_RSUB; DOT_RMUL] THEN
  UNDISCH_TAC `~((n:real^N) dot n = &0)` THEN CONV_TAC REAL_FIELD);;

(* The generic projected tangent ODE (second conjunct of NS_PROP_7_2).      *)
let NS_PF_PULSE_PROJ_ODE = prove
 (`!a b (nn:real^1->real^3) nn' (K:real^1->real^3^3) (dd:real^1->real) (f:real^1->real^3) x0.
    drop a <= drop b /\
    (!v. v IN interval[a,b] ==> (nn has_vector_derivative nn' v) (at v within interval[a,b])) /\
    (!v. v IN interval[a,b] ==> ~(nn v = vec 0)) /\
    nn' continuous_on interval[a,b] /\ f continuous_on interval[a,b] /\
    (!i j. (\v. lift(K v$i$j)) continuous_on interval[a,b]) /\
    (lift o dd) continuous_on interval[a,b] /\ nn a dot x0 = &0
    ==> ?u. u a = x0 /\
            (!v. v IN interval[a,b]
                 ==> (u has_vector_derivative
                       (ns_Amat (K v) (nn v) (nn' v) ** u v - dd v % u v -
                        (f v - ((nn v dot f v) / (nn v dot nn v)) % nn v))) (at v within interval[a,b]) /\
                     nn v dot u v = &0) /\
            (!w. w a = x0 /\
                 (!v. v IN interval[a,b]
                      ==> (w has_vector_derivative
                            (ns_Amat (K v) (nn v) (nn' v) ** w v - dd v % w v -
                             (f v - ((nn v dot f v) / (nn v dot nn v)) % nn v))) (at v within interval[a,b]))
                 ==> !v. v IN interval[a,b] ==> w v = u v)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `Am = \v:real^1. ns_Amat ((K:real^1->real^3^3) v) ((nn:real^1->real^3) v) (nn' v) -
                    (dd:real^1->real) v %% mat 1:real^3^3` THEN
  ABBREV_TAC
   `gm = \v:real^1. --((f:real^1->real^3) v -
                       (((nn:real^1->real^3) v dot f v) / (nn v dot nn v)) % nn v)` THEN
  SUBGOAL_THEN
   `!v (x:real^3).
      ns_Amat ((K:real^1->real^3^3) v) ((nn:real^1->real^3) v) (nn' v) ** x -
      (dd:real^1->real) v % x -
      ((f:real^1->real^3) v - ((nn v dot f v) / (nn v dot nn v)) % nn v) =
      (Am:real^1->real^3^3) v ** x + gm v`
  (LABEL_TAC "idA") THENL
   [REPEAT GEN_TAC THEN MAP_EVERY EXPAND_TAC ["Am"; "gm"] THEN
    REWRITE_TAC[MATRIX_VECTOR_MUL_SUB_RDISTRIB; MATRIX_VECTOR_LMUL; MATRIX_VECTOR_MUL_LID] THEN
    VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "idA" (fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `(nn:real^1->real^3) continuous_on interval[a,b]` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_VDERIV_CONTINUOUS_ON THEN
    EXISTS_TAC `nn':real^1->real^3` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!v. v IN interval[a,b] ==> ~((nn:real^1->real^3) v dot nn v = &0)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[DOT_EQ_0]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. (\v. lift((nn:real^1->real^3) v$i)) continuous_on interval[a,b]`
  ASSUME_TAC THENL [ASM_SIMP_TAC[CONTINUOUS_ON_LIFT_COMPONENT_COMPOSE]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. (\v. lift((nn':real^1->real^3) v$i)) continuous_on interval[a,b]`
  ASSUME_TAC THENL [ASM_SIMP_TAC[CONTINUOUS_ON_LIFT_COMPONENT_COMPOSE]; ALL_TAC] THEN
  SUBGOAL_THEN `(\v. lift((dd:real^1->real) v)) continuous_on interval[a,b]` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[GSYM o_DEF]; ALL_TAC] THEN
  SUBGOAL_THEN `(\v. lift((nn:real^1->real^3) v dot nn v)) continuous_on interval[a,b]`
  ASSUME_TAC THENL [MATCH_MP_TAC CONTINUOUS_ON_LIFT_DOT2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\v. lift((nn:real^1->real^3) v dot (f:real^1->real^3) v)) continuous_on interval[a,b]`
  ASSUME_TAC THENL [MATCH_MP_TAC CONTINUOUS_ON_LIFT_DOT2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!i j. (\v. lift((Am:real^1->real^3^3) v$i$j)) continuous_on interval[a,b]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_ENTRIES_ALL THEN REWRITE_TAC[DIMINDEX_3] THEN
    REPEAT STRIP_TAC THEN EXPAND_TAC "Am" THEN
    ASM_SIMP_TAC[MATRIX_SUB_COMPONENT; MATRIX_CMUL_COMPONENT; MAT_COMPONENT; ns_Amat;
                 LAMBDA_BETA; DIMINDEX_3; matrix_vector_mul; transp; SUM_3; ARITH] THEN
    NS_PF_PULSE_LCONT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(gm:real^1->real^3) continuous_on interval[a,b]` ASSUME_TAC THENL
   [EXPAND_TAC "gm" THEN MATCH_MP_TAC CONTINUOUS_ON_NEG THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUB THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[ETA_AX; o_DEF] THEN
    NS_PF_PULSE_LCONT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Am:real^1->real^3^3`; `gm:real^1->real^3`; `a:real^1`; `b:real^1`;
                 `x0:real^3`] NS_PF_PULSE_LINODE_EXISTS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `u:real^1->real^3` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `u:real^1->real^3` THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `w:real^1->real^3` THEN STRIP_TAC THEN
    MATCH_MP_TAC NS_PF_PULSE_LINODE_UNIQUE THEN
    MAP_EVERY EXISTS_TAC [`Am:real^1->real^3^3`; `gm:real^1->real^3`] THEN
    ASM_SIMP_TAC[]] THEN
  SUBGOAL_THEN `!v. v IN interval[a,b] ==> lift((nn:real^1->real^3) v dot u v) = vec 0`
  (fun th -> X_GEN_TAC `v:real^1` THEN DISCH_TAC THEN
             ONCE_REWRITE_TAC[GSYM LIFT_EQ] THEN ASM_SIMP_TAC[LIFT_NUM; th]) THEN
  MATCH_MP_TAC NS_PF_PULSE_LINODE_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`\v:real^1. --((dd:real^1->real) v) %% mat 1:real^1^1`;
                        `\v:real^1. vec 0:real^1`] THEN
  ASM_REWRITE_TAC[LIFT_NUM; VECTOR_ADD_RID; MATRIX_VECTOR_MUL_RZERO;
                  HAS_VECTOR_DERIVATIVE_CONST; DOT_RZERO] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_ENTRIES_ALL THEN REWRITE_TAC[DIMINDEX_1] THEN
    REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[MATRIX_CMUL_COMPONENT; MAT_COMPONENT; DIMINDEX_1] THEN
    NS_PF_PULSE_LCONT_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `v:real^1` THEN DISCH_TAC THEN
  REWRITE_TAC[MATRIX_VECTOR_LMUL; MATRIX_VECTOR_MUL_LID] THEN
  SUBGOAL_THEN `~((nn:real^1->real^3) v dot nn v = &0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(nn:real^1->real^3) v dot ((Am:real^1->real^3^3) v ** u v + gm v) =
    --((dd:real^1->real) v) * (nn v dot u v) - (nn':real^1->real^3) v dot u v`
  ASSUME_TAC THENL
   [USE_THEN "idA" (fun th -> REWRITE_TAC[GSYM th]) THEN
    REWRITE_TAC[DOT_RSUB; DOT_RMUL] THEN ASM_SIMP_TAC[NS_PF_PULSE_AMAT_NORMAL] THEN
    UNDISCH_TAC `~((nn:real^1->real^3) v dot nn v = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\x y:real^3. lift(x dot y)`; `nn:real^1->real^3`; `u:real^1->real^3`;
                 `(nn':real^1->real^3) v`;
                 `(Am:real^1->real^3^3) v ** u v + gm v`;
                 `v:real^1`; `interval[a:real^1,b]`]
         HAS_VECTOR_DERIVATIVE_BILINEAR_WITHIN) THEN
  ASM_SIMP_TAC[BILINEAR_DOT] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  ASM_REWRITE_TAC[GSYM LIFT_ADD; GSYM LIFT_CMUL; LIFT_EQ] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Corollary 7.3: raising the first band n0 keeps pulse solvability.        *)
(* Every Section 7 object of a label depends on the geometry record only     *)
(* through its components other than n0, so it is unchanged by              *)
(* ns69g_with_n0; only the label set shrinks.  A source for the raised      *)
(* geometry is extended by zero to the dropped labels, which needs the       *)
(* sign of the polynomial weight (S delta^(-1))^b to be uniform on the       *)
(* shell (NS_PF_PULSE_SHELLD_SIGN: delta is positive on the shell, or        *)
(* constant there when Xa <= 0, where log is an epsilon-value).              *)
(* ------------------------------------------------------------------------- *)

let NS_PF_PULSE_WITHN0_ACCESS = prove
 (`!(g:ns69geo) n1.
     ns69g_n0 (ns69g_with_n0 g n1) = n1 /\
     ns69g_chi (ns69g_with_n0 g n1) = ns69g_chi g /\
     ns69g_sm (ns69g_with_n0 g n1) = ns69g_sm g /\
     ns69g_cen (ns69g_with_n0 g n1) = ns69g_cen g /\
     ns69g_r0 (ns69g_with_n0 g n1) = ns69g_r0 g /\
     ns69g_x0 (ns69g_with_n0 g n1) = ns69g_x0 g /\
     ns69g_chig (ns69g_with_n0 g n1) = ns69g_chig g /\
     ns69g_psi (ns69g_with_n0 g n1) = ns69g_psi g /\
     ns69g_chim (ns69g_with_n0 g n1) = ns69g_chim g /\
     ns69g_rhob (ns69g_with_n0 g n1) = ns69g_rhob g /\
     ns69g_sgth (ns69g_with_n0 g n1) = ns69g_sgth g /\
     ns69g_sgz (ns69g_with_n0 g n1) = ns69g_sgz g /\
     ns69g_fiv (ns69g_with_n0 g n1) = ns69g_fiv g`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REWRITE_TAC(ns69g_with_n0 :: ns69geo_accessors));;

(* The label objects are invariant (each at its most partial application). *)
let NS_PF_PULSE_WITHN0_GEOM = prove
 (`!(c:ns69ctx) (g:ns69geo) n1.
     ns_rect c (ns69g_with_n0 g n1) = ns_rect c g /\
     ns_orect c (ns69g_with_n0 g n1) = ns_orect c g /\
     ns_rpair c (ns69g_with_n0 g n1) = ns_rpair c g /\
     ns_lcut c (ns69g_with_n0 g n1) = ns_lcut c g`,
  REWRITE_TAC[FUN_EQ_THM; ns_rect; ns_orect; ns_rpair; ns_lcut;
              NS_PF_PULSE_WITHN0_ACCESS]);;

let NS_PF_PULSE_WITHN0_DOMS = prove
 (`!(c:ns69ctx) (g:ns69geo) n1.
     ns_vcoord c (ns69g_with_n0 g n1) = ns_vcoord c g /\
     ns_Ls c (ns69g_with_n0 g n1) = ns_Ls c g /\
     ns_Edom c (ns69g_with_n0 g n1) = ns_Edom c g /\
     ns_Ecl c (ns69g_with_n0 g n1) = ns_Ecl c g /\
     ns_Kstar c (ns69g_with_n0 g n1) = ns_Kstar c g`,
  REWRITE_TAC[FUN_EQ_THM; ns_vcoord; ns_Ls; ns_Edom; ns_Ecl; ns_Kstar;
              NS_PF_PULSE_WITHN0_GEOM; NS_PF_PULSE_WITHN0_ACCESS]);;

let NS_PF_PULSE_WITHN0_OM = prove
 (`!(c:ns69ctx) (g:ns69geo) n1.
     ns_Om c (ns69g_with_n0 g n1) = ns_Om c g`,
  REWRITE_TAC[FUN_EQ_THM; ns_Om; NS_PF_PULSE_WITHN0_DOMS; NS_PF_PULSE_WITHN0_GEOM;
              NS_PF_PULSE_WITHN0_ACCESS]);;

let NS_PF_PULSE_WITHN0_WAVE = prove
 (`!(c:ns69ctx) (g:ns69geo) n1.
     ns_lF0 c (ns69g_with_n0 g n1) = ns_lF0 c g /\
     ns_lN c (ns69g_with_n0 g n1) = ns_lN c g /\
     ns_lK c (ns69g_with_n0 g n1) = ns_lK c g /\
     ns_llam0 c (ns69g_with_n0 g n1) = ns_llam0 c g`,
  REWRITE_TAC[FUN_EQ_THM; ns_lF0; ns_lN; ns_lK; ns_llam0; NS_PF_PULSE_WITHN0_ACCESS]);;

let NS_PF_PULSE_WITHN0_WAVE2 = prove
 (`!(c:ns69ctx) (g:ns69geo) n1.
     ns_lBs c (ns69g_with_n0 g n1) = ns_lBs c g /\
     ns_lslope c (ns69g_with_n0 g n1) = ns_lslope c g /\
     ns_lrate c (ns69g_with_n0 g n1) = ns_lrate c g /\
     ns_lptil c (ns69g_with_n0 g n1) = ns_lptil c g /\
     ns_lp c (ns69g_with_n0 g n1) = ns_lp c g /\
     ns_lpz c (ns69g_with_n0 g n1) = ns_lpz c g /\
     ns_lx0 c (ns69g_with_n0 g n1) = ns_lx0 c g`,
  REWRITE_TAC[FUN_EQ_THM; ns_lBs; ns_lslope; ns_lrate; ns_lptil; ns_lp; ns_lpz;
              ns_lx0; NS_PF_PULSE_WITHN0_WAVE; NS_PF_PULSE_WITHN0_DOMS;
              NS_PF_PULSE_WITHN0_ACCESS]);;

let NS_PF_PULSE_WITHN0_ENV = prove
 (`!(c:ns69ctx) (g:ns69geo) n1.
     ns_lenv c (ns69g_with_n0 g n1) = ns_lenv c g`,
  REWRITE_TAC[FUN_EQ_THM; ns_lenv; NS_PF_PULSE_WITHN0_WAVE2; NS_PF_PULSE_WITHN0_DOMS]);;

let NS_PF_PULSE_WITHN0_PULSE = prove
 (`!(c:ns69ctx) (g:ns69geo) n1.
     ns_lnorm c (ns69g_with_n0 g n1) = ns_lnorm c g /\
     ns_lnormd c (ns69g_with_n0 g n1) = ns_lnormd c g /\
     ns_ldamp c (ns69g_with_n0 g n1) = ns_ldamp c g /\
     ns_pulse_eq c (ns69g_with_n0 g n1) = ns_pulse_eq c g`,
  REWRITE_TAC[FUN_EQ_THM; ns_lnorm; ns_lnormd; ns_ldamp; ns_pulse_eq;
              NS_PF_PULSE_WITHN0_WAVE2; NS_PF_PULSE_WITHN0_DOMS]);;

let NS_PF_PULSE_WITHN0_LABELS = prove
 (`!(c:ns69ctx) (g:ns69geo) n1 lab.
     lab IN ns_labels c (ns69g_with_n0 g n1) <=>
     n1 <= ns_lband lab /\
     ~(ns_sbox (&2) (ns_lband lab) (ns_lbox lab) INTER ns_active c = {})`,
  REWRITE_TAC[ns_labels; IN_ELIM_THM; NS_PF_PULSE_WITHN0_ACCESS]);;

(* log is constant (an epsilon-value) on the nonpositive reals.             *)
let NS_PF_PULSE_LOG_NONPOS = prove
 (`!y. y <= &0 ==> log y = log(&0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[log_def] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real` THEN
  MP_TAC(SPEC `x:real` REAL_EXP_POS_LT) THEN ASM_REAL_ARITH_TAC);;

(* The inverse edge distance of the shell has a uniform sign.               *)
let NS_PF_PULSE_SHELLD_SIGN = prove
 (`!c:ns69ctx. (!p. p IN ns_cshell c ==> &0 < ns_shelld c p) \/
               (?k. !p. p IN ns_cshell c ==> ns_shelld c p = k)`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `!p. p IN ns_cshell c
        ==> &0 < ns_Xc (ns69_h c) (fstcart p) /\
            ns69_Xa c < ns_Xc (ns69_h c) (fstcart p) /\
            ns_Xc (ns69_h c) (fstcart p) < ns69_Xb c`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_cshell; ns_shell; ns_cdom; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    ASM_REWRITE_TAC[ns_Xc] THEN MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[ns_shelld; ns_delta] THEN
  ASM_CASES_TAC `&0 < ns69_Xa c` THENL
   [DISJ1_TAC THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:real^(3,2)finite_sum`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN MATCH_MP_TAC REAL_LT_INV THEN
    REWRITE_TAC[REAL_LT_MIN; REAL_LT_01] THEN CONJ_TAC THEN MATCH_MP_TAC LOG_POS_LT THEN
    ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!p. p IN ns_cshell c
        ==> log(ns_Xc (ns69_h c) (fstcart p) / ns69_Xa c) = log(&0) /\
            &0 < log(ns69_Xb c / ns_Xc (ns69_h c) (fstcart p))`
  ASSUME_TAC THENL
   [X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:real^(3,2)finite_sum`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_PULSE_LOG_NONPOS THEN REWRITE_TAC[real_div] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= x * --y ==> x * y <= &0`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[GSYM REAL_INV_NEG] THEN REWRITE_TAC[REAL_LE_INV_EQ] THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_POS_LT THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LID]];
    ALL_TAC] THEN
  ASM_CASES_TAC `&0 < log(&0)` THENL
   [DISJ1_TAC THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:real^(3,2)finite_sum`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_INV THEN
    ASM_REWRITE_TAC[REAL_LT_MIN; REAL_LT_01];
    DISJ2_TAC THEN EXISTS_TAC `inv(log(&0))` THEN
    X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `p:real^(3,2)finite_sum`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
    ASM_REAL_ARITH_TAC]);;

(* Restricting a weighted bound to smaller domains.                         *)
let NS_PF_PULSE_WBOUND_MONO = prove
 (`!(s:A->real^M->bool) s' E S lg w alpha (f:A->real^M->real^N).
     ns_wbound s' E S lg w alpha f /\ (!g. s g SUBSET s' g)
     ==> ns_wbound s E S lg w alpha f`,
  REWRITE_TAC[ns_wbound; SUBSET] THEN MESON_TAC[]);;

(* A sign-aware product bound.                                              *)
let NS_PF_PULSE_SIGN_ARITH = prove
 (`!C e y w sg. &0 <= e * w /\ abs y = sg * y
                ==> C * e * y * w <= abs C * (sg * y) * (e * w)`,
  REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `abs(C * y) * (e * w)` THEN CONJ_TAC THENL
   [SUBGOAL_THEN `C * e * y * w = (C * y) * (e * w)` SUBST1_TAC THENL
     [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_LE]];
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[REAL_ABS_MUL] THEN
    REWRITE_TAC[REAL_MUL_ASSOC; REAL_LE_REFL]]);;

(* Extending a weighted family by zero (the weight sign is uniform).        *)
let NS_PF_PULSE_WBOUND_EXTEND = prove
 (`!(s:A->real^M->bool) s' E S lg w alpha (f:A->real^M->real^N) h P.
     ns_wbound s' E S lg w alpha f /\
     (!g. P g ==> s g = s' g /\ h g = f g) /\
     (!g. ~P g ==> h g = (\x. vec 0)) /\
     (!g. &0 < E g /\ &0 <= S g) /\ (!g x. x IN s g ==> &0 <= w g x) /\
     ((!g x. x IN s g ==> &0 < lg g x) \/ (?k. !g x. x IN s g ==> lg g x = k))
     ==> ns_wbound s E S lg w alpha h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wbound] THEN
  INTRO_TAC "wb Ps nP pos wpos sign" THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  USE_THEN "wb" (MP_TAC o SPEC `l:num list`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `b:num` (LABEL_TAC "Cb"))) THEN
  SUBGOAL_THEN
   `?sg. (sg = &1 \/ sg = --(&1)) /\
         !g x. x IN (s:A->real^M->bool) g ==> &0 <= sg * (S g * lg g x) pow b`
  (X_CHOOSE_THEN `sg:real` (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THENL
   [REMOVE_THEN "sign" DISJ_CASES_TAC THENL
     [EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_MUL_LID] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      FIRST_X_ASSUM(X_CHOOSE_TAC `k:real`) THEN
      EXISTS_TAC `if &0 <= k pow b then &1 else --(&1)` THEN
      CONJ_TAC THENL [COND_CASES_TAC THEN REWRITE_TAC[]; ALL_TAC] THEN
      REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_POW_MUL] THEN
      ONCE_REWRITE_TAC[REAL_ARITH `s * a * b = a * (s * b)`] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POW_LE] THEN
      COND_CASES_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `sg * abs C` THEN EXISTS_TAC `b:num` THEN
  MAP_EVERY X_GEN_TAC [`g:A`; `x:real^M`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= (E:A->real) g rpow alpha * w g (x:real^M)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= sg * ((S:A->real) g * lg g (x:real^M)) pow b` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(sg * abs C) * (E:A->real) g rpow alpha * ((S:A->real) g * lg g (x:real^M)) pow b *
    w g x =
    abs C * (sg * (S g * lg g x) pow b) * (E g rpow alpha * w g x)`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `(P:A->bool) g` THENL
   [SUBGOAL_THEN `(x:real^M) IN s' (g:A) /\ (h:A->real^M->real^N) g = f g`
    STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS
     `C * (E:A->real) g rpow alpha * ((S:A->real) g * lg g (x:real^M)) pow b * w g x` THEN
    CONJ_TAC THENL [USE_THEN "Cb" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_PULSE_SIGN_ARITH THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST_ALL_TAC o check (is_disj o concl)) THEN
    ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `(h:A->real^M->real^N) g = (\x. vec 0)` SUBST1_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[TEXT_ITERATED_PARTIAL_ZERO; NORM_0] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]]);;

let NS_PF_PULSE_LABELS_RAISE = prove
 (`!(c:ns69ctx) (g:ns69geo) n1 lab.
     ns69g_n0 g <= n1 /\ lab IN ns_labels c (ns69g_with_n0 g n1) ==> lab IN ns_labels c g`,
  REWRITE_TAC[NS_PF_PULSE_WITHN0_LABELS; ns_labels; IN_ELIM_THM] THEN MESON_TAC[LE_TRANS]);;

(* W-classes: restriction to the raised label set.                          *)
let NS_PF_PULSE_WCLS_RAISE_DOWN = prove
 (`!(c:ns69ctx) (g:ns69geo) n1 P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
     ns69g_n0 g <= n1 /\ ns_wcls c g P alpha a
     ==> ns_wcls c (ns69g_with_n0 g n1) P alpha a`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_wcls; NS_PF_PULSE_WITHN0_DOMS; NS_PF_PULSE_WITHN0_OM] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [ASM_MESON_TAC[NS_PF_PULSE_LABELS_RAISE]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_PULSE_WBOUND_MONO THEN
  EXISTS_TAC
   `\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
               &0 <= ns_vcoord c g lab (sndcart p) /\
               ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}` THEN
  ASM_REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
  ASM_MESON_TAC[NS_PF_PULSE_LABELS_RAISE]);;

(* W-classes: extension by zero from the raised label set.                  *)
let NS_PF_PULSE_WCLS_RAISE_UP = prove
 (`!(c:ns69ctx) (g:ns69geo) n1 P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
     ns69g_n0 g <= n1 /\ (!lab v. &0 <= P lab v) /\
     ns_wcls c (ns69g_with_n0 g n1) P alpha a
     ==> ns_wcls c g P alpha
           (\lab. if lab IN ns_labels c (ns69g_with_n0 g n1) then a lab else (\p. vec 0))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_wcls; NS_PF_PULSE_WITHN0_DOMS; NS_PF_PULSE_WITHN0_OM] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_CONST];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_PULSE_WBOUND_EXTEND THEN
  EXISTS_TAC
   `\lab. {p | lab IN ns_labels c (ns69g_with_n0 g n1) /\ p IN ns_Ecl c g lab /\
               p IN ns_cshell c /\
               &0 <= ns_vcoord c g lab (sndcart p) /\
               ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}` THEN
  EXISTS_TAC `a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N` THEN
  EXISTS_TAC `\lab. lab IN ns_labels c (ns69g_with_n0 g n1)` THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[EXTENSION; IN_ELIM_THM] THEN
    ASM_MESON_TAC[NS_PF_PULSE_LABELS_RAISE];
    SIMP_TAC[];
    GEN_TAC THEN REWRITE_TAC[ns_beps; ns_bS; REAL_LE_POW_2] THEN
    MATCH_MP_TAC RPOW_POS_LT THEN REWRITE_TAC[ns_bQ] THEN
    MATCH_MP_TAC REAL_LT_INV THEN MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SQRT_POS_LE THEN REWRITE_TAC[ns_shellw; ns_flatw] THEN
    COND_CASES_TAC THEN REWRITE_TAC[REAL_EXP_POS_LE; REAL_LE_REFL];
    MP_TAC(SPEC `c:ns69ctx` NS_PF_PULSE_SHELLD_SIGN) THEN
    REWRITE_TAC[IN_ELIM_THM] THEN MESON_TAC[]]);;

(* Corollary 7.3.                                                           *)
(* The cut source class is also invariant (Omega_cut).                       *)
let NS_PF_PULSE_WITHN0_OMCUT = prove
 (`!(c:ns69ctx) (g:ns69geo) n1.
     ns_Omcut c (ns69g_with_n0 g n1) = ns_Omcut c g`,
  REWRITE_TAC[FUN_EQ_THM; ns_Omcut; NS_PF_PULSE_WITHN0_OM; NS_PF_PULSE_WITHN0_DOMS;
              NS_PF_PULSE_WITHN0_ACCESS]);;

(* Cut W-classes: extension by zero from the raised label set.              *)
let NS_PF_PULSE_WCLS_CUT_RAISE_UP = prove
 (`!(c:ns69ctx) (g:ns69geo) n1 P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
     ns69g_n0 g <= n1 /\ (!lab v. &0 <= P lab v) /\
     ns_wcls_cut c (ns69g_with_n0 g n1) P alpha a
     ==> ns_wcls_cut c g P alpha
           (\lab. if lab IN ns_labels c (ns69g_with_n0 g n1) then a lab else (\p. vec 0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wcls_cut; NS_PF_PULSE_WITHN0_OMCUT] THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_WCLS_RAISE_UP THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    COND_CASES_TAC THENL
     [ASM_SIMP_TAC[];
      REWRITE_TAC[SMOOTH_MAP_ON_CONST; ns_zper]];
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    COND_CASES_TAC THENL
     [ASM_SIMP_TAC[];
      REWRITE_TAC[ns_cdesc]]]);;

let NS_COR_7_3 = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
    ns_pulse_solvable c g us
    ==> !n1. ns69g_n0 g <= n1 ==> ns_pulse_solvable c (ns69g_with_n0 g n1) us`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pulse_solvable] THEN DISCH_TAC THEN
  X_GEN_TAC `n1:num` THEN DISCH_TAC THEN
  REWRITE_TAC[NS_PF_PULSE_WITHN0_DOMS; NS_PF_PULSE_WITHN0_ENV; NS_PF_PULSE_WITHN0_PULSE;
              NS_PF_PULSE_WITHN0_GEOM; NS_PF_PULSE_WITHN0_ACCESS] THEN
  MAP_EVERY X_GEN_TAC
   [`alpha:real`; `m:int`; `f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `!lab v. &0 <= ns_lenv c g us lab v` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[ns_lenv] THEN COND_CASES_TAC THEN
    REWRITE_TAC[REAL_EXP_POS_LE];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`alpha:real`; `m:int`;
    `\lab. if lab IN ns_labels c (ns69g_with_n0 g n1)
           then (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab
           else (\i:num p:real^(3,2)finite_sum. Cx(&0))`] o
    check (is_forall o concl)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(\lab. (if lab IN ns_labels c (ns69g_with_n0 g n1)
              then (f:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab
              else (\i:num p:real^(3,2)finite_sum. Cx(&0))) i) =
      (\lab. if lab IN ns_labels c (ns69g_with_n0 g n1) then (\lab. f lab i) lab
             else (\p. vec 0))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN COND_CASES_TAC THEN
      REWRITE_TAC[COMPLEX_VEC_0];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_PULSE_WCLS_CUT_RAISE_UP THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `t:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex` THEN
  MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `pr:num#(int#int#int)#bool->real^(3,2)finite_sum->complex` THEN
  STRIP_TAC THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] o
      check (fun th -> can (find_term (fun t -> is_const t &&
               fst(dest_const t) = "ns_pulse_eq")) (concl th))) THEN
    ASM_MESON_TAC[NS_PF_PULSE_LABELS_RAISE];
    ASM_MESON_TAC[NS_PF_PULSE_LABELS_RAISE];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN MATCH_MP_TAC NS_PF_PULSE_WCLS_RAISE_DOWN THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_PULSE_WCLS_RAISE_DOWN THEN ASM_REWRITE_TAC[];
    ASM_MESON_TAC[NS_PF_PULSE_LABELS_RAISE];
    ASM_MESON_TAC[NS_PF_PULSE_LABELS_RAISE];
    ASM_MESON_TAC[NS_PF_PULSE_LABELS_RAISE]]);;

(* ------------------------------------------------------------------------- *)
(* Generic layer 4: the oriented time integral on (parameter, time) space   *)
(*   oint v0 F (x, v) = the integral of F(x, s) over s from v0 to v          *)
(*                    = (v - v0) int_0^1 F(x, v0 + s (v - v0)) ds,           *)
(* for real^(M,1)finite_sum points (x = fstcart, v = drop o sndcart), on    *)
(* open domains star-shaped in time about v0.  Smoothness, the parameter     *)
(* partials (commute with oint), the time partial (= F), a weighted bound.  *)
(* ------------------------------------------------------------------------- *)

let ns_pf_pulse_oint = new_definition
 `ns_pf_pulse_oint v0 (ff:real^(M,1)finite_sum->real^N) (z:real^(M,1)finite_sum) =
    (drop(sndcart z) - v0) %
    integral (interval[vec 0,vec 1])
      (\s:real^1. ff(pastecart (fstcart z) (lift(v0 + drop s * (drop(sndcart z) - v0)))))`;;

(* The time-scaled point tau_s(z) and its smoothness in (z, s).             *)
let NS_PF_PULSE_TAU_SMOOTH = prove
 (`!v0. smooth_map_on (:real^((M,1)finite_sum,1)finite_sum)
          (\w. pastecart (fstcart(fstcart w))
                 (lift(v0 + drop(sndcart w) * (drop(sndcart(fstcart w)) - v0))))`,
  GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN REWRITE_TAC[OPEN_UNIV] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NSPA_SMOOTH_LINEAR THEN REWRITE_TAC[OPEN_UNIV] THEN
    REWRITE_TAC[linear; FSTCART_ADD; FSTCART_CMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\w:real^((M,1)finite_sum,1)finite_sum.
       lift(v0 + drop(sndcart w) * (drop(sndcart(fstcart w)) - v0))) =
    (\w. lift v0 + drop((\w. sndcart w) w) % (sndcart(fstcart w) - lift v0))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; GSYM DROP_EQ; DROP_ADD; DROP_CMUL; DROP_SUB; LIFT_DROP];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN REWRITE_TAC[OPEN_UNIV; SMOOTH_MAP_ON_CONST] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NSPA_SMOOTH_LINEAR THEN REWRITE_TAC[OPEN_UNIV] THEN
    REWRITE_TAC[linear; SNDCART_ADD; SNDCART_CMUL];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN REWRITE_TAC[OPEN_UNIV; SMOOTH_MAP_ON_CONST] THEN
    MATCH_MP_TAC NSPA_SMOOTH_LINEAR THEN REWRITE_TAC[OPEN_UNIV] THEN
    REWRITE_TAC[linear; SNDCART_ADD; SNDCART_CMUL; FSTCART_ADD; FSTCART_CMUL]]);;

(* The derivative of the time scaling z -> tau_s(z) (an affine map).        *)
let NS_PF_PULSE_TAU_HAS_DERIVATIVE = prove
 (`!v0 (s:real^1) (w:real^(M,1)finite_sum).
     ((\w. pastecart (fstcart w) (lift(v0 + drop s * (drop(sndcart w) - v0))))
      has_derivative (\h. pastecart (fstcart h) (drop s % sndcart h))) (at w)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `(\w:real^(M,1)finite_sum.
       pastecart (fstcart w) (lift(v0 + drop s * (drop(sndcart w) - v0)))) =
    (\w. pastecart (fstcart w) (drop s % sndcart w) +
         pastecart (vec 0) (lift(v0 - drop s * v0)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; PASTECART_EQ; FSTCART_ADD; SNDCART_ADD; FSTCART_PASTECART;
                SNDCART_PASTECART; VECTOR_ADD_RID] THEN
    REWRITE_TAC[GSYM DROP_EQ; DROP_ADD; DROP_CMUL; LIFT_DROP] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV o ABS_CONV) [GSYM VECTOR_ADD_RID] THEN
  MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN REWRITE_TAC[HAS_DERIVATIVE_CONST] THEN
  MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
  REWRITE_TAC[linear; PASTECART_EQ; FSTCART_ADD; FSTCART_CMUL; SNDCART_ADD; SNDCART_CMUL;
              FSTCART_PASTECART; SNDCART_PASTECART] THEN
  REPEAT STRIP_TAC THEN VECTOR_ARITH_TAC);;

(* Smoothness of oint on a time-star-shaped open domain.                    *)
let NS_PF_PULSE_OINT_SMOOTH = prove
 (`!(ff:real^(M,1)finite_sum->real^N) W v0.
     open W /\
     (!z s. z IN W /\ s IN interval[vec 0,vec 1]
            ==> pastecart (fstcart z) (lift(v0 + drop s * (drop(sndcart z) - v0))) IN W) /\
     smooth_map_on W ff
     ==> smooth_map_on W (ns_pf_pulse_oint v0 ff) /\
         smooth_map_on W
           (\z. integral (interval[vec 0,vec 1])
                  (\s:real^1. ff(pastecart (fstcart z)
                              (lift(v0 + drop s * (drop(sndcart z) - v0)))))) /\
         !z i. z IN W
               ==> partial_derivative i
                     (\z. integral (interval[vec 0,vec 1])
                            (\s:real^1. ff(pastecart (fstcart z)
                                        (lift(v0 + drop s * (drop(sndcart z) - v0)))))) z =
                   integral (interval[vec 0,vec 1])
                     (\s:real^1. partial_derivative i
                                  (\z. ff(pastecart (fstcart z)
                                        (lift(v0 + drop s * (drop(sndcart z) - v0))))) z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC
   `rho = \w:real^((M,1)finite_sum,1)finite_sum.
            pastecart (fstcart(fstcart w))
                      (lift(v0 + drop(sndcart w) * (drop(sndcart(fstcart w)) - v0)))` THEN
  SUBGOAL_THEN `smooth_map_on (:real^((M,1)finite_sum,1)finite_sum)
                  (rho:real^((M,1)finite_sum,1)finite_sum->real^(M,1)finite_sum)`
  ASSUME_TAC THENL [EXPAND_TAC "rho" THEN REWRITE_TAC[NS_PF_PULSE_TAU_SMOOTH]; ALL_TAC] THEN
  SUBGOAL_THEN
   `open {w | (rho:real^((M,1)finite_sum,1)finite_sum->real^(M,1)finite_sum) w IN W}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:real^((M,1)finite_sum,1)finite_sum` THEN
    MATCH_MP_TAC DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `(:real^((M,1)finite_sum,1)finite_sum)` THEN
    ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`W:real^(M,1)finite_sum->bool`;
                 `{w | (rho:real^((M,1)finite_sum,1)finite_sum->real^(M,1)finite_sum) w IN W}`;
                 `vec 0:real^1`; `vec 1:real^1`;
                 `(ff:real^(M,1)finite_sum->real^N) o
                  (rho:real^((M,1)finite_sum,1)finite_sum->real^(M,1)finite_sum)`]
         NS_PARAM_INTEGRAL_SMOOTH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `W:real^(M,1)finite_sum->bool` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
      EXISTS_TAC `(:real^((M,1)finite_sum,1)finite_sum)` THEN
      ASM_REWRITE_TAC[SUBSET_UNIV];
      MAP_EVERY X_GEN_TAC [`z:real^(M,1)finite_sum`; `s:real^1`] THEN STRIP_TAC THEN
      REWRITE_TAC[IN_ELIM_THM] THEN EXPAND_TAC "rho" THEN
      REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(z:real^(M,1)finite_sum) (s:real^1).
          ((ff:real^(M,1)finite_sum->real^N) o
           (rho:real^((M,1)finite_sum,1)finite_sum->real^(M,1)finite_sum)) (pastecart z s) =
          ff(pastecart (fstcart z) (lift(v0 + drop s * (drop(sndcart z) - v0))))`
  (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "rho" THEN REWRITE_TAC[o_THM; FSTCART_PASTECART; SNDCART_PASTECART];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `ns_pf_pulse_oint v0 (ff:real^(M,1)finite_sum->real^N) =
    (\z. drop((\z. sndcart z - lift v0) z) %
         (\z. integral (interval[vec 0,vec 1])
                (\s:real^1. ff(pastecart (fstcart z)
                              (lift(v0 + drop s * (drop(sndcart z) - v0)))))) z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_pf_pulse_oint; DROP_SUB; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
  MATCH_MP_TAC NSPA_SMOOTH_LINEAR THEN ASM_REWRITE_TAC[LINEAR_SNDCART]);;

(* Partial derivatives of z -> ff(tau_s(z)).                                *)
let NS_PF_PULSE_TAU_PARTIAL = prove
 (`!(ff:real^(M,1)finite_sum->real^N) v0 (s:real^1) z i.
     ff differentiable (at (pastecart (fstcart z) (lift(v0 + drop s * (drop(sndcart z) - v0)))))
     ==> partial_derivative i
           (\z. ff(pastecart (fstcart z) (lift(v0 + drop s * (drop(sndcart z) - v0))))) z =
         frechet_derivative ff
           (at (pastecart (fstcart z) (lift(v0 + drop s * (drop(sndcart z) - v0)))))
           (pastecart (fstcart(basis i:real^(M,1)finite_sum))
                      (drop s % sndcart(basis i:real^(M,1)finite_sum)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `tau = \z:real^(M,1)finite_sum.
            pastecart (fstcart z) (lift(v0 + drop s * (drop(sndcart z) - v0)))` THEN
  SUBGOAL_THEN
   `(\z:real^(M,1)finite_sum. (ff:real^(M,1)finite_sum->real^N)
       (pastecart (fstcart z) (lift(v0 + drop s * (drop(sndcart z) - v0))))) = ff o tau`
  SUBST1_TAC THENL [EXPAND_TAC "tau" THEN REWRITE_TAC[o_DEF]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((tau:real^(M,1)finite_sum->real^(M,1)finite_sum) has_derivative
     (\h. pastecart (fstcart h) (drop s % sndcart h))) (at z)`
  ASSUME_TAC THENL [EXPAND_TAC "tau" THEN REWRITE_TAC[NS_PF_PULSE_TAU_HAS_DERIVATIVE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `pastecart (fstcart z) (lift(v0 + drop s * (drop(sndcart z) - v0))) =
    (tau:real^(M,1)finite_sum->real^(M,1)finite_sum) z`
  SUBST_ALL_TAC THENL [EXPAND_TAC "tau" THEN REWRITE_TAC[]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PARTIAL_DERIVATIVE_CHAIN o lhand o snd) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REWRITE_TAC[differentiable] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE THEN ASM_REWRITE_TAC[]);;

(* The oint as a product, and the partials of its scalar factor.           *)
let NS_PF_PULSE_OINT_PRODUCT = prove
 (`!v0 (ff:real^(M,1)finite_sum->real^N).
     ns_pf_pulse_oint v0 ff =
     (\z. drop((\z. sndcart z - lift v0) z) %
          (\z. integral (interval[vec 0,vec 1])
                 (\s:real^1. ff(pastecart (fstcart z)
                               (lift(v0 + drop s * (drop(sndcart z) - v0)))))) z)`,
  REWRITE_TAC[FUN_EQ_THM; ns_pf_pulse_oint; DROP_SUB; LIFT_DROP]);;

let NS_PF_PULSE_TIMEAFF_PARTIAL = prove
 (`!v0 (z:real^(M,1)finite_sum) i.
     partial_derivative i (\z. sndcart z - lift v0) z = sndcart(basis i:real^(M,1)finite_sum)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE THEN
  MP_TAC(ISPECL [`\z:real^(M,1)finite_sum. sndcart z`; `\h:real^(M,1)finite_sum. sndcart h`;
                 `\z:real^(M,1)finite_sum. lift v0`; `\h:real^(M,1)finite_sum. vec 0:real^1`;
                 `at (z:real^(M,1)finite_sum)`] HAS_DERIVATIVE_SUB) THEN
  REWRITE_TAC[VECTOR_SUB_RZERO; ETA_AX; HAS_DERIVATIVE_CONST] THEN
  DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
  REWRITE_TAC[LINEAR_SNDCART]);;

(* Parameter partials commute with oint.                                    *)
let NS_PF_PULSE_OINT_PARAM_PARTIAL = prove
 (`!(ff:real^(M,1)finite_sum->real^N) W v0 z i.
     open W /\
     (!z s. z IN W /\ s IN interval[vec 0,vec 1]
            ==> pastecart (fstcart z) (lift(v0 + drop s * (drop(sndcart z) - v0))) IN W) /\
     smooth_map_on W ff /\ z IN W /\ 1 <= i /\ i <= dimindex(:M)
     ==> partial_derivative i (ns_pf_pulse_oint v0 ff) z =
         ns_pf_pulse_oint v0 (partial_derivative i ff) z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ff:real^(M,1)finite_sum->real^N`; `W:real^(M,1)finite_sum->bool`;
                 `v0:real`] NS_PF_PULSE_OINT_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pd"))) THEN
  REWRITE_TAC[NS_PF_PULSE_OINT_PRODUCT] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PARTIAL_DERIVATIVE_MUL o lhand o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC DIFFERENTIABLE_SUB THEN REWRITE_TAC[DIFFERENTIABLE_CONST] THEN
      MATCH_MP_TAC DIFFERENTIABLE_LINEAR THEN REWRITE_TAC[LINEAR_SNDCART];
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `W:real^(M,1)finite_sum->bool` THEN ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[NS_PF_PULSE_TIMEAFF_PARTIAL; TEXT_BASIS_LOW; DROP_VEC; VECTOR_MUL_LZERO;
               VECTOR_ADD_RID] THEN
  REWRITE_TAC[ns_pf_pulse_oint; DROP_SUB; LIFT_DROP] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `pastecart (fstcart z) (lift(v0 + drop s * (drop(sndcart z) - v0))) IN
    (W:real^(M,1)finite_sum->bool)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) NS_PF_PULSE_TAU_PARTIAL o lhand o snd) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `W:real^(M,1)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  ASM_SIMP_TAC[TEXT_BASIS_LOW; VECTOR_MUL_RZERO; TEXT_PASTECART_BASIS_LOW] THEN
  REWRITE_TAC[partial_derivative]);;

(* Chain rule for a path through a differentiable map.                       *)
let NS_PF_PULSE_VDERIV_CHAIN = prove
 (`!(gam:real^1->real^M) gam' (ff:real^M->real^N) s.
     (gam has_vector_derivative gam') (at s) /\ ff differentiable (at (gam s))
     ==> ((\s. ff(gam s)) has_vector_derivative
          frechet_derivative ff (at (gam s)) gam') (at s)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[has_vector_derivative] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [FRECHET_DERIVATIVE_WORKS]) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`gam:real^1->real^M`; `ff:real^M->real^N`;
                 `\h:real^1. drop h % (gam':real^M)`;
                 `frechet_derivative (ff:real^M->real^N) (at (gam(s:real^1)))`;
                 `s:real^1`] DIFF_CHAIN_AT) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN BINOP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM] THEN GEN_TAC THEN
  MATCH_MP_TAC LINEAR_CMUL THEN MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN
  ASM_REWRITE_TAC[differentiable] THEN ASM_MESON_TAC[]);;

(* The time partial of oint is the integrand (fundamental theorem).          *)
let NS_PF_PULSE_OINT_TIME_PARTIAL = prove
 (`!(ff:real^(M,1)finite_sum->real^N) W v0 z.
     open W /\
     (!z s. z IN W /\ s IN interval[vec 0,vec 1]
            ==> pastecart (fstcart z) (lift(v0 + drop s * (drop(sndcart z) - v0))) IN W) /\
     smooth_map_on W ff /\ z IN W
     ==> partial_derivative (dimindex(:M) + 1) (ns_pf_pulse_oint v0 ff) z = ff z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ff:real^(M,1)finite_sum->real^N`; `W:real^(M,1)finite_sum->bool`;
                 `v0:real`] NS_PF_PULSE_OINT_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pd"))) THEN
  REWRITE_TAC[NS_PF_PULSE_OINT_PRODUCT] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PARTIAL_DERIVATIVE_MUL o lhand o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC DIFFERENTIABLE_SUB THEN REWRITE_TAC[DIFFERENTIABLE_CONST] THEN
      MATCH_MP_TAC DIFFERENTIABLE_LINEAR THEN REWRITE_TAC[LINEAR_SNDCART];
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `W:real^(M,1)finite_sum->bool` THEN ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(INST_TYPE [`:1`,`:N`] (ISPEC `1` TEXT_BASIS_HIGH)) THEN
  REWRITE_TAC[LE_REFL; DIMINDEX_1] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NS_PF_PULSE_TIMEAFF_PARTIAL] THEN
  REWRITE_TAC[DROP_BASIS; VECTOR_MUL_LID; DROP_SUB; LIFT_DROP] THEN
  ABBREV_TAC `c = drop(sndcart(z:real^(M,1)finite_sum)) - v0` THEN
  ABBREV_TAC
   `gam = \s:real^1. pastecart (fstcart(z:real^(M,1)finite_sum)) (lift(v0 + drop s * c))` THEN
  SUBGOAL_THEN `!s. s IN interval[vec 0,vec 1] ==> (gam:real^1->real^(M,1)finite_sum) s IN W`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN EXPAND_TAC "gam" THEN EXPAND_TAC "c" THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `c % basis(dimindex(:M) + 1):real^(M,1)finite_sum = pastecart (vec 0:real^M) (lift c)`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM PASTECART_FST_SND] THEN
    ASM_REWRITE_TAC[GSYM PASTECART_CMUL; VECTOR_MUL_RZERO; TEXT_BASIS_1_LIFT;
                    GSYM LIFT_CMUL; REAL_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s:real^1. ((gam:real^1->real^(M,1)finite_sum) has_vector_derivative
               (c % basis(dimindex(:M) + 1))) (at s)`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:real^1` THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "gam" THEN
    REWRITE_TAC[has_vector_derivative; GSYM PASTECART_CMUL; VECTOR_MUL_RZERO] THEN
    MATCH_MP_TAC HAS_DERIVATIVE_PASTECART THEN REWRITE_TAC[HAS_DERIVATIVE_CONST] THEN
    SUBGOAL_THEN `(\x:real^1. lift(v0 + drop x * c)) = (\x. lift v0 + c % x)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; GSYM DROP_EQ; DROP_ADD; DROP_CMUL; LIFT_DROP] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(\h:real^1. drop h % lift c) = (\h. vec 0 + c % h)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; GSYM DROP_EQ; DROP_ADD; DROP_CMUL; LIFT_DROP; DROP_VEC] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN REWRITE_TAC[HAS_DERIVATIVE_CONST] THEN
    MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN REWRITE_TAC[linear] THEN
    REPEAT STRIP_TAC THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC
   `D = \s:real^1. partial_derivative (dimindex(:M) + 1) (ff:real^(M,1)finite_sum->real^N)
                     ((gam:real^1->real^(M,1)finite_sum) s)` THEN
  SUBGOAL_THEN `!s. s IN interval[vec 0,vec 1]
                    ==> (ff:real^(M,1)finite_sum->real^N) differentiable
                        (at ((gam:real^1->real^(M,1)finite_sum) s))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `W:real^(M,1)finite_sum->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "pd" (fun th -> ASM_SIMP_TAC[th]) THEN
  SUBGOAL_THEN
   `integral (interval[vec 0,vec 1])
      (\s:real^1. partial_derivative (dimindex(:M) + 1)
                    (\z. (ff:real^(M,1)finite_sum->real^N)
                           (pastecart (fstcart z) (lift(v0 + drop s * (drop(sndcart z) - v0))))) z) =
    integral (interval[vec 0,vec 1]) (\s. drop s % (D:real^1->real^N) s)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN BETA_TAC THEN
    W(MP_TAC o PART_MATCH (lhand o rand) NS_PF_PULSE_TAU_PARTIAL o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `s:real^1` o check (fun th ->
        can (find_term (fun t -> is_const t && fst(dest_const t) = "differentiable")) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "gam" THEN REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "D" THEN EXPAND_TAC "gam" THEN
    REWRITE_TAC[partial_derivative] THEN
    SUBGOAL_THEN `pastecart (vec 0:real^M) (drop s % basis 1:real^1) =
                  drop s % basis(dimindex(:M) + 1)` SUBST1_TAC THENL
     [GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM PASTECART_FST_SND] THEN
      ASM_REWRITE_TAC[GSYM PASTECART_CMUL; VECTOR_MUL_RZERO];
      ALL_TAC] THEN
    MATCH_MP_TAC LINEAR_CMUL THEN MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s:real^1` o check (fun th ->
      can (find_term (fun t -> is_const t && fst(dest_const t) = "differentiable")) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "gam" THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\s:real^1. (ff:real^(M,1)finite_sum->real^N) ((gam:real^1->real^(M,1)finite_sum) s))
                continuous_on interval[vec 0,vec 1] /\
                (D:real^1->real^N) continuous_on interval[vec 0,vec 1]`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `(gam:real^1->real^(M,1)finite_sum) continuous_on interval[vec 0,vec 1]`
    ASSUME_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
      X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN
      MATCH_MP_TAC DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN REWRITE_TAC[differentiable] THEN
      EXISTS_TAC `\h:real^1. drop h % (c % basis(dimindex(:M) + 1):real^(M,1)finite_sum)` THEN
      REWRITE_TAC[GSYM has_vector_derivative] THEN
      FIRST_X_ASSUM(MATCH_ACCEPT_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) = "has_vector_derivative"))
            (concl th)));
      ALL_TAC] THEN
    SUBGOAL_THEN
     `IMAGE (gam:real^1->real^(M,1)finite_sum) (interval[vec 0,vec 1]) SUBSET W`
    ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM o_DEF] THEN MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `W:real^(M,1)finite_sum->bool` THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON];
      EXPAND_TAC "D" THEN REWRITE_TAC[GSYM o_DEF] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `W:real^(M,1)finite_sum->bool` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\s. drop s % c % (D:real^1->real^N) s +
          (ff:real^(M,1)finite_sum->real^N) ((gam:real^1->real^(M,1)finite_sum) s))
     has_integral (drop(vec 1:real^1) % ff(gam(vec 1)) - drop(vec 0:real^1) % ff(gam(vec 0))))
    (interval[vec 0,vec 1])`
  MP_TAC THENL
   [MP_TAC(ISPECL [`\s:real^1. drop s % (ff:real^(M,1)finite_sum->real^N)
                                          ((gam:real^1->real^(M,1)finite_sum) s)`;
                   `\s:real^1. drop s % c % (D:real^1->real^N) s +
                               (ff:real^(M,1)finite_sum->real^N)
                                 ((gam:real^1->real^(M,1)finite_sum) s)`;
                   `vec 0:real^1`; `vec 1:real^1`] FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[DROP_VEC; REAL_POS] THEN X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
    MP_TAC(ISPECL [`\x:real^1 y:real^N. drop x % y`; `\s:real^1. s`;
                   `\s:real^1. (ff:real^(M,1)finite_sum->real^N)
                                 ((gam:real^1->real^(M,1)finite_sum) s)`;
                   `vec 1:real^1`; `c % (D:real^1->real^N) s`; `s:real^1`]
           HAS_VECTOR_DERIVATIVE_BILINEAR_AT) THEN
    REWRITE_TAC[BILINEAR_DROP_MUL; HAS_VECTOR_DERIVATIVE_ID; DROP_VEC; VECTOR_MUL_LID] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    SUBGOAL_THEN `c % (D:real^1->real^N) s =
                  frechet_derivative (ff:real^(M,1)finite_sum->real^N)
                    (at ((gam:real^1->real^(M,1)finite_sum) s))
                    (c % basis(dimindex(:M) + 1))`
    SUBST1_TAC THENL
     [EXPAND_TAC "D" THEN REWRITE_TAC[partial_derivative] THEN
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC LINEAR_CMUL THEN
      MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_PF_PULSE_VDERIV_CHAIN THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(gam:real^1->real^(M,1)finite_sum) (vec 1) = z` SUBST1_TAC THENL
   [EXPAND_TAC "gam" THEN EXPAND_TAC "c" THEN
    REWRITE_TAC[DROP_VEC; REAL_MUL_LID; REAL_ARITH `v0 + (x - v0) = x`; LIFT_DROP;
                PASTECART_FST_SND];
    ALL_TAC] THEN
  REWRITE_TAC[DROP_VEC; VECTOR_MUL_LID; VECTOR_MUL_LZERO; VECTOR_SUB_RZERO] THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP INTEGRAL_UNIQUE) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) INTEGRAL_ADD o rand o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUS_ON_MUL THEN REWRITE_TAC[o_DEF; LIFT_DROP] THEN
    REWRITE_TAC[CONTINUOUS_ON_ID] THEN MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  EXPAND_TAC "gam" THEN REWRITE_TAC[] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[VECTOR_MUL_ASSOC] THEN ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
  REWRITE_TAC[GSYM VECTOR_MUL_ASSOC] THEN
  MATCH_MP_TAC(GSYM INTEGRAL_CMUL) THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
  MATCH_MP_TAC CONTINUOUS_ON_MUL THEN REWRITE_TAC[o_DEF; LIFT_DROP; CONTINUOUS_ON_ID] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Generic layer 5: weighted jet bounds                                     *)
(*   |d^l f(x)| <= Q w(x)   for all lists l of length <= m and x in s,      *)
(* the weighted analogue of ns_jet_bound (ns_jet_bounds.ml): recursion on   *)
(* the order, sums, Leibniz products with sup-bounded factors, components,  *)
(* and matrix-vector products.                                               *)
(* ------------------------------------------------------------------------- *)

let ns_pf_pulse_wjet = new_definition
 `ns_pf_pulse_wjet m (s:real^M->bool) (w:real^M->real) (f:real^M->real^N) Q <=>
    !l x. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ LENGTH l <= m /\ x IN s
          ==> norm(iterated_partial l f x) <= Q * w x`;;

let NS_PF_PULSE_WJET_0 = prove
 (`!s w (f:real^M->real^N) Q.
      ns_pf_pulse_wjet 0 s w f Q <=> !x. x IN s ==> norm(f x) <= Q * w x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_pulse_wjet; LE; LENGTH_EQ_NIL] THEN
  EQ_TAC THEN REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`[]:num list`; `x:real^M`]) THEN
    ASM_REWRITE_TAC[ALL; iterated_partial];
    ASM_SIMP_TAC[ALL; iterated_partial]]);;

let NS_PF_PULSE_WJET_SUC = prove
 (`!m s w (f:real^M->real^N) Q.
      ns_pf_pulse_wjet (SUC m) s w f Q <=>
      (!x. x IN s ==> norm(f x) <= Q * w x) /\
      (!i. 1 <= i /\ i <= dimindex(:M)
           ==> ns_pf_pulse_wjet m s w (partial_derivative i f) Q)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[ns_pf_pulse_wjet] THEN DISCH_TAC THEN CONJ_TAC THENL
     [X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`[]:num list`; `x:real^M`]) THEN
      ASM_REWRITE_TAC[ALL; LENGTH; iterated_partial; LE_0];
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      MAP_EVERY X_GEN_TAC [`l:num list`; `x:real^M`] THEN STRIP_TAC THEN
      REWRITE_TAC[GSYM NS_JET_ITERATED_PARTIAL_SNOC] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[ALL_APPEND; ALL; LENGTH_APPEND; LENGTH] THEN
      ASM_ARITH_TAC];
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "d")) THEN
    REWRITE_TAC[ns_pf_pulse_wjet] THEN
    MAP_EVERY X_GEN_TAC [`l:num list`; `x:real^M`] THEN
    DISJ_CASES_THEN MP_TAC (SPEC `l:num list` NS_JET_LIST_CASES_SNOC) THENL
     [DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[iterated_partial] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[];
      DISCH_THEN(X_CHOOSE_THEN `l':num list`
        (X_CHOOSE_THEN `i:num` SUBST1_TAC)) THEN
      REWRITE_TAC[ALL_APPEND; ALL; LENGTH_APPEND; LENGTH;
                  NS_JET_ITERATED_PARTIAL_SNOC] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `ns_pf_pulse_wjet m s w (partial_derivative i (f:real^M->real^N)) Q`
      MP_TAC THENL
       [USE_THEN "d" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[ns_pf_pulse_wjet] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]);;

let NS_PF_PULSE_WJET_MONO = prove
 (`!m n s w (f:real^M->real^N) Q Q'.
      ns_pf_pulse_wjet m s w f Q /\ n <= m /\ Q <= Q' /\ (!x. x IN s ==> &0 <= w x)
      ==> ns_pf_pulse_wjet n s w f Q'`,
  REWRITE_TAC[ns_pf_pulse_wjet] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `Q * (w:real^M->real) x` THEN CONJ_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[]]);;

let NS_PF_PULSE_WJET_EQ_OPEN = prove
 (`!m s w (f:real^M->real^N) g Q.
      open s /\ (!x. x IN s ==> f x = g x) /\ ns_pf_pulse_wjet m s w f Q
      ==> ns_pf_pulse_wjet m s w g Q`,
  REWRITE_TAC[ns_pf_pulse_wjet] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `iterated_partial l (g:real^M->real^N) x = iterated_partial l f x`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_MESON_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let NS_PF_PULSE_WJET_ADD = prove
 (`!m s w (f:real^M->real^N) g A B.
    open s /\ smooth_map_on s f /\ smooth_map_on s g /\
    ns_pf_pulse_wjet m s w f A /\ ns_pf_pulse_wjet m s w g B
    ==> ns_pf_pulse_wjet m s w (\x. f x + g x) (A + B)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_pulse_wjet] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `x:real^M`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `iterated_partial l (\x. (f:real^M->real^N) x + g x) x =
    iterated_partial l f x + iterated_partial l g x`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`l:num list`; `s:real^M->bool`; `f:real^M->real^N`;
                   `g:real^M->real^N`] NS_JET_ITERATED_PARTIAL_ADD) THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[REAL_ADD_RDISTRIB] THEN
    MATCH_MP_TAC(NORM_ARITH
     `norm(a:real^N) <= x /\ norm(b:real^N) <= y ==> norm(a + b) <= x + y`) THEN
    CONJ_TAC THEN ASM_SIMP_TAC[]]);;

let NS_PF_PULSE_WJET_SUC_IMP = prove
 (`!m s w (f:real^M->real^N) Q.
      ns_pf_pulse_wjet (SUC m) s w f Q ==> ns_pf_pulse_wjet m s w f Q`,
  REWRITE_TAC[ns_pf_pulse_wjet] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

(* Leibniz products: a sup-bounded scalar times a weighted vector.         *)
let NS_PF_PULSE_WJET_MUL = prove
 (`!m s w (a:real^M->real^1) (g:real^M->real^N) A B.
    open s /\ smooth_map_on s a /\ smooth_map_on s g /\
    ns_jet_bound m s a A /\ ns_pf_pulse_wjet m s w g B
    ==> ns_pf_pulse_wjet m s w (\x. drop(a x) % g x) (&2 pow m * A * B)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[NS_JET_BOUND_0; NS_PF_PULSE_WJET_0; real_pow; REAL_MUL_LID] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[NORM_MUL; GSYM REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE; GSYM NORM_1] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "IH") THEN
  MAP_EVERY X_GEN_TAC
   [`s:real^M->bool`; `w:real^M->real`; `a:real^M->real^1`; `g:real^M->real^N`;
    `A:real`; `B:real`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_jet_bound m s (a:real^M->real^1) A /\
    ns_pf_pulse_wjet m s w (g:real^M->real^N) B`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_JET_BOUND_SUC_IMP; NS_PF_PULSE_WJET_SUC_IMP]; ALL_TAC] THEN
  UNDISCH_TAC `ns_pf_pulse_wjet (SUC m) s w (g:real^M->real^N) B` THEN
  UNDISCH_TAC `ns_jet_bound (SUC m) s (a:real^M->real^1) A` THEN
  REWRITE_TAC[NS_JET_BOUND_SUC; NS_PF_PULSE_WJET_SUC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a0") (LABEL_TAC "a1")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "g0") (LABEL_TAC "g1")) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `norm((a:real^M->real^1) x) <= A /\ norm((g:real^M->real^N) x) <= B * w x`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[NORM_MUL; GSYM NORM_1] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `(p * A * B) * w = p * A * (B * w)`] THEN
    MATCH_MP_TAC NS_JET_MUL_ARITH0 THEN ASM_REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_PULSE_WJET_EQ_OPEN THEN
  EXISTS_TAC
   `\x. drop((a:real^M->real^1) x) % partial_derivative i (g:real^M->real^N) x +
        drop(partial_derivative i a x) % g x` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    X_GEN_TAC `y:real^M` THEN DISCH_TAC THEN BETA_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_JET_PARTIAL_MUL_OPEN THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 pow SUC m * A * B = &2 pow m * A * B + &2 pow m * A * B`
  SUBST1_TAC THENL
   [REWRITE_TAC[real_pow] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_PULSE_WJET_ADD THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_MUL_DROP_OPEN; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX] THEN
  CONJ_TAC THEN USE_THEN "IH" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX]);;

(* A weighted scalar times a sup-bounded vector.                            *)
let NS_PF_PULSE_WJET_MULW = prove
 (`!m s w (a:real^M->real^1) (g:real^M->real^N) A B.
    open s /\ smooth_map_on s a /\ smooth_map_on s g /\
    ns_pf_pulse_wjet m s w a A /\ ns_jet_bound m s g B
    ==> ns_pf_pulse_wjet m s w (\x. drop(a x) % g x) (&2 pow m * A * B)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[NS_JET_BOUND_0; NS_PF_PULSE_WJET_0; real_pow; REAL_MUL_LID] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[NORM_MUL; GSYM NORM_1] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `(A * B) * w = (A * w) * B`] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "IH") THEN
  MAP_EVERY X_GEN_TAC
   [`s:real^M->bool`; `w:real^M->real`; `a:real^M->real^1`; `g:real^M->real^N`;
    `A:real`; `B:real`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_pf_pulse_wjet m s w (a:real^M->real^1) A /\
    ns_jet_bound m s (g:real^M->real^N) B`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_JET_BOUND_SUC_IMP; NS_PF_PULSE_WJET_SUC_IMP]; ALL_TAC] THEN
  UNDISCH_TAC `ns_jet_bound (SUC m) s (g:real^M->real^N) B` THEN
  UNDISCH_TAC `ns_pf_pulse_wjet (SUC m) s w (a:real^M->real^1) A` THEN
  REWRITE_TAC[NS_JET_BOUND_SUC; NS_PF_PULSE_WJET_SUC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a0") (LABEL_TAC "a1")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "g0") (LABEL_TAC "g1")) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `norm((a:real^M->real^1) x) <= A * w x /\ norm((g:real^M->real^N) x) <= B`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[NORM_MUL; GSYM NORM_1] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `(p * A * B) * w = p * (A * w) * B`] THEN
    MATCH_MP_TAC NS_JET_MUL_ARITH0 THEN ASM_REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_PULSE_WJET_EQ_OPEN THEN
  EXISTS_TAC
   `\x. drop((a:real^M->real^1) x) % partial_derivative i (g:real^M->real^N) x +
        drop(partial_derivative i a x) % g x` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    X_GEN_TAC `y:real^M` THEN DISCH_TAC THEN BETA_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_JET_PARTIAL_MUL_OPEN THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 pow SUC m * A * B = &2 pow m * A * B + &2 pow m * A * B`
  SUBST1_TAC THENL
   [REWRITE_TAC[real_pow] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_PULSE_WJET_ADD THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_MUL_DROP_OPEN; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX] THEN
  CONJ_TAC THEN USE_THEN "IH" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX]);;

(* Iterated partials of a component.                                        *)
let NS_PF_PULSE_ITERATED_PARTIAL_COMPONENT = prove
 (`!l s (f:real^M->real^N) j.
     open s /\ smooth_map_on s f
     ==> !x. x IN s
             ==> iterated_partial l (\x. lift(f x$j)) x = lift(iterated_partial l f x$j)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial] THEN
  MAP_EVERY X_GEN_TAC [`s:real^M->bool`; `f:real^M->real^N`; `j:num`] THEN
  STRIP_TAC THEN X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `partial_derivative h
                (\x. lift(iterated_partial t (f:real^M->real^N) x$j)) x` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `s:real^M->bool` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real^M` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`s:real^M->bool`; `f:real^M->real^N`; `j:num`]) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC PARTIAL_DERIVATIVE_COMPONENT THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `s:real^M->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL]]);;

let NS_PF_PULSE_WJET_COMPONENT = prove
 (`!m s w (f:real^M->real^N) Q j.
     open s /\ smooth_map_on s f /\ ns_pf_pulse_wjet m s w f Q
     ==> ns_pf_pulse_wjet m s w (\x. lift(f x$j)) Q`,
  REWRITE_TAC[ns_pf_pulse_wjet] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `s:real^M->bool`; `f:real^M->real^N`; `j:num`]
    NS_PF_PULSE_ITERATED_PARTIAL_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NORM_LIFT] THEN
  TRANS_TAC REAL_LE_TRANS `norm(iterated_partial l (f:real^M->real^N) x)` THEN
  ASM_SIMP_TAC[COMPONENT_LE_NORM]);;

(* A vector-valued jet bound from jet bounds of the components.             *)
let NS_PF_PULSE_JET_BOUND_COMPONENTS = prove
 (`!m s (g:real^M->real^N) B.
     open s /\ smooth_map_on s g /\
     (!k. 1 <= k /\ k <= dimindex(:N) ==> ns_jet_bound m s (\x. lift(g x$k)) B)
     ==> ns_jet_bound m s g (&(dimindex(:N)) * B)`,
  REWRITE_TAC[ns_jet_bound] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum(1..dimindex(:N)) (\k. abs(iterated_partial l (g:real^M->real^N) x$k))` THEN
  REWRITE_TAC[NORM_LE_L1] THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o RAND_CONV) [GSYM CARD_NUMSEG_1] THEN
  MATCH_MP_TAC SUM_BOUND THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`l:num list`; `x:real^M`]) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:num list`; `s:real^M->bool`; `g:real^M->real^N`; `k:num`]
    NS_PF_PULSE_ITERATED_PARTIAL_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NORM_LIFT]);;

(* Weighted jets of finite sums.                                            *)
let NS_PF_PULSE_WJET_VSUM = prove
 (`!m s w (f:A->real^M->real^N) Q k.
     open s /\ FINITE k /\
     (!a. a IN k ==> smooth_map_on s (f a) /\ ns_pf_pulse_wjet m s w (f a) (Q a))
     ==> ns_pf_pulse_wjet m s w (\x. vsum k (\a. f a x)) (sum k Q)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN DISCH_TAC THEN
  SPEC_TAC(`k:A->bool`,`k:A->bool`) THEN MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[VSUM_CLAUSES; SUM_CLAUSES; NOT_IN_EMPTY] THEN CONJ_TAC THENL
   [REWRITE_TAC[ns_pf_pulse_wjet; TEXT_ITERATED_PARTIAL_ZERO; NORM_0; REAL_MUL_LZERO;
                REAL_LE_REFL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `k:A->bool`] THEN STRIP_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!b. b IN k ==> smooth_map_on s ((f:A->real^M->real^N) b) /\
                   ns_pf_pulse_wjet m s w (f b) (Q b)`
  ASSUME_TAC THENL [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on s ((f:A->real^M->real^N) a) /\ ns_pf_pulse_wjet m s w (f a) (Q a)`
  STRIP_ASSUME_TAC THENL [ASM_MESON_TAC[IN_INSERT]; ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; SUM_CLAUSES] THEN
  MATCH_MP_TAC NS_PF_PULSE_WJET_ADD THEN ASM_SIMP_TAC[ETA_AX] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_SIMP_TAC[]);;

(* Weighted jets of a matrix-vector product (sup-bounded matrix entries).    *)
let NS_PF_PULSE_WJET_MATVEC = prove
 (`!m s w (A:real^M->real^N^N) (f:real^M->real^N) L Q.
     open s /\ (!i j. smooth_map_on s (\x. lift(A x$i$j))) /\ smooth_map_on s f /\
     (!i j. ns_jet_bound m s (\x. lift(A x$i$j)) L) /\ ns_pf_pulse_wjet m s w f Q
     ==> ns_pf_pulse_wjet m s w (\x. A x ** f x)
           (&(dimindex(:N)) * &2 pow m * Q * &(dimindex(:N)) * L)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. smooth_map_on s (\x. transp((A:real^M->real^N^N) x)$i)` ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`s:real^M->bool`; `\x. transp((A:real^M->real^N^N) x)$i`]
      SMOOTH_MAP_ON_COMPONENTWISE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[TRANSP_COMPONENT];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_PULSE_WJET_EQ_OPEN THEN
  EXISTS_TAC
   `\x. vsum(1..dimindex(:N))
          (\i. drop(lift((f:real^M->real^N) x$i)) % transp((A:real^M->real^N^N) x)$i)` THEN
  ASM_REWRITE_TAC[MATRIX_VECTOR_COLUMN; LIFT_DROP] THEN
  SUBGOAL_THEN
   `&(dimindex(:N)) * &2 pow m * Q * &(dimindex(:N)) * L =
    sum(1..dimindex(:N)) (\i. &2 pow m * Q * (&(dimindex(:N)) * L))`
  SUBST1_TAC THENL
   [REWRITE_TAC[SUM_CONST_NUMSEG; ADD_SUB] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:num`; `s:real^M->bool`; `w:real^M->real`;
                 `\i x. drop(lift((f:real^M->real^N) x$i)) % transp((A:real^M->real^N^N) x)$i`;
                 `\i:num. &2 pow m * Q * (&(dimindex(:N)) * L)`; `1..dimindex(:N)`]
         NS_PF_PULSE_WJET_VSUM) THEN
  REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on s (\x. lift((f:real^M->real^N) x$i))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x. lift((f:real^M->real^N) x$i)`;
                 `\x. transp((A:real^M->real^N^N) x)$i`] SMOOTH_MAP_ON_MUL_DROP_OPEN) THEN
  ASM_REWRITE_TAC[LIFT_DROP] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`m:num`; `s:real^M->bool`; `w:real^M->real`;
                 `\x. lift((f:real^M->real^N) x$i)`;
                 `\x. transp((A:real^M->real^N^N) x)$i`;
                 `Q:real`; `&(dimindex(:N)) * L`] NS_PF_PULSE_WJET_MULW) THEN
  REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_WJET_COMPONENT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_PULSE_JET_BOUND_COMPONENTS THEN
    ASM_REWRITE_TAC[TRANSP_COMPONENT]]);;

(* ------------------------------------------------------------------------- *)
(* Weighted jets of the oriented time integral, with the weight             *)
(* exp(gam |v - v0|): time-free derivatives commute with oint and gain the   *)
(* factor 1/gam; a time derivative removes the integral.                    *)
(* ------------------------------------------------------------------------- *)

let NS_PF_PULSE_LIST_SPLIT_LAST = prove
 (`!l (i:num). MEM i l ==> ?l1 l2. l = APPEND l1 (CONS i l2) /\ ~MEM i l2`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[MEM] THEN X_GEN_TAC `i:num` THEN
  ASM_CASES_TAC `MEM (i:num) t` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `l1:num list` (X_CHOOSE_THEN `l2:num list` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`CONS (h:num) l1`; `l2:num list`] THEN
    ASM_REWRITE_TAC[APPEND];
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MAP_EVERY EXISTS_TAC [`[]:num list`; `t:num list`] THEN ASM_REWRITE_TAC[APPEND]]);;

let NS_PF_PULSE_OINT_PARAM_ITER = prove
 (`!l (ff:real^(M,1)finite_sum->real^N) W v0.
     open W /\
     (!z s. z IN W /\ s IN interval[vec 0,vec 1]
            ==> pastecart (fstcart z) (lift(v0 + drop s * (drop(sndcart z) - v0))) IN W) /\
     smooth_map_on W ff /\ ALL (\i. 1 <= i /\ i <= dimindex(:M)) l
     ==> !z. z IN W ==> iterated_partial l (ns_pf_pulse_oint v0 ff) z =
                        ns_pf_pulse_oint v0 (iterated_partial l ff) z`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial; ALL] THEN
  MAP_EVERY X_GEN_TAC [`ff:real^(M,1)finite_sum->real^N`; `W:real^(M,1)finite_sum->bool`;
                       `v0:real`] THEN
  STRIP_TAC THEN X_GEN_TAC `z:real^(M,1)finite_sum` THEN DISCH_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `partial_derivative h
                (ns_pf_pulse_oint v0 (iterated_partial t (ff:real^(M,1)finite_sum->real^N))) z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `W:real^(M,1)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`ff:real^(M,1)finite_sum->real^N`;
                                  `W:real^(M,1)finite_sum->bool`; `v0:real`]) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_PULSE_OINT_PARAM_PARTIAL THEN
    EXISTS_TAC `W:real^(M,1)finite_sum->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL]]);;

(* The pointwise weighted bound of oint.                                     *)
let NS_PF_PULSE_OINT_BOUND = prove
 (`!(ff:real^(M,1)finite_sum->real^N) v0 z Q gam.
     &0 < gam /\
     (\s. ff(pastecart (fstcart z) (lift(v0 + drop s * (drop(sndcart z) - v0)))))
       continuous_on interval[vec 0,vec 1] /\
     (!s. s IN interval[vec 0,vec 1]
          ==> norm(ff(pastecart (fstcart z) (lift(v0 + drop s * (drop(sndcart z) - v0)))))
              <= Q * exp(gam * drop s * abs(drop(sndcart z) - v0)))
     ==> norm(ns_pf_pulse_oint v0 ff z) <=
         Q * exp(gam * abs(drop(sndcart z) - v0)) / gam`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= Q` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `vec 0:real^1`) THEN
    REWRITE_TAC[ENDS_IN_UNIT_INTERVAL; DROP_VEC; REAL_MUL_LZERO; REAL_MUL_RZERO;
                REAL_EXP_0; REAL_MUL_RID] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> x <= q ==> &0 <= q`) THEN REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  ABBREV_TAC `c = abs(drop(sndcart(z:real^(M,1)finite_sum)) - v0)` THEN
  REWRITE_TAC[ns_pf_pulse_oint; NORM_MUL] THEN ASM_REWRITE_TAC[] THEN
  ASM_CASES_TAC `c = &0` THENL
   [ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_EXP_0; REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < c` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN UNDISCH_TAC `~(c = &0)` THEN EXPAND_TAC "c" THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\s:real^1. (ff:real^(M,1)finite_sum->real^N)
                  (pastecart (fstcart z) (lift(v0 + drop s * (drop(sndcart z) - v0))))`;
    `vec 0:real^1`; `vec 1:real^1`; `Q:real`; `gam * c`] NS_PF_PULSE_INTEGRAL_EXP_BOUND) THEN
  ASM_SIMP_TAC[DROP_VEC; REAL_POS; REAL_LT_MUL; REAL_SUB_RZERO; REAL_MUL_RID] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[REAL_ARITH `(g * c) * s = g * s * c`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `c * Q * exp(gam * c) / (gam * c)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    UNDISCH_TAC `&0 < c` THEN UNDISCH_TAC `&0 < gam` THEN CONV_TAC REAL_FIELD]);;

(* Weighted jets of oint (the weight exp(gam |v - v0|)).                     *)
let NS_PF_PULSE_WJET_OINT = prove
 (`!k (ff:real^(M,1)finite_sum->real^N) W v0 gam Q Q'.
     open W /\
     (!z s. z IN W /\ s IN interval[vec 0,vec 1]
            ==> pastecart (fstcart z) (lift(v0 + drop s * (drop(sndcart z) - v0))) IN W) /\
     smooth_map_on W ff /\ &0 < gam /\
     ns_pf_pulse_wjet k W (\z. exp(gam * abs(drop(sndcart z) - v0))) ff Q /\
     ns_pf_pulse_wjet (k - 1) W (\z. exp(gam * abs(drop(sndcart z) - v0))) ff Q'
     ==> ns_pf_pulse_wjet k W (\z. exp(gam * abs(drop(sndcart z) - v0)))
           (ns_pf_pulse_oint v0 ff) (max (Q / gam) Q')`,
  REPEAT GEN_TAC THEN INTRO_TAC "oW star sm gam wk wk1" THEN
  REWRITE_TAC[ns_pf_pulse_wjet] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `z:real^(M,1)finite_sum`] THEN STRIP_TAC THEN
  RULE_ASSUM_TAC(REWRITE_RULE[TEXT_DIMINDEX_SPACETIME]) THEN
  ASM_CASES_TAC `MEM (dimindex(:M) + 1) l` THENL
   [FIRST_X_ASSUM(MP_TAC o MATCH_MP NS_PF_PULSE_LIST_SPLIT_LAST) THEN
    DISCH_THEN(X_CHOOSE_THEN `l1:num list` (X_CHOOSE_THEN `l2:num list` STRIP_ASSUME_TAC)) THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    UNDISCH_TAC `ALL (\i. 1 <= i /\ i <= dimindex(:M) + 1)
                   (APPEND l1 (CONS (dimindex(:M) + 1) l2))` THEN
    UNDISCH_TAC `LENGTH (APPEND l1 (CONS (dimindex(:M) + 1) l2)) <= k` THEN
    REWRITE_TAC[ALL_APPEND; ALL; LENGTH_APPEND; LENGTH] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ALL (\i. 1 <= i /\ i <= dimindex(:M)) l2` ASSUME_TAC THENL
     [UNDISCH_TAC `~MEM (dimindex(:M) + 1) l2` THEN
      UNDISCH_TAC `ALL (\i. 1 <= i /\ i <= dimindex(:M) + 1) l2` THEN
      REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[ARITH_RULE
       `i <= m + 1 /\ ~(i = m + 1) ==> i <= m`];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!y. y IN W
          ==> partial_derivative (dimindex(:M) + 1)
                (iterated_partial l2 (ns_pf_pulse_oint v0 (ff:real^(M,1)finite_sum->real^N))) y =
              iterated_partial l2 ff y`
    ASSUME_TAC THENL
     [X_GEN_TAC `y:real^(M,1)finite_sum` THEN DISCH_TAC THEN
      MATCH_MP_TAC EQ_TRANS THEN
      EXISTS_TAC `partial_derivative (dimindex(:M) + 1)
                    (ns_pf_pulse_oint v0 (iterated_partial l2 (ff:real^(M,1)finite_sum->real^N))) y` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
        EXISTS_TAC `W:real^(M,1)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN
        MP_TAC(ISPECL [`l2:num list`; `ff:real^(M,1)finite_sum->real^N`;
                       `W:real^(M,1)finite_sum->bool`; `v0:real`]
          NS_PF_PULSE_OINT_PARAM_ITER) THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC NS_PF_PULSE_OINT_TIME_PARTIAL THEN
        EXISTS_TAC `W:real^(M,1)finite_sum->bool` THEN
        ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL]];
      ALL_TAC] THEN
    REWRITE_TAC[ITERATED_PARTIAL_APPEND; iterated_partial] THEN
    SUBGOAL_THEN
     `iterated_partial l1
        (partial_derivative (dimindex(:M) + 1)
          (iterated_partial l2 (ns_pf_pulse_oint v0 (ff:real^(M,1)finite_sum->real^N)))) z =
      iterated_partial (APPEND l1 l2) ff z`
    SUBST1_TAC THENL
     [REWRITE_TAC[ITERATED_PARTIAL_APPEND] THEN
      MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN
      EXISTS_TAC `W:real^(M,1)finite_sum->bool` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `Q' * exp(gam * abs(drop(sndcart(z:real^(M,1)finite_sum)) - v0))` THEN
    CONJ_TAC THENL
     [USE_THEN "wk1" (MP_TAC o REWRITE_RULE[ns_pf_pulse_wjet]) THEN
      DISCH_THEN(MP_TAC o SPECL [`APPEND l1 l2:num list`; `z:real^(M,1)finite_sum`]) THEN
      REWRITE_TAC[TEXT_DIMINDEX_SPACETIME] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[ALL_APPEND; LENGTH_APPEND] THEN ASM_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_MAX_MAX; REAL_EXP_POS_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ALL (\i. 1 <= i /\ i <= dimindex(:M)) l` ASSUME_TAC THENL
   [UNDISCH_TAC `~MEM (dimindex(:M) + 1) l` THEN
    UNDISCH_TAC `ALL (\i. 1 <= i /\ i <= dimindex(:M) + 1) l` THEN
    REWRITE_TAC[GSYM ALL_MEM] THEN MESON_TAC[ARITH_RULE
     `i <= m + 1 /\ ~(i = m + 1) ==> i <= m`];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:num list`; `ff:real^(M,1)finite_sum->real^N`;
                 `W:real^(M,1)finite_sum->bool`; `v0:real`] NS_PF_PULSE_OINT_PARAM_ITER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  TRANS_TAC REAL_LE_TRANS
   `Q * exp(gam * abs(drop(sndcart(z:real^(M,1)finite_sum)) - v0)) / gam` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_OINT_BOUND THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\s:real^1. iterated_partial l (ff:real^(M,1)finite_sum->real^N)
           (pastecart (fstcart z) (lift(v0 + drop s * (drop(sndcart z) - v0))))) =
        iterated_partial l ff o
        (\s. pastecart (fstcart z) (lift(v0 + drop s * (drop(sndcart z) - v0))))`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
        SUBGOAL_THEN
         `(\s:real^1. lift(v0 + drop s * (drop(sndcart(z:real^(M,1)finite_sum)) - v0))) =
          (\s. lift v0 + (drop(sndcart z) - v0) % s)`
        SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; GSYM DROP_EQ; DROP_ADD; DROP_CMUL; LIFT_DROP] THEN
          REAL_ARITH_TAC;
          MATCH_MP_TAC CONTINUOUS_ON_ADD THEN REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
          MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN REWRITE_TAC[CONTINUOUS_ON_ID]];
        MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `W:real^(M,1)finite_sum->bool` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
          ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL];
          REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]]];
      X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN
      USE_THEN "wk" (MP_TAC o REWRITE_RULE[ns_pf_pulse_wjet]) THEN
      DISCH_THEN(MP_TAC o SPECL
        [`l:num list`;
         `pastecart (fstcart z) (lift(v0 + drop s * (drop(sndcart(z:real^(M,1)finite_sum)) - v0)))`]) THEN
      ASM_SIMP_TAC[TEXT_DIMINDEX_SPACETIME; SNDCART_PASTECART; LIFT_DROP] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_INTERVAL_1; DROP_VEC]) THEN
      REWRITE_TAC[REAL_ARITH `(v0 + s * d) - v0 = s * d`; REAL_ABS_MUL] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 <= s ==> abs s = s`]];
    REWRITE_TAC[real_div] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `q * e * i = (q * i) * e`] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    REWRITE_TAC[GSYM real_div; REAL_MAX_MAX]]);;

(* ------------------------------------------------------------------------- *)
(* Generic layer 6: smoothness of solutions of linear ODE systems in their  *)
(* parameters (Picard series with exponentially weighted jet bounds).       *)
(* ------------------------------------------------------------------------- *)

(* Smoothness of a matrix-vector product.                                   *)
let NS_PF_PULSE_SMOOTH_MATVEC = prove
 (`!s (A:real^M->real^N^N) (f:real^M->real^N).
     open s /\ (!i j. smooth_map_on s (\x. lift(A x$i$j))) /\ smooth_map_on s f
     ==> smooth_map_on s (\x. A x ** f x)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[MATRIX_VECTOR_COLUMN] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
  X_GEN_TAC `i:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x. lift((f:real^M->real^N) x$i)`;
                 `\x. transp((A:real^M->real^N^N) x)$i`] SMOOTH_MAP_ON_MUL_DROP_OPEN) THEN
  REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x. transp((A:real^M->real^N^N) x)$i`]
    SMOOTH_MAP_ON_COMPONENTWISE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[TRANSP_COMPONENT]);;

(* An element of a finite sum of nonnegative terms.                          *)
let NS_PF_PULSE_ELEMENT_LE_SUM = prove
 (`!(f:A->real) s a. FINITE s /\ (!x. x IN s ==> &0 <= f x) /\ a IN s ==> f a <= sum s f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:A->real`; `s:A->bool`; `a:A`] SUM_DELETE) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(INST [`f:A->real`,`f:A->real`] (ISPEC `s DELETE (a:A)` SUM_POS_LE)) THEN
  ASM_SIMP_TAC[FINITE_DELETE; IN_DELETE] THEN REAL_ARITH_TAC);;

(* Sup jet bounds on a compact subset of an open set of smoothness.         *)
let NS_PF_PULSE_JET_BOUND_COMPACT = prove
 (`!m W (f:real^M->real^N) K.
     open W /\ smooth_map_on W f /\ compact K /\ K SUBSET W
     ==> ?B. ns_jet_bound m K f B`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!l. ?B. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l
            ==> !x. x IN K ==> norm(iterated_partial l (f:real^M->real^N) x) <= B`
  MP_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[RIGHT_EXISTS_IMP_THM] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`iterated_partial l (f:real^M->real^N)`; `K:real^M->bool`]
      COMPACT_CONTINUOUS_IMAGE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `W:real^M->bool` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL];
      DISCH_THEN(MP_TAC o MATCH_MP COMPACT_IMP_BOUNDED) THEN
      REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN MESON_TAC[]];
    REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `B:(num)list->real`)] THEN
  ABBREV_TAC `Ls = {l:(num)list | LENGTH l <= m /\ ALL (\i. 1 <= i /\ i <= dimindex(:M)) l}` THEN
  SUBGOAL_THEN `FINITE(Ls:(num)list->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Ls" THEN REWRITE_TAC[TEXT_FINITE_LISTS]; ALL_TAC] THEN
  EXISTS_TAC `sum Ls (\l:(num)list. abs(B l))` THEN
  REWRITE_TAC[ns_jet_bound] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `abs((B:(num)list->real) l)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `x <= b ==> x <= abs b`) THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\l:(num)list. abs((B:(num)list->real) l)`; `Ls:(num)list->bool`;
                 `l:(num)list`] NS_PF_PULSE_ELEMENT_LE_SUM) THEN
  REWRITE_TAC[REAL_ABS_POS] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "Ls" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[]);;

(* Order-zero weighted bound of oint (gain 1/gam).                          *)
let NS_PF_PULSE_WJET_OINT_0 = prove
 (`!(ff:real^(M,1)finite_sum->real^N) W v0 gam Q.
     open W /\
     (!z s. z IN W /\ s IN interval[vec 0,vec 1]
            ==> pastecart (fstcart z) (lift(v0 + drop s * (drop(sndcart z) - v0))) IN W) /\
     smooth_map_on W ff /\ &0 < gam /\
     ns_pf_pulse_wjet 0 W (\z. exp(gam * abs(drop(sndcart z) - v0))) ff Q
     ==> ns_pf_pulse_wjet 0 W (\z. exp(gam * abs(drop(sndcart z) - v0)))
           (ns_pf_pulse_oint v0 ff) (Q / gam)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NS_PF_PULSE_WJET_0] THEN STRIP_TAC THEN
  X_GEN_TAC `z:real^(M,1)finite_sum` THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `Q * exp(gam * abs(drop(sndcart(z:real^(M,1)finite_sum)) - v0)) / gam` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_OINT_BOUND THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\s:real^1. (ff:real^(M,1)finite_sum->real^N)
           (pastecart (fstcart z) (lift(v0 + drop s * (drop(sndcart z) - v0))))) =
        ff o (\s. pastecart (fstcart z) (lift(v0 + drop s * (drop(sndcart z) - v0))))`
      SUBST1_TAC THENL [REWRITE_TAC[o_DEF]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
        SUBGOAL_THEN
         `(\s:real^1. lift(v0 + drop s * (drop(sndcart(z:real^(M,1)finite_sum)) - v0))) =
          (\s. lift v0 + (drop(sndcart z) - v0) % s)`
        SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM; GSYM DROP_EQ; DROP_ADD; DROP_CMUL; LIFT_DROP] THEN
          REAL_ARITH_TAC;
          MATCH_MP_TAC CONTINUOUS_ON_ADD THEN REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
          MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN REWRITE_TAC[CONTINUOUS_ON_ID]];
        MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `W:real^(M,1)finite_sum->bool` THEN
        ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]];
      X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC
        `pastecart (fstcart z) (lift(v0 + drop s * (drop(sndcart(z:real^(M,1)finite_sum)) - v0)))`) THEN
      ASM_SIMP_TAC[SNDCART_PASTECART; LIFT_DROP] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      RULE_ASSUM_TAC(REWRITE_RULE[IN_INTERVAL_1; DROP_VEC]) THEN
      REWRITE_TAC[REAL_ARITH `(v0 + s * d) - v0 = s * d`; REAL_ABS_MUL] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 <= s ==> abs s = s`]];
    REWRITE_TAC[real_div] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `q * e * i = (q * i) * e`] THEN
    REWRITE_TAC[REAL_LE_REFL]]);;

(* Time-star-shaped boxes with compact closure around each point.           *)
let NS_PF_PULSE_STAR_BOX = prove
 (`!(W:real^(M,1)finite_sum->bool) v0 z1.
     open W /\
     (!z s. z IN W /\ s IN interval[vec 0,vec 1]
            ==> pastecart (fstcart z) (lift(v0 + drop s * (drop(sndcart z) - v0))) IN W) /\
     z1 IN W
     ==> ?D K. open D /\ z1 IN D /\ D SUBSET K /\ compact K /\ K SUBSET W /\
               (!z s. z IN D /\ s IN interval[vec 0,vec 1]
                      ==> pastecart (fstcart z) (lift(v0 + drop s * (drop(sndcart z) - v0))) IN D) /\
               (?T. !z. z IN D ==> abs(drop(sndcart z) - v0) <= T)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `x1 = fstcart(z1:real^(M,1)finite_sum)` THEN
  ABBREV_TAC `v1 = drop(sndcart(z1:real^(M,1)finite_sum))` THEN
  SUBGOAL_THEN
   `!t. min v0 v1 <= t /\ t <= max v0 v1 ==> pastecart (x1:real^M) (lift t) IN W`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    ASM_CASES_TAC `v1:real = v0` THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`z1:real^(M,1)finite_sum`; `vec 0:real^1`]) THEN
      ASM_REWRITE_TAC[ENDS_IN_UNIT_INTERVAL; DROP_VEC; REAL_MUL_LZERO; REAL_ADD_RID] THEN
      MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      AP_TERM_TAC THEN UNDISCH_TAC `min v0 v1 <= t` THEN UNDISCH_TAC `t <= max v0 v1` THEN
      ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM(MP_TAC o SPECL [`z1:real^(M,1)finite_sum`; `lift((t - v0) / (v1 - v0))`]) THEN
      ASM_REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP; DROP_VEC] THEN ANTS_TAC THENL
       [ASM_CASES_TAC `&0 < v1 - v0` THENL
         [ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
          SUBGOAL_THEN `(t - v0) / (v1 - v0) = (v0 - t) / (v0 - v1)` SUBST1_TAC THENL
           [UNDISCH_TAC `~(v1:real = v0)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
          SUBGOAL_THEN `&0 < v0 - v1` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
          ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC];
        MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
        AP_TERM_TAC THEN UNDISCH_TAC `~(v1:real = v0)` THEN CONV_TAC REAL_FIELD]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`IMAGE (\t:real^1. pastecart (x1:real^M) t) (interval[lift(min v0 v1),lift(max v0 v1)])`;
                 `(:real^(M,1)finite_sum) DIFF W`] SEPARATE_COMPACT_CLOSED) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN REWRITE_TAC[COMPACT_INTERVAL] THEN
      MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
      REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
      ASM_REWRITE_TAC[GSYM OPEN_CLOSED];
      REWRITE_TAC[EXTENSION; IN_INTER; IN_DIFF; IN_UNIV; NOT_IN_EMPTY; IN_IMAGE] THEN
      REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN
      ASM_MESON_TAC[LIFT_DROP]];
    DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC)] THEN
  ABBREV_TAC `a = min v0 v1 - d / &2` THEN ABBREV_TAC `b = max v0 v1 + d / &2` THEN
  SUBGOAL_THEN `!t. t IN interval[lift a,lift b] ==> pastecart (x1:real^M) t IN W`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN STRIP_TAC THEN
    ONCE_REWRITE_TAC[TAUT `p <=> ~ ~p`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL
     [`pastecart (x1:real^M) (lift(max (min v0 v1) (min (max v0 v1) (drop t))))`;
      `pastecart (x1:real^M) (t:real^1)`]) THEN
    ASM_REWRITE_TAC[IN_DIFF; IN_UNIV; IN_IMAGE; NOT_IMP] THEN CONJ_TAC THENL
     [EXISTS_TAC `lift(max (min v0 v1) (min (max v0 v1) (drop t)))` THEN
      REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN REAL_ARITH_TAC;
      REWRITE_TAC[dist; PASTECART_SUB; NORM_PASTECART; VECTOR_SUB_REFL; NORM_0] THEN
      REWRITE_TAC[REAL_ARITH `&0 pow 2 + x = x`; POW_2_SQRT_ABS; REAL_ABS_NORM] THEN
      REWRITE_TAC[NORM_1; DROP_SUB; LIFT_DROP] THEN
      MAP_EVERY EXPAND_TAC ["a"; "b"] THEN
      UNDISCH_TAC `&0 < d` THEN UNDISCH_TAC `a <= drop t` THEN UNDISCH_TAC `drop t <= b` THEN
      MAP_EVERY EXPAND_TAC ["a"; "b"] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`W:real^(M,1)finite_sum->bool`; `x1:real^M`; `interval[lift a,lift b]`]
    NSPA_TUBE) THEN
  ASM_REWRITE_TAC[COMPACT_INTERVAL] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC
   [`ball(x1:real^M,r) PCROSS interval(lift a,lift b)`;
    `cball(x1:real^M,r) PCROSS interval[lift a,lift b]`] THEN
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[OPEN_PCROSS; OPEN_BALL; OPEN_INTERVAL];
    REWRITE_TAC[NS_TI_IN_PCROSS] THEN ASM_REWRITE_TAC[CENTRE_IN_BALL] THEN
    REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXPAND_TAC ["a"; "b"] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[SUBSET; NS_TI_IN_PCROSS] THEN
    MESON_TAC[SUBSET; BALL_SUBSET_CBALL; INTERVAL_OPEN_SUBSET_CLOSED];
    SIMP_TAC[COMPACT_PCROSS; COMPACT_CBALL; COMPACT_INTERVAL];
    REWRITE_TAC[SUBSET; FORALL_IN_PCROSS] THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`z:real^(M,1)finite_sum`; `s:real^1`] THEN
    REWRITE_TAC[NS_TI_IN_PCROSS; FSTCART_PASTECART; SNDCART_PASTECART] THEN
    REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP; DROP_VEC] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `v0 + drop s * (drop(sndcart(z:real^(M,1)finite_sum)) - v0) =
                  (&1 - drop s) * v0 + drop s * drop(sndcart z)`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `a < v0 /\ v0 < b` STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["a"; "b"] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONVEX_BOUND_GT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_CONVEX_BOUND_LT THEN ASM_REAL_ARITH_TAC];
    EXISTS_TAC `b - a` THEN REWRITE_TAC[NS_TI_IN_PCROSS; IN_INTERVAL_1; LIFT_DROP] THEN
    X_GEN_TAC `z:real^(M,1)finite_sum` THEN STRIP_TAC THEN
    SUBGOAL_THEN `a < v0 /\ v0 < b` STRIP_ASSUME_TAC THENL
     [MAP_EVERY EXPAND_TAC ["a"; "b"] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC]);;

(* Geometric decay of the weighted jets of the Picard differences.          *)
let NS_PF_PULSE_PICARD_DECAY = prove
 (`!m (A:real^(M,1)finite_sum->real^N^N) (psi:num->real^(M,1)finite_sum->real^N) D v0 L c0.
     open D /\
     (!z s. z IN D /\ s IN interval[vec 0,vec 1]
            ==> pastecart (fstcart z) (lift(v0 + drop s * (drop(sndcart z) - v0))) IN D) /\
     (!i j. smooth_map_on D (\z. lift(A z$i$j))) /\
     (!i j. ns_jet_bound m D (\z. lift(A z$i$j)) L) /\
     (!n. smooth_map_on D (psi n)) /\
     (!n z. z IN D ==> psi (SUC n) z = ns_pf_pulse_oint v0 (\z. A z ** psi n z) z) /\
     ns_jet_bound m D (psi 0) c0
     ==> !n k. k <= m
               ==> ns_pf_pulse_wjet k D
                     (\z. exp((&2 * (&(dimindex(:N)) * &2 pow m * &(dimindex(:N)) * abs L + &1)) *
                              abs(drop(sndcart z) - v0)))
                     (psi n)
                     ((&2 * (&(dimindex(:N)) * &2 pow m * &(dimindex(:N)) * abs L + &1)) pow k *
                      abs c0 * inv(&2) pow n)`,
  REPEAT GEN_TAC THEN INTRO_TAC "oD star smA jA smpsi rec j0" THEN
  ABBREV_TAC `Lam = &(dimindex(:N)) * &2 pow m * &(dimindex(:N)) * abs L + &1` THEN
  SUBGOAL_THEN `&1 <= Lam` ASSUME_TAC THENL
   [EXPAND_TAC "Lam" THEN MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &1 <= x + &1`) THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    REWRITE_TAC[REAL_POS; REAL_ABS_POS; REAL_LE_POW_2] THEN
    MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `w = \z:real^(M,1)finite_sum. exp((&2 * Lam) * abs(drop(sndcart z) - v0))` THEN
  SUBGOAL_THEN `!z:real^(M,1)finite_sum. &1 <= w z` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "w" THEN REWRITE_TAC[] THEN
    MP_TAC(SPEC `(&2 * Lam) * abs(drop(sndcart(z:real^(M,1)finite_sum)) - v0)` REAL_EXP_LE_X) THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= y ==> &1 + y <= e ==> &1 <= e`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!z:real^(M,1)finite_sum. &0 <= w z` ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_ARITH `&1 <= x ==> &0 <= x`]; ALL_TAC] THEN
  SUBGOAL_THEN `!k. &0 <= (&2 * Lam) pow k /\ &1 <= (&2 * Lam) pow k` ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    REWRITE_TAC[ns_pf_pulse_wjet; real_pow; REAL_MUL_RID] THEN
    MAP_EVERY X_GEN_TAC [`l:num list`; `z:real^(M,1)finite_sum`] THEN STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS `abs c0` THEN CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `x <= c ==> x <= abs c`) THEN
      USE_THEN "j0" (MP_TAC o REWRITE_RULE[ns_jet_bound]) THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `(&2 * Lam) pow k * abs c0` THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REWRITE_TAC[REAL_ABS_POS];
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]];
    ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!j. j <= m
        ==> ns_pf_pulse_wjet j D w (\z. (A:real^(M,1)finite_sum->real^N^N) z ** (psi:num->real^(M,1)finite_sum->real^N) n z)
              (Lam * ((&2 * Lam) pow j * abs c0 * inv(&2) pow n))`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC NS_PF_PULSE_WJET_MONO THEN
    MAP_EVERY EXISTS_TAC
     [`j:num`; `&(dimindex(:N)) * &2 pow j * ((&2 * Lam) pow j * abs c0 * inv(&2) pow n) *
                &(dimindex(:N)) * abs L`] THEN
    ASM_REWRITE_TAC[LE_REFL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_PULSE_WJET_MATVEC THEN ASM_SIMP_TAC[ETA_AX] THEN
      X_GEN_TAC `i:num` THEN X_GEN_TAC `jj:num` THEN
      MATCH_MP_TAC NS_JET_BOUND_MONO THEN
      MAP_EVERY EXISTS_TAC [`m:num`; `L:real`] THEN ASM_REWRITE_TAC[] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    ABBREV_TAC `q = (&2 * Lam) pow j * abs c0 * inv(&2) pow n` THEN
    SUBGOAL_THEN `&0 <= q` ASSUME_TAC THENL
     [EXPAND_TAC "q" THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_REWRITE_TAC[REAL_ABS_POS] THEN MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&2 pow j <= &2 pow m` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    EXPAND_TAC "Lam" THEN
    MATCH_MP_TAC(REAL_ARITH
     `&0 <= q /\ n * p * q * n * a <= n * P * n * a * q
      ==> n * p * q * n * a <= (n * P * n * a + &1) * q`) THEN
    ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `n * p * q * n * a = (n * n * a * q) * p`;
                     REAL_ARITH `n * P * n * a * q = (n * n * a * q) * P`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[REAL_POS; REAL_ABS_POS];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_PULSE_WJET_EQ_OPEN THEN
  EXISTS_TAC `ns_pf_pulse_oint v0 (\z. (A:real^(M,1)finite_sum->real^N^N) z ** (psi:num->real^(M,1)finite_sum->real^N) n z)` THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `smooth_map_on D (\z. (A:real^(M,1)finite_sum->real^N^N) z ** (psi:num->real^(M,1)finite_sum->real^N) n z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_SMOOTH_MATVEC THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 * Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `k = 0` THENL
   [FIRST_X_ASSUM SUBST_ALL_TAC THEN
    MP_TAC(ISPECL [`\z. (A:real^(M,1)finite_sum->real^N^N) z ** (psi:num->real^(M,1)finite_sum->real^N) n z`;
                   `D:real^(M,1)finite_sum->bool`; `v0:real`; `&2 * Lam`;
                   `Lam * ((&2 * Lam) pow 0 * abs c0 * inv(&2) pow n)`]
           NS_PF_PULSE_WJET_OINT_0) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN EXPAND_TAC "w" THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `0` o check (is_forall o concl)) THEN
      REWRITE_TAC[LE_0] THEN EXPAND_TAC "w" THEN REWRITE_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "w" THEN
    MATCH_MP_TAC(MESON[] `(a:real) = b ==> (P:real->bool) a ==> P b`) THEN
    REWRITE_TAC[real_pow] THEN UNDISCH_TAC `&1 <= Lam` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPEC `k:num` num_CASES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `k':num` SUBST_ALL_TAC) THEN
  MP_TAC(ISPECL [`SUC k'`; `\z. (A:real^(M,1)finite_sum->real^N^N) z ** (psi:num->real^(M,1)finite_sum->real^N) n z`;
                 `D:real^(M,1)finite_sum->bool`; `v0:real`; `&2 * Lam`;
                 `Lam * ((&2 * Lam) pow (SUC k') * abs c0 * inv(&2) pow n)`;
                 `Lam * ((&2 * Lam) pow k' * abs c0 * inv(&2) pow n)`]
         NS_PF_PULSE_WJET_OINT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[SUC_SUB1] THEN EXPAND_TAC "w" THEN CONJ_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_forall o concl)) THENL
     [DISCH_THEN(MP_TAC o SPEC `SUC k'`); DISCH_THEN(MP_TAC o SPEC `k':num`)] THEN
    ASM_SIMP_TAC[ARITH_RULE `SUC k' <= m ==> k' <= m`] THEN EXPAND_TAC "w" THEN REWRITE_TAC[];
    ALL_TAC] THEN
  EXPAND_TAC "w" THEN
  MATCH_MP_TAC(MESON[] `(a:real) = b ==> (P:real->bool) a ==> P b`) THEN
  SUBGOAL_THEN
   `(Lam * ((&2 * Lam) pow SUC k' * abs c0 * inv(&2) pow n)) / (&2 * Lam) =
    (&2 * Lam) pow SUC k' * abs c0 * inv(&2) pow SUC n /\
    Lam * ((&2 * Lam) pow k' * abs c0 * inv(&2) pow n) =
    (&2 * Lam) pow SUC k' * abs c0 * inv(&2) pow SUC n`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[real_pow] THEN CONJ_TAC THEN UNDISCH_TAC `&1 <= Lam` THEN
    CONV_TAC REAL_FIELD;
    REWRITE_TAC[REAL_MAX_ACI]]);;

(* One jet bound for all entries of a smooth matrix on a compact set.       *)
let NS_PF_PULSE_ENTRIES_JET_BOUND = prove
 (`!m W (A:real^M->real^N^P) K.
     open W /\ (!i j. smooth_map_on W (\z. lift(A z$i$j))) /\ compact K /\ K SUBSET W
     ==> ?L. !i j. ns_jet_bound m K (\z. lift(A z$i$j)) L`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i j. ?B. ns_jet_bound m K (\z. lift((A:real^M->real^N^P) z$i$j)) B`
  MP_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC NS_PF_PULSE_JET_BOUND_COMPACT THEN
    EXISTS_TAC `W:real^M->bool` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `B:num->num->real`)] THEN
  EXISTS_TAC `sum(1..dimindex(:P)) (\i. sum(1..dimindex(:N)) (\j. abs(B i j)))` THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN
  MP_TAC(ISPEC `i:num` (INST_TYPE [`:real^N`,`:A`; `:P`,`:N`] FINITE_INDEX_INRANGE)) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `j:num` (INST_TYPE [`:real`,`:A`] FINITE_INDEX_INRANGE)) THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_JET_BOUND_LE THEN
  EXISTS_TAC `(B:num->num->real) k l` THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS `abs((B:num->num->real) k l)` THEN REWRITE_TAC[REAL_ABS_LE] THEN
  TRANS_TAC REAL_LE_TRANS `sum(1..dimindex(:N)) (\j. abs((B:num->num->real) k j))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`\j. abs((B:num->num->real) k j)`; `1..dimindex(:N)`; `l:num`]
      NS_PF_PULSE_ELEMENT_LE_SUM) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG; REAL_ABS_POS];
    MP_TAC(ISPECL [`\i. sum(1..dimindex(:N)) (\j. abs((B:num->num->real) i j))`;
                   `1..dimindex(:P)`; `k:num`] NS_PF_PULSE_ELEMENT_LE_SUM) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN
    REWRITE_TAC[REAL_ABS_POS]]);;

(* Jet bounds restrict to subsets.                                           *)
let NS_PF_PULSE_JET_BOUND_SUBSET = prove
 (`!m s t (f:real^M->real^N) B.
     ns_jet_bound m t f B /\ s SUBSET t ==> ns_jet_bound m s f B`,
  REWRITE_TAC[ns_jet_bound; SUBSET] THEN MESON_TAC[]);;

(* The Picard series is smooth on each local star box.                      *)
let NS_PF_PULSE_PICARD_SERIES_LOCAL = prove
 (`!(A:real^(M,1)finite_sum->real^N^N) (psi:num->real^(M,1)finite_sum->real^N) W D K v0.
     open W /\ open D /\ D SUBSET K /\ compact K /\ K SUBSET W /\
     (!z s. z IN D /\ s IN interval[vec 0,vec 1]
            ==> pastecart (fstcart z) (lift(v0 + drop s * (drop(sndcart z) - v0))) IN D) /\
     (?T. !z. z IN D ==> abs(drop(sndcart z) - v0) <= T) /\
     (!i j. smooth_map_on W (\z. lift(A z$i$j))) /\
     (!n. smooth_map_on W (psi n)) /\
     (!n z. z IN D ==> psi (SUC n) z = ns_pf_pulse_oint v0 (\z. A z ** psi n z) z)
     ==> smooth_map_on D (\z. infsum (from 0) (\n. psi n z)) /\
         !l z. ALL (\i. 1 <= i /\ i <= dimindex(:(M,1)finite_sum)) l /\ z IN D
               ==> ((\n. iterated_partial l (psi n) z) sums
                    iterated_partial l (\z. infsum (from 0) (\n. psi n z)) z) (from 0)`,
  REPEAT GEN_TAC THEN INTRO_TAC "oW oD DK cK KW star T smA smpsi rec" THEN
  USE_THEN "T" (X_CHOOSE_TAC `TT:real`) THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SERIES THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `W:real^(M,1)finite_sum->bool` THEN ASM_MESON_TAC[SUBSET_TRANS];
    ALL_TAC] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  ABBREV_TAC `m = LENGTH(l:num list)` THEN
  MP_TAC(ISPECL [`m:num`; `W:real^(M,1)finite_sum->bool`; `A:real^(M,1)finite_sum->real^N^N`;
                 `K:real^(M,1)finite_sum->bool`] NS_PF_PULSE_ENTRIES_JET_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `L:real`) THEN
  MP_TAC(ISPECL [`m:num`; `W:real^(M,1)finite_sum->bool`;
                 `(psi:num->real^(M,1)finite_sum->real^N) 0`;
                 `K:real^(M,1)finite_sum->bool`] NS_PF_PULSE_JET_BOUND_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `c0:real`) THEN
  MP_TAC(ISPECL [`m:num`; `A:real^(M,1)finite_sum->real^N^N`;
                 `psi:num->real^(M,1)finite_sum->real^N`; `D:real^(M,1)finite_sum->bool`;
                 `v0:real`; `L:real`; `c0:real`] NS_PF_PULSE_PICARD_DECAY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
      EXISTS_TAC `W:real^(M,1)finite_sum->bool` THEN ASM_MESON_TAC[SUBSET_TRANS];
      REPEAT GEN_TAC THEN MATCH_MP_TAC NS_PF_PULSE_JET_BOUND_SUBSET THEN
      EXISTS_TAC `K:real^(M,1)finite_sum->bool` THEN ASM_REWRITE_TAC[];
      GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
      EXISTS_TAC `W:real^(M,1)finite_sum->bool` THEN ASM_MESON_TAC[SUBSET_TRANS];
      MATCH_MP_TAC NS_PF_PULSE_JET_BOUND_SUBSET THEN
      EXISTS_TAC `K:real^(M,1)finite_sum->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `Lam = &(dimindex(:N)) * &2 pow m * &(dimindex(:N)) * abs L + &1` THEN
  DISCH_TAC THEN
  EXISTS_TAC `\n. ((&2 * Lam) pow m * abs c0 * exp((&2 * Lam) * TT)) * inv(&2) pow n` THEN
  EXISTS_TAC `0` THEN CONJ_TAC THENL
   [REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC SUMMABLE_CMUL THEN
    MATCH_MP_TAC SUMMABLE_REAL_GP THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `z:real^(M,1)finite_sum`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `m:num`]) THEN REWRITE_TAC[LE_REFL] THEN
  REWRITE_TAC[ns_pf_pulse_wjet] THEN
  DISCH_THEN(MP_TAC o SPECL [`l:num list`; `z:real^(M,1)finite_sum`]) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  SUBGOAL_THEN `&1 <= Lam` ASSUME_TAC THENL
   [EXPAND_TAC "Lam" THEN MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &1 <= x + &1`) THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    REWRITE_TAC[REAL_POS; REAL_ABS_POS] THEN MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((&2 * Lam) pow m * abs c0 * inv (&2) pow n) *
    exp ((&2 * Lam) * abs (drop (sndcart (z:real^(M,1)finite_sum)) - v0)) <=
    ((&2 * Lam) pow m * abs c0 * inv (&2) pow n) * exp ((&2 * Lam) * TT)`
  MP_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC]);;

(* oint vanishes at the initial time.                                        *)
let NS_PF_PULSE_OINT_AT0 = prove
 (`!v0 (ff:real^(M,1)finite_sum->real^N) z.
     drop(sndcart z) = v0 ==> ns_pf_pulse_oint v0 ff z = vec 0`,
  SIMP_TAC[ns_pf_pulse_oint; REAL_SUB_REFL; VECTOR_MUL_LZERO]);;

(* Smoothness in the parameters of the solution of a linear ODE system      *)
(* u' = A u + g with initial value u0 at time v0, on a time-star-shaped      *)
(* open set W of (parameter, time) space; the solution is the sum of the     *)
(* Picard series u0 + sum_n psi_n.                                           *)
let NS_PF_PULSE_PARAM_ODE_SMOOTH = prove
 (`!(A:real^(M,1)finite_sum->real^N^N) (g:real^(M,1)finite_sum->real^N)
    (u0:real^(M,1)finite_sum->real^N) W v0.
     open W /\
     (!z s. z IN W /\ s IN interval[vec 0,vec 1]
            ==> pastecart (fstcart z) (lift(v0 + drop s * (drop(sndcart z) - v0))) IN W) /\
     (!i j. smooth_map_on W (\z. lift(A z$i$j))) /\ smooth_map_on W g /\
     smooth_map_on W u0 /\
     (!z. z IN W ==> partial_derivative (dimindex(:M) + 1) u0 z = vec 0)
     ==> ?u. smooth_map_on W u /\
             (!z. z IN W ==> partial_derivative (dimindex(:M) + 1) u z = A z ** u z + g z) /\
             (!z. z IN W /\ drop(sndcart z) = v0 ==> u z = u0 z)`,
  REPEAT GEN_TAC THEN INTRO_TAC "oW star smA smg smu0 u0t" THEN
  MP_TAC(ISPECL
   [`ns_pf_pulse_oint v0 (\z. (A:real^(M,1)finite_sum->real^N^N) z ** u0 z + g z)`;
    `\(p:real^(M,1)finite_sum->real^N) (n:num).
       ns_pf_pulse_oint v0 (\z. (A:real^(M,1)finite_sum->real^N^N) z ** p z)`]
   num_RECURSION) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `psi:num->real^(M,1)finite_sum->real^N`
    (CONJUNCTS_THEN2 (LABEL_TAC "r0") (LABEL_TAC "rS"))) THEN
  SUBGOAL_THEN `smooth_map_on W (\z. (A:real^(M,1)finite_sum->real^N^N) z ** u0 z + g z)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_PULSE_SMOOTH_MATVEC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. smooth_map_on W ((psi:num->real^(M,1)finite_sum->real^N) n)` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[] THENL
     [MP_TAC(ISPECL [`\z. (A:real^(M,1)finite_sum->real^N^N) z ** u0 z + g z`;
                     `W:real^(M,1)finite_sum->bool`; `v0:real`] NS_PF_PULSE_OINT_SMOOTH) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      MP_TAC(ISPECL [`\z. (A:real^(M,1)finite_sum->real^N^N) z **
                           (psi:num->real^(M,1)finite_sum->real^N) n z`;
                     `W:real^(M,1)finite_sum->bool`; `v0:real`] NS_PF_PULSE_OINT_SMOOTH) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_PULSE_SMOOTH_MATVEC THEN
        ASM_REWRITE_TAC[ETA_AX];
        SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!z1. z1 IN W
         ==> ?D. open D /\ z1 IN D /\ D SUBSET W /\
                 smooth_map_on D (\z. infsum (from 0) (\n. (psi:num->real^(M,1)finite_sum->real^N) n z)) /\
                 !l z. ALL (\i. 1 <= i /\ i <= dimindex(:(M,1)finite_sum)) l /\ z IN D
                       ==> ((\n. iterated_partial l (psi n) z) sums
                            iterated_partial l (\z. infsum (from 0) (\n. psi n z)) z) (from 0)`
  (LABEL_TAC "loc") THENL
   [X_GEN_TAC `z1:real^(M,1)finite_sum` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`W:real^(M,1)finite_sum->bool`; `v0:real`; `z1:real^(M,1)finite_sum`]
      NS_PF_PULSE_STAR_BOX) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `D:real^(M,1)finite_sum->bool`
      (X_CHOOSE_THEN `K:real^(M,1)finite_sum->bool` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `D:real^(M,1)finite_sum->bool` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_MESON_TAC[SUBSET_TRANS]; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_PULSE_PICARD_SERIES_LOCAL THEN
    MAP_EVERY EXISTS_TAC [`A:real^(M,1)finite_sum->real^N^N`; `W:real^(M,1)finite_sum->bool`;
                          `K:real^(M,1)finite_sum->bool`; `v0:real`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `\z. (u0:real^(M,1)finite_sum->real^N) z +
                  infsum (from 0) (\n. (psi:num->real^(M,1)finite_sum->real^N) n z)` THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[smooth_map_on] THEN X_GEN_TAC `k:num` THEN
    ASM_SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_LOCAL_OPEN] THEN
    X_GEN_TAC `z1:real^(M,1)finite_sum` THEN DISCH_TAC THEN
    USE_THEN "loc" (MP_TAC o SPEC `z1:real^(M,1)finite_sum`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `D:real^(M,1)finite_sum->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `D:real^(M,1)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [SUBGOAL_THEN `smooth_map_on D (u0:real^(M,1)finite_sum->real^N)` MP_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `W:real^(M,1)finite_sum->bool` THEN
        ASM_REWRITE_TAC[];
        SIMP_TAC[smooth_map_on; ETA_AX]];
      UNDISCH_TAC `smooth_map_on D
         (\z. infsum (from 0) (\n. (psi:num->real^(M,1)finite_sum->real^N) n z))` THEN
      SIMP_TAC[smooth_map_on]];
    X_GEN_TAC `z:real^(M,1)finite_sum` THEN DISCH_TAC THEN
    USE_THEN "loc" (MP_TAC o SPEC `z:real^(M,1)finite_sum`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `D:real^(M,1)finite_sum->bool` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM((fun th -> MP_TAC(SPECL [`[dimindex(:M) + 1]`; `z:real^(M,1)finite_sum`] th) THEN
                             MP_TAC(SPECL [`[]:num list`; `z:real^(M,1)finite_sum`] th)) o
      check (fun th -> is_forall(concl th) &&
        can (find_term (fun t -> is_const t && fst(dest_const t) = "sums")) (concl th))) THEN
    ASM_REWRITE_TAC[ALL; iterated_partial; TEXT_DIMINDEX_SPACETIME] THEN
    REWRITE_TAC[ARITH_RULE `1 <= m + 1 /\ m + 1 <= m + 1`] THEN
    DISCH_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `partial_derivative (dimindex(:M) + 1)
        (\z. (u0:real^(M,1)finite_sum->real^N) z +
             infsum (from 0) (\n. (psi:num->real^(M,1)finite_sum->real^N) n z)) z =
      partial_derivative (dimindex(:M) + 1) u0 z +
      partial_derivative (dimindex(:M) + 1)
        (\z. infsum (from 0) (\n. (psi:num->real^(M,1)finite_sum->real^N) n z)) z`
    SUBST1_TAC THENL
     [MATCH_MP_TAC PARTIAL_DERIVATIVE_ADD THEN CONJ_TAC THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THENL
       [EXISTS_TAC `W:real^(M,1)finite_sum->bool`; EXISTS_TAC `D:real^(M,1)finite_sum->bool`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[VECTOR_ADD_LID] THEN
    SUBGOAL_THEN
     `!n. partial_derivative (dimindex(:M) + 1) ((psi:num->real^(M,1)finite_sum->real^N) (SUC n)) z =
          (A:real^(M,1)finite_sum->real^N^N) z ** psi n z`
    ASSUME_TAC THENL
     [GEN_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`\z. (A:real^(M,1)finite_sum->real^N^N) z **
                           (psi:num->real^(M,1)finite_sum->real^N) n z`;
                     `W:real^(M,1)finite_sum->bool`; `v0:real`; `z:real^(M,1)finite_sum`]
        NS_PF_PULSE_OINT_TIME_PARTIAL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_PULSE_SMOOTH_MATVEC THEN
        ASM_REWRITE_TAC[ETA_AX];
        REWRITE_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `partial_derivative (dimindex(:M) + 1) ((psi:num->real^(M,1)finite_sum->real^N) 0) z =
      (A:real^(M,1)finite_sum->real^N^N) z ** u0 z + g z`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`\z. (A:real^(M,1)finite_sum->real^N^N) z ** u0 z + g z`;
                     `W:real^(M,1)finite_sum->bool`; `v0:real`; `z:real^(M,1)finite_sum`]
        NS_PF_PULSE_OINT_TIME_PARTIAL) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REMOVE_THEN "r0" (K ALL_TAC) THEN REMOVE_THEN "rS" (K ALL_TAC) THEN
    SUBGOAL_THEN
     `((\n. partial_derivative (dimindex(:M) + 1) ((psi:num->real^(M,1)finite_sum->real^N) n) z)
       sums ((A:real^(M,1)finite_sum->real^N^N) z **
             infsum (from 0) (\n. psi n z) + (A z ** u0 z + g z))) (from 0)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `((\n. partial_derivative (dimindex(:M) + 1) ((psi:num->real^(M,1)finite_sum->real^N) n) z)
         sums ((A:real^(M,1)finite_sum->real^N^N) z ** infsum (from 0) (\n. psi n z)))
        (from 1)`
      MP_TAC THENL
       [MP_TAC(ISPECL
         [`1`; `\n. partial_derivative (dimindex(:M) + 1)
                       ((psi:num->real^(M,1)finite_sum->real^N) n) z`;
          `(A:real^(M,1)finite_sum->real^N^N) z ** infsum (from 0) (\n. psi n z)`; `0`]
         SUMS_REINDEX) THEN
        REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
        SUBGOAL_THEN
         `(\x. partial_derivative (dimindex(:M) + 1)
                 ((psi:num->real^(M,1)finite_sum->real^N) (x + 1)) z) =
          (\n. (A:real^(M,1)finite_sum->real^N^N) z ** psi n z)`
        SUBST1_TAC THENL
         [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `n:num` THEN
          SUBST1_TAC(ARITH_RULE `n + 1 = SUC n`) THEN ASM_REWRITE_TAC[];
          ALL_TAC] THEN
        MP_TAC(ISPECL [`\n. (psi:num->real^(M,1)finite_sum->real^N) n z`;
                       `\x:real^N. (A:real^(M,1)finite_sum->real^N^N) z ** x`;
                       `infsum (from 0) (\n. (psi:num->real^(M,1)finite_sum->real^N) n z)`;
                       `from 0`] SERIES_LINEAR) THEN
        ASM_REWRITE_TAC[MATRIX_VECTOR_MUL_LINEAR];
        ALL_TAC] THEN
      DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] SUMS_OFFSET_REV)) THEN
      DISCH_THEN(MP_TAC o SPEC `0`) THEN REWRITE_TAC[ARITH; LE_0] THEN
      ASM_REWRITE_TAC[VSUM_SING_NUMSEG; SUB_REFL];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`\n. partial_derivative (dimindex(:M) + 1) ((psi:num->real^(M,1)finite_sum->real^N) n) z`;
      `(A:real^(M,1)finite_sum->real^N^N) z ** infsum (from 0) (\n. psi n z) +
       (A z ** u0 z + g z)`;
      `partial_derivative (dimindex(:M) + 1)
         (\z. infsum (from 0) (\n. (psi:num->real^(M,1)finite_sum->real^N) n z)) z`;
      `from 0`] SERIES_UNIQUE) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[MATRIX_VECTOR_MUL_ADD_LDISTRIB] THEN VECTOR_ARITH_TAC;
    X_GEN_TAC `z:real^(M,1)finite_sum` THEN STRIP_TAC THEN BETA_TAC THEN
    SUBGOAL_THEN `(\n. (psi:num->real^(M,1)finite_sum->real^N) n z) = (\n. vec 0)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN INDUCT_TAC THEN ASM_SIMP_TAC[NS_PF_PULSE_OINT_AT0];
      REWRITE_TAC[INFSUM_0; VECTOR_ADD_RID]]]);;

(* ========================================================================= *)
(* Fragment f8: derivative bounds of all orders for linear ODE families.    *)
(* Along each time line of a parameter family, the log-norm bound gives the *)
(* envelope estimate; parameter derivatives satisfy the differentiated      *)
(* equation (Leibniz remainder), time derivatives come from the equation.   *)
(* ========================================================================= *)

(* The derivative along a time line is the last partial derivative.        *)
let NS_PF_PULSE_LINE_VDERIV = prove
 (`!(ff:real^(M,1)finite_sum->real^N) (x:real^M) (s:real^1).
     ff differentiable (at (pastecart x s))
     ==> ((\s. ff(pastecart x s)) has_vector_derivative
          partial_derivative (dimindex(:M) + 1) ff (pastecart x s)) (at s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `basis(dimindex(:M) + 1):real^(M,1)finite_sum = pastecart (vec 0) (vec 1)`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM PASTECART_FST_SND] THEN
    MP_TAC(INST_TYPE [`:1`,`:N`] (ISPEC `1` TEXT_BASIS_HIGH)) THEN
    REWRITE_TAC[LE_REFL; DIMINDEX_1] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[TEXT_BASIS_1_LIFT; PASTECART_INJ] THEN
    REWRITE_TAC[GSYM DROP_EQ; LIFT_DROP; DROP_VEC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[partial_derivative] THEN
  MP_TAC(ISPECL [`\s:real^1. pastecart (x:real^M) s`; `pastecart (vec 0:real^M) (vec 1:real^1)`;
                 `ff:real^(M,1)finite_sum->real^N`; `s:real^1`] NS_PF_PULSE_VDERIV_CHAIN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[has_vector_derivative] THEN
  SUBGOAL_THEN `(\h:real^1. drop h % pastecart (vec 0:real^M) (vec 1:real^1)) = (\h. pastecart (vec 0) h)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; GSYM PASTECART_CMUL; VECTOR_MUL_RZERO; PASTECART_INJ] THEN
    REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL; DROP_VEC; REAL_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`at (s:real^1)`; `\s:real^1. x:real^M`; `\s:real^1. s`;
                 `\h:real^1. vec 0:real^M`; `\h:real^1. h`] HAS_DERIVATIVE_PASTECART) THEN
  REWRITE_TAC[HAS_DERIVATIVE_CONST; HAS_DERIVATIVE_ID]);;

(* Envelope bound: log-norm along a time line, envelope exp(Lam).         *)
let NS_PF_PULSE_ENV_BOUND = prove
 (`!(u:real^1->real^N) (A:real^1->real^N^N) (h:real^1->real^N) (Lam:real->real) r K L Q.
     &0 <= L /\ &0 <= K /\ &0 <= Q /\
     (!v. v IN interval[lift(&0),lift L]
          ==> (u has_vector_derivative (A v ** u v + h v)) (at v within interval[lift(&0),lift L])) /\
     h continuous_on interval[lift(&0),lift L] /\
     (!w. &0 <= w /\ w <= L ==> (Lam has_real_derivative r w) (atreal w within real_interval[&0,L])) /\
     (!v y. v IN interval[lift(&0),lift L] ==> y dot (A v ** y) <= (r(drop v) + K) * (y dot y)) /\
     (!v. v IN interval[lift(&0),lift L] ==> norm(h v) <= Q * exp(Lam(drop v)))
     ==> !v. v IN interval[lift(&0),lift L]
             ==> norm(u v) <=
                 exp(K * L) * exp(Lam(drop v)) * (norm(u(lift(&0))) * exp(--Lam(&0)) + Q * L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `M = \w:real^1. Lam(drop w) + K * drop w` THEN
  SUBGOAL_THEN
   `!v. v IN interval[lift(&0),lift L]
        ==> ((lift o M) has_vector_derivative lift(r(drop v) + K))
            (at v within interval[lift(&0),lift L])`
  ASSUME_TAC THENL
   [X_GEN_TAC `v:real^1` THEN DISCH_TAC THEN
    SUBGOAL_THEN `lift o (M:real^1->real) = lift o (\w. Lam w + K * w) o drop` SUBST1_TAC THENL
     [EXPAND_TAC "M" THEN REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    SUBGOAL_THEN `interval[lift(&0),lift L] = IMAGE lift (real_interval[&0,L])` SUBST1_TAC THENL
     [REWRITE_TAC[IMAGE_LIFT_REAL_INTERVAL]; ALL_TAC] THEN
    SUBGOAL_THEN `((\w. (Lam:real->real) w + K * w) has_real_derivative (r(drop v) + K))
                  (atreal (drop v) within real_interval[&0,L])` MP_TAC THENL
     [ALL_TAC; REWRITE_TAC[HAS_REAL_VECTOR_DERIVATIVE_WITHIN; LIFT_DROP]] THEN
    UNDISCH_TAC `v IN interval[lift(&0),lift L]` THEN
    REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN STRIP_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_WITHIN THEN
      REWRITE_TAC[HAS_REAL_DERIVATIVE_ID]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`u:real^1->real^N`; `\v:real^1. (A:real^1->real^N^N) v ** u v + h v`;
                 `M:real^1->real`; `\v:real^1. r(drop v) + K:real`;
                 `\v:real^1. norm((h:real^1->real^N) v)`; `lift(&0)`; `lift L`]
         NS_PF_PULSE_LOGNORM) THEN
  ASM_SIMP_TAC[LIFT_DROP] THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `v:real^1` THEN DISCH_TAC THEN REWRITE_TAC[NORM_POS_LE] THEN
      REWRITE_TAC[DOT_RADD; NORM_POW_2] THEN
      MATCH_MP_TAC(REAL_ARITH `a <= x /\ b <= y ==> a + b <= x + y`) THEN CONJ_TAC THENL
       [ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN
        ASM_SIMP_TAC[GSYM DOT_RMUL] THEN ASM_MESON_TAC[REAL_MUL_SYM];
        REWRITE_TAC[NORM_CAUCHY_SCHWARZ]]];
    ALL_TAC] THEN
  DISCH_TAC THEN X_GEN_TAC `v:real^1` THEN DISCH_TAC THEN
  SUBGOAL_THEN `interval[lift(&0),v] SUBSET interval[lift(&0),lift L]` ASSUME_TAC THENL
   [UNDISCH_TAC `v IN interval[lift(&0),lift L]` THEN
    REWRITE_TAC[SUBSET_INTERVAL_1; IN_INTERVAL_1; LIFT_DROP] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= drop v /\ drop v <= L` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `v IN interval[lift(&0),lift L]` THEN
    REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `(lift o (M:real^1->real)) continuous_on interval[lift(&0),lift L]` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_VDERIV_CONTINUOUS_ON THEN
    EXISTS_TAC `\v:real^1. lift(r(drop v) + K:real)` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `drop(integral (interval[lift(&0),v])
          (\w. lift(exp(--(M:real^1->real) w) * norm((h:real^1->real^N) w)))) <= Q * L`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `drop(integral (interval[lift(&0),v]) (\w:real^1. lift Q))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRAL_DROP_LE THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
        MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
        EXISTS_TAC `interval[lift(&0),lift L]` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC NS_PF_PULSE_LCONT_MUL THEN CONJ_TAC THENL
         [MP_TAC(ISPECL [`\w:real^1. --((M:real^1->real) w)`; `interval[lift(&0),lift L]`]
                 NS_PF_PULSE_CONTINUOUS_ON_EXP) THEN
          REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
          REWRITE_TAC[LIFT_NEG] THEN MATCH_MP_TAC CONTINUOUS_ON_NEG THEN
          UNDISCH_TAC `(lift o (M:real^1->real)) continuous_on interval[lift(&0),lift L]` THEN
          REWRITE_TAC[o_DEF];
          MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN ASM_REWRITE_TAC[]];
        REWRITE_TAC[INTEGRABLE_CONST];
        X_GEN_TAC `w:real^1` THEN DISCH_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
        SUBGOAL_THEN `w IN interval[lift(&0),lift L]` ASSUME_TAC THENL
         [ASM SET_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN `&0 <= drop w` ASSUME_TAC THENL
         [UNDISCH_TAC `w IN interval[lift(&0),lift L]` THEN
          REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN REAL_ARITH_TAC;
          ALL_TAC] THEN
        EXPAND_TAC "M" THEN
        REWRITE_TAC[REAL_NEG_ADD; REAL_EXP_ADD] THEN
        TRANS_TAC REAL_LE_TRANS
         `(exp(--(Lam:real->real)(drop w)) * exp(--(K * drop w))) * Q * exp(Lam(drop w))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_LMUL THEN
          SIMP_TAC[REAL_LE_MUL; REAL_EXP_POS_LE] THEN ASM_SIMP_TAC[];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `(exp(--(Lam:real->real)(drop w)) * exp(--(K * drop w))) * Q * exp(Lam(drop w)) =
          exp(--(K * drop w)) * Q`
        SUBST1_TAC THENL
         [MP_TAC(SPEC `(Lam:real->real)(drop w)` REAL_EXP_NEG_MUL) THEN CONV_TAC REAL_RING;
          ALL_TAC] THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN REWRITE_TAC[REAL_EXP_MONO_LE] THEN
        MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> --x <= &0`) THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[INTEGRAL_CONST] THEN
      SUBGOAL_THEN `drop(lift(&0)) <= drop v` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
      ASM_SIMP_TAC[CONTENT_1; DROP_CMUL; LIFT_DROP] THEN
      REWRITE_TAC[REAL_SUB_RZERO] THEN
      GEN_REWRITE_TAC LAND_CONV [REAL_MUL_SYM] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `v:real^1`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(M:real^1->real)(lift(&0)) = Lam(&0)` SUBST1_TAC THENL
   [EXPAND_TAC "M" THEN REWRITE_TAC[LIFT_DROP] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `exp(--(M:real^1->real) v) * norm((u:real^1->real^N) v) <=
    norm(u(lift(&0))) * exp(--Lam(&0)) + Q * L`
  ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `exp((M:real^1->real) v) * (norm((u:real^1->real^N)(lift(&0))) * exp(--Lam(&0)) + Q * L)` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `norm((u:real^1->real^N) v) = exp((M:real^1->real) v) * (exp(--M v) * norm(u v))`
    SUBST1_TAC THENL
     [REWRITE_TAC[REAL_MUL_ASSOC; GSYM REAL_EXP_ADD; REAL_ADD_RINV; REAL_EXP_0; REAL_MUL_LID];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
   [EXPAND_TAC "M" THEN REWRITE_TAC[REAL_EXP_ADD] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE; REAL_EXP_MONO_LE] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LE; NORM_POS_LE]]);;
(* Leibniz remainder: all derivatives on the second factor removed.         *)
let NS_PF_PULSE_LEIBNIZ_REM = prove
 (`!m (h:real^P->real^Q->real^R) K (U:real^M->bool) x.
    open U /\ x IN U /\ bilinear h /\ &0 <= K /\
    (!u v. norm(h u v) <= K * norm u * norm v)
    ==> !(f:real^M->real^P) (g:real^M->real^Q) A B.
          smooth_map_on U f /\ smooth_map_on U g /\ &0 <= A /\ &0 <= B /\
          (!l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ ~(l = []) /\ LENGTH l <= m
               ==> norm(iterated_partial l f x) <= A) /\
          (!l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ LENGTH l < m
               ==> norm(iterated_partial l g x) <= B)
          ==> !l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ LENGTH l = m
                  ==> norm(iterated_partial l (\y. h (f y) (g y)) x -
                           h (f x) (iterated_partial l g x))
                      <= &2 pow m * K * A * B`,
  INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN
    UNDISCH_TAC `LENGTH(l:num list) = 0` THEN REWRITE_TAC[LENGTH_EQ_NIL] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[iterated_partial; VECTOR_SUB_REFL; NORM_0] THEN
    REWRITE_TAC[real_pow; REAL_MUL_LID] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`h:real^P->real^Q->real^R`; `K:real`; `U:real^M->bool`; `x:real^M`] THEN
  STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`f:real^M->real^P`; `g:real^M->real^Q`; `A:real`; `B:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "bf") (LABEL_TAC "bg")))))) THEN
  X_GEN_TAC `l:num list` THEN
  DISJ_CASES_THEN MP_TAC (SPEC `l:num list` NS_JET_LIST_CASES_SNOC) THENL
   [DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LENGTH; NOT_SUC]; ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`l':num list`; `i:num`] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ALL_APPEND; ALL; LENGTH_APPEND; LENGTH; NS_JET_ITERATED_PARTIAL_SNOC] THEN
  REWRITE_TAC[ARITH_RULE `n + SUC 0 = SUC m <=> n = m`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `iterated_partial l'
      (partial_derivative i
        (\y. (h:real^P->real^Q->real^R) ((f:real^M->real^P) y) ((g:real^M->real^Q) y))) x =
    iterated_partial l' (\y. h (f y) (partial_derivative i g y)) x +
    iterated_partial l' (\y. h (partial_derivative i f y) (g y)) x`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `iterated_partial l'
        (\y. (h:real^P->real^Q->real^R) ((f:real^M->real^P) y)
                (partial_derivative i (g:real^M->real^Q) y) +
             h (partial_derivative i f y) (g y)) x` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN EXISTS_TAC `U:real^M->bool` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_CLASSES_PARTIAL_BILINEAR_OPEN THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`l':num list`; `U:real^M->bool`;
                     `\y. (h:real^P->real^Q->real^R) ((f:real^M->real^P) y)
                            (partial_derivative i (g:real^M->real^Q) y)`;
                     `\y. (h:real^P->real^Q->real^R) (partial_derivative i (f:real^M->real^P) y)
                            ((g:real^M->real^Q) y)`]
             NS_JET_ITERATED_PARTIAL_ADD) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_BILINEAR_OPEN THEN
        ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX];
        DISCH_THEN(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 pow SUC m * K * A * B = &2 pow m * K * A * B + &2 pow m * K * A * B`
  SUBST1_TAC THENL [REWRITE_TAC[real_pow] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(a - c:real^R) <= A /\ norm(b:real^R) <= B ==> norm((a + b) - c) <= A + B`) THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`h:real^P->real^Q->real^R`; `K:real`; `U:real^M->bool`;
                                  `x:real^M`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`f:real^M->real^P`; `partial_derivative i (g:real^M->real^Q)`;
                               `A:real`; `B:real`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE] THEN CONJ_TAC THENL
       [X_GEN_TAC `l'':num list` THEN STRIP_TAC THEN USE_THEN "bf" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
        X_GEN_TAC `l'':num list` THEN STRIP_TAC THEN
        REWRITE_TAC[GSYM NS_JET_ITERATED_PARTIAL_SNOC] THEN USE_THEN "bg" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[ALL_APPEND; ALL; LENGTH_APPEND; LENGTH] THEN ASM_ARITH_TAC];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL [`m:num`; `h:real^P->real^Q->real^R`; `K:real`; `U:real^M->bool`; `x:real^M`]
           NS_PF_CLASSES_LEIBNIZ_AT) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`partial_derivative i (f:real^M->real^P)`; `g:real^M->real^Q`;
                               `A:real`; `B:real`]) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE] THEN CONJ_TAC THENL
       [X_GEN_TAC `l'':num list` THEN STRIP_TAC THEN
        REWRITE_TAC[GSYM NS_JET_ITERATED_PARTIAL_SNOC] THEN USE_THEN "bf" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[ALL_APPEND; ALL; LENGTH_APPEND; LENGTH; APPEND_EQ_NIL; NOT_CONS_NIL] THEN
        ASM_ARITH_TAC;
        X_GEN_TAC `l'':num list` THEN STRIP_TAC THEN USE_THEN "bg" MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[LE_REFL]]]);;
let NS_PF_PULSE_JET_COMPONENTS_AT = prove
 (`!l (U:real^M->bool) (g:real^M->real^N) y.
     open U /\ y IN U /\ smooth_map_on U g
     ==> norm(iterated_partial l g y) <=
         sum(1..dimindex(:N)) (\k. norm(iterated_partial l (\x. lift(g x$k)) y))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum(1..dimindex(:N)) (\k. abs(iterated_partial l (g:real^M->real^N) y$k))` THEN
  REWRITE_TAC[NORM_LE_L1] THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:num list`; `U:real^M->bool`; `g:real^M->real^N`; `k:num`]
         NS_PF_PULSE_ITERATED_PARTIAL_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `y:real^M`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NORM_LIFT]);;

let NS_PF_PULSE_MATVEC_COLUMNS = prove
 (`!(A:real^N^P) (x:real^N).
     A ** x = vsum(1..dimindex(:N)) (\j. drop(lift(x$j)) % column j A)`,
  SIMP_TAC[CART_EQ; MATRIX_VECTOR_MUL_COMPONENT; VSUM_COMPONENT; VECTOR_MUL_COMPONENT;
           column; LAMBDA_BETA; LIFT_DROP; dot] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_EQ THEN SIMP_TAC[IN_NUMSEG; LAMBDA_BETA] THEN
  REPEAT STRIP_TAC THEN REAL_ARITH_TAC);;

let NS_PF_PULSE_COLUMN_SMOOTH = prove
 (`!(U:real^M->bool) (A:real^M->real^N^P) j.
     open U /\ (!i j. smooth_map_on U (\x. lift(A x$i$j)))
     ==> smooth_map_on U (\x. column j (A x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`U:real^M->bool`; `\x. column j ((A:real^M->real^N^P) x)`]
         SMOOTH_MAP_ON_COMPONENTWISE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\x. lift(column j ((A:real^M->real^N^P) x)$k)) = (\x. lift(A x$k$j))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; column] THEN ASM_SIMP_TAC[LAMBDA_BETA]; ASM_REWRITE_TAC[]]);;

let NS_PF_PULSE_COLUMN_JET = prove
 (`!l (U:real^M->bool) (A:real^M->real^N^P) j y Qa.
     open U /\ y IN U /\ (!i j. smooth_map_on U (\x. lift(A x$i$j))) /\
     (!i. norm(iterated_partial l (\x. lift(A x$i$j)) y) <= Qa)
     ==> norm(iterated_partial l (\x. column j (A x)) y) <= &(dimindex(:P)) * Qa`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `U:real^M->bool`; `\x. column j ((A:real^M->real^N^P) x)`;
                 `y:real^M`] NS_PF_PULSE_JET_COMPONENTS_AT) THEN
  ASM_SIMP_TAC[NS_PF_PULSE_COLUMN_SMOOTH] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV o RAND_CONV) [GSYM CARD_NUMSEG_1] THEN
  MATCH_MP_TAC SUM_BOUND THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\x. lift(column j ((A:real^M->real^N^P) x)$k)) = (\x. lift(A x$k$j))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; column] THEN ASM_SIMP_TAC[LAMBDA_BETA]; ASM_REWRITE_TAC[]]);;
let NS_PF_PULSE_DROP_MUL_BOUND = prove
 (`(!u:real^1 v:real^N. norm(drop u % v) <= &1 * norm u * norm v) /\
   (!v:real^N u:real^1. norm(drop u % v) <= &1 * norm v * norm u)`,
  REWRITE_TAC[NORM_MUL; REAL_MUL_LID; GSYM NORM_1] THEN
  REPEAT STRIP_TAC THEN REAL_ARITH_TAC);;

let NS_PF_PULSE_MATVEC_TERM_SMOOTH = prove
 (`!(U:real^M->bool) (A:real^M->real^N^P) (z:real^M->real^N) j.
     open U /\ (!i j. smooth_map_on U (\x. lift(A x$i$j))) /\ smooth_map_on U z
     ==> smooth_map_on U (\x. drop(lift(z x$j)) % column j (A x))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
  ASM_SIMP_TAC[NS_PF_PULSE_COLUMN_SMOOTH; SMOOTH_MAP_ON_LIFT_COMPONENT]);;

let NS_PF_PULSE_MATVEC_EXPAND = prove
 (`!l (U:real^M->bool) (A:real^M->real^N^P) (z:real^M->real^N) y.
     open U /\ y IN U /\ (!i j. smooth_map_on U (\x. lift(A x$i$j))) /\ smooth_map_on U z
     ==> iterated_partial l (\x. A x ** z x) y =
         vsum(1..dimindex(:N))
           (\j. iterated_partial l (\x. drop(lift(z x$j)) % column j (A x)) y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x. (A:real^M->real^N^P) x ** (z:real^M->real^N) x) =
    (\x. vsum(1..dimindex(:N)) (\j. drop(lift(z x$j)) % column j (A x)))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; NS_PF_PULSE_MATVEC_COLUMNS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:num list`; `U:real^M->bool`;
                 `\j (x:real^M). drop(lift((z:real^M->real^N) x$j)) %
                                 column j ((A:real^M->real^N^P) x)`;
                 `1..dimindex(:N)`] NS_PF_CLASSES_ITERATED_PARTIAL_VSUM) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; NS_PF_PULSE_MATVEC_TERM_SMOOTH; ETA_AX]);;

let NS_PF_PULSE_MATVEC_JET = prove
 (`!m (U:real^M->bool) y (A:real^M->real^N^P) (z:real^M->real^N) Qa Qz.
     open U /\ y IN U /\ (!i j. smooth_map_on U (\x. lift(A x$i$j))) /\ smooth_map_on U z /\
     &0 <= Qa /\ &0 <= Qz /\
     (!l i j. ALL (\k. 1 <= k /\ k <= dimindex(:M)) l /\ LENGTH l <= m
              ==> norm(iterated_partial l (\x. lift(A x$i$j)) y) <= Qa) /\
     (!l. ALL (\k. 1 <= k /\ k <= dimindex(:M)) l /\ LENGTH l <= m
          ==> norm(iterated_partial l z y) <= Qz)
     ==> !l. ALL (\k. 1 <= k /\ k <= dimindex(:M)) l /\ LENGTH l <= m
             ==> norm(iterated_partial l (\x. A x ** z x) y) <=
                 &(dimindex(:N)) * &2 pow m * &1 * Qz * &(dimindex(:P)) * Qa`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `l:num list` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `U:real^M->bool`; `A:real^M->real^N^P`; `z:real^M->real^N`;
                 `y:real^M`] NS_PF_PULSE_MATVEC_EXPAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC REAL_LE_TRANS
   `sum(1..dimindex(:N)) (\j. &2 pow m * &1 * Qz * &(dimindex(:P)) * Qa)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    SIMP_TAC[SUM_CONST; FINITE_NUMSEG; CARD_NUMSEG_1; REAL_LE_REFL]] THEN
  MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:num`; `\a:real^1 u:real^P. drop a % u`; `&1`; `U:real^M->bool`; `y:real^M`]
         NS_PF_CLASSES_LEIBNIZ_AT) THEN
  ASM_REWRITE_TAC[BILINEAR_DROP_MUL; NS_PF_PULSE_DROP_MUL_BOUND; REAL_POS] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\x. lift((z:real^M->real^N) x$j)`; `\x. column j ((A:real^M->real^N^P) x)`;
    `Qz:real`; `&(dimindex(:P)) * Qa`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COMPONENT; NS_PF_PULSE_COLUMN_SMOOTH] THEN CONJ_TAC THENL
     [X_GEN_TAC `l':num list` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`l':num list`; `U:real^M->bool`; `z:real^M->real^N`; `j:num`]
             NS_PF_PULSE_ITERATED_PARTIAL_COMPONENT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `y:real^M`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NORM_LIFT] THEN
      TRANS_TAC REAL_LE_TRANS `norm(iterated_partial l' (z:real^M->real^N) y)` THEN
      ASM_SIMP_TAC[COMPONENT_LE_NORM];
      X_GEN_TAC `l':num list` THEN STRIP_TAC THEN
      MATCH_MP_TAC NS_PF_PULSE_COLUMN_JET THEN EXISTS_TAC `U:real^M->bool` THEN
      ASM_SIMP_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[]]);;
let NS_PF_PULSE_BILINEAR_DROP_MUL_SWAP = prove
 (`bilinear (\(u:real^N) (a:real^1). drop a % u)`,
  ONCE_REWRITE_TAC[GSYM BILINEAR_SWAP] THEN REWRITE_TAC[BILINEAR_DROP_MUL]);;

let NS_PF_PULSE_MATVEC_REM = prove
 (`!m (U:real^M->bool) y (A:real^M->real^N^P) (z:real^M->real^N) Qa Qz.
     open U /\ y IN U /\ (!i j. smooth_map_on U (\x. lift(A x$i$j))) /\ smooth_map_on U z /\
     &0 <= Qa /\ &0 <= Qz /\
     (!l i j. ALL (\k. 1 <= k /\ k <= dimindex(:M)) l /\ ~(l = []) /\ LENGTH l <= m
              ==> norm(iterated_partial l (\x. lift(A x$i$j)) y) <= Qa) /\
     (!l. ALL (\k. 1 <= k /\ k <= dimindex(:M)) l /\ LENGTH l < m
          ==> norm(iterated_partial l z y) <= Qz)
     ==> !l. ALL (\k. 1 <= k /\ k <= dimindex(:M)) l /\ LENGTH l = m
             ==> norm(iterated_partial l (\x. A x ** z x) y - A y ** iterated_partial l z y) <=
                 &(dimindex(:N)) * &2 pow m * &1 * (&(dimindex(:P)) * Qa) * Qz`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `l:num list` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `U:real^M->bool`; `A:real^M->real^N^P`; `z:real^M->real^N`;
                 `y:real^M`] NS_PF_PULSE_MATVEC_EXPAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [NS_PF_PULSE_MATVEC_COLUMNS] THEN
  SIMP_TAC[GSYM VSUM_SUB; FINITE_NUMSEG] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum(1..dimindex(:N)) (\j. &2 pow m * &1 * (&(dimindex(:P)) * Qa) * Qz)` THEN
  CONJ_TAC THENL
   [ALL_TAC;
    SIMP_TAC[SUM_CONST; FINITE_NUMSEG; CARD_NUMSEG_1; REAL_LE_REFL]] THEN
  MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `U:real^M->bool`; `z:real^M->real^N`; `j:num`]
         NS_PF_PULSE_ITERATED_PARTIAL_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `y:real^M`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`m:num`; `\(u:real^P) (a:real^1). drop a % u`; `&1`; `U:real^M->bool`;
                 `y:real^M`] NS_PF_PULSE_LEIBNIZ_REM) THEN
  ASM_REWRITE_TAC[NS_PF_PULSE_BILINEAR_DROP_MUL_SWAP; NS_PF_PULSE_DROP_MUL_BOUND; REAL_POS] THEN
  DISCH_THEN(MP_TAC o SPECL
   [`\x. column j ((A:real^M->real^N^P) x)`; `\x. lift((z:real^M->real^N) x$j)`;
    `&(dimindex(:P)) * Qa`; `Qz:real`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COMPONENT; NS_PF_PULSE_COLUMN_SMOOTH; REAL_LE_MUL;
                 REAL_POS] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `l':num list` THEN STRIP_TAC THEN
      MATCH_MP_TAC NS_PF_PULSE_COLUMN_JET THEN EXISTS_TAC `U:real^M->bool` THEN
      ASM_SIMP_TAC[];
      X_GEN_TAC `l':num list` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`l':num list`; `U:real^M->bool`; `z:real^M->real^N`; `j:num`]
             NS_PF_PULSE_ITERATED_PARTIAL_COMPONENT) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `y:real^M`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NORM_LIFT] THEN
      TRANS_TAC REAL_LE_TRANS `norm(iterated_partial l' (z:real^M->real^N) y)` THEN
      ASM_SIMP_TAC[COMPONENT_LE_NORM]];
    DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[]]);;
let NS_PF_PULSE_MONO3 = prove
 (`!C C' t w b b'.
     &0 <= C /\ C <= C' /\ &1 <= t /\ &0 <= w /\ b <= b'
     ==> C * t pow b * w <= C' * t pow b' * w`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= t pow b /\ t pow b <= t pow b'` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
                    MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]]);;

let NS_PF_PULSE_UNIF = prove
 (`!(Fb:num list->I->real^M->real->real) (sg:I->real^M->real) (wt:I->real^M->real->real)
    (D:I->real^M->real->bool) d.
     (!ix x v. D ix x v ==> &1 <= sg ix x /\ &0 <= wt ix x v) /\
     (!l. ALL (\k. 1 <= k /\ k <= d) l
          ==> ?C b. !ix x v. D ix x v ==> Fb l ix x v <= C * sg ix x pow b * wt ix x v)
     ==> !m. ?C b. &0 <= C /\
               !l ix x v. ALL (\k. 1 <= k /\ k <= d) l /\ LENGTH l <= m /\ D ix x v
                          ==> Fb l ix x v <= C * sg ix x pow b * wt ix x v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `m:num` THEN
  MP_TAC(ISPECL
   [`\l C b. &0 <= C /\
             !ix x v. (D:I->real^M->real->bool) ix x v
                      ==> (Fb:num list->I->real^M->real->real) l ix x v <=
                          C * (sg:I->real^M->real) ix x pow b * (wt:I->real^M->real->real) ix x v`;
    `{l:num list | ALL (\k. 1 <= k /\ k <= d) l /\ LENGTH l <= m}`]
   NS_PF_CLASSES_FINITE_MERGE) THEN
  REWRITE_TAC[NS_PF_CLASSES_MULTI_FINITE; IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`l:num list`; `C:real`; `C':real`; `b:num`; `b':num`] THEN
      STRIP_TAC THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`ix:I`; `x:real^M`; `v:real`] THEN DISCH_TAC THEN
      TRANS_TAC REAL_LE_TRANS
       `C * (sg:I->real^M->real) ix x pow b * (wt:I->real^M->real->real) ix x v` THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC NS_PF_PULSE_MONO3 THEN ASM_MESON_TAC[];
      X_GEN_TAC `l:num list` THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_TAC `b:num`)) THEN
      MAP_EVERY EXISTS_TAC [`max C (&0)`; `b:num`] THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`ix:I`; `x:real^M`; `v:real`] THEN DISCH_TAC THEN
      TRANS_TAC REAL_LE_TRANS
       `C * (sg:I->real^M->real) ix x pow b * (wt:I->real^M->real->real) ix x v` THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE; ALL_TAC] THEN
      ASM_MESON_TAC[REAL_ARITH `&1 <= t ==> &0 <= t`]];
    REPEAT STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`C:real`; `b:num`] THEN ASM_MESON_TAC[]]);;
let NS_PF_PULSE_FILTER_LENGTH = prove
 (`!P (l:A list). LENGTH(FILTER P l) + LENGTH(FILTER (\x. ~P x) l) = LENGTH l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[FILTER; LENGTH; ADD_CLAUSES] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[LENGTH; ADD_CLAUSES]);;

let NS_PF_PULSE_FILTER_ALL_EQ = prove
 (`!P (l:A list). ALL P l ==> FILTER P l = l`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_SIMP_TAC[FILTER; ALL]);;

let NS_PF_PULSE_FILTER_NONE = prove
 (`!P (l:A list). ALL (\x. ~P x) l ==> FILTER P l = []`,
  GEN_TAC THEN LIST_INDUCT_TAC THEN ASM_SIMP_TAC[FILTER; ALL]);;

let NS_PF_PULSE_TIME_COMMUTE = prove
 (`!(W:real^(M,1)finite_sum->bool) (f:real^(M,1)finite_sum->real^N) l.
     open W /\ smooth_map_on W f /\ ALL (\i. 1 <= i /\ i <= dimindex(:M)) l
     ==> !y. y IN W
             ==> partial_derivative (dimindex(:M) + 1) (iterated_partial l f) y =
                 iterated_partial l (partial_derivative (dimindex(:M) + 1) f) y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`W:real^(M,1)finite_sum->bool`; `f:real^(M,1)finite_sum->real^N`;
                 `dimindex(:M) + 1`] TEXT_ITERATED_PARTIAL_CANON) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[TEXT_DIMINDEX_SPACETIME] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `CONS (dimindex(:M) + 1) l`) THEN ANTS_TAC THENL
   [REWRITE_TAC[ALL; TEXT_DIMINDEX_SPACETIME] THEN CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `ALL (\i. 1 <= i /\ i <= dimindex(:M)) l` THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ALL_IMP) THEN SIMP_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `y:real^(M,1)finite_sum`) THEN ASM_REWRITE_TAC[iterated_partial] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[FILTER] THEN
  SUBGOAL_THEN `FILTER (\j:num. ~(j = dimindex(:M) + 1)) (l:num list) = l /\ FILTER (\j:num. j = dimindex(:M) + 1) l = []`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_PULSE_FILTER_ALL_EQ; MATCH_MP_TAC NS_PF_PULSE_FILTER_NONE] THEN
    UNDISCH_TAC `ALL (\i. 1 <= i /\ i <= dimindex(:M)) l` THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ALL_IMP) THEN SIMP_TAC[] THEN ARITH_TAC;
    REWRITE_TAC[NS_JET_ITERATED_PARTIAL_SNOC]]);;
let NS_PF_PULSE_LINE_BOUND = prove
 (`!(W:real^(M,1)finite_sum->bool) (A:real^(M,1)finite_sum->real^N^N)
    (ff:real^(M,1)finite_sum->real^N) (h:real^(M,1)finite_sum->real^N) (x:real^M)
    (Lam:real->real) r S L K0 C0 Q.
     open W /\ smooth_map_on W ff /\ h continuous_on W /\
     (!v. &0 <= v /\ v <= L ==> pastecart x (lift v) IN W) /\
     (!v. &0 <= v /\ v <= L
          ==> partial_derivative (dimindex(:M) + 1) ff (pastecart x (lift v)) =
              A(pastecart x (lift v)) ** ff(pastecart x (lift v)) + h(pastecart x (lift v))) /\
     &1 <= S /\ &0 <= L /\ L <= C0 * S /\ &0 <= K0 /\ &0 <= Q /\
     (!w. &0 <= w /\ w <= L
          ==> (Lam has_real_derivative r w) (atreal w within real_interval[&0,L])) /\
     (!v y. &0 <= v /\ v <= L
            ==> y dot (A(pastecart x (lift v)) ** y) <= (r v + K0 / S) * (y dot y)) /\
     (!v. &0 <= v /\ v <= L ==> norm(h(pastecart x (lift v))) <= Q * exp(Lam v))
     ==> !v. &0 <= v /\ v <= L
             ==> norm(ff(pastecart x (lift v))) <=
                 exp(K0 * C0) * exp(Lam v) *
                 (norm(ff(pastecart x (lift(&0)))) * exp(--Lam(&0)) + Q * L)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!s. s IN interval[lift(&0),lift L] ==> pastecart (x:real^M) s IN W` ASSUME_TAC THENL
   [X_GEN_TAC `s:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN STRIP_TAC THEN
    SUBST1_TAC(SYM(SPEC `s:real^1` (CONJUNCT1 LIFT_DROP))) THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\s:real^1. (ff:real^(M,1)finite_sum->real^N)(pastecart x s)`;
                 `\s:real^1. (A:real^(M,1)finite_sum->real^N^N)(pastecart x s)`;
                 `\s:real^1. (h:real^(M,1)finite_sum->real^N)(pastecart x s)`;
                 `Lam:real->real`; `r:real->real`; `K0 / S:real`; `L:real`; `Q:real`]
         NS_PF_PULSE_ENV_BOUND) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
      SUBGOAL_THEN
       `(A:real^(M,1)finite_sum->real^N^N)(pastecart x s) ** (ff:real^(M,1)finite_sum->real^N)(pastecart x s) +
        (h:real^(M,1)finite_sum->real^N)(pastecart x s) =
        partial_derivative (dimindex(:M) + 1) ff (pastecart x s)`
      SUBST1_TAC THENL
       [UNDISCH_TAC `s IN interval[lift(&0),lift L]` THEN
        REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN STRIP_TAC THEN
        SUBST1_TAC(SYM(SPEC `s:real^1` (CONJUNCT1 LIFT_DROP))) THEN
        CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      MATCH_MP_TAC NS_PF_PULSE_LINE_VDERIV THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `W:real^(M,1)finite_sum->bool` THEN ASM_SIMP_TAC[];
      SUBGOAL_THEN `(\s:real^1. (h:real^(M,1)finite_sum->real^N)(pastecart x s)) =
                    h o (\s. pastecart x s)` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
        REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
        MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `W:real^(M,1)finite_sum->bool` THEN
        ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[]];
      MAP_EVERY X_GEN_TAC [`s:real^1`; `y:real^N`] THEN
      REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN STRIP_TAC THEN
      SUBST1_TAC(SYM(SPEC `s:real^1` (CONJUNCT1 LIFT_DROP))) THEN REWRITE_TAC[CONJUNCT2 LIFT_DROP] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `s:real^1` THEN
      REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN STRIP_TAC THEN
      SUBST1_TAC(SYM(SPEC `s:real^1` (CONJUNCT1 LIFT_DROP))) THEN REWRITE_TAC[CONJUNCT2 LIFT_DROP] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_TAC THEN X_GEN_TAC `v:real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `lift v`) THEN
  ASM_REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= b ==> x <= a ==> x <= b`) THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE; REAL_EXP_MONO_LE] THEN
    REWRITE_TAC[real_div; REAL_ARITH `(k * i) * l = k * (l * i)`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM real_div; REAL_LE_LDIV_EQ; REAL_ARITH `&1 <= S ==> &0 < S`];
    MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LE; NORM_POS_LE]]);;
let NS_PF_PULSE_COMBINE2 = prove
 (`!t w C1 C2 b1 b2.
     &1 <= t /\ &0 <= w /\ &0 <= C1 /\ &0 <= C2
     ==> C1 * t pow b1 * w + C2 * t pow b2 * w <= (C1 + C2) * t pow (b1 + b2) * w`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `t pow b1 <= t pow (b1 + b2) /\ t pow b2 <= t pow (b1 + b2)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_RDISTRIB] THEN MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]);;

let NS_PF_PULSE_LINE_ARITH = prove
 (`!E e x0 tt w Ci Cq bi bq C0 S L.
     &0 <= E /\ &0 <= e /\ &1 <= tt /\ &0 <= w /\ &0 <= Ci /\ &0 <= Cq /\ &0 <= C0 /\
     S <= tt /\ &0 <= L /\ L <= C0 * S /\ x0 <= Ci * tt pow bi * w
     ==> E * e * (x0 + (Cq * tt pow bq * w) * L) <=
         (E * (Ci + Cq * C0)) * tt pow (bi + bq + 1) * w * e`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(Cq * tt pow bq * w) * L <= (Cq * C0) * tt pow ((bq:num) + 1) * w` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(Cq * tt pow bq * w) * (C0 * tt)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
        TRANS_TAC REAL_LE_TRANS `C0 * S:real` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]];
      REWRITE_TAC[REAL_POW_ADD; REAL_POW_1] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `x0 + (Cq * tt pow bq * w) * L <= (Ci + Cq * C0) * tt pow ((bi:num) + bq + 1) * w`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `Ci * tt pow bi * w + (Cq * C0) * tt pow ((bq:num) + 1) * w` THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ARITH_RULE `(bi:num) + bq + 1 = bi + (bq + 1)`] THEN
    MATCH_MP_TAC NS_PF_PULSE_COMBINE2 THEN ASM_SIMP_TAC[REAL_LE_MUL];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `E * e * ((Ci + Cq * C0) * tt pow ((bi:num) + bq + 1) * w)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    REAL_ARITH_TAC]);;
let NS_PF_PULSE_TIME_CANON2 = prove
 (`!l. ALL (\i. 1 <= i /\ i <= dimindex(:(M,1)finite_sum)) l /\ MEM (dimindex(:M) + 1) l
       ==> ?l1. ALL (\i. 1 <= i /\ i <= dimindex(:(M,1)finite_sum)) l1 /\
                LENGTH l1 + 1 = LENGTH l /\
                !(W:real^(M,1)finite_sum->bool) (f:real^(M,1)finite_sum->real^N).
                  open W /\ smooth_map_on W f
                  ==> !y. y IN W
                          ==> iterated_partial l f y =
                              iterated_partial l1 (partial_derivative (dimindex(:M) + 1) f) y`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `d = dimindex(:M) + 1` THEN
  SUBGOAL_THEN `~(FILTER (\j:num. j = d) (l:num list) = [])` ASSUME_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `MEM (d:num) (FILTER (\j:num. j = d) (l:num list))` MP_TAC THENL
     [ASM_REWRITE_TAC[MEM_FILTER]; ASM_REWRITE_TAC[MEM]];
    ALL_TAC] THEN
  SUBGOAL_THEN `?l2. FILTER (\j:num. j = d) (l:num list) = APPEND l2 [d]` STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `FILTER (\j:num. j = d) (l:num list)` NS_JET_LIST_CASES_SNOC) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`l2:num list`; `i:num`] THEN DISCH_TAC THEN
    SUBGOAL_THEN `i:num = d` (fun th -> ASM_MESON_TAC[th]) THEN
    SUBGOAL_THEN `MEM (i:num) (FILTER (\j:num. j = d) (l:num list))` MP_TAC THENL
     [ASM_REWRITE_TAC[MEM_APPEND; MEM]; REWRITE_TAC[MEM_FILTER] THEN MESON_TAC[]];
    ALL_TAC] THEN
  EXISTS_TAC `APPEND (FILTER (\j:num. ~(j = d)) (l:num list)) (l2:num list)` THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `ALL (\i. 1 <= i /\ i <= dimindex(:(M,1)finite_sum)) (l2:num list)` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ALL (\i. 1 <= i /\ i <= dimindex(:(M,1)finite_sum)) (FILTER (\j:num. j = d) (l:num list))`
      MP_TAC THENL
       [REWRITE_TAC[ALL_FILTER] THEN
        UNDISCH_TAC `ALL (\i. 1 <= i /\ i <= dimindex(:(M,1)finite_sum)) l` THEN
        MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ALL_IMP) THEN SIMP_TAC[];
        ASM_REWRITE_TAC[] THEN SIMP_TAC[ALL_APPEND]];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[ALL_APPEND; ALL_FILTER] THEN
    UNDISCH_TAC `ALL (\i. 1 <= i /\ i <= dimindex(:(M,1)finite_sum)) l` THEN
    MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] ALL_IMP) THEN SIMP_TAC[];
    MP_TAC(ISPECL [`\j:num. j = d`; `l:num list`] NS_PF_PULSE_FILTER_LENGTH) THEN
    ASM_REWRITE_TAC[LENGTH_APPEND; LENGTH] THEN ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`W:real^(M,1)finite_sum->bool`; `f:real^(M,1)finite_sum->real^N`] THEN
    STRIP_TAC THEN
    MP_TAC(ISPECL [`W:real^(M,1)finite_sum->bool`; `f:real^(M,1)finite_sum->real^N`; `d:num`]
           TEXT_ITERATED_PARTIAL_CANON) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[TEXT_DIMINDEX_SPACETIME] THEN EXPAND_TAC "d" THEN ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    X_GEN_TAC `y:real^(M,1)finite_sum` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[APPEND_ASSOC; NS_JET_ITERATED_PARTIAL_SNOC]]);;
let NS_PF_PULSE_UNIF_ENTRIES = prove
 (`!(A:I->real^(M,1)finite_sum->real^N^N) (X:I->real^M->bool) (L:I->real) (sg:I->real^M->real).
     (!ix x v. x IN X ix /\ &0 <= v /\ v <= L ix ==> &1 <= sg ix x) /\
     (!l. ALL (\i. 1 <= i /\ i <= dimindex(:(M,1)finite_sum)) l
          ==> ?C b. !ix x v i j. x IN X ix /\ &0 <= v /\ v <= L ix
                    ==> norm(iterated_partial l (\y. lift(A ix y$i$j)) (pastecart x (lift v))) <=
                        C * sg ix x pow b)
     ==> !m. ?Ca ba. &0 <= Ca /\
             !l ix x v i j. ALL (\i. 1 <= i /\ i <= dimindex(:(M,1)finite_sum)) l /\ LENGTH l <= m /\
                            x IN X ix /\ &0 <= v /\ v <= L ix
                            ==> norm(iterated_partial l (\y. lift(A ix y$i$j)) (pastecart x (lift v))) <=
                                Ca * sg ix x pow ba`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pos") (LABEL_TAC "jet")) THEN
  X_GEN_TAC `m:num` THEN
  MP_TAC(ISPECL
    [`\l (q:I#num#num) (x:real^M) v.
        norm(iterated_partial l
               (\y. lift((A:I->real^(M,1)finite_sum->real^N^N) (FST q) y$(FST(SND q))$(SND(SND q))))
               (pastecart x (lift v)))`;
     `\(q:I#num#num) (x:real^M). (sg:I->real^M->real) (FST q) x`;
     `\(q:I#num#num) (x:real^M) (v:real). &1`;
     `\(q:I#num#num) (x:real^M) v.
        x IN (X:I->real^M->bool) (FST q) /\ &0 <= v /\ v <= (L:I->real) (FST q)`;
     `dimindex(:(M,1)finite_sum)`] NS_PF_PULSE_UNIF) THEN
  REWRITE_TAC[REAL_MUL_RID; REAL_POS] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`q:I#num#num`; `x:real^M`; `v:real`] THEN STRIP_TAC THEN
      USE_THEN "pos" MATCH_MP_TAC THEN EXISTS_TAC `v:real` THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
      USE_THEN "jet" (MP_TAC o SPEC `l:num list`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_TAC `b:num`)) THEN
      MAP_EVERY EXISTS_TAC [`C:real`; `b:num`] THEN
      MAP_EVERY X_GEN_TAC [`q:I#num#num`; `x:real^M`; `v:real`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`FST(q:I#num#num)`; `x:real^M`; `v:real`;
                                    `FST(SND(q:I#num#num))`; `SND(SND(q:I#num#num))`]) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `m:num`) THEN
    DISCH_THEN(X_CHOOSE_THEN `Ca:real` (X_CHOOSE_THEN `ba:num` STRIP_ASSUME_TAC)) THEN
    MAP_EVERY EXISTS_TAC [`Ca:real`; `ba:num`] THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`l:num list`; `ix:I`; `x:real^M`; `v:real`; `i:num`; `j:num`] THEN
    STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`l:num list`; `(ix:I,i:num,j:num)`; `x:real^M`; `v:real`]) THEN
    ASM_REWRITE_TAC[]]);;

(* Derivative bounds of all orders for a family of linear ODE systems       *)
(* d/dv z = A z + g, from the log-norm bound along every time line, the     *)
(* coefficient and source jets and the parameter jets of the initial data. *)
let NS_PF_PULSE_ODE_JETS = prove
 (`!(W:I->real^(M,1)finite_sum->bool) (A:I->real^(M,1)finite_sum->real^N^N)
    (g:I->real^(M,1)finite_sum->real^N) (z:I->real^(M,1)finite_sum->real^N)
    (X:I->real^M->bool) (L:I->real) (S:I->real) (sg:I->real^M->real) (om:I->real^M->real)
    (Lam:I->real->real) (r:I->real->real) K0 C0.
     (!ix. open(W ix) /\ (!i j. smooth_map_on (W ix) (\y. lift(A ix y$i$j))) /\
           smooth_map_on (W ix) (g ix) /\ smooth_map_on (W ix) (z ix) /\
           (!y. y IN W ix
                ==> partial_derivative (dimindex(:M) + 1) (z ix) y = A ix y ** z ix y + g ix y)) /\
     (!ix x v. x IN X ix /\ &0 <= v /\ v <= L ix ==> pastecart x (lift v) IN W ix) /\
     (!ix. &1 <= S ix /\ &0 <= L ix /\ L ix <= C0 * S ix) /\ &0 <= K0 /\ &0 <= C0 /\
     (!ix x. x IN X ix ==> S ix <= sg ix x /\ &0 <= om ix x) /\
     (!ix w. &0 <= w /\ w <= L ix
             ==> (Lam ix has_real_derivative r ix w) (atreal w within real_interval[&0,L ix])) /\
     (!ix x v y. x IN X ix /\ &0 <= v /\ v <= L ix
                 ==> y dot (A ix (pastecart x (lift v)) ** y) <= (r ix v + K0 / S ix) * (y dot y)) /\
     (!l. ALL (\i. 1 <= i /\ i <= dimindex(:(M,1)finite_sum)) l
          ==> ?C b. !ix x v i j. x IN X ix /\ &0 <= v /\ v <= L ix
                    ==> norm(iterated_partial l (\y. lift(A ix y$i$j)) (pastecart x (lift v))) <=
                        C * sg ix x pow b) /\
     (!l. ALL (\i. 1 <= i /\ i <= dimindex(:(M,1)finite_sum)) l
          ==> ?C b. !ix x v. x IN X ix /\ &0 <= v /\ v <= L ix
                    ==> norm(iterated_partial l (g ix) (pastecart x (lift v))) <=
                        C * sg ix x pow b * om ix x * exp(Lam ix v)) /\
     (!l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l
          ==> ?C b. !ix x. x IN X ix
                    ==> norm(iterated_partial l (z ix) (pastecart x (lift(&0)))) <=
                        C * sg ix x pow b * om ix x * exp(Lam ix (&0)))
     ==> !l. ALL (\i. 1 <= i /\ i <= dimindex(:(M,1)finite_sum)) l
             ==> ?C b. !ix x v. x IN X ix /\ &0 <= v /\ v <= L ix
                       ==> norm(iterated_partial l (z ix) (pastecart x (lift v))) <=
                           C * sg ix x pow b * om ix x * exp(Lam ix v)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sys") (CONJUNCTS_THEN2 (LABEL_TAC "path")
   (CONJUNCTS_THEN2 (LABEL_TAC "SL") (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "sgom") (CONJUNCTS_THEN2 (LABEL_TAC "lam")
   (CONJUNCTS_THEN2 (LABEL_TAC "lognorm") (CONJUNCTS_THEN2 (LABEL_TAC "Ajet")
   (CONJUNCTS_THEN2 (LABEL_TAC "gjet") (LABEL_TAC "zjet0"))))))))))) THEN
  SUBGOAL_THEN
   `!ix x v. x IN (X:I->real^M->bool) ix /\ &0 <= v /\ v <= (L:I->real) ix
             ==> &1 <= (sg:I->real^M->real) ix x /\
                 &0 <= (om:I->real^M->real) ix x * exp((Lam:I->real->real) ix v)`
  (LABEL_TAC "pos") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[REAL_LE_TRANS];
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_EXP_POS_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. ?Cg bg. &0 <= Cg /\
        !l ix x v. ALL (\i. 1 <= i /\ i <= dimindex(:(M,1)finite_sum)) l /\ LENGTH l <= m /\
                   x IN (X:I->real^M->bool) ix /\ &0 <= v /\ v <= (L:I->real) ix
                   ==> norm(iterated_partial l ((g:I->real^(M,1)finite_sum->real^N) ix)
                                              (pastecart x (lift v))) <=
                       Cg * (sg:I->real^M->real) ix x pow bg * (om:I->real^M->real) ix x *
                       exp((Lam:I->real->real) ix v)`
  (LABEL_TAC "Ug") THENL
   [MATCH_MP_TAC(REWRITE_RULE[] (ISPECL
      [`\l (ix:I) (x:real^M) v. norm(iterated_partial l ((g:I->real^(M,1)finite_sum->real^N) ix)
                                                      (pastecart x (lift v)))`;
       `sg:I->real^M->real`;
       `\(ix:I) (x:real^M) v. (om:I->real^M->real) ix x * exp((Lam:I->real->real) ix v)`;
       `\(ix:I) (x:real^M) v. x IN (X:I->real^M->bool) ix /\ &0 <= v /\ v <= (L:I->real) ix`;
       `dimindex(:(M,1)finite_sum)`] NS_PF_PULSE_UNIF)) THEN
    CONJ_TAC THENL [USE_THEN "pos" ACCEPT_TAC; USE_THEN "gjet" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. ?Ca ba. &0 <= Ca /\
        !l ix x v i j. ALL (\i. 1 <= i /\ i <= dimindex(:(M,1)finite_sum)) l /\ LENGTH l <= m /\
                   x IN (X:I->real^M->bool) ix /\ &0 <= v /\ v <= (L:I->real) ix
                   ==> norm(iterated_partial l
                              (\y. lift((A:I->real^(M,1)finite_sum->real^N^N) ix y$i$j))
                              (pastecart x (lift v))) <=
                       Ca * (sg:I->real^M->real) ix x pow ba`
  (LABEL_TAC "Ua") THENL
   [MATCH_MP_TAC NS_PF_PULSE_UNIF_ENTRIES THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`ix:I`; `x:real^M`; `v:real`] THEN DISCH_TAC THEN
      USE_THEN "pos" (MP_TAC o SPECL [`ix:I`; `x:real^M`; `v:real`]) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; SIMP_TAC[]];
      USE_THEN "Ajet" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m l. ALL (\i. 1 <= i /\ i <= dimindex(:(M,1)finite_sum)) l /\ LENGTH l < m
          ==> ?C b. !ix x v. x IN (X:I->real^M->bool) ix /\ &0 <= v /\ v <= (L:I->real) ix
                    ==> norm(iterated_partial l ((z:I->real^(M,1)finite_sum->real^N) ix)
                                               (pastecart x (lift v))) <=
                        C * (sg:I->real^M->real) ix x pow b * (om:I->real^M->real) ix x *
                        exp((Lam:I->real->real) ix v)`
  (fun th -> X_GEN_TAC `l:num list` THEN DISCH_TAC THEN MATCH_MP_TAC th THEN
             EXISTS_TAC `SUC(LENGTH(l:num list))` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC) THEN
  INDUCT_TAC THENL [REWRITE_TAC[LT]; ALL_TAC] THEN
  POP_ASSUM(LABEL_TAC "IH") THEN X_GEN_TAC `l:num list` THEN STRIP_TAC THEN
  ASM_CASES_TAC `LENGTH(l:num list) < m` THENL
   [USE_THEN "IH" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `LENGTH(l:num list) = m` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `?Cz bz. &0 <= Cz /\
            !l' ix x v. ALL (\i. 1 <= i /\ i <= dimindex(:(M,1)finite_sum)) l' /\ LENGTH l' < m /\
                        x IN (X:I->real^M->bool) ix /\ &0 <= v /\ v <= (L:I->real) ix
                        ==> norm(iterated_partial l' ((z:I->real^(M,1)finite_sum->real^N) ix)
                                                    (pastecart x (lift v))) <=
                            Cz * (sg:I->real^M->real) ix x pow bz * (om:I->real^M->real) ix x *
                            exp((Lam:I->real->real) ix v)`
  (X_CHOOSE_THEN `Cz:real` (X_CHOOSE_THEN `bz:num` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "Uz"))))
  THENL
   [MP_TAC(REWRITE_RULE[] (ISPECL
      [`\l' (ix:I) (x:real^M) v.
          if LENGTH(l':num list) < m
          then norm(iterated_partial l' ((z:I->real^(M,1)finite_sum->real^N) ix)
                                        (pastecart x (lift v)))
          else &0`;
       `sg:I->real^M->real`;
       `\(ix:I) (x:real^M) v. (om:I->real^M->real) ix x * exp((Lam:I->real->real) ix v)`;
       `\(ix:I) (x:real^M) v. x IN (X:I->real^M->bool) ix /\ &0 <= v /\ v <= (L:I->real) ix`;
       `dimindex(:(M,1)finite_sum)`] NS_PF_PULSE_UNIF)) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [USE_THEN "pos" ACCEPT_TAC; ALL_TAC] THEN
      X_GEN_TAC `l':num list` THEN DISCH_TAC THEN
      ASM_CASES_TAC `LENGTH(l':num list) < m` THEN ASM_REWRITE_TAC[] THENL
       [USE_THEN "IH" (MP_TAC o SPEC `l':num list`) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[]];
        MAP_EVERY EXISTS_TAC [`&0`; `0`] THEN REWRITE_TAC[REAL_MUL_LZERO; REAL_LE_REFL]];
      DISCH_THEN(MP_TAC o SPEC `m:num`) THEN
      DISCH_THEN(X_CHOOSE_THEN `Cz:real` (X_CHOOSE_THEN `bz:num` STRIP_ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`Cz:real`; `bz:num`] THEN ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`l':num list`; `ix:I`; `x:real^M`; `v:real`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`l':num list`; `ix:I`; `x:real^M`; `v:real`]) THEN
      ASM_SIMP_TAC[LT_IMP_LE]];
    ALL_TAC] THEN
  USE_THEN "Ua" (X_CHOOSE_THEN `Ca:real` (X_CHOOSE_THEN `ba:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "Ua0"))) o SPEC `m:num`) THEN
  USE_THEN "Ug" (X_CHOOSE_THEN `Cg:real` (X_CHOOSE_THEN `bg:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "Ug0"))) o SPEC `m:num`) THEN
  ASM_CASES_TAC `MEM (dimindex(:M) + 1) (l:num list)` THENL
   [MP_TAC(ISPEC `l:num list` NS_PF_PULSE_TIME_CANON2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `l1:num list` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "canon")))) THEN
    MAP_EVERY EXISTS_TAC
     [`&(dimindex(:N)) * &2 pow m * &(dimindex(:N)) * Cz * Ca + Cg`; `(ba + bz) + bg:num`] THEN
    MAP_EVERY X_GEN_TAC [`ix:I`; `x:real^M`; `v:real`] THEN STRIP_TAC THEN
    USE_THEN "sys" (MP_TAC o SPEC `ix:I`) THEN STRIP_TAC THEN
    ABBREV_TAC `y0 = pastecart (x:real^M) (lift v)` THEN
    SUBGOAL_THEN `(y0:real^(M,1)finite_sum) IN (W:I->real^(M,1)finite_sum->bool) ix` ASSUME_TAC THENL
     [EXPAND_TAC "y0" THEN USE_THEN "path" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `&1 <= (sg:I->real^M->real) ix x /\
                  &0 <= (om:I->real^M->real) ix x * exp((Lam:I->real->real) ix v)`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "pos" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (om:I->real^M->real) ix x` ASSUME_TAC THENL
     [USE_THEN "sgom" (MP_TAC o SPECL [`ix:I`; `x:real^M`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `iterated_partial l ((z:I->real^(M,1)finite_sum->real^N) ix) y0 =
      iterated_partial l1 (\y. (A:I->real^(M,1)finite_sum->real^N^N) ix y ** z ix y) y0 +
      iterated_partial l1 ((g:I->real^(M,1)finite_sum->real^N) ix) y0`
    SUBST1_TAC THENL
     [USE_THEN "canon" (MP_TAC o SPECL [`(W:I->real^(M,1)finite_sum->bool) ix`;
                                        `(z:I->real^(M,1)finite_sum->real^N) ix`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(MP_TAC o SPEC `y0:real^(M,1)finite_sum`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
      TRANS_TAC EQ_TRANS
       `iterated_partial l1
          (\y. (A:I->real^(M,1)finite_sum->real^N^N) ix y ** (z:I->real^(M,1)finite_sum->real^N) ix y +
               (g:I->real^(M,1)finite_sum->real^N) ix y) y0` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN
        EXISTS_TAC `(W:I->real^(M,1)finite_sum->bool) ix` THEN ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`l1:num list`; `(W:I->real^(M,1)finite_sum->bool) ix`;
                       `\y. (A:I->real^(M,1)finite_sum->real^N^N) ix y ** (z:I->real^(M,1)finite_sum->real^N) ix y`;
                       `(g:I->real^(M,1)finite_sum->real^N) ix`] NS_JET_ITERATED_PARTIAL_ADD) THEN
        ANTS_TAC THENL
         [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_PULSE_SMOOTH_MATVEC THEN ASM_REWRITE_TAC[ETA_AX];
          DISCH_THEN(MP_TAC o SPEC `y0:real^(M,1)finite_sum`) THEN ASM_REWRITE_TAC[]]];
      ALL_TAC] THEN
    MATCH_MP_TAC(GEN_ALL(NORM_ARITH
     `norm(a:real^N) <= p /\ norm(b:real^N) <= q /\ p + q <= c ==> norm(a + b) <= c`)) THEN
    EXISTS_TAC
     `(&(dimindex(:N)) * &2 pow m * &(dimindex(:N)) * Cz * Ca) *
      (sg:I->real^M->real) ix x pow (ba + bz) *
      ((om:I->real^M->real) ix x * exp((Lam:I->real->real) ix v))` THEN
    EXISTS_TAC
     `Cg * (sg:I->real^M->real) ix x pow bg *
      ((om:I->real^M->real) ix x * exp((Lam:I->real->real) ix v))` THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`LENGTH(l1:num list)`; `(W:I->real^(M,1)finite_sum->bool) ix`;
                      `y0:real^(M,1)finite_sum`;
                      `(A:I->real^(M,1)finite_sum->real^N^N) ix`; `(z:I->real^(M,1)finite_sum->real^N) ix`;
                      `Ca * (sg:I->real^M->real) ix x pow ba`;
                      `Cz * (sg:I->real^M->real) ix x pow bz * (om:I->real^M->real) ix x *
                       exp((Lam:I->real->real) ix v)`] NS_PF_PULSE_MATVEC_JET) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
          MAP_EVERY X_GEN_TAC [`l':num list`; `i:num`; `j:num`] THEN STRIP_TAC THEN
          EXPAND_TAC "y0" THEN USE_THEN "Ua0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
          ASM_ARITH_TAC;
          X_GEN_TAC `l':num list` THEN STRIP_TAC THEN
          EXPAND_TAC "y0" THEN USE_THEN "Uz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
          ASM_ARITH_TAC];
        DISCH_THEN(MP_TAC o SPEC `l1:num list`) THEN ASM_REWRITE_TAC[LE_REFL] THEN
        MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
        TRANS_TAC REAL_LE_TRANS
         `&(dimindex(:N)) * &2 pow m * &1 *
          (Cz * (sg:I->real^M->real) ix x pow bz * (om:I->real^M->real) ix x *
           exp((Lam:I->real->real) ix v)) * &(dimindex(:N)) * (Ca * sg ix x pow ba)` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
          MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
           [MATCH_MP_TAC REAL_POW_MONO THEN CONJ_TAC THENL [REAL_ARITH_TAC; ASM_ARITH_TAC];
            REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
            ASM_REWRITE_TAC[REAL_POS; REAL_EXP_POS_LE] THEN
            MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC];
          REWRITE_TAC[REAL_POW_ADD] THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN REAL_ARITH_TAC]];
      EXPAND_TAC "y0" THEN USE_THEN "Ug0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      MATCH_MP_TAC NS_PF_PULSE_COMBINE2 THEN ASM_REWRITE_TAC[] THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC];
    SUBGOAL_THEN `ALL (\i. 1 <= i /\ i <= dimindex(:M)) (l:num list)` ASSUME_TAC THENL
     [UNDISCH_TAC `~MEM (dimindex(:M) + 1) (l:num list)` THEN
      UNDISCH_TAC `ALL (\i. 1 <= i /\ i <= dimindex(:(M,1)finite_sum)) (l:num list)` THEN
      REWRITE_TAC[TEXT_DIMINDEX_SPACETIME; GSYM ALL_MEM] THEN
      DISCH_THEN(LABEL_TAC "allm") THEN DISCH_TAC THEN X_GEN_TAC `x:num` THEN DISCH_TAC THEN
      ASM_CASES_TAC `x:num = dimindex(:M) + 1` THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      USE_THEN "allm" (MP_TAC o SPEC `x:num`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    USE_THEN "zjet0" (MP_TAC o SPEC `l:num list`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `Ci:real` (X_CHOOSE_THEN `bi:num` (LABEL_TAC "Ci"))) THEN
    ABBREV_TAC `Cq = &(dimindex(:N)) * &2 pow m * &1 * &(dimindex(:N)) * Ca * Cz + Cg` THEN
    SUBGOAL_THEN `&0 <= Cq` ASSUME_TAC THENL
     [EXPAND_TAC "Cq" THEN MATCH_MP_TAC REAL_LE_ADD THEN ASM_REWRITE_TAC[] THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MAP_EVERY EXISTS_TAC
     [`exp(K0 * C0) * (max Ci (&0) + Cq * C0)`; `bi + ((ba + bz) + bg) + 1`] THEN
    MAP_EVERY X_GEN_TAC [`ix:I`; `x:real^M`; `v:real`] THEN STRIP_TAC THEN
    USE_THEN "sys" (MP_TAC o SPEC `ix:I`) THEN STRIP_TAC THEN
    SUBGOAL_THEN `&1 <= (sg:I->real^M->real) ix x /\ &0 <= (om:I->real^M->real) ix x /\
                  (S:I->real) ix <= sg ix x`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "sgom" (MP_TAC o SPECL [`ix:I`; `x:real^M`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      USE_THEN "pos" (MP_TAC o SPECL [`ix:I`; `x:real^M`; `v:real`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `&1 <= (S:I->real) ix /\ &0 <= (L:I->real) ix /\ L ix <= C0 * S ix`
    STRIP_ASSUME_TAC THENL [USE_THEN "SL" (MP_TAC o SPEC `ix:I`) THEN SIMP_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `ff = iterated_partial l ((z:I->real^(M,1)finite_sum->real^N) ix)` THEN
    SUBGOAL_THEN `smooth_map_on ((W:I->real^(M,1)finite_sum->bool) ix) (ff:real^(M,1)finite_sum->real^N)`
    ASSUME_TAC THENL
     [EXPAND_TAC "ff" THEN MATCH_MP_TAC SMOOTH_MAP_ON_ITERATED_PARTIAL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL
     [`(W:I->real^(M,1)finite_sum->bool) ix`; `(A:I->real^(M,1)finite_sum->real^N^N) ix`;
      `ff:real^(M,1)finite_sum->real^N`;
      `\y. partial_derivative (dimindex(:M) + 1) (ff:real^(M,1)finite_sum->real^N) y -
           (A:I->real^(M,1)finite_sum->real^N^N) ix y ** ff y`;
      `x:real^M`; `(Lam:I->real->real) ix`; `(r:I->real->real) ix`; `(S:I->real) ix`;
      `(L:I->real) ix`; `K0:real`; `C0:real`;
      `Cq * (sg:I->real^M->real) ix x pow ((ba + bz) + bg) * (om:I->real^M->real) ix x`]
     NS_PF_PULSE_LINE_BOUND) THEN
    ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC CONTINUOUS_ON_SUB THEN CONJ_TAC THEN
        MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN REWRITE_TAC[ETA_AX] THENL
         [MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC NS_PF_PULSE_SMOOTH_MATVEC THEN ASM_REWRITE_TAC[]];
        GEN_TAC THEN STRIP_TAC THEN USE_THEN "path" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        GEN_TAC THEN STRIP_TAC THEN VECTOR_ARITH_TAC;
        ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[]; ASM_REWRITE_TAC[];
        REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
        GEN_TAC THEN STRIP_TAC THEN USE_THEN "lam" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MAP_EVERY X_GEN_TAC [`w:real`; `yy:real^N`] THEN STRIP_TAC THEN
        USE_THEN "lognorm" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `w:real` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
        ABBREV_TAC `yw = pastecart (x:real^M) (lift w)` THEN
        SUBGOAL_THEN `(yw:real^(M,1)finite_sum) IN (W:I->real^(M,1)finite_sum->bool) ix`
        ASSUME_TAC THENL
         [EXPAND_TAC "yw" THEN USE_THEN "path" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
        SUBGOAL_THEN
         `partial_derivative (dimindex(:M) + 1) (ff:real^(M,1)finite_sum->real^N) yw =
          iterated_partial l (\y. (A:I->real^(M,1)finite_sum->real^N^N) ix y **
                                  (z:I->real^(M,1)finite_sum->real^N) ix y) yw +
          iterated_partial l ((g:I->real^(M,1)finite_sum->real^N) ix) yw`
        SUBST1_TAC THENL
         [EXPAND_TAC "ff" THEN
          MP_TAC(ISPECL [`(W:I->real^(M,1)finite_sum->bool) ix`;
                         `(z:I->real^(M,1)finite_sum->real^N) ix`; `l:num list`]
                 NS_PF_PULSE_TIME_COMMUTE) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
          DISCH_THEN(MP_TAC o SPEC `yw:real^(M,1)finite_sum`) THEN
          ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
          TRANS_TAC EQ_TRANS
           `iterated_partial l
              (\y. (A:I->real^(M,1)finite_sum->real^N^N) ix y ** (z:I->real^(M,1)finite_sum->real^N) ix y +
                   (g:I->real^(M,1)finite_sum->real^N) ix y) yw` THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN
            EXISTS_TAC `(W:I->real^(M,1)finite_sum->bool) ix` THEN ASM_REWRITE_TAC[];
            MP_TAC(ISPECL [`l:num list`; `(W:I->real^(M,1)finite_sum->bool) ix`;
                           `\y. (A:I->real^(M,1)finite_sum->real^N^N) ix y ** (z:I->real^(M,1)finite_sum->real^N) ix y`;
                           `(g:I->real^(M,1)finite_sum->real^N) ix`] NS_JET_ITERATED_PARTIAL_ADD) THEN
            ANTS_TAC THENL
             [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_PULSE_SMOOTH_MATVEC THEN
              ASM_REWRITE_TAC[ETA_AX];
              DISCH_THEN(MP_TAC o SPEC `yw:real^(M,1)finite_sum`) THEN ASM_REWRITE_TAC[]]];
          ALL_TAC] THEN
        SUBGOAL_THEN `(ff:real^(M,1)finite_sum->real^N) yw =
                      iterated_partial l ((z:I->real^(M,1)finite_sum->real^N) ix) yw`
        SUBST1_TAC THENL [EXPAND_TAC "ff" THEN REFL_TAC; ALL_TAC] THEN
        SUBGOAL_THEN `&0 <= (om:I->real^M->real) ix x * exp((Lam:I->real->real) ix w)` ASSUME_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE]; ALL_TAC] THEN
        MATCH_MP_TAC(GEN_ALL(NORM_ARITH
         `norm(a - c:real^N) <= p /\ norm(b:real^N) <= q /\ p + q <= e
          ==> norm((a + b) - c) <= e`)) THEN
        EXISTS_TAC
         `(&(dimindex(:N)) * &2 pow m * &1 * &(dimindex(:N)) * Ca * Cz) *
          (sg:I->real^M->real) ix x pow (ba + bz) *
          ((om:I->real^M->real) ix x * exp((Lam:I->real->real) ix w))` THEN
        EXISTS_TAC
         `Cg * (sg:I->real^M->real) ix x pow bg *
          ((om:I->real^M->real) ix x * exp((Lam:I->real->real) ix w))` THEN
        REPEAT CONJ_TAC THENL
         [MP_TAC(ISPECL [`m:num`; `(W:I->real^(M,1)finite_sum->bool) ix`; `yw:real^(M,1)finite_sum`;
                         `(A:I->real^(M,1)finite_sum->real^N^N) ix`;
                         `(z:I->real^(M,1)finite_sum->real^N) ix`;
                         `Ca * (sg:I->real^M->real) ix x pow ba`;
                         `Cz * (sg:I->real^M->real) ix x pow bz * (om:I->real^M->real) ix x *
                          exp((Lam:I->real->real) ix w)`] NS_PF_PULSE_MATVEC_REM) THEN
          ANTS_TAC THENL
           [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
             [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
              MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
              MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
              MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
              MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
              MAP_EVERY X_GEN_TAC [`l':num list`; `i:num`; `j:num`] THEN STRIP_TAC THEN
              EXPAND_TAC "yw" THEN USE_THEN "Ua0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
              X_GEN_TAC `l':num list` THEN STRIP_TAC THEN
              EXPAND_TAC "yw" THEN USE_THEN "Uz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
            DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
            MATCH_MP_TAC(REAL_ARITH `a = b ==> x <= a ==> x <= b`) THEN
            REWRITE_TAC[REAL_POW_ADD] THEN REAL_ARITH_TAC];
          EXPAND_TAC "yw" THEN USE_THEN "Ug0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[LE_REFL];
          TRANS_TAC REAL_LE_TRANS
           `(&(dimindex(:N)) * &2 pow m * &1 * &(dimindex(:N)) * Ca * Cz + Cg) *
            (sg:I->real^M->real) ix x pow ((ba + bz) + bg) *
            ((om:I->real^M->real) ix x * exp((Lam:I->real->real) ix w))` THEN
          CONJ_TAC THENL
           [MATCH_MP_TAC NS_PF_PULSE_COMBINE2 THEN ASM_REWRITE_TAC[] THEN
            REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[REAL_POS] THEN
            MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
            EXPAND_TAC "Cq" THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN REAL_ARITH_TAC]]];
      DISCH_THEN(MP_TAC o SPEC `v:real`) THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
      MP_TAC(ISPECL [`exp(K0 * C0)`; `exp((Lam:I->real->real) ix v)`;
                     `norm((ff:real^(M,1)finite_sum->real^N)(pastecart x (lift(&0)))) *
                      exp(--(Lam:I->real->real) ix (&0))`;
                     `(sg:I->real^M->real) ix x`; `(om:I->real^M->real) ix x`; `max Ci (&0)`;
                     `Cq:real`; `bi:num`; `(ba + bz) + bg:num`; `C0:real`; `(S:I->real) ix`;
                     `(L:I->real) ix`] NS_PF_PULSE_LINE_ARITH) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[REAL_EXP_POS_LE] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        USE_THEN "Ci" (MP_TAC o SPECL [`ix:I`; `x:real^M`]) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
        TRANS_TAC REAL_LE_TRANS
         `(Ci * (sg:I->real^M->real) ix x pow bi * (om:I->real^M->real) ix x *
           exp((Lam:I->real->real) ix (&0))) * exp(--Lam ix (&0))` THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE];
          ALL_TAC] THEN
        SUBGOAL_THEN
         `(Ci * (sg:I->real^M->real) ix x pow bi * (om:I->real^M->real) ix x *
           exp((Lam:I->real->real) ix (&0))) * exp(--Lam ix (&0)) =
          Ci * sg ix x pow bi * om ix x`
        SUBST1_TAC THENL
         [MP_TAC(SPEC `(Lam:I->real->real) ix (&0)` REAL_EXP_NEG_MUL) THEN CONV_TAC REAL_RING;
          ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
        DISCH_THEN ACCEPT_TAC]]]);;
(* ========================================================================= *)
(* Fragment f9: band levels and the label geometry of the pulse coordinates. *)
(* Copied from ns_pf_phase_l71.ml (levels, chart factors, the covering       *)
(* matrix, rectangle coordinates and the pulse coordinate v) and renamed     *)
(* with the prefix NS_PF_PULSE_PH_.  Proofs unchanged.                       *)
(* ========================================================================= *)

let NS_PF_PULSE_PH_BQ = prove
 (`!n. &0 < ns_bQ n /\ ns_bQ n <= &1`,
  GEN_TAC THEN REWRITE_TAC[ns_bQ] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_INV THEN MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_INV_LE_1 THEN MATCH_MP_TAC REAL_POW_LE_1 THEN REAL_ARITH_TAC]);;


let NS_PF_PULSE_PH_NONNEG_TAC =
  REPEAT((MATCH_MP_TAC REAL_LE_ADD ORELSE MATCH_MP_TAC REAL_LE_MUL ORELSE
          MATCH_MP_TAC REAL_LE_DIV ORELSE MATCH_MP_TAC REAL_POW_LE) THEN TRY CONJ_TAC) THEN
  ASM_REAL_ARITH_TAC;;

let NS_PF_PULSE_PH_BQ_RPOW = prove
 (`!h n. ns_bQ n rpow (--(&1 + h)) = (&2 rpow (&1 + h)) pow n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_bQ; RPOW_INV; RPOW_NEG; REAL_INV_INV] THEN
  REWRITE_TAC[GSYM RPOW_POW] THEN
  SIMP_TAC[RPOW_RPOW; REAL_POS] THEN REWRITE_TAC[REAL_MUL_SYM]);;

let NS_PF_PULSE_PH_GAMMA_BOUNDS = prove
 (`!h. &0 <= h /\ h <= &1 ==> &2 <= &2 rpow (&1 + h) /\ &2 rpow (&1 + h) <= &4`,
  GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 rpow &1` THEN CONJ_TAC THENL
     [REWRITE_TAC[RPOW_POW; REAL_POW_1; REAL_LE_REFL];
      MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 rpow &2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[RPOW_POW] THEN REAL_ARITH_TAC]]);;

let NS_PF_PULSE_PH_TG = prove
 (`&4 <= ns_Tg /\ &1 < ns_Tg`,
  REWRITE_TAC[ns_Tg] THEN MP_TAC(SPEC `&2` SQRT_POS_LE) THEN REAL_ARITH_TAC);;

let NS_PF_PULSE_PH_SQ_LE_2POW = prove
 (`!n. 4 <= n ==> n EXP 2 <= 2 EXP n`,
  INDUCT_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  ASM_CASES_TAC `n = 3` THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `4 <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `n EXP 2 <= 2 EXP n` MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `4 * n <= n * n` MP_TAC THENL
   [REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[EXP_2; EXP; ADD1] THEN ASM_ARITH_TAC);;

let NS_PF_PULSE_PH_XN_GE1 = prove
 (`!h n. &0 <= h /\ h <= &1 /\ 4 <= n ==> &1 <= ns_bQ n rpow (--(&1 + h)) / ns_bS n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[NS_PF_PULSE_PH_BQ_RPOW; ns_bS] THEN
  SUBGOAL_THEN `&0 < &n pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 pow n` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE] THEN
    MATCH_MP_TAC NS_PF_PULSE_PH_SQ_LE_2POW THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_POW_LE2 THEN
    MP_TAC(SPEC `h:real` NS_PF_PULSE_PH_GAMMA_BOUNDS) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC]);;

let NS_PF_PULSE_PH_FLOORLOG = prove
 (`!x b. &1 <= x /\ &1 < b ==> ?i. b pow i <= x /\ x < b pow (SUC i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`b:real`; `x:real`] REAL_ARCH_POW) THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `i:num` SUBST_ALL_TAC)
    (SPEC `k:num` num_CASES) THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[real_pow]) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[GSYM REAL_NOT_LT] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC);;

let NS_PF_PULSE_PH_ILEV = prove
 (`!h n. &0 <= h /\ h <= &1 /\ 4 <= n
     ==> ns_Tg pow (ns_ilev h n) <= ns_bQ n rpow (--(&1 + h)) / ns_bS n /\
         ns_bQ n rpow (--(&1 + h)) / ns_bS n < ns_Tg pow (SUC (ns_ilev h n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_ilev] THEN
  CONV_TAC SELECT_CONV THEN MATCH_MP_TAC NS_PF_PULSE_PH_FLOORLOG THEN
  ASM_SIMP_TAC[NS_PF_PULSE_PH_XN_GE1; NS_PF_PULSE_PH_TG]);;

(* Q^(-1-h) Q^(1+h) = 1.                                                      *)
let NS_PF_PULSE_PH_BQ_CANCEL = prove
 (`!h n. ns_bQ n rpow (--(&1 + h)) * ns_bQ n rpow (&1 + h) = &1`,
  REPEAT GEN_TAC THEN MP_TAC(SPEC `n:num` NS_PF_PULSE_PH_BQ) THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM RPOW_ADD] THEN REWRITE_TAC[REAL_ARITH `--x + x = &0`; RPOW_0]);;

(* c_i = Tg^i Q^(1+h) is in (1/(Tg S), 1/S].                                  *)
let NS_PF_PULSE_PH_CBAND = prove
 (`!h n. &0 <= h /\ h <= &1 /\ 4 <= n
     ==> &0 < ns_cband h n /\ ns_cband h n <= inv(ns_bS n) /\
         inv(ns_Tg * ns_bS n) < ns_cband h n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_PULSE_PH_ILEV) THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_PULSE_PH_BQ_CANCEL) THEN
  MP_TAC NS_PF_PULSE_PH_TG THEN
  SUBGOAL_THEN `&0 < ns_bS n` MP_TAC THENL
   [REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
    UNDISCH_TAC `&0 <= h /\ h <= &1 /\ 4 <= n` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_bQ n rpow (&1 + h)` MP_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN REWRITE_TAC[NS_PF_PULSE_PH_BQ]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_Tg pow (ns_ilev h n)` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN MP_TAC NS_PF_PULSE_PH_TG THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_cband; real_pow] THEN
  SPEC_TAC(`ns_bQ n rpow (&1 + h)`, `a:real`) THEN
  SPEC_TAC(`ns_bQ n rpow (--(&1 + h))`, `b:real`) THEN
  SPEC_TAC(`ns_bS n`, `S:real`) THEN SPEC_TAC(`ns_Tg pow (ns_ilev h n)`, `t:real`) THEN
  SPEC_TAC(`ns_Tg`, `Tg:real`) THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(b / S) * a = inv S` ASSUME_TAC THENL
   [SUBGOAL_THEN `~(S = &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `b * a = &1` THEN UNDISCH_TAC `~(S = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `inv S < Tg * (t * a)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_INV_MUL] THEN
    SUBGOAL_THEN `&0 < Tg` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `inv Tg * inv S < inv Tg * (Tg * (t * a))` MP_TAC THENL
     [MATCH_MP_TAC REAL_LT_LMUL THEN ASM_SIMP_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_LT_IMP_NZ; REAL_MUL_LID]]);;

let NS_PF_PULSE_PH_DIV_LE = prove
 (`!A B C D. &0 < B /\ &0 < D /\ A * D <= C * B ==> A / B <= C / D`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  SUBGOAL_THEN `C / D * B = (C * B) / D` SUBST1_TAC THENL
   [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ]);;

let NS_PF_PULSE_PH_XN_MONO2 = prove
 (`!h k. &0 <= h /\ h <= &1 /\ 4 <= k
         ==> ns_bQ k rpow (--(&1 + h)) / ns_bS k <=
             ns_bQ (k + 2) rpow (--(&1 + h)) / ns_bS (k + 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[NS_PF_PULSE_PH_BQ_RPOW; ns_bS; REAL_POW_ADD; GSYM REAL_OF_NUM_ADD] THEN
  MP_TAC(SPEC `h:real` NS_PF_PULSE_PH_GAMMA_BOUNDS) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`&2 rpow (&1 + h)`, `ga:real`) THEN GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&4 <= &k` MP_TAC THENL [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  SPEC_TAC(`&k`, `x:real`) THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < ga pow k` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_PULSE_PH_DIV_LE THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(x + &2) pow 2 <= ga pow 2 * x pow 2` ASSUME_TAC THENL
   [SUBGOAL_THEN `&4 <= ga pow 2 /\ &4 * x <= x * x` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [SUBGOAL_THEN `&2 pow 2 <= ga pow 2` MP_TAC THENL
         [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&4 * x pow 2` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_POW_2] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ga pow k * (x + &2) pow 2 <= ga pow k * ga pow 2 * x pow 2` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; REAL_ARITH_TAC]);;

let NS_PF_PULSE_PH_CLEV_LE = prove
 (`!h n. &0 <= h /\ h <= &1 /\ 6 <= n ==> ns_clev h n <= ns_ilev h n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_clev] THEN
  MP_TAC(SPECL [`h:real`; `n - 2`] NS_PF_PULSE_PH_ILEV) THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_PULSE_PH_ILEV) THEN
  MP_TAC(SPECL [`h:real`; `n - 2`] NS_PF_PULSE_PH_XN_MONO2) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `4 <= n - 2 /\ 4 <= n /\ n - 2 + 2 = n` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM LT_SUC_LE] THEN
  SUBGOAL_THEN `ns_Tg pow (ns_ilev h (n - 2)) < ns_Tg pow (SUC(ns_ilev h n))` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[NOT_LT; REAL_NOT_LT] THEN
  DISCH_TAC THEN MATCH_MP_TAC REAL_POW_MONO THEN
  ASM_REWRITE_TAC[] THEN MP_TAC NS_PF_PULSE_PH_TG THEN REAL_ARITH_TAC);;

let NS_PF_PULSE_PH_CFAC_CBAND = prove
 (`!h n. ns_clev h n <= ns_ilev h n
         ==> ns_cfac h n * ns_Tg pow (ns_ilev h n - ns_clev h n) = ns_cband h n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_cfac; ns_cband] THEN
  SUBGOAL_THEN `ns_Tg pow (ns_clev h n) * ns_Tg pow (ns_ilev h n - ns_clev h n) =
                ns_Tg pow (ns_ilev h n)`
  (fun th -> REWRITE_TAC[GSYM th]) THENL
   [REWRITE_TAC[GSYM REAL_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REAL_ARITH_TAC);;

let NS_PF_PULSE_PH_LS = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     &0 <= ns69_h c /\ ns69_h c <= &1 /\ 4 <= ns_lband lab /\ &0 < ns69g_r0 g
     ==> &2 * ns69g_r0 g * ns_bS (ns_lband lab) <= ns_Ls c g lab /\
         ns_Ls c g lab <= &2 * ns69g_r0 g * ns_Tg * ns_bS (ns_lband lab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_Ls] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_PULSE_PH_CBAND) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < ns_bS (ns_lband lab)` MP_TAC THENL
   [REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC NS_PF_PULSE_PH_TG THEN UNDISCH_TAC `&0 < ns69g_r0 g` THEN
  SPEC_TAC(`ns_cband (ns69_h c) (ns_lband lab)`, `cb:real`) THEN
  SPEC_TAC(`ns_bS (ns_lband lab)`, `S:real`) THEN SPEC_TAC(`ns_Tg`, `Tg:real`) THEN
  SPEC_TAC(`ns69g_r0 g`, `r:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&2 * r / cb = (&2 * r) * inv cb` SUBST1_TAC THENL
   [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `S <= inv cb /\ inv cb <= Tg * S` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_INV_INV] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
      ASM_REAL_ARITH_TAC;
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_INV THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]);;

(* Exponentials beat polynomials: for b > 1 and e > 0, eventually n^m <= e b^n. *)
let NS_PF_PULSE_PH_POLY_EXP = prove
 (`!m b e. &1 < b /\ &0 < e ==> ?N. !n. N <= n ==> &n pow m <= e * b pow n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < log b` ASSUME_TAC THENL [ASM_SIMP_TAC[LOG_POS_LT]; ALL_TAC] THEN
  MP_TAC REALLIM_LOG_OVER_N THEN REWRITE_TAC[REALLIM_SEQUENTIALLY; REAL_SUB_RZERO] THEN
  DISCH_THEN(MP_TAC o SPEC `log b / (&2 * (&m + &1))`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `N1:num`) THEN
  MP_TAC(SPEC `--(&2 * log e) / log b` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N2:num`) THEN
  EXISTS_TAC `N1 + N2 + 1` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `log(&n) <= log b / (&2 * (&m + &1)) * &n` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`] THEN
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&m * log(&n) <= log b * &n / &2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&m * (log b / (&2 * (&m + &1)) * &n)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
    SUBGOAL_THEN `&m * (log b / (&2 * (&m + &1)) * &n) = (&m / (&m + &1)) * (log b * &n / &2)`
    SUBST1_TAC THENL
     [REWRITE_TAC[real_div] THEN
      SUBGOAL_THEN `~(&m + &1 = &0)` MP_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL
     [SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&0 < &m + &1`] THEN REAL_ARITH_TAC;
      NS_PF_PULSE_PH_NONNEG_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `--(&2 * log e) / log b <= &n` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&N2` THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `--(log e) <= log b * &n / &2` ASSUME_TAC THENL
   [UNDISCH_TAC `--(&2 * log e) / log b <= &n` THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&n pow m = exp(&m * log(&n)) /\ e * b pow n = exp(log e + &n * log b)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SIMP_TAC[GSYM LOG_POW; EXP_LOG; REAL_POW_LT; REAL_EXP_ADD] THEN
    ASM_SIMP_TAC[REAL_EXP_N; EXP_LOG; REAL_ARITH `&1 < b ==> &0 < b`];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_PULSE_PH_POLY_BQ = prove
 (`!m h e. &0 < h /\ &0 < e ==> ?N. !n. N <= n ==> &n pow m * ns_bQ n rpow h <= e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `&2 rpow h`; `e:real`] NS_PF_PULSE_PH_POLY_EXP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RPOW_LT_1 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ns_bQ n rpow h = inv((&2 rpow h) pow n)` SUBST1_TAC THENL
   [REWRITE_TAC[ns_bQ; RPOW_INV; GSYM RPOW_POW] THEN
    SIMP_TAC[RPOW_RPOW; REAL_POS] THEN REWRITE_TAC[REAL_MUL_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (&2 rpow h) pow n` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN MATCH_MP_TAC RPOW_POS_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ]);;

(* ========================================================================= *)
(* Fragment f3: the pulse coordinate.  Coordinates in the basis (vr, vt),    *)
(* linearity of the powers of Jg (Jg vt = Tg vt), uniqueness of the          *)
(* rectangle coordinates under the slot system, local affineness of          *)
(* ns_vcoord on the open enlarged rectangle, openness of ns_orect, the       *)
(* derivative along vt (equal to 1 / cfac), smoothness of the pulse          *)
(* coordinate on the set of points whose sndcart lies in ns_orect (2 r0).    *)
(* ========================================================================= *)

let ns_pf_pulse_ph_ca = new_definition
 `ns_pf_pulse_ph_ca (w:real^2) = (w$1 - ns_bg * w$2) / (&1 + ns_bg pow 2)`;;

let ns_pf_pulse_ph_cb = new_definition
 `ns_pf_pulse_ph_cb (w:real^2) = (ns_bg * w$1 + w$2) / (&1 + ns_bg pow 2)`;;

(* Copied from ns_pf_labels.ml, renamed.                                      *)
let NS_PF_PULSE_PH_BG = prove
 (`&0 < ns_bg /\ ns_bg < &1`,
  REWRITE_TAC[ns_bg] THEN
  MP_TAC(SPECL [`&1`; `&2`] SQRT_MONO_LT) THEN
  MP_TAC(SPECL [`&2`; `&4`] SQRT_MONO_LT) THEN
  REWRITE_TAC[SQRT_1] THEN
  SUBGOAL_THEN `sqrt(&4) = &2` SUBST1_TAC THENL
   [MATCH_MP_TAC SQRT_UNIQUE THEN CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  REAL_ARITH_TAC);;

let NS_PF_PULSE_PH_JG_COMPONENTS = prove
 (`!y:real^2. (ns_Jg y)$1 = &3 * y$1 + y$2 /\ (ns_Jg y)$2 = y$1 + &5 * y$2`,
  REWRITE_TAC[ns_Jg; VECTOR_2]);;

let NS_PF_PULSE_PH_JPOW_ADD = prove
 (`!i (x:real^2) y. ns_Jpow i (x + y) = ns_Jpow i x + ns_Jpow i y`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ns_Jpow] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; NS_PF_PULSE_PH_JG_COMPONENTS;
              VECTOR_ADD_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_PF_PULSE_PH_JPOW_CMUL = prove
 (`!i c (x:real^2). ns_Jpow i (c % x) = c % ns_Jpow i x`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ns_Jpow] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; NS_PF_PULSE_PH_JG_COMPONENTS;
              VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_PF_PULSE_PH_JPOW_LINEAR = prove
 (`!i. linear(ns_Jpow i)`,
  REWRITE_TAC[linear; NS_PF_PULSE_PH_JPOW_ADD; NS_PF_PULSE_PH_JPOW_CMUL]);;

let NS_PF_PULSE_PH_JG_VT = prove
 (`ns_Jg ns_vt = ns_Tg % ns_vt`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; NS_PF_PULSE_PH_JG_COMPONENTS;
              VECTOR_MUL_COMPONENT; ns_vt; ns_bg; ns_Tg; VECTOR_2] THEN
  MP_TAC(SPEC `&2` SQRT_POW_2) THEN REWRITE_TAC[REAL_POS] THEN
  CONV_TAC REAL_RING);;

let NS_PF_PULSE_PH_JG_CMUL = prove
 (`!c (x:real^2). ns_Jg (c % x) = c % ns_Jg x`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; NS_PF_PULSE_PH_JG_COMPONENTS;
              VECTOR_MUL_COMPONENT] THEN REAL_ARITH_TAC);;

let NS_PF_PULSE_PH_JPOW_VT = prove
 (`!i. ns_Jpow i ns_vt = ns_Tg pow i % ns_vt`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ns_Jpow; real_pow; VECTOR_MUL_LID] THEN
  REWRITE_TAC[NS_PF_PULSE_PH_JG_CMUL; NS_PF_PULSE_PH_JG_VT; VECTOR_MUL_ASSOC; REAL_MUL_SYM]);;

(* Copied from ns_pf_labels.ml, renamed.                                      *)
let NS_PF_PULSE_PH_JPOW_BOUND = prove
 (`!i (y:real^2) M. abs(y$1) <= M /\ abs(y$2) <= M
     ==> abs((ns_Jpow i y)$1) <= &6 pow i * M /\ abs((ns_Jpow i y)$2) <= &6 pow i * M`,
  INDUCT_TAC THENL
   [SIMP_TAC[ns_Jpow; real_pow; REAL_MUL_LID]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`y:real^2`; `M:real`]) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_Jpow; real_pow; NS_PF_PULSE_PH_JG_COMPONENTS] THEN REAL_ARITH_TAC);;

let NS_PF_PULSE_PH_CACB = prove
 (`!w:real^2. w = ns_pf_pulse_ph_ca w % ns_vr + ns_pf_pulse_ph_cb w % ns_vt`,
  GEN_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_ADD_COMPONENT;
                           VECTOR_MUL_COMPONENT; ns_vr; ns_vt; VECTOR_2;
                           ns_pf_pulse_ph_ca; ns_pf_pulse_ph_cb] THEN
  SUBGOAL_THEN `~(&1 + ns_bg pow 2 = &0)` MP_TAC THENL
   [MP_TAC(SPEC `ns_bg` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let NS_PF_PULSE_PH_CACB_LINEAR = prove
 (`(!x y:real^2. ns_pf_pulse_ph_ca(x + y) = ns_pf_pulse_ph_ca x + ns_pf_pulse_ph_ca y) /\
   (!x y:real^2. ns_pf_pulse_ph_cb(x + y) = ns_pf_pulse_ph_cb x + ns_pf_pulse_ph_cb y) /\
   (!c x:real^2. ns_pf_pulse_ph_ca(c % x) = c * ns_pf_pulse_ph_ca x) /\
   (!c x:real^2. ns_pf_pulse_ph_cb(c % x) = c * ns_pf_pulse_ph_cb x) /\
   ns_pf_pulse_ph_ca ns_vt = &0 /\ ns_pf_pulse_ph_cb ns_vt = &1`,
  REWRITE_TAC[ns_pf_pulse_ph_ca; ns_pf_pulse_ph_cb; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
              ns_vt; VECTOR_2] THEN
  SUBGOAL_THEN `~(&1 + ns_bg pow 2 = &0)` MP_TAC THENL
   [MP_TAC(SPEC `ns_bg` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let NS_PF_PULSE_PH_CACB_BOUND = prove
 (`!w:real^2. abs(ns_pf_pulse_ph_ca w) <= abs(w$1) + abs(w$2) /\
              abs(ns_pf_pulse_ph_cb w) <= abs(w$1) + abs(w$2)`,
  GEN_TAC THEN REWRITE_TAC[ns_pf_pulse_ph_ca; ns_pf_pulse_ph_cb] THEN
  MP_TAC NS_PF_PULSE_PH_BG THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= &1 + ns_bg pow 2` ASSUME_TAC THENL
   [MP_TAC(SPEC `ns_bg` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_DIV] THEN
  SUBGOAL_THEN `abs(&1 + ns_bg pow 2) = &1 + ns_bg pow 2` SUBST1_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &1 + ns_bg pow 2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  SUBGOAL_THEN `abs(ns_bg * (w:real^2)$2) <= abs(w$2) /\ abs(ns_bg * (w:real^2)$1) <= abs(w$1)`
  MP_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN ASM_SIMP_TAC[REAL_ARITH `&0 < b ==> abs b = b`] THEN
    CONJ_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (abs((w:real^2)$1) + abs(w$2)) * ns_bg pow 2` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

let NS_PF_PULSE_PH_ZVEC_SUB = prove
 (`!k k':real^2. ns_zvec k /\ ns_zvec k' ==> ns_zvec(k - k')`,
  SIMP_TAC[ns_zvec; VECTOR_SUB_COMPONENT; INTEGER_CLOSED]);;

let NS_PF_PULSE_PH_RPAIR_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2) xi et k.
     ns_slot_system c g /\ abs xi < &2 * ns69g_r0 g /\ abs et < &2 * ns69g_r0 g /\ ns_zvec k /\
     ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) H =
     ns69g_cen g lab + xi % ns_vr + et % ns_vt + k
     ==> ns_rpair c g lab H = (xi, et)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_rpair] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN
  REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`xi':real`; `et':real`] THEN EQ_TAC THENL
   [ALL_TAC;
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN EXISTS_TAC `k:real^2` THEN ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `k':real^2` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `ns_slot_system c g` THEN REWRITE_TAC[ns_slot_system] THEN
  DISCH_THEN(MP_TAC o SPECL [`xi' - xi`; `et' - et`; `k - k':real^2`] o CONJUNCT1 o CONJUNCT2) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[FST; SND]) THEN
    REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC) THEN
    TRY(MATCH_MP_TAC NS_PF_PULSE_PH_ZVEC_SUB THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    UNDISCH_TAC `ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) H =
                 ns69g_cen g lab + xi % ns_vr + et % ns_vt + k` THEN
    UNDISCH_TAC `ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) H =
                 ns69g_cen g lab + xi' % ns_vr + et' % ns_vt + k'` THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC VECTOR_ARITH;
    REAL_ARITH_TAC]);;

let NS_PF_PULSE_PH_ORECT_LOCAL = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H0:real^2).
     H0 IN ns_orect c g (&2 * ns69g_r0 g) lab
     ==> ?e. &0 < e /\
         !y. norm(y - H0) < e
             ==> y IN ns_orect c g (&2 * ns69g_r0 g) lab /\
                 (ns_slot_system c g
                  ==> ns_vcoord c g lab y =
                      ns_vcoord c g lab H0 +
                      ns_pf_pulse_ph_cb
                        (ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))
                                 (y - H0)) /
                      ns_cband (ns69_h c) (ns_lband lab))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_orect; IN_ELIM_THM] THEN
  ABBREV_TAC `d = ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)` THEN
  DISCH_THEN(X_CHOOSE_THEN `xi0:real` (X_CHOOSE_THEN `et0:real`
    (X_CHOOSE_THEN `k:real^2` STRIP_ASSUME_TAC))) THEN
  ABBREV_TAC `m = &2 * ns69g_r0 g - max (abs xi0) (abs et0)` THEN
  SUBGOAL_THEN `&0 < m` ASSUME_TAC THENL [EXPAND_TAC "m" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 * &6 pow d` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_OF_NUM_LT; ARITH] THEN
    MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `m / (&2 * &6 pow d)` THEN ASM_SIMP_TAC[REAL_LT_DIV] THEN
  X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN
  ABBREV_TAC `w = ns_Jpow d (y - H0:real^2)` THEN
  SUBGOAL_THEN `abs(ns_pf_pulse_ph_ca w) < m /\ abs(ns_pf_pulse_ph_cb w) < m` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `abs((w:real^2)$1) <= &6 pow d * norm(y - H0:real^2) /\
                  abs((w:real^2)$2) <= &6 pow d * norm(y - H0:real^2)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN MATCH_MP_TAC NS_PF_PULSE_PH_JPOW_BOUND THEN
      REWRITE_TAC[COMPONENT_LE_NORM];
      ALL_TAC] THEN
    SUBGOAL_THEN `&2 * &6 pow d * norm(y - H0:real^2) < m` ASSUME_TAC THENL
     [UNDISCH_TAC `norm(y - H0:real^2) < m / (&2 * &6 pow d)` THEN
      ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPEC `w:real^2` NS_PF_PULSE_PH_CACB_BOUND) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_Jpow d y = ns69g_cen g lab + (xi0 + ns_pf_pulse_ph_ca w) % ns_vr +
                              (et0 + ns_pf_pulse_ph_cb w) % ns_vt + k`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `y:real^2 = H0 + (y - H0)` SUBST1_TAC THENL
     [VECTOR_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[NS_PF_PULSE_PH_JPOW_ADD] THEN ASM_REWRITE_TAC[VECTOR_ARITH `H0 + y - H0:real^2 = y`] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [NS_PF_PULSE_PH_CACB] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(xi0 + ns_pf_pulse_ph_ca w) < &2 * ns69g_r0 g /\
                abs(et0 + ns_pf_pulse_ph_cb w) < &2 * ns69g_r0 g`
  STRIP_ASSUME_TAC THENL [EXPAND_TAC "m" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`xi0 + ns_pf_pulse_ph_ca w`; `et0 + ns_pf_pulse_ph_cb w`; `k:real^2`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[ns_vcoord] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `y:real^2`;
                `xi0 + ns_pf_pulse_ph_ca w`; `et0 + ns_pf_pulse_ph_cb w`; `k:real^2`]
         NS_PF_PULSE_PH_RPAIR_EQ) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `H0:real^2`;
                `xi0:real`; `et0:real`; `k:real^2`] NS_PF_PULSE_PH_RPAIR_EQ) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let NS_PF_PULSE_PH_ORECT_OPEN = prove
 (`!(c:ns69ctx) (g:ns69geo) lab. open(ns_orect c g (&2 * ns69g_r0 g) lab)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[OPEN_CONTAINS_BALL] THEN X_GEN_TAC `H0:real^2` THEN
  DISCH_THEN(MP_TAC o MATCH_MP NS_PF_PULSE_PH_ORECT_LOCAL) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SUBSET; IN_BALL] THEN X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:real^2`) THEN ANTS_TAC THENL
   [ONCE_REWRITE_TAC[NORM_SUB] THEN ASM_REWRITE_TAC[GSYM dist]; SIMP_TAC[]]);;

let NS_PF_PULSE_PH_VT_NZ = prove
 (`~(ns_vt = vec 0) /\ &0 < norm ns_vt`,
  REWRITE_TAC[NORM_POS_LT] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; ns_vt; VECTOR_2; VEC_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_PF_PULSE_PH_VCOORD_VT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H0:real^2).
     ns_slot_system c g /\ H0 IN ns_orect c g (&2 * ns69g_r0 g) lab /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab)
     ==> ?e. &0 < e /\
             !t. abs t < e
                 ==> H0 + t % ns_vt IN ns_orect c g (&2 * ns69g_r0 g) lab /\
                     ns_vcoord c g lab (H0 + t % ns_vt) =
                     ns_vcoord c g lab H0 + t / ns_cfac (ns69_h c) (ns_lband lab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP NS_PF_PULSE_PH_ORECT_LOCAL) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `e / norm ns_vt` THEN
  ASM_SIMP_TAC[REAL_LT_DIV; NS_PF_PULSE_PH_VT_NZ] THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `H0 + t % ns_vt`) THEN ANTS_TAC THENL
   [REWRITE_TAC[VECTOR_ARITH `(H0 + t % v) - H0:real^2 = t % v`; NORM_MUL] THEN
    UNDISCH_TAC `abs t < e / norm ns_vt` THEN
    SIMP_TAC[REAL_LT_RDIV_EQ; NS_PF_PULSE_PH_VT_NZ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[VECTOR_ARITH `(H0 + t % v) - H0:real^2 = t % v`] THEN
  REWRITE_TAC[NS_PF_PULSE_PH_JPOW_CMUL; NS_PF_PULSE_PH_JPOW_VT; VECTOR_MUL_ASSOC;
              NS_PF_PULSE_PH_CACB_LINEAR; REAL_MUL_RID] THEN
  AP_TERM_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_PULSE_PH_CFAC_CBAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `&0 < ns_Tg pow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN MP_TAC NS_PF_PULSE_PH_TG THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(ns_cfac (ns69_h c) (ns_lband lab) = &0)` MP_TAC THENL
   [REWRITE_TAC[ns_cfac] THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC REAL_LT_MUL THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN MP_TAC NS_PF_PULSE_PH_TG THEN REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_POS_LT THEN REWRITE_TAC[NS_PF_PULSE_PH_BQ]];
    ALL_TAC] THEN
  UNDISCH_TAC `&0 < ns_Tg pow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))` THEN
  CONV_TAC REAL_FIELD);;

let NS_PF_PULSE_PH_OPEN_SNDCART = prove
 (`!u:real^2->bool. open u ==> open {p:real^(3,2)finite_sum | sndcart p IN u}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{p:real^(3,2)finite_sum | sndcart p IN u} = (:real^3) PCROSS u` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; PCROSS; IN_UNIV] THEN
    MESON_TAC[PASTECART_FST_SND; FSTCART_PASTECART; SNDCART_PASTECART];
    ASM_SIMP_TAC[OPEN_PCROSS; OPEN_UNIV]]);;

let NS_PF_PULSE_PH_SMOOTH_LINEAR = prove
 (`!s (f:real^M->real^N). open s /\ linear f ==> smooth_map_on s f`,
  SIMP_TAC[smooth_map_on; CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN]);;

let NS_PF_PULSE_PH_VCOORD_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     ns_slot_system c g
     ==> smooth_map_on {p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}
                       (\p. lift(ns_vcoord c g lab (sndcart p)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_QSCALE_SMOOTH_LOCAL THEN
  SIMP_TAC[NS_PF_PULSE_PH_OPEN_SNDCART; NS_PF_PULSE_PH_ORECT_OPEN] THEN
  X_GEN_TAC `p:real^(3,2)finite_sum` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_PULSE_PH_ORECT_LOCAL) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `{q:real^(3,2)finite_sum | sndcart q IN ball(sndcart(p:real^(3,2)finite_sum),e)}` THEN
  SIMP_TAC[NS_PF_PULSE_PH_OPEN_SNDCART; OPEN_BALL] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; CENTRE_IN_BALL] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_BALL] THEN X_GEN_TAC `q:real^(3,2)finite_sum` THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `sndcart(q:real^(3,2)finite_sum)`) THEN
    ANTS_TAC THENL [ONCE_REWRITE_TAC[NORM_SUB] THEN ASM_REWRITE_TAC[GSYM dist]; SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `d = ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)` THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC `\q:real^(3,2)finite_sum.
                lift(ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum)) -
                     ns_pf_pulse_ph_cb (ns_Jpow d (sndcart p)) / ns_cband (ns69_h c) (ns_lband lab)) +
                lift(ns_pf_pulse_ph_cb (ns_Jpow d (sndcart q)) / ns_cband (ns69_h c) (ns_lband lab))` THEN
  SIMP_TAC[NS_PF_PULSE_PH_OPEN_SNDCART; OPEN_BALL] THEN CONJ_TAC THENL
   [X_GEN_TAC `q:real^(3,2)finite_sum` THEN REWRITE_TAC[IN_ELIM_THM; IN_BALL] THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `sndcart(q:real^(3,2)finite_sum)`) THEN
    ANTS_TAC THENL [ONCE_REWRITE_TAC[NORM_SUB] THEN ASM_REWRITE_TAC[GSYM dist]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[GSYM LIFT_ADD] THEN AP_TERM_TAC THEN
    REWRITE_TAC[VECTOR_SUB; NS_PF_PULSE_PH_JPOW_ADD; NS_PF_PULSE_PH_JPOW_CMUL; VECTOR_NEG_MINUS1;
                NS_PF_PULSE_PH_CACB_LINEAR] THEN
    REWRITE_TAC[GSYM VECTOR_NEG_MINUS1; real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN
  SIMP_TAC[NS_PF_PULSE_PH_OPEN_SNDCART; OPEN_BALL; SMOOTH_MAP_ON_CONST] THEN
  MATCH_MP_TAC NS_PF_PULSE_PH_SMOOTH_LINEAR THEN
  SIMP_TAC[NS_PF_PULSE_PH_OPEN_SNDCART; OPEN_BALL] THEN
  REWRITE_TAC[linear; LIFT_ADD; LIFT_CMUL; SNDCART_ADD; SNDCART_CMUL;
              NS_PF_PULSE_PH_JPOW_ADD; NS_PF_PULSE_PH_JPOW_CMUL; NS_PF_PULSE_PH_CACB_LINEAR] THEN
  REWRITE_TAC[real_div; REAL_ADD_RDISTRIB; GSYM LIFT_ADD; GSYM LIFT_CMUL] THEN
  REPEAT GEN_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

let NS_PF_PULSE_PH_RECT_SUB = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     &0 < ns69g_r0 g ==> ns_rect c g (ns69g_r0 g) lab SUBSET ns_orect c g (&2 * ns69g_r0 g) lab`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET; ns_rect; ns_orect; IN_ELIM_THM] THEN
  X_GEN_TAC `H:real^2` THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `xi:real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `et:real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `k:real^2` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_PULSE_PH_ECL_EDOM = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     &0 < ns69g_r0 g ==> ns_Ecl c g lab SUBSET ns_Edom c g lab`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET; ns_Ecl; ns_Edom; IN_ELIM_THM] THEN
  X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PULSE_PH_RECT_SUB) THEN
  ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* The pulse coordinate of a point of the closed rectangle lies in [0, Ls]. *)
let NS_PF_PULSE_PH_VCOORD_RECT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab H.
     ns_slot_system c g /\ &0 < ns_cband (ns69_h c) (ns_lband lab) /\
     H IN ns_rect c g (ns69g_r0 g) lab
     ==> &0 <= ns_vcoord c g lab H /\ ns_vcoord c g lab H <= ns_Ls c g lab`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_rect; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `xi:real` (X_CHOOSE_THEN `et:real`
    (X_CHOOSE_THEN `k:real^2` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `H:real^2`;
                `xi:real`; `et:real`; `k:real^2`] NS_PF_PULSE_PH_RPAIR_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[ns_vcoord; ns_Ls] THEN
  REWRITE_TAC[REAL_ARITH `&2 * r / c = (&2 * r) / c`] THEN
  ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]);;

(* Smoothness of real-valued combinations (copied from ns_pf_phase_l71.ml    *)
(* and renamed in the same way), and a recursive smoothness tactic.          *)
let NS_PF_PULSE_PH_SM_ADD = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x + g x))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`;
                 `\x:real^M. lift((g:real^M->real) x)`] SMOOTH_MAP_ON_LIFT_ADD) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_PF_PULSE_PH_SM_SUB = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x - g x))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`;
                 `\x:real^M. lift((g:real^M->real) x)`] SMOOTH_MAP_ON_LIFT_SUB) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_PF_PULSE_PH_SM_MUL = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x * g x))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`;
                 `\x:real^M. lift((g:real^M->real) x)`] SMOOTH_MAP_ON_LIFT_MUL) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_PF_PULSE_PH_SM_DIV = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x)) /\
     (!x. x IN s ==> ~(g x = &0))
     ==> smooth_map_on s (\x. lift(f x / g x))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`;
                 `\x:real^M. lift((g:real^M->real) x)`] SMOOTH_MAP_ON_LIFT_DIV) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_PF_PULSE_PH_SM_NEG = prove
 (`!s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x)) ==> smooth_map_on s (\x. lift(--(f x)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`] SMOOTH_MAP_ON_LIFT_NEG) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_PF_PULSE_PH_SM_POW = prove
 (`!s (f:real^M->real) n.
     open s /\ smooth_map_on s (\x. lift(f x)) ==> smooth_map_on s (\x. lift(f x pow n))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`; `n:num`]
         SMOOTH_MAP_ON_LIFT_POW) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_PF_PULSE_PH_SM_RPOW = prove
 (`!s (f:real^M->real) a.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> &0 < f x)
     ==> smooth_map_on s (\x. lift(f x rpow a))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`; `a:real`]
         SMOOTH_MAP_ON_LIFT_RPOW) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_PF_PULSE_PH_SM_SQRT = prove
 (`!s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> &0 < f x)
     ==> smooth_map_on s (\x. lift(sqrt(f x)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`]
         SMOOTH_MAP_ON_LIFT_SQRT) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_PF_PULSE_PH_SM_CONST = prove
 (`!s c. smooth_map_on (s:real^M->bool) (\x. lift c)`,
  REWRITE_TAC[SMOOTH_MAP_ON_CONST]);;

(* Recursive tactic: the leaves are closed by the given theorems (typically  *)
(* smoothness of building blocks, openness, nonvanishing and positivity).   *)
let NS_PF_PULSE_PH_SMOOTH_TAC ths =
  let base = FIRST (map MATCH_ACCEPT_TAC (ths @ [NS_PF_PULSE_PH_SM_CONST])) in
  let rec tac g =
    (base ORELSE
     (MATCH_MP_TAC NS_PF_PULSE_PH_SM_ADD THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_PULSE_PH_SM_SUB THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_PULSE_PH_SM_MUL THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_PULSE_PH_SM_DIV THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_PULSE_PH_SM_NEG THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_PULSE_PH_SM_POW THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_PULSE_PH_SM_RPOW THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_PULSE_PH_SM_SQRT THEN REPEAT CONJ_TAC THEN tac)) g in
  tac;;

let NS_PF_PULSE_PH_SMOOTH_ASM_TAC = W(fun (asl,w) -> NS_PF_PULSE_PH_SMOOTH_TAC (map snd asl));;


(* ========================================================================= *)
(* Fragment f10: pulse paths and the ODE coordinates of a label.  A point   *)
(* y = (q, w) stands for the lifted point phi(y) = q + (0, c w vt) at pulse *)
(* coordinate w along the path from the base point q; psi(p) is the base    *)
(* point and pulse coordinate of p; W is the open time-star-shaped domain.  *)
(* ========================================================================= *)

let NS_PF_PULSE_ORECT_REP = prove
 (`!(c:ns69ctx) (g:ns69geo) lab H.
     ns_slot_system c g /\ H IN ns_orect c g (&2 * ns69g_r0 g) lab
     ==> ?k. ns_zvec k /\ abs(FST(ns_rpair c g lab H)) < &2 * ns69g_r0 g /\
             abs(SND(ns_rpair c g lab H)) < &2 * ns69g_r0 g /\
             ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) H =
             ns69g_cen g lab + FST(ns_rpair c g lab H) % ns_vr + SND(ns_rpair c g lab H) % ns_vt + k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[ns_orect; IN_ELIM_THM]) THEN
  DISCH_THEN(X_CHOOSE_THEN `xi:real` (X_CHOOSE_THEN `et:real`
    (X_CHOOSE_THEN `k:real^2` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `H:real^2`;
                 `xi:real`; `et:real`; `k:real^2`] NS_PF_PULSE_PH_RPAIR_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  EXISTS_TAC `k:real^2` THEN ASM_REWRITE_TAC[]);;

let NS_PF_PULSE_RPAIR_PATH = prove
 (`!(c:ns69ctx) (g:ns69geo) lab H t.
     ns_slot_system c g /\ H IN ns_orect c g (&2 * ns69g_r0 g) lab /\
     abs(SND(ns_rpair c g lab H) +
         t * ns_Tg pow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)))
     < &2 * ns69g_r0 g
     ==> H + t % ns_vt IN ns_orect c g (&2 * ns69g_r0 g) lab /\
         ns_rpair c g lab (H + t % ns_vt) =
         (FST(ns_rpair c g lab H),
          SND(ns_rpair c g lab H) +
          t * ns_Tg pow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `H:real^2`]
         NS_PF_PULSE_ORECT_REP) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `dd = ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)` THEN
  DISCH_THEN(X_CHOOSE_THEN `k:real^2` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ns_Jpow dd (H + t % ns_vt) =
    ns69g_cen g lab + FST(ns_rpair c g lab H) % ns_vr +
    (SND(ns_rpair c g lab H) + t * ns_Tg pow dd) % ns_vt + k`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NS_PF_PULSE_PH_JPOW_ADD; NS_PF_PULSE_PH_JPOW_CMUL; NS_PF_PULSE_PH_JPOW_VT] THEN
    VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ns_orect; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY EXISTS_TAC [`FST(ns_rpair c g lab H)`; `SND(ns_rpair c g lab H) + t * ns_Tg pow dd`;
                          `k:real^2`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_PULSE_PH_RPAIR_EQ THEN EXISTS_TAC `k:real^2` THEN ASM_REWRITE_TAC[]]);;

let NS_PF_PULSE_VCOORD_PATH = prove
 (`!(c:ns69ctx) (g:ns69geo) lab H w.
     ns_slot_system c g /\ H IN ns_orect c g (&2 * ns69g_r0 g) lab /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\
     abs(SND(ns_rpair c g lab H) + ns_cband (ns69_h c) (ns_lband lab) * w) < &2 * ns69g_r0 g
     ==> H + (ns_cfac (ns69_h c) (ns_lband lab) * w) % ns_vt IN ns_orect c g (&2 * ns69g_r0 g) lab /\
         ns_vcoord c g lab (H + (ns_cfac (ns69_h c) (ns_lband lab) * w) % ns_vt) =
         ns_vcoord c g lab H + w /\
         FST(ns_rpair c g lab (H + (ns_cfac (ns69_h c) (ns_lband lab) * w) % ns_vt)) =
         FST(ns_rpair c g lab H)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_PULSE_PH_CFAC_CBAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `H:real^2`;
                 `ns_cfac (ns69_h c) (ns_lband lab) * w`] NS_PF_PULSE_RPAIR_PATH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `(a * w) * t = (a * t) * w`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ns_vcoord] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `(a * w) * t = (a * t) * w`] THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `&0 < ns_cband (ns69_h c) (ns_lband lab)` THEN CONV_TAC REAL_FIELD);;
let ns_pf_pulse_phi = new_definition
 `ns_pf_pulse_phi (c:ns69ctx) (lab:num#(int#int#int)#bool)
                  (y:real^((3,2)finite_sum,1)finite_sum) =
    pastecart (fstcart(fstcart y))
              (sndcart(fstcart y) + (ns_cfac (ns69_h c) (ns_lband lab) * drop(sndcart y)) % ns_vt)
    :real^(3,2)finite_sum`;;

let ns_pf_pulse_psi = new_definition
 `ns_pf_pulse_psi (c:ns69ctx) (g:ns69geo) (lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum) =
    pastecart (pastecart (fstcart p)
                         (sndcart p - (ns_cfac (ns69_h c) (ns_lband lab) *
                                       ns_vcoord c g lab (sndcart p)) % ns_vt))
              (lift(ns_vcoord c g lab (sndcart p)))
    :real^((3,2)finite_sum,1)finite_sum`;;

let ns_pf_pulse_W = new_definition
 `ns_pf_pulse_W (c:ns69ctx) (g:ns69geo) (lab:num#(int#int#int)#bool) =
    {y:real^((3,2)finite_sum,1)finite_sum |
       !s. s IN interval[vec 0,vec 1]
           ==> ns_pf_pulse_phi c lab (pastecart (fstcart y) (lift(drop s * drop(sndcart y))))
               IN ns_Edom c g lab}`;;

let NS_PF_PULSE_PHI_LINEAR = prove
 (`!(c:ns69ctx) lab. linear(ns_pf_pulse_phi c lab)`,
  REWRITE_TAC[linear; ns_pf_pulse_phi] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[FSTCART_ADD; SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL; DROP_ADD; DROP_CMUL;
              PASTECART_ADD; GSYM PASTECART_CMUL; PASTECART_INJ] THEN
  REPEAT CONJ_TAC THEN VECTOR_ARITH_TAC);;

let NS_PF_PULSE_PHI_PSI = prove
 (`!(c:ns69ctx) (g:ns69geo) lab p. ns_pf_pulse_phi c lab (ns_pf_pulse_psi c g lab p) = p`,
  REWRITE_TAC[ns_pf_pulse_phi; ns_pf_pulse_psi; FSTCART_PASTECART; SNDCART_PASTECART;
              LIFT_DROP] THEN
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM PASTECART_FST_SND] THEN
  REWRITE_TAC[PASTECART_INJ] THEN VECTOR_ARITH_TAC);;

let NS_PF_PULSE_W_STAR = prove
 (`!(c:ns69ctx) (g:ns69geo) lab z s.
     z IN ns_pf_pulse_W c g lab /\ s IN interval[vec 0,vec 1]
     ==> pastecart (fstcart z) (lift(&0 + drop s * (drop(sndcart z) - &0))) IN ns_pf_pulse_W c g lab`,
  REWRITE_TAC[ns_pf_pulse_W; IN_ELIM_THM; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP;
              REAL_ADD_LID; REAL_SUB_RZERO] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN
  SUBGOAL_THEN `drop s' * drop s = drop(lift(drop s' * drop s))` SUBST1_TAC THENL
   [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  UNDISCH_TAC `s IN interval[vec 0:real^1,vec 1]` THEN
  UNDISCH_TAC `s' IN interval[vec 0:real^1,vec 1]` THEN
  REWRITE_TAC[IN_INTERVAL_1; DROP_VEC; LIFT_DROP] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]]);;
let NS_PF_PULSE_ARITH_SEG = prove
 (`!s e r. &0 <= s /\ s <= &1 /\ &0 < r /\ abs e < &2 * r ==> abs(s * (e + r) - r) < &2 * r`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `&0 <= e + r` THENL
   [SUBGOAL_THEN `&0 <= s * (e + r) /\ s * (e + r) <= e + r` MP_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]];
      ASM_REAL_ARITH_TAC];
    SUBGOAL_THEN `e + r <= s * (e + r) /\ s * (e + r) <= &0` MP_TAC THENL
     [CONJ_TAC THENL
       [ONCE_REWRITE_TAC[REAL_ARITH `e + r <= x <=> --x <= &1 * --(e + r)`] THEN
        REWRITE_TAC[REAL_ARITH `--(s * x) = s * --x`] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_ARITH `s * x <= &0 <=> &0 <= s * --x`] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC]]);;

let NS_PF_PULSE_PSI_IN_W = prove
 (`!(c:ns69ctx) (g:ns69geo) lab p.
     ns_slot_system c g /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\ p IN ns_Edom c g lab
     ==> ns_pf_pulse_psi c g lab p IN ns_pf_pulse_W c g lab`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pf_pulse_W; IN_ELIM_THM; ns_pf_pulse_psi; ns_pf_pulse_phi; FSTCART_PASTECART;
              SNDCART_PASTECART; LIFT_DROP] THEN
  X_GEN_TAC `s:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; DROP_VEC] THEN STRIP_TAC THEN
  ABBREV_TAC `cf = ns_cfac (ns69_h c) (ns_lband lab)` THEN
  ABBREV_TAC `v = ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum))` THEN
  SUBGOAL_THEN
   `(sndcart(p:real^(3,2)finite_sum) - (cf * v) % ns_vt) + (cf * (drop s * v)) % ns_vt =
    sndcart p + (cf * ((drop s - &1) * v)) % ns_vt`
  SUBST1_TAC THENL [VECTOR_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_Edom c g lab` THEN
  REWRITE_TAC[ns_Edom; ns_ldom; IN_ELIM_THM; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "cf" THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                 `sndcart(p:real^(3,2)finite_sum)`; `(drop s - &1) * v`] NS_PF_PULSE_VCOORD_PATH) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                 `sndcart(p:real^(3,2)finite_sum)`] NS_PF_PULSE_ORECT_REP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_cband (ns69_h c) (ns_lband lab) * v = SND(ns_rpair c g lab (sndcart(p:real^(3,2)finite_sum))) + ns69g_r0 g`
  ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN REWRITE_TAC[ns_vcoord] THEN
    UNDISCH_TAC `&0 < ns_cband (ns69_h c) (ns_lband lab)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `SND(ns_rpair c g lab (sndcart(p:real^(3,2)finite_sum))) +
    ns_cband (ns69_h c) (ns_lband lab) * (drop s - &1) * v =
    drop s * (SND(ns_rpair c g lab (sndcart p)) + ns69g_r0 g) - ns69g_r0 g`
  SUBST1_TAC THENL
   [UNDISCH_TAC `ns_cband (ns69_h c) (ns_lband lab) * v =
                 SND(ns_rpair c g lab (sndcart(p:real^(3,2)finite_sum))) + ns69g_r0 g` THEN
    CONV_TAC REAL_RING;
    MATCH_MP_TAC NS_PF_PULSE_ARITH_SEG THEN ASM_REWRITE_TAC[]]);;
let NS_PF_PULSE_W_OPEN = prove
 (`!(c:ns69ctx) (g:ns69geo) lab. open(ns_Edom c g lab) ==> open(ns_pf_pulse_W c g lab)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC
   `Wp = {ys:real^(((3,2)finite_sum,1)finite_sum,1)finite_sum |
           ns_pf_pulse_phi c lab
             (pastecart (fstcart(fstcart ys)) (drop(sndcart ys) % sndcart(fstcart ys)))
           IN ns_Edom c g lab}` THEN
  SUBGOAL_THEN `open(Wp:real^(((3,2)finite_sum,1)finite_sum,1)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Wp" THEN MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `ys:real^(((3,2)finite_sum,1)finite_sum,1)finite_sum` THEN
    SUBGOAL_THEN
     `(\ys:real^(((3,2)finite_sum,1)finite_sum,1)finite_sum.
         ns_pf_pulse_phi c lab
           (pastecart (fstcart(fstcart ys)) (drop(sndcart ys) % sndcart(fstcart ys)))) =
      ns_pf_pulse_phi c lab o
      (\ys. pastecart (fstcart(fstcart ys)) (drop(sndcart ys) % sndcart(fstcart ys)))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_AT_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_PASTECART THEN CONJ_TAC THENL
       [MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN
        REWRITE_TAC[linear; FSTCART_ADD; FSTCART_CMUL];
        MATCH_MP_TAC CONTINUOUS_MUL THEN CONJ_TAC THENL
         [REWRITE_TAC[o_DEF; LIFT_DROP; ETA_AX] THEN
          MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN REWRITE_TAC[LINEAR_SNDCART];
          MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN
          REWRITE_TAC[linear; FSTCART_ADD; FSTCART_CMUL; SNDCART_ADD; SNDCART_CMUL]]];
      MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN REWRITE_TAC[NS_PF_PULSE_PHI_LINEAR]];
    ALL_TAC] THEN
  REWRITE_TAC[OPEN_CONTAINS_CBALL] THEN X_GEN_TAC `y0:real^((3,2)finite_sum,1)finite_sum` THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`Wp:real^(((3,2)finite_sum,1)finite_sum,1)finite_sum->bool`;
                 `y0:real^((3,2)finite_sum,1)finite_sum`; `interval[vec 0:real^1,vec 1]`]
         NSPA_TUBE) THEN
  ASM_REWRITE_TAC[COMPACT_INTERVAL] THEN ANTS_TAC THENL
   [X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN EXPAND_TAC "Wp" THEN
    REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART; SNDCART_PASTECART] THEN
    UNDISCH_TAC `(y0:real^((3,2)finite_sum,1)finite_sum) IN ns_pf_pulse_W c g lab` THEN
    REWRITE_TAC[ns_pf_pulse_W; IN_ELIM_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `t:real^1`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[LIFT_CMUL; LIFT_DROP];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `r:real` THEN ASM_REWRITE_TAC[SUBSET] THEN
  X_GEN_TAC `y:real^((3,2)finite_sum,1)finite_sum` THEN DISCH_TAC THEN
  REWRITE_TAC[ns_pf_pulse_W; IN_ELIM_THM] THEN X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`y:real^((3,2)finite_sum,1)finite_sum`; `s:real^1`]) THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "Wp" THEN
  REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  REWRITE_TAC[LIFT_CMUL; LIFT_DROP]);;

(* Jets of compositions with locally affine maps, at one point.             *)
let NS_PF_PULSE_AFFINE_SMOOTH = prove
 (`!(U:real^M->bool) (g:real^M->real^N) (L:real^M->real^N) y0 (g0:real^N).
     open U /\ linear L /\ (!y. y IN U ==> g y = g0 + L(y - y0))
     ==> smooth_map_on U g`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC `\y:real^M. (g0:real^N) + L(y - y0)` THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN
  ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
  SUBGOAL_THEN `(\y:real^M. (L:real^M->real^N)(y - y0)) = L o (\y. y - y0)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_LINEAR_O THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST; SMOOTH_MAP_ON_ID]);;

let NS_PF_PULSE_AFFINE_PARTIAL = prove
 (`!(U:real^M->bool) (V:real^N->bool) (f:real^N->real^P) (g:real^M->real^N) (L:real^M->real^N) y0 (g0:real^N) i.
     open U /\ open V /\ linear L /\ smooth_map_on V f /\
     (!y. y IN U ==> g y IN V /\ g y = g0 + L(y - y0))
     ==> !y. y IN U
             ==> partial_derivative i (f o g) y =
                 vsum(1..dimindex(:N)) (\k. (L(basis i))$k % partial_derivative k f (g y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `y:real^M` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `partial_derivative i ((f:real^N->real^P) o (g:real^M->real^N)) y =
    partial_derivative i (f o (\y. g0 + (L:real^M->real^N)(y - y0))) y`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `U:real^M->bool` THEN
    ASM_SIMP_TAC[o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(f:real^N->real^P) differentiable (at ((g:real^M->real^N) y))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `V:real^N->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\y. (g0:real^N) + (L:real^M->real^N)(y - y0)) has_derivative L) (at y)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(\y. (g0:real^N) + (L:real^M->real^N)(y - y0)) =
                  (\y. (g0 - L y0) + L y)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SIMP_TAC[LINEAR_SUB] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`\y:real^M. (g0:real^N) - (L:real^M->real^N) y0`; `\h:real^M. vec 0:real^N`;
                   `L:real^M->real^N`; `L:real^M->real^N`; `at (y:real^M)`] HAS_DERIVATIVE_ADD) THEN
    ASM_SIMP_TAC[HAS_DERIVATIVE_CONST; HAS_DERIVATIVE_LINEAR; VECTOR_ADD_LID; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`i:num`; `\y. (g0:real^N) + (L:real^M->real^N)(y - y0)`;
                 `f:real^N->real^P`; `y:real^M`] PARTIAL_DERIVATIVE_CHAIN) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[differentiable]; ALL_TAC] THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(g0:real^N) + (L:real^M->real^N)(y - y0) = g y` SUBST1_TAC THENL
     [ASM_MESON_TAC[]; FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `partial_derivative i (\y. (g0:real^N) + (L:real^M->real^N)(y - y0)) y =
                L(basis i)` SUBST1_TAC THENL
   [REWRITE_TAC[partial_derivative] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP FRECHET_DERIVATIVE_AT th)]);
    ALL_TAC] THEN
  SUBGOAL_THEN `(g0:real^N) + (L:real^M->real^N)(y - y0) = g y`
  (fun th -> REWRITE_TAC[th]) THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `linear(frechet_derivative (f:real^N->real^P) (at ((g:real^M->real^N) y)))` ASSUME_TAC THENL
   [MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM BASIS_EXPANSION] THEN
  SIMP_TAC[LINEAR_VSUM; FINITE_NUMSEG; o_DEF; partial_derivative;
           ASSUME `linear(frechet_derivative (f:real^N->real^P) (at ((g:real^M->real^N) y)))`] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC LINEAR_CMUL THEN ASM_REWRITE_TAC[]);;
let NS_PF_PULSE_JET_AFFINE_AT = prove
 (`!m (U:real^M->bool) (V:real^N->bool) (g:real^M->real^N) (L:real^M->real^N) y0 (g0:real^N) B.
     open U /\ open V /\ y0 IN U /\ linear L /\ &0 <= B /\
     (!y. y IN U ==> g y IN V /\ g y - g0 = L(y - y0)) /\
     (!i k. abs(L(basis i)$k) <= B)
     ==> !(f:real^N->real^P) A.
           smooth_map_on V f /\ &0 <= A /\
           (!l. ALL (\k. 1 <= k /\ k <= dimindex(:N)) l /\ LENGTH l <= m
                ==> norm(iterated_partial l f (g y0)) <= A)
           ==> !l. ALL (\k. 1 <= k /\ k <= dimindex(:M)) l /\ LENGTH l <= m
                   ==> norm(iterated_partial l (f o g) y0) <=
                       (&(dimindex(:N)) * B) pow (LENGTH l) * A`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    X_GEN_TAC `l:num list` THEN REWRITE_TAC[LE; LENGTH_EQ_NIL] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[iterated_partial; LENGTH; real_pow; REAL_MUL_LID; o_THM] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `[]:num list`) THEN
    REWRITE_TAC[ALL; LENGTH; LE_REFL; iterated_partial];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`f:real^N->real^P`; `A:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "fj"))) THEN
  SUBGOAL_THEN `!y. y IN U ==> (g:real^M->real^N) y IN V /\ g y = g0 + (L:real^M->real^N)(y - y0)`
  (LABEL_TAC "aff") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:real^M` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    POP_ASSUM MP_TAC THEN CONV_TAC VECTOR_ARITH;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on U (g:real^M->real^N)` ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPECL [`U:real^M->bool`; `g:real^M->real^N`; `L:real^M->real^N`; `y0:real^M`;
                         `g0:real^N`] NS_PF_PULSE_AFFINE_SMOOTH) THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "aff" (fun th -> MESON_TAC[th]);
    ALL_TAC] THEN
  X_GEN_TAC `l:num list` THEN
  DISJ_CASES_THEN MP_TAC (SPEC `l:num list` NS_JET_LIST_CASES_SNOC) THENL
   [DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[iterated_partial; LENGTH; real_pow; REAL_MUL_LID; o_THM] THEN
    DISCH_THEN(K ALL_TAC) THEN
    USE_THEN "fj" (MP_TAC o SPEC `[]:num list`) THEN
    REWRITE_TAC[ALL; LENGTH; LE_0; iterated_partial];
    ALL_TAC] THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`l':num list`; `i:num`] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ALL_APPEND; ALL; LENGTH_APPEND; LENGTH; NS_JET_ITERATED_PARTIAL_SNOC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `iterated_partial l' (partial_derivative i ((f:real^N->real^P) o (g:real^M->real^N))) y0 =
    vsum(1..dimindex(:N))
      (\k. ((L:real^M->real^N)(basis i))$k % iterated_partial l' (partial_derivative k f o g) y0)`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `iterated_partial l'
        (\y. vsum(1..dimindex(:N))
               (\k. ((L:real^M->real^N)(basis i))$k %
                    (partial_derivative k (f:real^N->real^P) o (g:real^M->real^N)) y)) y0` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN EXISTS_TAC `U:real^M->bool` THEN
      ASM_REWRITE_TAC[o_THM] THEN
      MATCH_MP_TAC(ISPECL [`U:real^M->bool`; `V:real^N->bool`; `f:real^N->real^P`;
                           `g:real^M->real^N`; `L:real^M->real^N`; `y0:real^M`; `g0:real^N`; `i:num`]
                   NS_PF_PULSE_AFFINE_PARTIAL) THEN
      ASM_REWRITE_TAC[] THEN USE_THEN "aff" ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!k. smooth_map_on U (partial_derivative k (f:real^N->real^P) o (g:real^M->real^N))`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
      EXISTS_TAC `V:real^N->bool` THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; SUBSET; FORALL_IN_IMAGE];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l':num list`; `U:real^M->bool`;
                   `\k (y:real^M). ((L:real^M->real^N)(basis i))$k %
                                   (partial_derivative k (f:real^N->real^P) o (g:real^M->real^N)) y`;
                   `1..dimindex(:N)`] NS_PF_CLASSES_ITERATED_PARTIAL_VSUM) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[FINITE_NUMSEG] THEN REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[ETA_AX];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `y0:real^M`) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`l':num list`; `U:real^M->bool`; `((L:real^M->real^N)(basis i))$k`;
                   `partial_derivative k (f:real^N->real^P) o (g:real^M->real^N)`]
           NS_PF_CLASSES_ITERATED_PARTIAL_CMUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `y0:real^M`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `sum(1..dimindex(:N)) (\k:num. B * ((&(dimindex(:N)) * B) pow (LENGTH(l':num list)) * A))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_LE THEN REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN REWRITE_TAC[NORM_MUL] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`U:real^M->bool`; `V:real^N->bool`; `g:real^M->real^N`;
                                  `L:real^M->real^N`; `y0:real^M`; `g0:real^N`; `B:real`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`partial_derivative k (f:real^N->real^P)`; `A:real`]) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      X_GEN_TAC `l'':num list` THEN STRIP_TAC THEN
      REWRITE_TAC[GSYM NS_JET_ITERATED_PARTIAL_SNOC] THEN USE_THEN "fj" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[ALL_APPEND; ALL; LENGTH_APPEND; LENGTH] THEN ASM_ARITH_TAC;
      DISCH_THEN(MP_TAC o SPEC `l':num list`) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; REWRITE_TAC[]]];
    SIMP_TAC[SUM_CONST; FINITE_NUMSEG; CARD_NUMSEG_1] THEN
    REWRITE_TAC[ARITH_RULE `n + SUC 0 = SUC n`; real_pow] THEN
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN REAL_ARITH_TAC]);;
let NS_PF_PULSE_SLICE_PARTIAL = prove
 (`!l (W:real^(M,1)finite_sum->bool) (u:real^(M,1)finite_sum->real^N) tm.
     open W /\ smooth_map_on W u /\ ALL (\i. 1 <= i /\ i <= dimindex(:M)) l
     ==> !q. pastecart q (lift tm) IN W
             ==> iterated_partial l u (pastecart q (lift tm)) =
                 iterated_partial l (\q. u(pastecart q (lift tm))) q`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial; ALL] THEN
  MAP_EVERY X_GEN_TAC [`W:real^(M,1)finite_sum->bool`; `u:real^(M,1)finite_sum->real^N`; `tm:real`] THEN
  STRIP_TAC THEN X_GEN_TAC `q:real^M` THEN DISCH_TAC THEN
  ABBREV_TAC `Q = {q:real^M | pastecart q (lift tm) IN (W:real^(M,1)finite_sum->bool)}` THEN
  SUBGOAL_THEN `open(Q:real^M->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_PASTECART THEN
    REWRITE_TAC[CONTINUOUS_CONST; CONTINUOUS_AT_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `(q:real^M) IN Q` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `partial_derivative h (iterated_partial t (\q. (u:real^(M,1)finite_sum->real^N)(pastecart q (lift tm)))) q =
    partial_derivative h (iterated_partial t u o (\q:real^M. pastecart q (lift tm))) q`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `Q:real^M->bool` THEN
    ASM_REWRITE_TAC[o_THM] THEN X_GEN_TAC `q':real^M` THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM(MP_TAC o SPECL
     [`W:real^(M,1)finite_sum->bool`; `u:real^(M,1)finite_sum->real^N`; `tm:real`]) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    UNDISCH_TAC `(q':real^M) IN Q` THEN EXPAND_TAC "Q" THEN REWRITE_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on W (iterated_partial t (u:real^(M,1)finite_sum->real^N))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_ITERATED_PARTIAL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `((\q:real^M. pastecart q (lift tm)) has_derivative (\h. pastecart h (vec 0))) (at q)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`at (q:real^M)`; `\q:real^M. q`; `\q:real^M. lift tm`;
                   `\h:real^M. h`; `\h:real^M. vec 0:real^1`] HAS_DERIVATIVE_PASTECART) THEN
    REWRITE_TAC[HAS_DERIVATIVE_ID; HAS_DERIVATIVE_CONST];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:num`; `\q:real^M. pastecart q (lift tm)`;
                 `iterated_partial t (u:real^(M,1)finite_sum->real^N)`; `q:real^M`]
         PARTIAL_DERIVATIVE_CHAIN) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[differentiable];
      REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `W:real^(M,1)finite_sum->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `partial_derivative h (\q:real^M. pastecart q (lift tm)) q =
                pastecart (basis h) (vec 0:real^1)` SUBST1_TAC THENL
   [REWRITE_TAC[partial_derivative] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP FRECHET_DERIVATIVE_AT th)]);
    ALL_TAC] THEN
  ASM_SIMP_TAC[TEXT_PASTECART_BASIS_LOW; partial_derivative]);;


(* ========================================================================= *)
(* Fragment f11: the strong Lemma 7.1 as a predicate, and the per-label    *)
(* frame system of the homogeneous and the sourced pulses.                 *)
(* ========================================================================= *)

(* The body of the strong Lemma 7.1 (NS_PF_PHASE_LEMMA_7_1_STRONG of         *)
(* ns_pf_phase.ml, with the constants chosen before the threshold) as a      *)
(* predicate of the geometry and the constants and frames, verbatim.         *)
let ns_pf_pulse_strong = new_definition
 `ns_pf_pulse_strong (c:ns69ctx) (g:ns69geo) us C c1
     (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3)
     (Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2)
     (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2) <=>
   (!lab. lab IN ns_labels c g
                ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab) /\
                    ~(ns_lp c g us lab = &0) /\
                    c1 <= ns_llam0 c g lab /\ ns_llam0 c g lab <= C /\
                    c1 <= ns_lBs c g us lab /\ ns_lBs c g us lab <= C /\
                    smooth_map_on (ns_cdom (ns69_h c)) (lift o ns_bF c (ns_lband lab)) /\
                    smooth_map_on (ns_cdom (ns69_h c)) (lift o ns_bG c (ns_lband lab)) /\
                    smooth_map_on (ns_Edom c g lab) (ns_lnorm c g us lab) /\
                    smooth_map_on (ns_Edom c g lab) (ns_lnormd c g us lab) /\
                    (!i j. smooth_map_on (ns_Edom c g lab) (\p. lift(Bf lab p$i$j)) /\
                           smooth_map_on (ns_Edom c g lab) (\p. lift(Bl lab p$i$j)) /\
                           smooth_map_on (ns_Edom c g lab) (\p. lift(E lab p$i$j))) /\
                    (!p. p IN ns_Edom c g lab
                         ==> Bf lab p =
                             (let n = ns_lnorm c g us lab p
                              and mu = ns_lBs c g us lab * ns_lc0 c g lab *
                                       sqrt(&1 + ns_lslope c g us lab
                                                   (ns_vcoord c g lab (sndcart p)) pow 2) in
                              vector[vector[n$2 pow 2 + n$3 pow 2; n$2 pow 2 + n$3 pow 2];
                                     vector[--(n$1 * n$2) + mu * n$3; --(n$1 * n$2) - mu * n$3];
                                     vector[--(n$1 * n$3) - mu * n$2; --(n$1 * n$3) + mu * n$2]]:real^2^3) /\
                             transp(Bf lab p) ** ns_lnorm c g us lab p = vec 0 /\
                             Bl lab p ** Bf lab p = mat 1 /\
                             Bl lab p **
                               (ns_Amat (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab))
                                                 (fstcart p))
                                        (ns_lnorm c g us lab p) (ns_lnormd c g us lab p) ** Bf lab p -
                                (lambda i j. ns_cfac (ns69_h c) (ns_lband lab) *
                                             ns_tdir ns_vt (\q. lift(Bf lab q$i$j)) p$1)) =
                             (lambda i j. if i = j
                                          then (if i = 1 then &1 else --(&1)) *
                                               ns_llam0 c g lab /
                                               sqrt(&1 + ns_lslope c g us lab
                                                           (ns_vcoord c g lab (sndcart p)) pow 2)
                                          else &0) + E lab p)) /\
             (!lab p. lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\
                      fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
                      &0 <= ns_vcoord c g lab (sndcart p) /\
                      ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab
                      ==> norm(ns_lnorm c g us lab p -
                               ns_lBs c g us lab %
                               vector[ns_lslope c g us lab (ns_vcoord c g lab (sndcart p));
                                      ns_lK c g lab$1; ns_lK c g lab$2]) +
                          norm(ns_lnormd c g us lab p)
                          <= C / ns_bS (ns_lband lab) /\
                          abs(ns_ldamp c g us lab p -
                              ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2 *
                              ns_lBs c g us lab pow 2 *
                              (&1 + ns_lslope c g us lab (ns_vcoord c g lab (sndcart p)) pow 2))
                          <= C / ns_bS (ns_lband lab) /\
                          onorm(\v. Bf lab p ** v) <= C /\ onorm(\v. Bl lab p ** v) <= C /\
                          onorm(\v. E lab p ** v) <= C / ns_bS (ns_lband lab)) /\
             (!l. ALL (\i. 1 <= i /\ i <= 5) l
                  ==> ?C' b. !lab p i j.
                        lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\
                        fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
                        &0 <= ns_vcoord c g lab (sndcart p) /\
                        ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab
                        ==> norm(iterated_partial l (ns_lnorm c g us lab) p)
                              <= C' * ns_bS (ns_lband lab) pow b /\
                            norm(iterated_partial l (ns_lnormd c g us lab) p)
                              <= C' * ns_bS (ns_lband lab) pow b /\
                            norm(iterated_partial l (\q. lift(Bf lab q$i$j)) p)
                              <= C' * ns_bS (ns_lband lab) pow b /\
                            norm(iterated_partial l (\q. lift(Bl lab q$i$j)) p)
                              <= C' * ns_bS (ns_lband lab) pow b /\
                            norm(iterated_partial l (\q. lift(E lab q$i$j)) p)
                              <= C' * ns_bS (ns_lband lab) pow b) /\
             (!l. ALL (\i. 1 <= i /\ i <= 3) l
                  ==> ?C'. !lab x. lab IN ns_labels c g /\ x IN ns_cdom (ns69_h c) /\
                                   x IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab)
                                   ==> norm(iterated_partial l (lift o ns_bF c (ns_lband lab)) x) <= C' /\
                                       norm(iterated_partial l (lift o ns_bG c (ns_lband lab)) x) <= C')`;;

let NS_PF_PULSE_STRONG = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_setup c g us
     ==> ?C c1. &0 < c1 /\
                ns_eventually_g g (\g'. ?Bf Bl E. ns_pf_pulse_strong c g' us C c1 Bf Bl E)`,
  REWRITE_TAC[ns_pf_pulse_strong; NS_PF_PHASE_LEMMA_7_1_STRONG]);;

let NS_PF_PULSE_WITHN0_LC0 = prove
 (`!(c:ns69ctx) (g:ns69geo) n1. ns_lc0 c (ns69g_with_n0 g n1) = ns_lc0 c g`,
  REWRITE_TAC[FUN_EQ_THM; ns_lc0; NS_PF_PULSE_WITHN0_WAVE]);;

let NS_PF_PULSE_STRONG_RAISE = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E n1.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ ns69g_n0 g <= n1
     ==> ns_pf_pulse_strong c (ns69g_with_n0 g n1) us C c1 Bf Bl E`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_pf_pulse_strong; NS_PF_PULSE_WITHN0_DOMS; NS_PF_PULSE_WITHN0_PULSE;
              NS_PF_PULSE_WITHN0_WAVE; NS_PF_PULSE_WITHN0_WAVE2; NS_PF_PULSE_WITHN0_LC0] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (LABEL_TAC "s1") (CONJUNCTS_THEN2 (LABEL_TAC "s2")
     (CONJUNCTS_THEN2 (LABEL_TAC "s3") (LABEL_TAC "s4")))) ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!lab. lab IN ns_labels c (ns69g_with_n0 g n1) ==> lab IN ns_labels c g` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_PULSE_LABELS_RAISE THEN
    EXISTS_TAC `n1:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    USE_THEN "s1" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
    USE_THEN "s2" MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
    USE_THEN "s3" (MP_TAC o SPEC `l:num list`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
    USE_THEN "s4" (MP_TAC o SPEC `l:num list`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
    DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

(* The reference rate matrix, the frame-system coefficient and smoothness. *)
let NS_PF_PULSE_SMOOTH_ENTRIES_ALL = prove
 (`!(A:real^P->real^M^N) s.
     (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:M)
            ==> smooth_map_on s (\v. lift(A v$i$j)))
     ==> !i j. smooth_map_on s (\v. lift(A v$i$j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `i:num` (INST_TYPE [`:real^M`,`:A`] FINITE_INDEX_INRANGE)) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `j:num` (INST_TYPE [`:real`,`:A`; `:M`,`:N`] FINITE_INDEX_INRANGE)) THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[]);;

let NS_PF_PULSE_LAMFN_SMOOTH = prove
 (`!(s:real^M->bool) (h:real^M->real) a b cc.
     open s /\ smooth_map_on s (\x. lift(h x))
     ==> smooth_map_on s (\x. lift(a / sqrt(&1 + (b + cc * h x) pow 2)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_PULSE_PH_SM_DIV THEN
  ASM_REWRITE_TAC[NS_PF_PULSE_PH_SM_CONST] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_PH_SM_SQRT THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_PULSE_PH_SM_ADD THEN ASM_REWRITE_TAC[NS_PF_PULSE_PH_SM_CONST] THEN
      MATCH_MP_TAC NS_PF_PULSE_PH_SM_POW THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_PF_PULSE_PH_SM_ADD THEN ASM_REWRITE_TAC[NS_PF_PULSE_PH_SM_CONST] THEN
      MATCH_MP_TAC NS_PF_PULSE_PH_SM_MUL THEN ASM_REWRITE_TAC[NS_PF_PULSE_PH_SM_CONST];
      GEN_TAC THEN DISCH_TAC THEN
      MP_TAC(SPEC `b + cc * (h:real^M->real) x` REAL_LE_POW_2) THEN REAL_ARITH_TAC];
    GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
    MATCH_MP_TAC SQRT_POS_LT THEN
    MP_TAC(SPEC `b + cc * (h:real^M->real) x` REAL_LE_POW_2) THEN REAL_ARITH_TAC]);;

let ns_pf_pulse_lam = new_definition
 `ns_pf_pulse_lam (c:ns69ctx) (g:ns69geo) us (lab:num#(int#int#int)#bool) w =
    (lambda i j. if i = j then (if i = 1 then &1 else --(&1)) * ns_llam0 c g lab /
                               sqrt(&1 + ns_lslope c g us lab w pow 2)
                 else &0):real^2^2`;;

let ns_pf_pulse_M2 = new_definition
 `ns_pf_pulse_M2 (c:ns69ctx) (g:ns69geo) us
                 (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2)
                 (lab:num#(int#int#int)#bool) mm (y:real^((3,2)finite_sum,1)finite_sum) =
    ns_pf_pulse_lam c g us lab (drop(sndcart y)) + E lab (ns_pf_pulse_phi c lab y) -
    (mm * ns_ldamp c g us lab (ns_pf_pulse_phi c lab y)) %% mat 1`;;

let NS_PF_PULSE_LAM_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (s:real^((3,2)finite_sum,1)finite_sum->bool) i j.
     open s
     ==> smooth_map_on s (\y. lift(ns_pf_pulse_lam c g us lab (drop(sndcart y))$i$j))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC(REWRITE_RULE[RIGHT_IMP_FORALL_THM; IMP_IMP] NS_PF_PULSE_SMOOTH_ENTRIES_ALL) THEN
  REWRITE_TAC[DIMINDEX_2] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[ns_pf_pulse_lam; LAMBDA_BETA; DIMINDEX_2] THEN
  ASM_CASES_TAC `i:num = j` THEN ASM_REWRITE_TAC[NS_PF_PULSE_PH_SM_CONST] THEN
  REWRITE_TAC[ns_lslope] THEN
  SUBGOAL_THEN
   `(\y:real^((3,2)finite_sum,1)finite_sum.
       lift((if j = 1 then &1 else --(&1)) * ns_llam0 c g lab /
            sqrt(&1 + (ns_lsign lab * (us / &2 + us * drop(sndcart y) / ns_Ls c g lab)) pow 2))) =
    (\y. lift(((if j = 1 then &1 else --(&1)) * ns_llam0 c g lab) /
              sqrt(&1 + (ns_lsign lab * us / &2 + (ns_lsign lab * us / ns_Ls c g lab) *
                         drop(sndcart y)) pow 2)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:real^((3,2)finite_sum,1)finite_sum` THEN
    AP_TERM_TAC THEN
    SUBGOAL_THEN
     `ns_lsign lab * (us / &2 + us * drop(sndcart(y:real^((3,2)finite_sum,1)finite_sum)) / ns_Ls c g lab) =
      ns_lsign lab * us / &2 + (ns_lsign lab * us / ns_Ls c g lab) * drop(sndcart y)`
    SUBST1_TAC THENL [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_PULSE_LAMFN_SMOOTH THEN ASM_REWRITE_TAC[LIFT_DROP] THEN
  MATCH_MP_TAC NS_PF_PULSE_PH_SMOOTH_LINEAR THEN ASM_REWRITE_TAC[LINEAR_SNDCART; ETA_AX]);;

let NS_PF_PULSE_LDAMP_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab.
     open(ns_Edom c g lab) /\ smooth_map_on (ns_Edom c g lab) (ns_lnorm c g us lab)
     ==> smooth_map_on (ns_Edom c g lab) (\p. lift(ns_ldamp c g us lab p))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_ldamp] THEN
  MATCH_MP_TAC NS_PF_PULSE_PH_SM_MUL THEN ASM_REWRITE_TAC[NS_PF_PULSE_PH_SM_CONST] THEN
  MATCH_MP_TAC NS_PF_PULSE_PH_SM_MUL THEN ASM_REWRITE_TAC[NS_PF_PULSE_PH_SM_CONST] THEN
  MP_TAC(ISPECL [`ns_Edom c g lab`; `ns_lnorm c g us lab`; `ns_lnorm c g us lab`]
         SMOOTH_MAP_ON_DOT_OPEN) THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_PULSE_COMPOSE_PHI_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (s:real^((3,2)finite_sum,1)finite_sum->bool)
    (F0:real^(3,2)finite_sum->real^N).
     open s /\ open(ns_Edom c g lab) /\
     (!y. y IN s ==> ns_pf_pulse_phi c lab y IN ns_Edom c g lab) /\
     smooth_map_on (ns_Edom c g lab) F0
     ==> smooth_map_on s (\y. F0(ns_pf_pulse_phi c lab y))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\y. (F0:real^(3,2)finite_sum->real^N)(ns_pf_pulse_phi c lab y)) =
                F0 o ns_pf_pulse_phi c lab` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_Edom c g lab` THEN
  ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE] THEN
  MATCH_MP_TAC NS_PF_PULSE_PH_SMOOTH_LINEAR THEN ASM_REWRITE_TAC[NS_PF_PULSE_PHI_LINEAR]);;

let NS_PF_PULSE_M2_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2) lab mm
    (s:real^((3,2)finite_sum,1)finite_sum->bool).
     open s /\ open(ns_Edom c g lab) /\
     (!y. y IN s ==> ns_pf_pulse_phi c lab y IN ns_Edom c g lab) /\
     (!i j. smooth_map_on (ns_Edom c g lab) (\p. lift(E lab p$i$j))) /\
     smooth_map_on (ns_Edom c g lab) (ns_lnorm c g us lab)
     ==> !i j. smooth_map_on s (\y. lift(ns_pf_pulse_M2 c g us E lab mm y$i$j))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_PULSE_SMOOTH_ENTRIES_ALL THEN REWRITE_TAC[DIMINDEX_2] THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pf_pulse_M2; MATRIX_SUB_COMPONENT; MATRIX_ADD_COMPONENT; MATRIX_CMUL_COMPONENT] THEN
  ASM_SIMP_TAC[MAT_COMPONENT; DIMINDEX_2] THEN
  MATCH_MP_TAC NS_PF_PULSE_PH_SM_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_LAM_SMOOTH THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_PULSE_PH_SM_SUB THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                     `s:real^((3,2)finite_sum,1)finite_sum->bool`;
                     `\p. lift((E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2) lab p$i$j)`]
             NS_PF_PULSE_COMPOSE_PHI_SMOOTH) THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_PULSE_PH_SM_MUL THEN ASM_REWRITE_TAC[NS_PF_PULSE_PH_SM_CONST] THEN
      MATCH_MP_TAC NS_PF_PULSE_PH_SM_MUL THEN ASM_REWRITE_TAC[NS_PF_PULSE_PH_SM_CONST] THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                     `s:real^((3,2)finite_sum,1)finite_sum->bool`;
                     `\p. lift(ns_ldamp c g us lab p)`] NS_PF_PULSE_COMPOSE_PHI_SMOOTH) THEN
      ASM_SIMP_TAC[NS_PF_PULSE_LDAMP_SMOOTH]]]);;

(* Directional derivatives along vt: lines, the pulse coordinate, the normal. *)
let NS_PF_PULSE_TDIR_FRECHET = prove
 (`!(v:real^2) (G:real^(3,2)finite_sum->real^N) p.
     G differentiable (at p)
     ==> ns_tdir v G p = frechet_derivative G (at p) (pastecart (vec 0) v)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_tdir; partial_derivative] THEN
  SUBGOAL_THEN `linear(frechet_derivative (G:real^(3,2)finite_sum->real^N) (at p))` ASSUME_TAC THENL
   [MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `pastecart (vec 0) (v:real^2):real^(3,2)finite_sum = v$1 % basis 4 + v$2 % basis 5`
  SUBST1_TAC THENL
   [MP_TAC(INST_TYPE [`:3`,`:M`; `:2`,`:N`] (ISPEC `1` TEXT_BASIS_HIGH)) THEN
    MP_TAC(INST_TYPE [`:3`,`:M`; `:2`,`:N`] (ISPEC `2` TEXT_BASIS_HIGH)) THEN
    REWRITE_TAC[DIMINDEX_2; DIMINDEX_3; ARITH] THEN REPEAT STRIP_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM PASTECART_FST_SND] THEN
    ASM_REWRITE_TAC[FSTCART_ADD; SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL; VECTOR_MUL_RZERO;
                    VECTOR_ADD_LID; PASTECART_INJ] THEN
    SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
             BASIS_COMPONENT; ARITH] THEN REAL_ARITH_TAC;
    ASM_SIMP_TAC[LINEAR_ADD; LINEAR_CMUL]]);;

let NS_PF_PULSE_DIR_VIA_LINE = prove
 (`!(f:real^M->real^N) p h u'.
     f differentiable (at p) /\
     ((\s. f(p + drop s % h)) has_vector_derivative u') (at (vec 0))
     ==> frechet_derivative f (at p) h = u'`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `((\s:real^1. (f:real^M->real^N)(p + drop s % h)) has_vector_derivative
                 frechet_derivative f (at p) h) (at (vec 0))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\s:real^1. (p:real^M) + drop s % h`; `h:real^M`; `f:real^M->real^N`;
                   `vec 0:real^1`] NS_PF_PULSE_VDERIV_CHAIN) THEN
    REWRITE_TAC[DROP_VEC; VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[has_vector_derivative] THEN
    MP_TAC(ISPECL [`\s:real^1. p:real^M`; `\h:real^1. vec 0:real^M`;
                   `\s:real^1. drop s % (h:real^M)`; `\s:real^1. drop s % (h:real^M)`;
                   `at (vec 0:real^1)`] HAS_DERIVATIVE_ADD) THEN
    REWRITE_TAC[HAS_DERIVATIVE_CONST; VECTOR_ADD_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
    REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC VECTOR_DERIVATIVE_UNIQUE_AT THEN
  MAP_EVERY EXISTS_TAC [`\s:real^1. (f:real^M->real^N)(p + drop s % h)`; `vec 0:real^1`] THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_PULSE_LINE_AFFINE_VDERIV = prove
 (`!(u:real^1->real^N) f0 f1 e.
     &0 < e /\ (!s. abs(drop s) < e ==> u s = f0 + drop s % f1)
     ==> (u has_vector_derivative f1) (at (vec 0))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_AT THEN
  EXISTS_TAC `\s:real^1. (f0:real^N) + drop s % f1` THEN EXISTS_TAC `e:real` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `s:real^1` THEN REWRITE_TAC[DIST_0; NORM_1] THEN STRIP_TAC THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[has_vector_derivative] THEN
    MP_TAC(ISPECL [`\s:real^1. f0:real^N`; `\h:real^1. vec 0:real^N`;
                   `\s:real^1. drop s % (f1:real^N)`; `\s:real^1. drop s % (f1:real^N)`;
                   `at (vec 0:real^1)`] HAS_DERIVATIVE_ADD) THEN
    REWRITE_TAC[HAS_DERIVATIVE_CONST; VECTOR_ADD_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
    REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC]);;
let NS_PF_PULSE_LNORM_SHIFT = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (p:real^(3,2)finite_sum) p'.
     fstcart p' = fstcart p
     ==> ns_lnorm c g us lab p' =
         ns_lnorm c g us lab p +
         (ns_vcoord c g lab (sndcart p') - ns_vcoord c g lab (sndcart p)) % ns_lnormd c g us lab p`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_lnorm; ns_lnormd; ns_pnormal; LET_DEF; LET_END_DEF] THEN
  SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_PF_PULSE_VCOORD_DIFF = prove
 (`!(c:ns69ctx) (g:ns69geo) lab p.
     sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab /\ ns_slot_system c g
     ==> (\p:real^(3,2)finite_sum. lift(ns_vcoord c g lab (sndcart p))) differentiable (at p)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
  EXISTS_TAC `{p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}` THEN
  ASM_SIMP_TAC[NS_PF_PULSE_PH_VCOORD_SMOOTH; IN_ELIM_THM] THEN
  MATCH_MP_TAC NS_PF_PULSE_PH_OPEN_SNDCART THEN REWRITE_TAC[NS_PF_PULSE_PH_ORECT_OPEN]);;

let NS_PF_PULSE_LINE_VT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (p:real^(3,2)finite_sum).
     ns_slot_system c g /\ sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab)
     ==> ?e. &0 < e /\
             !s. abs s < e
                 ==> sndcart(p + s % pastecart (vec 0) ns_vt) IN ns_orect c g (&2 * ns69g_r0 g) lab /\
                     fstcart(p + s % pastecart (vec 0) ns_vt) = fstcart p /\
                     ns_vcoord c g lab (sndcart(p + s % pastecart (vec 0) ns_vt)) =
                     ns_vcoord c g lab (sndcart p) + s * inv(ns_cfac (ns69_h c) (ns_lband lab))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                 `sndcart(p:real^(3,2)finite_sum)`] NS_PF_PULSE_PH_VCOORD_VT) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:real` THEN DISCH_TAC THEN
  REWRITE_TAC[FSTCART_ADD; SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL; FSTCART_PASTECART;
              SNDCART_PASTECART; VECTOR_MUL_RZERO; VECTOR_ADD_RID] THEN
  ASM_SIMP_TAC[real_div]);;

let NS_PF_PULSE_VCOORD_TDIR = prove
 (`!(c:ns69ctx) (g:ns69geo) lab p.
     ns_slot_system c g /\ sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab)
     ==> ns_tdir ns_vt (\p. lift(ns_vcoord c g lab (sndcart p))) p =
         lift(inv(ns_cfac (ns69_h c) (ns_lband lab)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\p:real^(3,2)finite_sum. lift(ns_vcoord c g lab (sndcart p))) differentiable (at p)`
  ASSUME_TAC THENL [MATCH_MP_TAC NS_PF_PULSE_VCOORD_DIFF THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_PULSE_TDIR_FRECHET] THEN
  MATCH_MP_TAC NS_PF_PULSE_DIR_VIA_LINE THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                 `p:real^(3,2)finite_sum`] NS_PF_PULSE_LINE_VT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC NS_PF_PULSE_LINE_AFFINE_VDERIV THEN
  MAP_EVERY EXISTS_TAC [`lift(ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum)))`; `e:real`] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `drop s`) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[LIFT_ADD; LIFT_CMUL] THEN
  REWRITE_TAC[GSYM LIFT_CMUL; REAL_MUL_SYM]);;

let NS_PF_PULSE_LNORM_TDIR = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab p.
     ns_slot_system c g /\ sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     ~(ns_cfac (ns69_h c) (ns_lband lab) = &0) /\
     ns_lnorm c g us lab differentiable (at p)
     ==> ns_cfac (ns69_h c) (ns_lband lab) % ns_tdir ns_vt (ns_lnorm c g us lab) p =
         ns_lnormd c g us lab p`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_PF_PULSE_TDIR_FRECHET] THEN
  SUBGOAL_THEN
   `frechet_derivative (ns_lnorm c g us lab) (at p) (pastecart (vec 0) ns_vt) =
    inv(ns_cfac (ns69_h c) (ns_lband lab)) % ns_lnormd c g us lab p`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_DIR_VIA_LINE THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                   `p:real^(3,2)finite_sum`] NS_PF_PULSE_LINE_VT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC NS_PF_PULSE_LINE_AFFINE_VDERIV THEN
    MAP_EVERY EXISTS_TAC [`ns_lnorm c g us lab p`; `e:real`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `drop s`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                   `p:real^(3,2)finite_sum`; `(p:real^(3,2)finite_sum) + drop s % pastecart (vec 0) ns_vt`]
           NS_PF_PULSE_LNORM_SHIFT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[REAL_ARITH `(a + b) - a = b:real`; VECTOR_MUL_ASSOC];
    ASM_SIMP_TAC[VECTOR_MUL_ASSOC; REAL_MUL_RINV; VECTOR_MUL_LID]]);;
let NS_PF_PULSE_PHI_BASIS = prove
 (`!(c:ns69ctx) lab.
     ns_pf_pulse_phi c lab (basis(dimindex(:(3,2)finite_sum) + 1)) =
     ns_cfac (ns69_h c) (ns_lband lab) % pastecart (vec 0) ns_vt /\
     !i. 1 <= i /\ i <= dimindex(:(3,2)finite_sum)
         ==> ns_pf_pulse_phi c lab (basis i) = basis i`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_pulse_phi] THEN CONJ_TAC THENL
   [MP_TAC(INST_TYPE [`:(3,2)finite_sum`,`:M`; `:1`,`:N`] (ISPEC `1` TEXT_BASIS_HIGH)) THEN
    REWRITE_TAC[DIMINDEX_1; LE_REFL] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[TEXT_BASIS_1_LIFT; LIFT_DROP; REAL_MUL_RID; FSTCART_VEC; SNDCART_VEC;
                    VECTOR_ADD_LID; GSYM PASTECART_CMUL; VECTOR_MUL_RZERO];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MP_TAC(INST_TYPE [`:(3,2)finite_sum`,`:M`; `:1`,`:N`] (ISPEC `i:num` TEXT_BASIS_LOW)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[DROP_VEC; REAL_MUL_RZERO; VECTOR_MUL_LZERO; VECTOR_ADD_RID; PASTECART_FST_SND]]);;

let NS_PF_PULSE_PHI_PARTIAL = prove
 (`!(c:ns69ctx) lab (F0:real^(3,2)finite_sum->real^N) y.
     F0 differentiable (at (ns_pf_pulse_phi c lab y))
     ==> partial_derivative (dimindex(:(3,2)finite_sum) + 1) (\y. F0(ns_pf_pulse_phi c lab y)) y =
         ns_cfac (ns69_h c) (ns_lband lab) % ns_tdir ns_vt F0 (ns_pf_pulse_phi c lab y) /\
         !i. 1 <= i /\ i <= dimindex(:(3,2)finite_sum)
             ==> partial_derivative i (\y. F0(ns_pf_pulse_phi c lab y)) y =
                 partial_derivative i F0 (ns_pf_pulse_phi c lab y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\y. (F0:real^(3,2)finite_sum->real^N)(ns_pf_pulse_phi c lab y)) = F0 o ns_pf_pulse_phi c lab`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. partial_derivative i ((F0:real^(3,2)finite_sum->real^N) o ns_pf_pulse_phi c lab) y =
                    frechet_derivative F0 (at (ns_pf_pulse_phi c lab y)) (ns_pf_pulse_phi c lab (basis i))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`i:num`; `ns_pf_pulse_phi c lab`; `F0:real^(3,2)finite_sum->real^N`;
                   `y:real^((3,2)finite_sum,1)finite_sum`] PARTIAL_DERIVATIVE_CHAIN) THEN
    ASM_SIMP_TAC[DIFFERENTIABLE_LINEAR; NS_PF_PULSE_PHI_LINEAR; PARTIAL_DERIVATIVE_LINEAR];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[NS_PF_PULSE_PHI_BASIS] THEN
    ASM_SIMP_TAC[NS_PF_PULSE_TDIR_FRECHET] THEN
    MATCH_MP_TAC LINEAR_CMUL THEN MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[];
    SIMP_TAC[NS_PF_PULSE_PHI_BASIS; partial_derivative]]);;
let NS_PF_PULSE_PSI_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     ns_slot_system c g
     ==> smooth_map_on {p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}
                       (ns_pf_pulse_psi c g lab)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `O = {p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}` THEN
  SUBGOAL_THEN `open(O:real^(3,2)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "O" THEN MATCH_MP_TAC NS_PF_PULSE_PH_OPEN_SNDCART THEN
    REWRITE_TAC[NS_PF_PULSE_PH_ORECT_OPEN];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on O (\p:real^(3,2)finite_sum. lift(ns_vcoord c g lab (sndcart p)))`
  ASSUME_TAC THENL [EXPAND_TAC "O" THEN ASM_SIMP_TAC[NS_PF_PULSE_PH_VCOORD_SMOOTH]; ALL_TAC] THEN
  REWRITE_TAC[ETA_AX; GSYM(REWRITE_CONV[FUN_EQ_THM] `ns_pf_pulse_psi c g lab = \p. ns_pf_pulse_psi c g lab p`)] THEN
  SUBGOAL_THEN
   `ns_pf_pulse_psi c g lab =
    \p:real^(3,2)finite_sum.
      pastecart (pastecart (fstcart p)
                           (sndcart p - drop(lift(ns_cfac (ns69_h c) (ns_lband lab) *
                                                  ns_vcoord c g lab (sndcart p))) % ns_vt))
                (lift(ns_vcoord c g lab (sndcart p)))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_pf_pulse_psi; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_PH_SMOOTH_LINEAR THEN ASM_REWRITE_TAC[LINEAR_FSTCART; ETA_AX];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_PULSE_PH_SMOOTH_LINEAR THEN ASM_REWRITE_TAC[LINEAR_SNDCART; ETA_AX];
      MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
      MATCH_MP_TAC NS_PF_PULSE_PH_SM_MUL THEN ASM_REWRITE_TAC[NS_PF_PULSE_PH_SM_CONST]]]);;

let NS_PF_PULSE_PSI_LINE = prove
 (`!(c:ns69ctx) (g:ns69geo) lab p.
     ns_slot_system c g /\ sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     ~(ns_cfac (ns69_h c) (ns_lband lab) = &0)
     ==> ?e. &0 < e /\
             !s. abs s < e
                 ==> ns_pf_pulse_psi c g lab (p + s % pastecart (vec 0) ns_vt) =
                     ns_pf_pulse_psi c g lab p +
                     s % (inv(ns_cfac (ns69_h c) (ns_lband lab)) %
                          basis(dimindex(:(3,2)finite_sum) + 1))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                 `p:real^(3,2)finite_sum`] NS_PF_PULSE_LINE_VT) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:real` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `s:real`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(INST_TYPE [`:(3,2)finite_sum`,`:M`; `:1`,`:N`] (ISPEC `1` TEXT_BASIS_HIGH)) THEN
  REWRITE_TAC[DIMINDEX_1; LE_REFL] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pf_pulse_psi] THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV o RAND_CONV o RAND_CONV) [GSYM PASTECART_FST_SND] THEN
  ASM_REWRITE_TAC[TEXT_BASIS_1_LIFT; GSYM PASTECART_CMUL; PASTECART_ADD; VECTOR_MUL_RZERO;
                  PASTECART_INJ; VECTOR_ADD_RID] THEN
  REWRITE_TAC[SNDCART_ADD; SNDCART_CMUL; SNDCART_PASTECART] THEN
  REWRITE_TAC[GSYM LIFT_CMUL; GSYM LIFT_ADD; REAL_MUL_RID] THEN
  SUBGOAL_THEN
   `ns_cfac (ns69_h c) (ns_lband lab) *
    (ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum)) + s * inv(ns_cfac (ns69_h c) (ns_lband lab))) =
    ns_cfac (ns69_h c) (ns_lband lab) * ns_vcoord c g lab (sndcart p) + s`
  SUBST1_TAC THENL
   [UNDISCH_TAC `~(ns_cfac (ns69_h c) (ns_lband lab) = &0)` THEN CONV_TAC REAL_FIELD;
    VECTOR_ARITH_TAC]);;
let NS_PF_PULSE_AFFINE_LINE_VDERIV = prove
 (`!(a:real^M) (k:real^M). ((\s:real^1. a + drop s % k) has_vector_derivative k) (at (vec 0))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC NS_PF_PULSE_LINE_AFFINE_VDERIV THEN
  MAP_EVERY EXISTS_TAC [`a:real^M`; `&1`] THEN REWRITE_TAC[REAL_LT_01]);;

let NS_PF_PULSE_PSI_TDIR = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (th:real^((3,2)finite_sum,1)finite_sum->real^N) p.
     ns_slot_system c g /\ sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     ~(ns_cfac (ns69_h c) (ns_lband lab) = &0) /\
     th differentiable (at (ns_pf_pulse_psi c g lab p))
     ==> ns_tdir ns_vt (\p. th(ns_pf_pulse_psi c g lab p)) p =
         inv(ns_cfac (ns69_h c) (ns_lband lab)) %
         partial_derivative (dimindex(:(3,2)finite_sum) + 1) th (ns_pf_pulse_psi c g lab p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_pf_pulse_psi c g lab differentiable (at (p:real^(3,2)finite_sum))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `{p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}` THEN
    ASM_SIMP_TAC[NS_PF_PULSE_PSI_SMOOTH; IN_ELIM_THM] THEN
    MATCH_MP_TAC NS_PF_PULSE_PH_OPEN_SNDCART THEN REWRITE_TAC[NS_PF_PULSE_PH_ORECT_OPEN];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\p. (th:real^((3,2)finite_sum,1)finite_sum->real^N)(ns_pf_pulse_psi c g lab p))
                differentiable (at p)` ASSUME_TAC THENL
   [SUBGOAL_THEN `(\p. (th:real^((3,2)finite_sum,1)finite_sum->real^N)(ns_pf_pulse_psi c g lab p)) =
                  th o ns_pf_pulse_psi c g lab` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_PULSE_TDIR_FRECHET] THEN
  MATCH_MP_TAC NS_PF_PULSE_DIR_VIA_LINE THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                 `p:real^(3,2)finite_sum`] NS_PF_PULSE_PSI_LINE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `k = inv(ns_cfac (ns69_h c) (ns_lband lab)) %
                  basis(dimindex(:(3,2)finite_sum) + 1):real^((3,2)finite_sum,1)finite_sum` THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_TRANSFORM_AT THEN
  EXISTS_TAC `\s:real^1. (th:real^((3,2)finite_sum,1)finite_sum->real^N)
                           (ns_pf_pulse_psi c g lab p + drop s % k)` THEN
  EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `s:real^1` THEN REWRITE_TAC[DIST_0; NORM_1] THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\s:real^1. ns_pf_pulse_psi c g lab p + drop s % (k:real^((3,2)finite_sum,1)finite_sum)`;
                 `k:real^((3,2)finite_sum,1)finite_sum`;
                 `th:real^((3,2)finite_sum,1)finite_sum->real^N`; `vec 0:real^1`]
         NS_PF_PULSE_VDERIV_CHAIN) THEN
  REWRITE_TAC[NS_PF_PULSE_AFFINE_LINE_VDERIV; DROP_VEC; VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `frechet_derivative (th:real^((3,2)finite_sum,1)finite_sum->real^N) (at (ns_pf_pulse_psi c g lab p)) k =
    inv(ns_cfac (ns69_h c) (ns_lband lab)) %
    partial_derivative (dimindex(:(3,2)finite_sum) + 1) th (ns_pf_pulse_psi c g lab p)`
  SUBST1_TAC THENL
   [EXPAND_TAC "k" THEN REWRITE_TAC[partial_derivative] THEN
    MATCH_MP_TAC LINEAR_CMUL THEN MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[]]);;
let ns_pf_pulse_bf = new_definition
 `ns_pf_pulse_bf (n:real^3) mu =
    vector[vector[n$2 pow 2 + n$3 pow 2; n$2 pow 2 + n$3 pow 2];
           vector[--(n$1 * n$2) + mu * n$3; --(n$1 * n$2) - mu * n$3];
           vector[--(n$1 * n$3) - mu * n$2; --(n$1 * n$3) + mu * n$2]]:real^2^3`;;

let NS_PF_PULSE_BF_SPAN = prove
 (`!(n:real^3) mu (u:real^3).
     ~(n$2 pow 2 + n$3 pow 2 = &0) /\ ~(mu = &0) /\ n dot u = &0
     ==> u = ns_pf_pulse_bf n mu **
             vector[(u$1 / (n$2 pow 2 + n$3 pow 2) +
                     (n$3 * u$2 - n$2 * u$3) / (mu * (n$2 pow 2 + n$3 pow 2))) / &2;
                    (u$1 / (n$2 pow 2 + n$3 pow 2) -
                     (n$3 * u$2 - n$2 * u$3) / (mu * (n$2 pow 2 + n$3 pow 2))) / &2]`,
  REPEAT GEN_TAC THEN REWRITE_TAC[DOT_3] THEN STRIP_TAC THEN
  SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; ns_pf_pulse_bf; matrix_vector_mul; LAMBDA_BETA;
           DIMINDEX_2; SUM_2; VECTOR_2; VECTOR_3; ARITH] THEN
  REPEAT CONJ_TAC THEN POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN CONV_TAC REAL_FIELD);;

let NS_PF_PULSE_BF_PROJ = prove
 (`!(n:real^3) mu (Bl:real^3^2) (u:real^3).
     ~(n$2 pow 2 + n$3 pow 2 = &0) /\ ~(mu = &0) /\ Bl ** ns_pf_pulse_bf n mu = mat 1 /\
     n dot u = &0
     ==> ns_pf_pulse_bf n mu ** (Bl ** u) = u`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`n:real^3`; `mu:real`; `u:real^3`] NS_PF_PULSE_BF_SPAN) THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `w = vector[((u:real^3)$1 / ((n:real^3)$2 pow 2 + n$3 pow 2) +
                          (n$3 * u$2 - n$2 * u$3) / (mu * (n$2 pow 2 + n$3 pow 2))) / &2;
                         (u$1 / (n$2 pow 2 + n$3 pow 2) -
                          (n$3 * u$2 - n$2 * u$3) / (mu * (n$2 pow 2 + n$3 pow 2))) / &2]:real^2` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(Bl:real^3^2) ** (u:real^3) = w` SUBST1_TAC THENL
   [FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [th]) THEN
    ASM_REWRITE_TAC[MATRIX_VECTOR_MUL_ASSOC; MATRIX_VECTOR_MUL_LID];
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC RAND_CONV [th]) THEN REFL_TAC]);;

let NS_PF_PULSE_BF_NORMAL = prove
 (`!(n:real^3) mu. transp(ns_pf_pulse_bf n mu) ** n = vec 0`,
  SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; ns_pf_pulse_bf; matrix_vector_mul; transp; LAMBDA_BETA;
           DIMINDEX_3; SUM_3; VECTOR_2; VECTOR_3; VEC_COMPONENT; ARITH] THEN
  REPEAT GEN_TAC THEN CONJ_TAC THEN REAL_ARITH_TAC);;
let NS_PF_PULSE_PARTIAL_MATVEC = prove
 (`!(U:real^P->bool) (M:real^P->real^N^Q) (z:real^P->real^N) k y.
     open U /\ y IN U /\ (!i j. smooth_map_on U (\y. lift(M y$i$j))) /\ smooth_map_on U z
     ==> partial_derivative k (\y. M y ** z y) y =
         (lambda i j. drop(partial_derivative k (\y. lift(M y$i$j)) y)) ** z y +
         M y ** partial_derivative k z y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!j. (\y. column j ((M:real^P->real^N^Q) y)) differentiable (at y)` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `U:real^P->bool` THEN
    ASM_SIMP_TAC[NS_PF_PULSE_COLUMN_SMOOTH];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. (\y. lift((z:real^P->real^N) y$j)) differentiable (at y)` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `U:real^P->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COMPONENT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z:real^P->real^N) differentiable (at y)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `U:real^P->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i j. (\y. lift((M:real^P->real^N^Q) y$i$j)) differentiable (at y)` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `U:real^P->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[NS_PF_PULSE_MATVEC_COLUMNS] THEN
  MP_TAC(ISPECL [`k:num`; `\j (y:real^P). drop(lift((z:real^P->real^N) y$j)) % column j ((M:real^P->real^N^Q) y)`;
                 `1..dimindex(:N)`; `y:real^P`] PARTIAL_DERIVATIVE_VSUM) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[FINITE_NUMSEG] THEN X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC DIFFERENTIABLE_MUL_AT THEN REWRITE_TAC[o_DEF; LIFT_DROP] THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM VSUM_ADD_NUMSEG] THEN MATCH_MP_TAC VSUM_EQ_NUMSEG THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`k:num`; `\y. lift((z:real^P->real^N) y$j)`;
                 `\y. column j ((M:real^P->real^N^Q) y)`; `y:real^P`] PARTIAL_DERIVATIVE_MUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`k:num`; `j:num`; `z:real^P->real^N`; `y:real^P`] PARTIAL_DERIVATIVE_COMPONENT) THEN
  ASM_REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `partial_derivative k (\y. column j ((M:real^P->real^N^Q) y)) y =
    column j ((lambda i j. drop(partial_derivative k (\y. lift(M y$i$j)) y)):real^N^Q)`
  SUBST1_TAC THENL
   [REWRITE_TAC[CART_EQ] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:num`; `i:num`; `\y. column j ((M:real^P->real^N^Q) y)`; `y:real^P`]
           PARTIAL_DERIVATIVE_COMPONENT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o AP_TERM `drop`) THEN
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[column; LAMBDA_BETA];
    ALL_TAC] THEN
  REWRITE_TAC[LIFT_DROP] THEN VECTOR_ARITH_TAC);;
let NS_PF_PULSE_DOT_ZERO_TDIR = prove
 (`!(U:real^(3,2)finite_sum->bool) (nn:real^(3,2)finite_sum->real^N) bb (v:real^2) p.
     open U /\ p IN U /\ smooth_map_on U nn /\ smooth_map_on U bb /\
     (!q. q IN U ==> nn q dot bb q = &0)
     ==> ns_tdir v nn p dot bb p + nn p dot ns_tdir v bb p = &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i. (nn:real^(3,2)finite_sum->real^N) p dot partial_derivative i bb p +
        partial_derivative i nn p dot bb p = &0`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`\x y:real^N. lift(x dot y)`; `U:real^(3,2)finite_sum->bool`;
                   `nn:real^(3,2)finite_sum->real^N`; `bb:real^(3,2)finite_sum->real^N`; `i:num`]
           NS_PF_CLASSES_PARTIAL_BILINEAR_OPEN) THEN
    ASM_REWRITE_TAC[BILINEAR_DOT] THEN DISCH_THEN(MP_TAC o SPEC `p:real^(3,2)finite_sum`) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `partial_derivative i (\y. lift((nn:real^(3,2)finite_sum->real^N) y dot bb y)) p =
      partial_derivative i (\y:real^(3,2)finite_sum. vec 0:real^1) p`
    SUBST1_TAC THENL
     [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `U:real^(3,2)finite_sum->bool` THEN
      ASM_SIMP_TAC[LIFT_NUM];
      ALL_TAC] THEN
    REWRITE_TAC[PARTIAL_DERIVATIVE_CONST; GSYM LIFT_ADD; GSYM LIFT_NUM; LIFT_EQ] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_tdir; DOT_LADD; DOT_RADD; DOT_LMUL; DOT_RMUL] THEN
  FIRST_ASSUM(MP_TAC o SPEC `4`) THEN FIRST_X_ASSUM(MP_TAC o SPEC `5`) THEN
  CONV_TAC REAL_RING);;

let NS_PF_PULSE_TDIR_COMPONENT = prove
 (`!(v:real^2) (G:real^(3,2)finite_sum->real^N) p i.
     G differentiable (at p)
     ==> ns_tdir v (\q. lift(G q$i)) p = lift(ns_tdir v G p$i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_tdir] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_COMPONENT] THEN
  REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; LIFT_ADD; LIFT_CMUL]);;
let ns_pf_pulse_mu = new_definition
 `ns_pf_pulse_mu (c:ns69ctx) (g:ns69geo) us lab (p:real^(3,2)finite_sum) =
    ns_lBs c g us lab * ns_lc0 c g lab *
    sqrt(&1 + ns_lslope c g us lab (ns_vcoord c g lab (sndcart p)) pow 2)`;;

let ns_pf_pulse_bp = new_definition
 `ns_pf_pulse_bp (c:ns69ctx) (lab:num#(int#int#int)#bool)
                 (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) p =
    (lambda i j. ns_cfac (ns69_h c) (ns_lband lab) *
                 ns_tdir ns_vt (\q. lift(Bf lab q$i$j)) p$1):real^2^3`;;

let ns_pf_pulse_A = new_definition
 `ns_pf_pulse_A (c:ns69ctx) (g:ns69geo) us lab (p:real^(3,2)finite_sum) =
    ns_Amat (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p))
            (ns_lnorm c g us lab p) (ns_lnormd c g us lab p)`;;

let NS_PF_PULSE_STRONG_LABEL = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E lab.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ lab IN ns_labels c g
     ==> ~(ns_lp c g us lab = &0) /\
         c1 <= ns_llam0 c g lab /\ ns_llam0 c g lab <= C /\
         c1 <= ns_lBs c g us lab /\ ns_lBs c g us lab <= C /\
         smooth_map_on (ns_cdom (ns69_h c)) (lift o ns_bF c (ns_lband lab)) /\
         smooth_map_on (ns_cdom (ns69_h c)) (lift o ns_bG c (ns_lband lab)) /\
         smooth_map_on (ns_Edom c g lab) (ns_lnorm c g us lab) /\
         smooth_map_on (ns_Edom c g lab) (ns_lnormd c g us lab) /\
         (!i j. smooth_map_on (ns_Edom c g lab) (\p. lift(Bf lab p$i$j)) /\
                smooth_map_on (ns_Edom c g lab) (\p. lift(Bl lab p$i$j)) /\
                smooth_map_on (ns_Edom c g lab) (\p. lift(E lab p$i$j))) /\
         (!p. p IN ns_Edom c g lab
              ==> Bf lab p = ns_pf_pulse_bf (ns_lnorm c g us lab p) (ns_pf_pulse_mu c g us lab p) /\
                  transp(Bf lab p) ** ns_lnorm c g us lab p = vec 0 /\
                  Bl lab p ** Bf lab p = mat 1 /\
                  Bl lab p ** (ns_pf_pulse_A c g us lab p ** Bf lab p - ns_pf_pulse_bp c lab Bf p) =
                  ns_pf_pulse_lam c g us lab (ns_vcoord c g lab (sndcart p)) + E lab p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_pulse_strong] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (MP_TAC o SPEC `lab:num#(int#int#int)#bool`) (K ALL_TAC))
             ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `p:real^(3,2)finite_sum` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[LET_DEF; LET_END_DEF; ns_pf_pulse_bf; ns_pf_pulse_mu; ns_pf_pulse_A;
                  ns_pf_pulse_bp; ns_pf_pulse_lam] THEN
  SIMP_TAC[]);;
let NS_PF_PULSE_FRAME_NONDEG = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E lab p.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ lab IN ns_labels c g /\ &0 < c1 /\
     p IN ns_Edom c g lab
     ==> ~(ns_lnorm c g us lab p$2 pow 2 + ns_lnorm c g us lab p$3 pow 2 = &0) /\
         ~(ns_pf_pulse_mu c g us lab p = &0) /\
         ~(ns_lnorm c g us lab p dot ns_lnorm c g us lab p = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PULSE_STRONG_LABEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (fstcart(p:real^(3,2)finite_sum))$1` ASSUME_TAC THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_Edom c g lab` THEN
    SIMP_TAC[ns_Edom; ns_ldom; ns_cdom; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ns_lnorm c g us lab p$2 = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_lnorm; ns_pnormal; VECTOR_3] THEN
    ASM_SIMP_TAC[REAL_DIV_EQ_0; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 < a /\ &0 <= b ==> ~(a + b = &0)`) THEN
    ASM_SIMP_TAC[REAL_POW_2; REAL_LT_SQUARE; REAL_LE_SQUARE];
    REWRITE_TAC[ns_pf_pulse_mu; REAL_ENTIRE; DE_MORGAN_THM] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      REWRITE_TAC[ns_lc0; REAL_DIV_EQ_0; DE_MORGAN_THM] THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_TAC THEN
      UNDISCH_TAC `c1 <= ns_llam0 c g lab` THEN
      ASM_REWRITE_TAC[ns_llam0; REAL_NEG_0; REAL_MUL_LZERO; SQRT_0] THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC SQRT_POS_LT THEN
      MP_TAC(SPEC `ns_lslope c g us lab (ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum)))`
             REAL_LE_POW_2) THEN REAL_ARITH_TAC];
    REWRITE_TAC[DOT_3] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ &0 < b /\ &0 <= c ==> ~(a + b + c = &0)`) THEN
    ASM_SIMP_TAC[REAL_LE_SQUARE; REAL_LT_SQUARE]]);;
let NS_PF_PULSE_TRANSP_COLUMN = prove
 (`!(B:real^N^M) (x:real^M) j. 1 <= j /\ j <= dimindex(:N) ==> (transp B ** x)$j = column j B dot x`,
  SIMP_TAC[matrix_vector_mul; transp; column; LAMBDA_BETA; dot] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_EQ_NUMSEG THEN SIMP_TAC[LAMBDA_BETA] THEN REAL_ARITH_TAC);;

let NS_PF_PULSE_DOT_MATVEC = prove
 (`!(B:real^N^M) (x:real^M) (z:real^N).
     x dot (B ** z) = sum(1..dimindex(:N)) (\j. z$j * (x dot column j B))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NS_PF_PULSE_MATVEC_COLUMNS; LIFT_DROP] THEN
  SIMP_TAC[DOT_RSUM; FINITE_NUMSEG; DOT_RMUL]);;

let NS_PF_PULSE_BPRIME_NORMAL = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E lab p (z:real^2).
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ lab IN ns_labels c g /\
     ns_slot_system c g /\ open(ns_Edom c g lab) /\ p IN ns_Edom c g lab /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     ~(ns_cfac (ns69_h c) (ns_lband lab) = &0)
     ==> ns_lnorm c g us lab p dot (ns_pf_pulse_bp c lab Bf p ** z) =
         --(ns_lnormd c g us lab p dot (Bf lab p ** z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PULSE_STRONG_LABEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `sndcart(p:real^(3,2)finite_sum) IN ns_orect c g (&2 * ns69g_r0 g) lab` ASSUME_TAC THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_Edom c g lab` THEN SIMP_TAC[ns_Edom; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. smooth_map_on (ns_Edom c g lab)
                      (\q. column j ((Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab q))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_PULSE_COLUMN_SMOOTH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. 1 <= j /\ j <= 2
        ==> ns_lnormd c g us lab p dot column j ((Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab p) +
            ns_lnorm c g us lab p dot column j (ns_pf_pulse_bp c lab Bf p) = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ns_Edom c g lab`; `ns_lnorm c g us lab`;
                   `\q. column j ((Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab q)`;
                   `ns_vt`; `p:real^(3,2)finite_sum`] NS_PF_PULSE_DOT_ZERO_TDIR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
      REWRITE_TAC[] THEN ONCE_REWRITE_TAC[DOT_SYM] THEN
      MP_TAC(ISPECL [`(Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab q`;
                     `ns_lnorm c g us lab q`; `j:num`] NS_PF_PULSE_TRANSP_COLUMN) THEN
      ASM_SIMP_TAC[DIMINDEX_2; VEC_COMPONENT];
      ALL_TAC] THEN
    SUBGOAL_THEN `column j (ns_pf_pulse_bp c lab Bf p) =
                  ns_cfac (ns69_h c) (ns_lband lab) %
                  ns_tdir ns_vt (\q. column j ((Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab q)) p`
    SUBST1_TAC THENL
     [REWRITE_TAC[CART_EQ; DIMINDEX_3] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
      SUBGOAL_THEN
       `column j (ns_pf_pulse_bp c lab Bf p)$i =
        ns_cfac (ns69_h c) (ns_lband lab) *
        drop(ns_tdir ns_vt (\q. lift((Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab q$i$j)) p)`
      SUBST1_TAC THENL
       [ASM_SIMP_TAC[column; ns_pf_pulse_bp; LAMBDA_BETA; DIMINDEX_2; DIMINDEX_3; drop];
        ALL_TAC] THEN
      REWRITE_TAC[VECTOR_MUL_COMPONENT] THEN AP_TERM_TAC THEN
      MP_TAC(ISPECL [`ns_vt`; `\q. column j ((Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab q)`;
                     `p:real^(3,2)finite_sum`; `i:num`] NS_PF_PULSE_TDIR_COMPONENT) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_Edom c g lab` THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN
       `(\q. lift(column j ((Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab q)$i)) =
        (\q. lift(Bf lab q$i$j))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; column] THEN ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_3]; ALL_TAC] THEN
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LIFT_DROP];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                   `p:real^(3,2)finite_sum`] NS_PF_PULSE_LNORM_TDIR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `ns_Edom c g lab` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[DOT_LMUL; DOT_RMUL] THEN REWRITE_TAC[] THEN
    DISCH_TAC THEN ASM_REWRITE_TAC[GSYM REAL_ADD_LDISTRIB; REAL_MUL_RZERO];
    ALL_TAC] THEN
  REWRITE_TAC[NS_PF_PULSE_DOT_MATVEC; DIMINDEX_2; SUM_2] THEN
  FIRST_ASSUM(MP_TAC o SPEC `1`) THEN FIRST_X_ASSUM(MP_TAC o SPEC `2`) THEN
  REWRITE_TAC[ARITH] THEN CONV_TAC REAL_RING);;
let NS_PF_PULSE_FRAME_ALG = prove
 (`!(n:real^3) mu (Bf:real^2^3) (Bl:real^3^2) (Am:real^3^3) (Bp:real^2^3) (Lm:real^2^2)
    (Em:real^2^2) (z:real^2) (Q:real^3) d.
     ~(n$2 pow 2 + n$3 pow 2 = &0) /\ ~(mu = &0) /\ Bf = ns_pf_pulse_bf n mu /\
     transp Bf ** n = vec 0 /\ Bl ** Bf = mat 1 /\ Bl ** (Am ** Bf - Bp) = Lm + Em /\
     n dot ((Am ** Bf - Bp) ** z) = &0 /\ n dot Q = &0
     ==> Bp ** z + Bf ** ((Lm + Em - d %% mat 1) ** z - Bl ** Q) =
         Am ** (Bf ** z) - d % (Bf ** z) - Q /\
         n dot (Bf ** z) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[GSYM DOT_LMUL_MATRIX; VECTOR_MATRIX_MUL_TRANSP] THEN
    ASM_REWRITE_TAC[DOT_LZERO]] THEN
  SUBGOAL_THEN `((Lm:real^2^2) + (Em:real^2^2) - d %% mat 1) ** (z:real^2) = (Bl:real^3^2) ** (((Am:real^3^3) ** (Bf:real^2^3) - (Bp:real^2^3)) ** z) - d % z`
  SUBST1_TAC THENL
   [REWRITE_TAC[MATRIX_VECTOR_MUL_ASSOC] THEN
    REWRITE_TAC[ASSUME `(Bl:real^3^2) ** ((Am:real^3^3) ** (Bf:real^2^3) - (Bp:real^2^3)) =
                        (Lm:real^2^2) + (Em:real^2^2)`] THEN
    REWRITE_TAC[MATRIX_VECTOR_MUL_ADD_RDISTRIB; MATRIX_VECTOR_MUL_SUB_RDISTRIB;
                MATRIX_VECTOR_LMUL; MATRIX_VECTOR_MUL_LID] THEN
    VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[MATRIX_VECTOR_MUL_SUB_LDISTRIB; MATRIX_VECTOR_MUL_RMUL] THEN
  SUBGOAL_THEN `(Bf:real^2^3) ** (Bl:real^3^2) ** (((Am:real^3^3) ** Bf - (Bp:real^2^3)) ** (z:real^2)) = (Am ** Bf - Bp) ** z` SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) && lhs(concl th) = `Bf:real^2^3`)) THEN
    MATCH_MP_TAC NS_PF_PULSE_BF_PROJ THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Bf:real^2^3) ** (Bl:real^3^2) ** (Q:real^3) = Q` SUBST1_TAC THENL
   [FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> is_eq(concl th) && lhs(concl th) = `Bf:real^2^3`)) THEN
    MATCH_MP_TAC NS_PF_PULSE_BF_PROJ THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[MATRIX_VECTOR_MUL_SUB_RDISTRIB; GSYM MATRIX_VECTOR_MUL_ASSOC] THEN
  VECTOR_ARITH_TAC);;
let NS_PF_PULSE_THETA_ODE = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E lab mm
    (z:real^((3,2)finite_sum,1)finite_sum->real^2) (Q:real^3) y.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ lab IN ns_labels c g /\ &0 < c1 /\
     ns_slot_system c g /\ open(ns_Edom c g lab) /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     ~(ns_cfac (ns69_h c) (ns_lband lab) = &0) /\
     y IN ns_pf_pulse_W c g lab /\ smooth_map_on (ns_pf_pulse_W c g lab) z /\
     partial_derivative (dimindex(:(3,2)finite_sum) + 1) z y =
       ns_pf_pulse_M2 c g us E lab mm y ** z y - Bl lab (ns_pf_pulse_phi c lab y) ** Q /\
     ns_lnorm c g us lab (ns_pf_pulse_phi c lab y) dot Q = &0 /\
     ns_vcoord c g lab (sndcart(ns_pf_pulse_phi c lab y)) = drop(sndcart y)
     ==> partial_derivative (dimindex(:(3,2)finite_sum) + 1)
           (\y. Bf lab (ns_pf_pulse_phi c lab y) ** z y) y =
         ns_pf_pulse_A c g us lab (ns_pf_pulse_phi c lab y) **
           (Bf lab (ns_pf_pulse_phi c lab y) ** z y) -
         (mm * ns_ldamp c g us lab (ns_pf_pulse_phi c lab y)) %
           (Bf lab (ns_pf_pulse_phi c lab y) ** z y) - Q /\
         ns_lnorm c g us lab (ns_pf_pulse_phi c lab y) dot
           (Bf lab (ns_pf_pulse_phi c lab y) ** z y) = &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "str") (CONJUNCTS_THEN2 (LABEL_TAC "lab")
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "zode")
   (CONJUNCTS_THEN2 (LABEL_TAC "nQ") (LABEL_TAC "base")))))))))))) THEN
  ABBREV_TAC `p = ns_pf_pulse_phi c lab (y:real^((3,2)finite_sum,1)finite_sum)` THEN
  SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_Edom c g lab` ASSUME_TAC THENL
   [UNDISCH_TAC `(y:real^((3,2)finite_sum,1)finite_sum) IN ns_pf_pulse_W c g lab` THEN
    REWRITE_TAC[ns_pf_pulse_W; IN_ELIM_THM] THEN DISCH_THEN(MP_TAC o SPEC `vec 1:real^1`) THEN
    REWRITE_TAC[IN_INTERVAL_1; DROP_VEC; REAL_LE_REFL; REAL_POS; REAL_MUL_LID; LIFT_DROP;
                PASTECART_FST_SND] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PULSE_STRONG_LABEL) THEN
  ANTS_TAC THENL [USE_THEN "str" (fun th -> USE_THEN "lab" (fun th' -> REWRITE_TAC[th; th'])); ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (LABEL_TAC "sm3") (LABEL_TAC "atp"))))))))))) THEN
  SUBGOAL_THEN `open(ns_pf_pulse_W c g lab)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_W_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i j. smooth_map_on (ns_pf_pulse_W c g lab)
            (\y. lift((Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab
                        (ns_pf_pulse_phi c lab y)$i$j))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                   `ns_pf_pulse_W c g lab`;
                   `\p. lift((Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab p$i$j)`]
           NS_PF_PULSE_COMPOSE_PHI_SMOOTH) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ns_pf_pulse_W; IN_ELIM_THM] THEN
    X_GEN_TAC `y':real^((3,2)finite_sum,1)finite_sum` THEN
    DISCH_THEN(MP_TAC o SPEC `vec 1:real^1`) THEN
    REWRITE_TAC[IN_INTERVAL_1; DROP_VEC; REAL_LE_REFL; REAL_POS; REAL_MUL_LID; LIFT_DROP;
                PASTECART_FST_SND];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_pf_pulse_W c g lab`;
                 `\y. (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab (ns_pf_pulse_phi c lab y)`;
                 `z:real^((3,2)finite_sum,1)finite_sum->real^2`;
                 `dimindex(:(3,2)finite_sum) + 1`; `y:real^((3,2)finite_sum,1)finite_sum`]
         NS_PF_PULSE_PARTIAL_MATVEC) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN
   `(lambda i j. drop(partial_derivative (dimindex(:(3,2)finite_sum) + 1)
                       (\y. lift((Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab
                                   (ns_pf_pulse_phi c lab y)$i$j)) y)):real^2^3 =
    ns_pf_pulse_bp c lab Bf p`
  SUBST1_TAC THENL
   [SIMP_TAC[CART_EQ; ns_pf_pulse_bp; LAMBDA_BETA] THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `lab:num#(int#int#int)#bool`;
                   `\p. lift((Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab p$i$i')`;
                   `y:real^((3,2)finite_sum,1)finite_sum`] NS_PF_PULSE_PHI_PARTIAL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `ns_Edom c g lab` THEN ASM_REWRITE_TAC[] THEN
      USE_THEN "sm3" (fun th -> REWRITE_TAC[th]);
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[DROP_CMUL; drop];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pf_pulse_M2; ASSUME `ns_pf_pulse_phi c lab y = p`] THEN
  USE_THEN "base" (fun th -> REWRITE_TAC[SYM(REWRITE_RULE[ASSUME `ns_pf_pulse_phi c lab y = p`] th)]) THEN
  USE_THEN "atp" (MP_TAC o SPEC `p:real^(3,2)finite_sum`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_PULSE_FRAME_NONDEG) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "str" (fun th -> USE_THEN "lab" (fun th' -> REWRITE_TAC[th; th']));
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`;
                 `(z:real^((3,2)finite_sum,1)finite_sum->real^2) y`] NS_PF_PULSE_BPRIME_NORMAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN USE_THEN "str" (fun th -> USE_THEN "lab" (fun th' -> REWRITE_TAC[th; th']));
    DISCH_TAC] THEN
  MATCH_MP_TAC NS_PF_PULSE_FRAME_ALG THEN
  EXISTS_TAC `ns_pf_pulse_mu c g us lab p` THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[MATRIX_VECTOR_MUL_SUB_RDISTRIB; GSYM MATRIX_VECTOR_MUL_ASSOC; DOT_RSUB] THEN
  ASM_REWRITE_TAC[ns_pf_pulse_A] THEN
  ASM_SIMP_TAC[NS_PF_PULSE_AMAT_NORMAL] THEN REAL_ARITH_TAC);;

(* ========================================================================= *)
(* Fragment f12: the barrier for the frame coordinates (Riccati cone) and   *)
(* the growth of the leading coordinate; the homogeneous pulses (HPULSE).   *)
(* ========================================================================= *)

let NS_PF_PULSE_FIRST_EXIT = prove
 (`!(F0:num->real->real) D (K:num->bool) L.
     FINITE K /\ &0 < L /\
     (!k w. k IN K /\ w IN real_interval[&0,L]
            ==> (F0 k has_real_derivative D k w) (atreal w within real_interval[&0,L])) /\
     (!k. k IN K ==> F0 k (&0) < &0) /\
     (!t k. &0 < t /\ t <= L /\ (!j w. j IN K /\ &0 <= w /\ w < t ==> F0 j w < &0) /\
            (!j. j IN K ==> F0 j t <= &0) /\ k IN K /\ F0 k t = &0
            ==> D k t < &0)
     ==> !k w. k IN K /\ w IN real_interval[&0,L] ==> F0 k w < &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!k. k IN K ==> (F0:num->real->real) k real_continuous_on real_interval[&0,L]`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN
    X_GEN_TAC `w:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_IMP_CONTINUOUS_WITHINREAL THEN
    EXISTS_TAC `(D:num->real->real) k w` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`k0:num`; `w0:real`] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
  ABBREV_TAC `S1 = {s:real^1 | s IN interval[lift(&0),lift L] /\
                                ?k. k IN K /\ &0 <= (F0:num->real->real) k (drop s)}` THEN
  ABBREV_TAC `S = IMAGE drop S1` THEN
  SUBGOAL_THEN `!w. w IN S <=> w IN real_interval[&0,L] /\ ?k. k IN K /\ &0 <= (F0:num->real->real) k w`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:real` THEN EXPAND_TAC "S" THEN EXPAND_TAC "S1" THEN
    REWRITE_TAC[IN_IMAGE; IN_ELIM_THM; IN_INTERVAL_1; IN_REAL_INTERVAL; LIFT_DROP] THEN
    MESON_TAC[LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `compact (IMAGE lift S)` ASSUME_TAC THENL
   [SUBGOAL_THEN `IMAGE lift S = S1` SUBST1_TAC THENL
     [EXPAND_TAC "S" THEN REWRITE_TAC[GSYM IMAGE_o; o_DEF; LIFT_DROP; IMAGE_ID]; ALL_TAC] THEN
    REWRITE_TAC[COMPACT_EQ_BOUNDED_CLOSED] THEN CONJ_TAC THENL
     [MATCH_MP_TAC BOUNDED_SUBSET THEN EXISTS_TAC `interval[lift(&0),lift L]` THEN
      REWRITE_TAC[BOUNDED_INTERVAL] THEN EXPAND_TAC "S1" THEN SET_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `S1 = UNIONS (IMAGE (\k. {s | s IN interval[lift(&0),lift L] /\
                               (lift o (F0:num->real->real) k o drop) s IN {x:real^1 | x$1 >= &0}}) K)`
    SUBST1_TAC THENL
     [EXPAND_TAC "S1" THEN
      REWRITE_TAC[UNIONS_IMAGE; EXTENSION; IN_ELIM_THM; o_THM; GSYM drop; LIFT_DROP; real_ge] THEN
      MESON_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC CLOSED_UNIONS THEN ASM_SIMP_TAC[FINITE_IMAGE; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `k:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC CONTINUOUS_CLOSED_PREIMAGE THEN
    REWRITE_TAC[CLOSED_INTERVAL; CLOSED_HALFSPACE_COMPONENT_GE] THEN
    REWRITE_TAC[ETA_AX; GSYM IMAGE_LIFT_REAL_INTERVAL; GSYM REAL_CONTINUOUS_ON] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `S:real->bool` COMPACT_ATTAINS_INF) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN
    EXISTS_TAC `w0:real` THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `k0:num` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `t:real` (CONJUNCTS_THEN2 MP_TAC (LABEL_TAC "min"))) THEN
  ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
  DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!j w. j IN K /\ &0 <= w /\ w < t ==> (F0:num->real->real) j w < &0` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    USE_THEN "min" (MP_TAC o SPEC `w:real`) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[IN_REAL_INTERVAL] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[]];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_LT_LE] THEN ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
    UNDISCH_TAC `&0 <= (F0:num->real->real) k (&0)` THEN
    REWRITE_TAC[REAL_NOT_LE] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. j IN K ==> (F0:num->real->real) j t <= &0` ASSUME_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(F0:num->real->real) j real_continuous (atreal t within real_interval[&0,L])`
    MP_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `j:num` o check (fun th -> can (find_term ((=) `real_continuous_on`)) (concl th))) THEN
      ASM_REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_REAL_INTERVAL];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_CONTINUOUS_WITHINREAL; REALLIM_WITHINREAL] THEN
    DISCH_THEN(MP_TAC o SPEC `(F0:num->real->real) j t`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `max (&0) (t - d / &2)`) THEN
    ANTS_TAC THENL [REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(F0:num->real->real) j (max (&0) (t - d / &2)) < &0` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(F0:num->real->real) k t = &0` ASSUME_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ x <= &0 ==> x = &0`) THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(D:num->real->real) k t < &0` MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[REAL_NOT_LT] THEN
  MATCH_MP_TAC REAL_DERIVATIVE_POS_RIGHT_MAXIMUM THEN
  MAP_EVERY EXISTS_TAC [`(F0:num->real->real) k`; `&0`; `t:real`; `t:real`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_WITHIN_SUBSET THEN EXISTS_TAC `real_interval[&0,L]` THEN
    ASM_SIMP_TAC[IN_REAL_INTERVAL; SUBSET_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `x:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    ASM_CASES_TAC `x:real = t` THEN ASM_REWRITE_TAC[REAL_LE_REFL] THEN
    MATCH_MP_TAC REAL_LT_IMP_LE THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC]);;
let NS_PF_PULSE_CONE_ARITH = prove
 (`!eps rho lam0 m11 m12 m21 m22 u1.
     &0 < eps /\ &0 < lam0 /\ rho * lam0 = &2 * eps /\ rho <= &1 / &4 /\ &0 < u1 /\
     abs m12 <= eps /\ abs m21 <= eps /\ &2 * lam0 - &2 * eps <= m11 - m22
     ==> (m21 * u1 + m22 * (rho * u1)) - rho * (m11 * u1 + m12 * (rho * u1)) < &0 /\
         (--(m21 * u1 + m22 * (--rho * u1))) - rho * (m11 * u1 + m12 * (--rho * u1)) < &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= rho` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`--rho:real`; `lam0:real`] REAL_LT_MUL) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `m21 - rho * (m11 - m22) - rho pow 2 * m12 < &0 /\
                --m21 - rho * (m11 - m22) + rho pow 2 * m12 < &0`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `rho * (&2 * lam0 - &2 * eps) <= rho * (m11 - m22)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `abs(rho pow 2 * m12) <= rho pow 2 * eps` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 <= rho ==> abs rho = rho`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
      ALL_TAC] THEN
    SUBGOAL_THEN `rho pow 2 * eps <= (&1 / &4) * rho * eps` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_POW_2; REAL_MUL_ASSOC] THEN
      GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [REAL_MUL_SYM] THEN
      REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `rho * eps <= (&1 / &4) * eps` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_SUB_LDISTRIB] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN `(m21 * u1 + m22 * (rho * u1)) - rho * (m11 * u1 + m12 * (rho * u1)) =
                  u1 * (m21 - rho * (m11 - m22) - rho pow 2 * m12)` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `u * y < &0 <=> &0 < u * --y`] THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `(--(m21 * u1 + m22 * (--rho * u1))) - rho * (m11 * u1 + m12 * (--rho * u1)) =
                  u1 * (--m21 - rho * (m11 - m22) + rho pow 2 * m12)` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `u * y < &0 <=> &0 < u * --y`] THEN MATCH_MP_TAC REAL_LT_MUL THEN
    ASM_REAL_ARITH_TAC]);;
let NS_PF_PULSE_RICCATI = prove
 (`!(u1:real->real) u2 (m11:real->real) m12 m21 m22 L lam0 eps a B.
     &0 < L /\ &0 < lam0 /\ &0 < eps /\ &8 * eps <= lam0 /\ &0 < a /\ &0 <= B /\
     u1(&0) = a /\ u2(&0) = &0 /\
     (!w. w IN real_interval[&0,L]
          ==> (u1 has_real_derivative (m11 w * u1 w + m12 w * u2 w))
                (atreal w within real_interval[&0,L]) /\
              (u2 has_real_derivative (m21 w * u1 w + m22 w * u2 w))
                (atreal w within real_interval[&0,L]) /\
              abs(m12 w) <= eps /\ abs(m21 w) <= eps /\
              &2 * lam0 - &2 * eps <= m11 w - m22 w /\ abs(m11 w) <= B)
     ==> !w. w IN real_interval[&0,L]
             ==> &0 < u1 w /\ abs(u2 w) <= (&2 * eps / lam0) * u1 w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `rho = &2 * eps / lam0` THEN
  SUBGOAL_THEN `rho * lam0 = &2 * eps /\ rho <= &1 / &4 /\ &0 < rho` STRIP_ASSUME_TAC THENL
   [SUBST1_TAC(SYM(ASSUME `&2 * eps / lam0 = rho`)) THEN REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `&0 < lam0` THEN CONV_TAC REAL_FIELD;
      SUBGOAL_THEN `eps / lam0 <= &1 / &8` MP_TAC THENL
       [SIMP_TAC[REAL_LE_LDIV_EQ; ASSUME `&0 < lam0`] THEN
        UNDISCH_TAC `&8 * eps <= lam0` THEN REAL_ARITH_TAC;
        REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LT_DIV THEN
      UNDISCH_TAC `&0 < eps` THEN UNDISCH_TAC `&0 < lam0` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `Kc = B + eps + &1` THEN
  MP_TAC(ISPECL
   [`\k w. if k = 1 then (u2:real->real) w - rho * (u1:real->real) w
           else if k = 2 then --(u2 w) - rho * u1 w
           else a / &2 * exp(--(Kc * w)) - u1 w`;
    `\k w. if k = 1 then ((m21:real->real) w * (u1:real->real) w + (m22:real->real) w * (u2:real->real) w) -
                         rho * ((m11:real->real) w * u1 w + (m12:real->real) w * u2 w)
           else if k = 2 then --(m21 w * u1 w + m22 w * u2 w) - rho * (m11 w * u1 w + m12 w * u2 w)
           else a / &2 * (--Kc * exp(--(Kc * w))) - (m11 w * u1 w + m12 w * u2 w)`;
    `{1,2,3}`; `L:real`] NS_PF_PULSE_FIRST_EXIT) THEN
  REWRITE_TAC[FINITE_INSERT; FINITE_EMPTY; IN_INSERT; NOT_IN_EMPTY] THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC ASSUME_TAC) THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `w:real` o check (is_forall o concl)) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[ARITH] THENL
       [MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_WITHIN THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN CONJ_TAC THENL
         [MATCH_MP_TAC HAS_REAL_DERIVATIVE_NEG THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_WITHIN THEN ASM_REWRITE_TAC[]];
        MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_WITHIN THEN
        MATCH_MP_TAC NS_PF_PULSE_EXP_CHAIN THEN
        MATCH_MP_TAC HAS_REAL_DERIVATIVE_NEG THEN
        GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM REAL_MUL_RID] THEN
        MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_WITHIN THEN
        REWRITE_TAC[HAS_REAL_DERIVATIVE_ID]];
      SUBGOAL_THEN `&0 < rho * a` ASSUME_TAC THENL
       [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ARITH] THEN
      REWRITE_TAC[REAL_MUL_RZERO; REAL_NEG_0; REAL_EXP_0] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`t:real`; `k:num`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (LABEL_TAC "le") (CONJUNCTS_THEN2 ASSUME_TAC
       (LABEL_TAC "eq")))))) THEN
    SUBGOAL_THEN `t IN real_interval[&0,L]` ASSUME_TAC THENL
     [REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:real` o check (is_forall o concl)) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    USE_THEN "le" (MP_TAC o SPEC `1`) THEN USE_THEN "le" (MP_TAC o SPEC `2`) THEN
    USE_THEN "le" (MP_TAC o SPEC `3`) THEN REWRITE_TAC[ARITH] THEN
    REPEAT DISCH_TAC THEN
    SUBGOAL_THEN `&0 < (u1:real->real) t` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `a / &2 * exp(--(Kc * t))` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
     [UNDISCH_THEN `k = 1` SUBST_ALL_TAC THEN
      USE_THEN "eq" MP_TAC THEN REWRITE_TAC[ARITH] THEN DISCH_TAC THEN
      SUBGOAL_THEN `(u2:real->real) t = rho * u1 t` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`eps:real`; `rho:real`; `lam0:real`; `(m11:real->real) t`; `(m12:real->real) t`;
                     `(m21:real->real) t`; `(m22:real->real) t`; `(u1:real->real) t`]
             NS_PF_PULSE_CONE_ARITH) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
     [UNDISCH_THEN `k = 2` SUBST_ALL_TAC THEN
      USE_THEN "eq" MP_TAC THEN REWRITE_TAC[ARITH] THEN DISCH_TAC THEN
      SUBGOAL_THEN `(u2:real->real) t = --rho * u1 t` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`eps:real`; `rho:real`; `lam0:real`; `(m11:real->real) t`; `(m12:real->real) t`;
                     `(m21:real->real) t`; `(m22:real->real) t`; `(u1:real->real) t`]
             NS_PF_PULSE_CONE_ARITH) THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      ALL_TAC] THEN
    UNDISCH_THEN `k = 3` SUBST_ALL_TAC THEN
    USE_THEN "eq" MP_TAC THEN REWRITE_TAC[ARITH] THEN DISCH_TAC THEN
    SUBGOAL_THEN `a / &2 * exp(--(Kc * t)) = (u1:real->real) t` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `abs((u2:real->real) t) <= rho * u1 t` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `abs((m12:real->real) t * (u2:real->real) t) <= eps * rho * u1 t` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_REWRITE_TAC[REAL_ABS_POS];
      ALL_TAC] THEN
    SUBGOAL_THEN `abs((m11:real->real) t * (u1:real->real) t) <= B * u1 t` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < u ==> abs u = u`] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `eps * rho * (u1:real->real) t <= eps * u1 t` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `a / &2 * (--Kc * exp(--(Kc * t))) = --(Kc * (u1:real->real) t)` SUBST1_TAC THENL
     [SUBST1_TAC(SYM(ASSUME `a / &2 * exp(--(Kc * t)) = (u1:real->real) t`)) THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    EXPAND_TAC "Kc" THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN X_GEN_TAC `w:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(SPECL [`1`; `w:real`] th) THEN MP_TAC(SPECL [`2`; `w:real`] th) THEN
                          MP_TAC(SPECL [`3`; `w:real`] th)) THEN
  ASM_REWRITE_TAC[ARITH] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `a / &2 * exp(--(Kc * w))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC]);;
let NS_PF_PULSE_LOG_CHAIN = prove
 (`!(f:real->real) f' x s.
     (f has_real_derivative f') (atreal x within s) /\ &0 < f x
     ==> ((\x. log(f x)) has_real_derivative f' * inv(f x)) (atreal x within s)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:real. &0 < x`; `f:real->real`; `log`]
    (INST [`inv:real->real`,`g':real->real`] HAS_REAL_DERIVATIVE_CHAIN)) THEN
  ANTS_TAC THENL [SIMP_TAC[HAS_REAL_DERIVATIVE_LOG]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let NS_PF_PULSE_GROWTH = prove
 (`!(u1:real->real) u2 (m11:real->real) m12 (Lam:real->real) r L c.
     &0 <= L /\ &0 <= c /\
     (!w. w IN real_interval[&0,L]
          ==> (u1 has_real_derivative (m11 w * u1 w + m12 w * u2 w))
                (atreal w within real_interval[&0,L]) /\
              (Lam has_real_derivative r w) (atreal w within real_interval[&0,L]) /\
              &0 < u1 w /\ abs(m11 w - r w + m12 w * u2 w / u1 w) <= c)
     ==> !w. w IN real_interval[&0,L]
             ==> abs((log(u1 w) - Lam w) - (log(u1(&0)) - Lam(&0))) <= c * w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!w. w IN real_interval[&0,L]
        ==> ((\w. log((u1:real->real) w) - (Lam:real->real) w) has_real_derivative
             (((m11:real->real) w + (m12:real->real) w * (u2:real->real) w / u1 w) - (r:real->real) w))
            (atreal w within real_interval[&0,L])`
  ASSUME_TAC THENL
   [X_GEN_TAC `w:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:real`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(m11:real->real) w + (m12:real->real) w * (u2:real->real) w / u1 w =
                  (m11 w * u1 w + m12 w * u2 w) * inv((u1:real->real) w)` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < (u1:real->real) w` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_PULSE_LOG_CHAIN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `w:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 IN real_interval[&0,L] /\ &0 <= w` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `w IN real_interval[&0,L]` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `--(c * w) <= d /\ d <= c * w ==> abs d <= c * w`) THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`\w. (log((u1:real->real) w) - (Lam:real->real) w) + c * w`;
                   `\w. (((m11:real->real) w + (m12:real->real) w * (u2:real->real) w / (u1:real->real) w) -
                         (r:real->real) w) + c`;
                   `real_interval[&0,L]`; `&0`; `w:real`] HAS_REAL_DERIVATIVE_INCREASING_IMP) THEN
    REWRITE_TAC[IS_REALINTERVAL_INTERVAL] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `x:real` THEN DISCH_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN
        ASM_SIMP_TAC[] THEN GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM REAL_MUL_RID] THEN
        MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_WITHIN THEN REWRITE_TAC[HAS_REAL_DERIVATIVE_ID];
        X_GEN_TAC `x:real` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o check (fun th -> is_forall(concl th) &&
           can (find_term ((=) `c:real`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
      REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID] THEN REAL_ARITH_TAC];
    MP_TAC(ISPECL [`\w. --(log((u1:real->real) w) - (Lam:real->real) w) + c * w`;
                   `\w. --(((m11:real->real) w + (m12:real->real) w * (u2:real->real) w / (u1:real->real) w) -
                           (r:real->real) w) + c`;
                   `real_interval[&0,L]`; `&0`; `w:real`] HAS_REAL_DERIVATIVE_INCREASING_IMP) THEN
    REWRITE_TAC[IS_REALINTERVAL_INTERVAL] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [X_GEN_TAC `x:real` THEN DISCH_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN
        CONJ_TAC THENL
         [MATCH_MP_TAC HAS_REAL_DERIVATIVE_NEG THEN ASM_SIMP_TAC[];
          GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM REAL_MUL_RID] THEN
          MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_WITHIN THEN REWRITE_TAC[HAS_REAL_DERIVATIVE_ID]];
        X_GEN_TAC `x:real` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o check (fun th -> is_forall(concl th) &&
           can (find_term ((=) `c:real`)) (concl th))) THEN
        ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC];
      REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID] THEN REAL_ARITH_TAC]]);;

(* Per-label pulse construction: the frame system solution and the pulse.  *)
let NS_PF_PULSE_PHI_IN_EDOM = prove
 (`!(c:ns69ctx) (g:ns69geo) lab y.
     y IN ns_pf_pulse_W c g lab ==> ns_pf_pulse_phi c lab y IN ns_Edom c g lab`,
  REWRITE_TAC[ns_pf_pulse_W; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `vec 1:real^1`) THEN
  REWRITE_TAC[IN_INTERVAL_1; DROP_VEC; REAL_LE_REFL; REAL_POS; REAL_MUL_LID; LIFT_DROP;
              PASTECART_FST_SND]);;

let ns_pf_pulse_zsol = new_definition
 `ns_pf_pulse_zsol (c:ns69ctx) (g:ns69geo) us
    (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2) lab
    (z:real^((3,2)finite_sum,1)finite_sum->real^2) <=>
    smooth_map_on (ns_pf_pulse_W c g lab) z /\
    (!y. y IN ns_pf_pulse_W c g lab
         ==> partial_derivative (dimindex(:(3,2)finite_sum) + 1) z y =
             ns_pf_pulse_M2 c g us E lab (&1) y ** z y) /\
    (!y. y IN ns_pf_pulse_W c g lab /\ drop(sndcart y) = &0
         ==> z y = vector[ns_lenv c g us lab (&0); &0])`;;

let NS_PF_PULSE_ZSOL_EXISTS = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E lab.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ lab IN ns_labels c g /\ open(ns_Edom c g lab)
     ==> ?z. ns_pf_pulse_zsol c g us E lab z`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PULSE_STRONG_LABEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_pf_pulse_W c g lab)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_W_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_pf_pulse_M2 c g us E lab (&1)`;
                 `(\y. vec 0):real^((3,2)finite_sum,1)finite_sum->real^2`;
                 `(\y. vector[ns_lenv c g us lab (&0); &0]):real^((3,2)finite_sum,1)finite_sum->real^2`;
                 `ns_pf_pulse_W c g lab`; `&0`] NS_PF_PULSE_PARAM_ODE_SMOOTH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NS_PF_PULSE_W_STAR; SMOOTH_MAP_ON_CONST; PARTIAL_DERIVATIVE_CONST] THEN
    MATCH_MP_TAC NS_PF_PULSE_M2_SMOOTH THEN ASM_REWRITE_TAC[NS_PF_PULSE_PHI_IN_EDOM];
    ALL_TAC] THEN
  REWRITE_TAC[VECTOR_ADD_RID; ns_pf_pulse_zsol] THEN MESON_TAC[]);;

let NS_PF_PULSE_SMOOTH_MATVEC2 = prove
 (`!(U:real^M->bool) (A:real^M->real^N^P) (z:real^M->real^N).
     open U /\ (!i j. smooth_map_on U (\x. lift(A x$i$j))) /\ smooth_map_on U z
     ==> smooth_map_on U (\x. A x ** z x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x. (A:real^M->real^N^P) x ** (z:real^M->real^N) x) =
    (\x. vsum(1..dimindex(:N)) (\j. drop(lift(z x$j)) % column j (A x)))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; NS_PF_PULSE_MATVEC_COLUMNS]; ALL_TAC] THEN
  MP_TAC(ISPECL [`U:real^M->bool`;
                 `\j (x:real^M). drop(lift((z:real^M->real^N) x$j)) % column j ((A:real^M->real^N^P) x)`;
                 `1..dimindex(:N)`] SMOOTH_MAP_ON_VSUM_OPEN) THEN
  ASM_SIMP_TAC[FINITE_NUMSEG; NS_PF_PULSE_MATVEC_TERM_SMOOTH; ETA_AX]);;

let ns_pf_pulse_th = new_definition
 `ns_pf_pulse_th (c:ns69ctx) (g:ns69geo)
    (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3)
    (zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2)
    (lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum) =
    Bf lab p ** zf lab (ns_pf_pulse_psi c g lab p)`;;

let NS_PF_PULSE_TH_THETA = prove
 (`!(c:ns69ctx) (g:ns69geo) Bf zf lab.
     ns_pf_pulse_th c g Bf zf lab =
     (\p. (\y. Bf lab (ns_pf_pulse_phi c lab y) ** zf lab y) (ns_pf_pulse_psi c g lab p))`,
  REWRITE_TAC[FUN_EQ_THM; ns_pf_pulse_th; NS_PF_PULSE_PHI_PSI]);;

let NS_PF_PULSE_THETA_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3)
    (z:real^((3,2)finite_sum,1)finite_sum->real^2) lab.
     open(ns_Edom c g lab) /\
     (!i j. smooth_map_on (ns_Edom c g lab) (\p. lift(Bf lab p$i$j))) /\
     smooth_map_on (ns_pf_pulse_W c g lab) z
     ==> smooth_map_on (ns_pf_pulse_W c g lab) (\y. Bf lab (ns_pf_pulse_phi c lab y) ** z y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_pf_pulse_W c g lab)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_W_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_PULSE_SMOOTH_MATVEC2 THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                 `ns_pf_pulse_W c g lab`;
                 `\p. lift((Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab p$i$j)`]
         NS_PF_PULSE_COMPOSE_PHI_SMOOTH) THEN
  ASM_REWRITE_TAC[NS_PF_PULSE_PHI_IN_EDOM]);;

let NS_PF_PULSE_TH_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E lab zf.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ lab IN ns_labels c g /\
     ns_slot_system c g /\ open(ns_Edom c g lab) /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\
     ns_pf_pulse_zsol c g us E lab (zf lab)
     ==> smooth_map_on (ns_Edom c g lab) (ns_pf_pulse_th c g Bf zf lab)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_pulse_zsol] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PULSE_STRONG_LABEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_pf_pulse_W c g lab)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_W_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_pf_pulse_th c g Bf zf lab =
    (\y. (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab
           (ns_pf_pulse_phi c lab y) **
         (zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab y) o
    ns_pf_pulse_psi c g lab`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_pf_pulse_th; NS_PF_PULSE_PHI_PSI]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_pf_pulse_W c g lab` THEN
  ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NS_PF_PULSE_PSI_IN_W THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}` THEN
    ASM_SIMP_TAC[NS_PF_PULSE_PSI_SMOOTH] THEN
    REWRITE_TAC[SUBSET; ns_Edom; IN_ELIM_THM] THEN MESON_TAC[];
    MATCH_MP_TAC NS_PF_PULSE_THETA_SMOOTH THEN ASM_SIMP_TAC[ETA_AX]]);;
let NS_PF_PULSE_TH_ODE = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E lab zf p.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ lab IN ns_labels c g /\ &0 < c1 /\
     ns_slot_system c g /\ open(ns_Edom c g lab) /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\ ~(ns_cfac (ns69_h c) (ns_lband lab) = &0) /\
     ns_pf_pulse_zsol c g us E lab (zf lab) /\ p IN ns_Edom c g lab
     ==> ns_cfac (ns69_h c) (ns_lband lab) % ns_tdir ns_vt (ns_pf_pulse_th c g Bf zf lab) p =
         ns_Amat (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p))
                 (ns_lnorm c g us lab p) (ns_lnormd c g us lab p) ** ns_pf_pulse_th c g Bf zf lab p -
         ns_ldamp c g us lab p % ns_pf_pulse_th c g Bf zf lab p /\
         ns_lnorm c g us lab p dot ns_pf_pulse_th c g Bf zf lab p = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns_pf_pulse_zsol c g us E lab (zf lab)`) THEN
  REWRITE_TAC[ns_pf_pulse_zsol] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PULSE_STRONG_LABEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_pf_pulse_W c g lab)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_W_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_pf_pulse_psi c g lab p IN ns_pf_pulse_W c g lab` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_PSI_IN_W THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `sndcart(p:real^(3,2)finite_sum) IN ns_orect c g (&2 * ns69g_r0 g) lab`
  ASSUME_TAC THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_Edom c g lab` THEN
    REWRITE_TAC[ns_Edom; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\y. (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab (ns_pf_pulse_phi c lab y) **
         (zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab y)
    differentiable (at (ns_pf_pulse_psi c g lab p))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_pf_pulse_W c g lab` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_PULSE_THETA_SMOOTH THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_tdir ns_vt (ns_pf_pulse_th c g Bf zf lab) p =
    inv(ns_cfac (ns69_h c) (ns_lband lab)) %
    partial_derivative (dimindex(:(3,2)finite_sum) + 1)
      (\y. (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab (ns_pf_pulse_phi c lab y) **
           (zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab y)
      (ns_pf_pulse_psi c g lab p)`
  SUBST1_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RATOR_CONV o RAND_CONV) [NS_PF_PULSE_TH_THETA] THEN
    MATCH_MP_TAC NS_PF_PULSE_PSI_TDIR THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[VECTOR_MUL_ASSOC] THEN ASM_SIMP_TAC[REAL_MUL_RINV; VECTOR_MUL_LID] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`; `&1`;
                 `(zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab`;
                 `vec 0:real^3`; `ns_pf_pulse_psi c g lab p`] NS_PF_PULSE_THETA_ODE) THEN
  ASM_REWRITE_TAC[MATRIX_VECTOR_MUL_RZERO; VECTOR_SUB_RZERO; DOT_RZERO; NS_PF_PULSE_PHI_PSI] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(ASM_SIMP_TAC[] THEN NO_TAC) THEN
    REWRITE_TAC[ns_pf_pulse_psi; SNDCART_PASTECART; LIFT_DROP];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pf_pulse_th; ns_pf_pulse_A; REAL_MUL_LID] THEN SIMP_TAC[]);;
(* Two-sided uniqueness for linear systems, by time reflection.             *)
let NS_PF_PULSE_REFLECT_VDERIV = prove
 (`!(u:real^1->real^N) u' a b t.
     (u has_vector_derivative u') (at (--t) within interval[a,b])
     ==> ((u o (\t. --t)) has_vector_derivative --u') (at t within interval[--b,--a])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\t:real^1. --t`; `u:real^1->real^N`; `--(vec 1):real^1`; `u':real^N`;
                 `interval[--b:real^1,--a]`; `t:real^1`] VECTOR_DIFF_CHAIN_WITHIN) THEN
  REWRITE_TAC[DROP_NEG; DROP_VEC; VECTOR_MUL_LNEG; VECTOR_MUL_LID] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPEC `at (t:real^1) within interval[--b,--a]` HAS_VECTOR_DERIVATIVE_ID) THEN
    DISCH_THEN(MP_TAC o MATCH_MP HAS_VECTOR_DERIVATIVE_NEG) THEN REWRITE_TAC[];
    REWRITE_TAC[ETA_AX; REFLECT_INTERVAL; VECTOR_NEG_NEG] THEN ASM_REWRITE_TAC[]]);;

let NS_PF_PULSE_LINODE_UNIQUE2 = prove
 (`!(A:real^1->real^N^N) (g:real^1->real^N) a b c u w.
     c IN interval[a,b] /\ (!i j. (\v. lift(A v$i$j)) continuous_on interval[a,b]) /\
     (!v. v IN interval[a,b]
          ==> (u has_vector_derivative (A v ** u v + g v)) (at v within interval[a,b]) /\
              (w has_vector_derivative (A v ** w v + g v)) (at v within interval[a,b])) /\
     u c = w c
     ==> !v. v IN interval[a,b] ==> u v = w v`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cont")
    (CONJUNCTS_THEN2 (LABEL_TAC "der") ASSUME_TAC))) THEN
  X_GEN_TAC `v:real^1` THEN DISCH_TAC THEN
  ASM_CASES_TAC `drop c <= drop v` THENL
   [MP_TAC(ISPECL [`A:real^1->real^N^N`; `g:real^1->real^N`; `c:real^1`; `b:real^1`;
                   `u:real^1->real^N`; `w:real^1->real^N`] NS_PF_PULSE_LINODE_UNIQUE) THEN
    SUBGOAL_THEN `interval[c:real^1,b] SUBSET interval[a,b]` ASSUME_TAC THENL
     [REWRITE_TAC[SUBSET_INTERVAL_1] THEN
      UNDISCH_TAC `c IN interval[a:real^1,b]` THEN REWRITE_TAC[IN_INTERVAL_1] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
       [UNDISCH_TAC `c IN interval[a:real^1,b]` THEN REWRITE_TAC[IN_INTERVAL_1] THEN REAL_ARITH_TAC;
        REPEAT GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
        EXISTS_TAC `interval[a:real^1,b]` THEN ASM_REWRITE_TAC[] THEN USE_THEN "cont" ACCEPT_TAC;
        X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
        USE_THEN "der" (MP_TAC o SPEC `t:real^1`) THEN ANTS_TAC THENL
         [ASM SET_TAC[]; ALL_TAC] THEN
        STRIP_TAC THEN CONJ_TAC THEN MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_WITHIN_SUBSET THEN
        EXISTS_TAC `interval[a:real^1,b]` THEN ASM_REWRITE_TAC[]];
      DISCH_THEN MATCH_MP_TAC THEN
      MAP_EVERY UNDISCH_TAC [`v IN interval[a:real^1,b]`; `drop c <= drop v`] THEN
      REWRITE_TAC[IN_INTERVAL_1] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `interval[a:real^1,c] SUBSET interval[a,b]` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET_INTERVAL_1] THEN
    UNDISCH_TAC `c IN interval[a:real^1,b]` THEN REWRITE_TAC[IN_INTERVAL_1] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (\t:real^1. --t) (interval[--c,--a]) = interval[a,c]` ASSUME_TAC THENL
   [REWRITE_TAC[ETA_AX; REFLECT_INTERVAL; VECTOR_NEG_NEG]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\t. --((A:real^1->real^N^N)(--t))`; `\t. --((g:real^1->real^N)(--t))`;
                 `--c:real^1`; `--a:real^1`; `(u:real^1->real^N) o (\t. --t)`;
                 `(w:real^1->real^N) o (\t. --t)`] NS_PF_PULSE_LINODE_UNIQUE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[DROP_NEG; REAL_LE_NEG2; o_THM; VECTOR_NEG_NEG] THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [UNDISCH_TAC `c IN interval[a:real^1,b]` THEN REWRITE_TAC[IN_INTERVAL_1] THEN REAL_ARITH_TAC;
      REPEAT GEN_TAC THEN REWRITE_TAC[MATRIX_NEG_COMPONENT; LIFT_NEG] THEN
      MATCH_MP_TAC CONTINUOUS_ON_NEG THEN
      SUBGOAL_THEN `(\t. lift((A:real^1->real^N^N)(--t)$i$j)) = (\v. lift(A v$i$j)) o (\t. --t)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_NEG THEN REWRITE_TAC[CONTINUOUS_ON_ID];
        MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `interval[a:real^1,b]` THEN
        ASM_REWRITE_TAC[] THEN USE_THEN "cont" ACCEPT_TAC];
      X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
      SUBGOAL_THEN `--t IN interval[a:real^1,c]` ASSUME_TAC THENL
       [UNDISCH_TAC `t IN interval[--c:real^1,--a]` THEN
        REWRITE_TAC[IN_INTERVAL_1; DROP_NEG] THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      USE_THEN "der" (MP_TAC o SPEC `--t:real^1`) THEN ANTS_TAC THENL
       [ASM SET_TAC[]; ALL_TAC] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN
       `!x:real^N. --((A:real^1->real^N^N)(--t)) ** x + --((g:real^1->real^N)(--t)) =
                   --(A(--t) ** x + g(--t))`
      (fun th -> REWRITE_TAC[th]) THENL
       [REWRITE_TAC[MATRIX_VECTOR_MUL_LNEG] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
      CONJ_TAC THEN MATCH_MP_TAC NS_PF_PULSE_REFLECT_VDERIV THEN
      MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_WITHIN_SUBSET THEN
      EXISTS_TAC `interval[a:real^1,b]` THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(MP_TAC o SPEC `--v:real^1`) THEN REWRITE_TAC[o_THM; VECTOR_NEG_NEG] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MAP_EVERY UNDISCH_TAC [`v IN interval[a:real^1,b]`; `~(drop c <= drop v)`] THEN
    REWRITE_TAC[IN_INTERVAL_1; DROP_NEG] THEN REAL_ARITH_TAC]);;
(* Points on the pulse segment through p and the base lines.              *)
let NS_PF_PULSE_SEG_ARITH = prove
 (`!v x. min (&0) v <= x /\ x <= max (&0) v ==> ?t. &0 <= t /\ t <= &1 /\ x = t * v`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `v = &0` THENL
   [EXISTS_TAC `&0` THEN
    MAP_EVERY UNDISCH_TAC [`min (&0) v <= x`; `x <= max (&0) v`] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `x / v` THEN ASM_SIMP_TAC[REAL_DIV_RMUL] THEN
  DISJ_CASES_TAC(UNDISCH(REAL_ARITH `~(v = &0) ==> &0 < v \/ v < &0`)) THENL
   [SUBGOAL_THEN `&0 <= x /\ x <= &1 * v` STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`min (&0) v <= x`; `x <= max (&0) v`; `&0 < v`] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_LE_LDIV_EQ];
    SUBGOAL_THEN `x / v = (--x) / (--v)` SUBST1_TAC THENL
     [UNDISCH_TAC `~(v = &0)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= --x /\ --x <= &1 * --v /\ &0 < --v` STRIP_ASSUME_TAC THENL
     [MAP_EVERY UNDISCH_TAC [`min (&0) v <= x`; `x <= max (&0) v`; `v < &0`] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_LE_LDIV_EQ]]);;

let NS_PF_PULSE_SEG_POINT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab p t.
     ns_slot_system c g /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\ p IN ns_Edom c g lab /\ &0 <= t /\ t <= &1
     ==> pastecart (fstcart p)
           (sndcart p + (ns_cfac (ns69_h c) (ns_lband lab) *
                         ((t - &1) * ns_vcoord c g lab (sndcart p))) % ns_vt)
         IN ns_Edom c g lab /\
         ns_vcoord c g lab
           (sndcart p + (ns_cfac (ns69_h c) (ns_lband lab) *
                         ((t - &1) * ns_vcoord c g lab (sndcart p))) % ns_vt) =
         t * ns_vcoord c g lab (sndcart p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `v = ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum))` THEN
  UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_Edom c g lab` THEN
  REWRITE_TAC[ns_Edom; ns_ldom; IN_ELIM_THM; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                 `sndcart(p:real^(3,2)finite_sum)`; `(t - &1) * v`] NS_PF_PULSE_VCOORD_PATH) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC;
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                 `sndcart(p:real^(3,2)finite_sum)`] NS_PF_PULSE_ORECT_REP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_cband (ns69_h c) (ns_lband lab) * v =
    SND(ns_rpair c g lab (sndcart(p:real^(3,2)finite_sum))) + ns69g_r0 g`
  ASSUME_TAC THENL
   [EXPAND_TAC "v" THEN REWRITE_TAC[ns_vcoord] THEN
    UNDISCH_TAC `&0 < ns_cband (ns69_h c) (ns_lband lab)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `SND(ns_rpair c g lab (sndcart(p:real^(3,2)finite_sum))) +
    ns_cband (ns69_h c) (ns_lband lab) * (t - &1) * v =
    t * (SND(ns_rpair c g lab (sndcart p)) + ns69g_r0 g) - ns69g_r0 g`
  SUBST1_TAC THENL
   [UNDISCH_TAC `ns_cband (ns69_h c) (ns_lband lab) * v =
                 SND(ns_rpair c g lab (sndcart(p:real^(3,2)finite_sum))) + ns69g_r0 g` THEN
    CONV_TAC REAL_RING;
    MATCH_MP_TAC NS_PF_PULSE_ARITH_SEG THEN ASM_REWRITE_TAC[]]);;

let ns_pf_pulse_ival = new_definition
 `ns_pf_pulse_ival (c:ns69ctx) (g:ns69geo) lab (p:real^(3,2)finite_sum) =
    interval[lift(min (&0) (ns_vcoord c g lab (sndcart p))),
             lift(max (&0) (ns_vcoord c g lab (sndcart p)))]`;;

let ns_pf_pulse_ell = new_definition
 `ns_pf_pulse_ell (c:ns69ctx) (g:ns69geo) lab (p:real^(3,2)finite_sum) (s:real^1) =
    ns_pf_pulse_phi c lab (pastecart (fstcart(ns_pf_pulse_psi c g lab p)) s)`;;

let NS_PF_PULSE_LINE_IN = prove
 (`!(c:ns69ctx) (g:ns69geo) lab p s.
     ns_slot_system c g /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\ p IN ns_Edom c g lab /\
     s IN ns_pf_pulse_ival c g lab p
     ==> pastecart (fstcart(ns_pf_pulse_psi c g lab p)) s IN ns_pf_pulse_W c g lab /\
         ns_pf_pulse_ell c g lab p s IN ns_Edom c g lab /\
         fstcart(ns_pf_pulse_ell c g lab p s) = fstcart p /\
         ns_vcoord c g lab (sndcart(ns_pf_pulse_ell c g lab p s)) = drop s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `v = ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum))` THEN
  SUBGOAL_THEN `?t. &0 <= t /\ t <= &1 /\ drop s = t * v` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_SEG_ARITH THEN
    UNDISCH_TAC `s IN ns_pf_pulse_ival c g lab p` THEN
    ASM_REWRITE_TAC[ns_pf_pulse_ival; IN_INTERVAL_1; LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_pf_pulse_ell c g lab p s =
    pastecart (fstcart p)
      (sndcart p + (ns_cfac (ns69_h c) (ns_lband lab) * ((t - &1) * v)) % ns_vt)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[ns_pf_pulse_ell; ns_pf_pulse_phi; ns_pf_pulse_psi; FSTCART_PASTECART;
                    SNDCART_PASTECART] THEN
    AP_TERM_TAC THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                 `p:real^(3,2)finite_sum`; `t:real`] NS_PF_PULSE_SEG_POINT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                 `ns_pf_pulse_psi c g lab p`; `lift t`] NS_PF_PULSE_W_STAR) THEN
  ASM_SIMP_TAC[NS_PF_PULSE_PSI_IN_W; IN_INTERVAL_1; DROP_VEC; LIFT_DROP] THEN
  REWRITE_TAC[ns_pf_pulse_psi; SNDCART_PASTECART; LIFT_DROP] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_ADD_LID; REAL_SUB_RZERO] THEN
  SUBGOAL_THEN `lift(t * v) = s` (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[GSYM DROP_EQ; LIFT_DROP] THEN ASM_REWRITE_TAC[]);;
(* Dependence of the pulse coefficients on the base point only through x, v. *)
let NS_PF_PULSE_XV_LOCAL = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (p:real^(3,2)finite_sum) p'.
     fstcart p' = fstcart p /\ ns_vcoord c g lab (sndcart p') = ns_vcoord c g lab (sndcart p)
     ==> ns_lnorm c g us lab p' = ns_lnorm c g us lab p /\
         ns_lnormd c g us lab p' = ns_lnormd c g us lab p /\
         ns_ldamp c g us lab p' = ns_ldamp c g us lab p /\
         ns_pf_pulse_A c g us lab p' = ns_pf_pulse_A c g us lab p /\
         ns_pf_pulse_mu c g us lab p' = ns_pf_pulse_mu c g us lab p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_lnorm c g us lab p' = ns_lnorm c g us lab p /\
                ns_lnormd c g us lab p' = ns_lnormd c g us lab p`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_lnorm; ns_lnormd] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_ldamp; ns_pf_pulse_A; ns_pf_pulse_mu]);;

(* Continuity of the projected coefficient matrix along a curve.           *)
let NS_PF_PULSE_AMAT_CONT = prove
 (`!(K:real^M->real^3^3) (nn:real^M->real^3) nn' (dd:real^M->real) s.
     (!i j. (\v. lift(K v$i$j)) continuous_on s) /\
     (!i. (\v. lift(nn v$i)) continuous_on s) /\ (!i. (\v. lift(nn' v$i)) continuous_on s) /\
     (\v. lift(dd v)) continuous_on s /\ (!v. v IN s ==> ~(nn v dot nn v = &0))
     ==> !i j. (\v. lift((ns_Amat (K v) (nn v) (nn' v) - dd v %% mat 1)$i$j)) continuous_on s`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\v. lift((nn:real^M->real^3) v dot nn v)) continuous_on s` ASSUME_TAC THENL
   [REWRITE_TAC[DOT_3] THEN NS_PF_PULSE_LCONT_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_PULSE_ENTRIES_ALL THEN REWRITE_TAC[DIMINDEX_3] THEN
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[MATRIX_SUB_COMPONENT; MATRIX_CMUL_COMPONENT; MAT_COMPONENT; ns_Amat;
               LAMBDA_BETA; DIMINDEX_3; matrix_vector_mul; transp; SUM_3; ARITH] THEN
  NS_PF_PULSE_LCONT_TAC);;
let ns_pf_pulse_lcoef = new_definition
 `ns_pf_pulse_lcoef (c:ns69ctx) (g:ns69geo) us lab (p:real^(3,2)finite_sum) (s:real^1) =
    ns_Amat (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p))
            (ns_lnorm c g us lab (ns_pf_pulse_ell c g lab p s))
            (ns_lnormd c g us lab (ns_pf_pulse_ell c g lab p s)) -
    ns_ldamp c g us lab (ns_pf_pulse_ell c g lab p s) %% mat 1`;;

let ns_pf_pulse_lth = new_definition
 `ns_pf_pulse_lth (c:ns69ctx) (g:ns69geo)
    (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3)
    (zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2)
    (lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum) (s:real^1) =
    Bf lab (ns_pf_pulse_ell c g lab p s) **
    zf lab (pastecart (fstcart(ns_pf_pulse_psi c g lab p)) s)`;;

let NS_PF_PULSE_LINE_ODE = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E lab zf p s.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ lab IN ns_labels c g /\ &0 < c1 /\
     ns_slot_system c g /\ open(ns_Edom c g lab) /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\ ~(ns_cfac (ns69_h c) (ns_lband lab) = &0) /\
     ns_pf_pulse_zsol c g us E lab (zf lab) /\ p IN ns_Edom c g lab /\
     s IN ns_pf_pulse_ival c g lab p
     ==> (ns_pf_pulse_lth c g Bf zf lab p has_vector_derivative
          ns_pf_pulse_lcoef c g us lab p s ** ns_pf_pulse_lth c g Bf zf lab p s)
         (at s within ns_pf_pulse_ival c g lab p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns_pf_pulse_zsol c g us E lab (zf lab)`) THEN
  REWRITE_TAC[ns_pf_pulse_zsol] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                 `p:real^(3,2)finite_sum`; `s:real^1`] NS_PF_PULSE_LINE_IN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PULSE_STRONG_LABEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_pf_pulse_W c g lab)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_W_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `q = fstcart(ns_pf_pulse_psi c g lab p)` THEN
  SUBGOAL_THEN
   `(\y. (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab (ns_pf_pulse_phi c lab y) **
         (zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab y)
    differentiable (at (pastecart q s))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_pf_pulse_W c g lab` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_PULSE_THETA_SMOOTH THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_pf_pulse_lth c g Bf zf lab p =
    (\s. (\y. (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab
                (ns_pf_pulse_phi c lab y) **
              (zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab y)
         (pastecart q s))`
  (fun th -> GEN_REWRITE_TAC (RATOR_CONV o LAND_CONV) [th]) THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_pf_pulse_lth; ns_pf_pulse_ell] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
  SUBGOAL_THEN
   `ns_pf_pulse_lcoef c g us lab p s ** ns_pf_pulse_lth c g Bf zf lab p s =
    partial_derivative (dimindex(:(3,2)finite_sum) + 1)
      (\y. (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab (ns_pf_pulse_phi c lab y) **
           (zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab y)
      (pastecart q s)`
  SUBST1_TAC THENL
   [ALL_TAC;
    MP_TAC(ISPECL
      [`\y. (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab (ns_pf_pulse_phi c lab y) **
            (zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab y`;
       `q:real^(3,2)finite_sum`; `s:real^1`] NS_PF_PULSE_LINE_VDERIV) THEN
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`; `&1`;
                 `(zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab`;
                 `vec 0:real^3`; `pastecart (q:real^(3,2)finite_sum) (s:real^1)`] NS_PF_PULSE_THETA_ODE) THEN
  SUBGOAL_THEN `ns_pf_pulse_phi c lab (pastecart q s) = ns_pf_pulse_ell c g lab p s` SUBST1_TAC THENL
   [REWRITE_TAC[ns_pf_pulse_ell] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[MATRIX_VECTOR_MUL_RZERO; VECTOR_SUB_RZERO; DOT_RZERO; SNDCART_PASTECART] THEN
  ANTS_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `pastecart (q:real^(3,2)finite_sum) (s:real^1)` o
      check (fun th -> is_forall(concl th) &&
                       can (find_term ((=) `ns_pf_pulse_M2`)) (concl th) &&
                       can (find_term (fun t -> try fst(dest_const t) = "partial_derivative"
                                                with Failure _ -> false)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[ns_pf_pulse_ell] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  REWRITE_TAC[ns_pf_pulse_lcoef; ns_pf_pulse_lth; ns_pf_pulse_A; REAL_MUL_LID] THEN
  ASM_REWRITE_TAC[MATRIX_VECTOR_MUL_SUB_RDISTRIB; MATRIX_VECTOR_LMUL; MATRIX_VECTOR_MUL_LID]);;
let NS_PF_PULSE_ELL_CONT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab p (F0:real^(3,2)finite_sum->real^N).
     ns_slot_system c g /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\ p IN ns_Edom c g lab /\
     smooth_map_on (ns_Edom c g lab) F0
     ==> (\s. F0(ns_pf_pulse_ell c g lab p s)) continuous_on ns_pf_pulse_ival c g lab p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\s. (F0:real^(3,2)finite_sum->real^N)(ns_pf_pulse_ell c g lab p s)) =
                F0 o ns_pf_pulse_ell c g lab p` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `ns_pf_pulse_ell c g lab p =
      ns_pf_pulse_phi c lab o (\s. pastecart (fstcart(ns_pf_pulse_psi c g lab p)) s)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_pf_pulse_ell]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
      MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN REWRITE_TAC[NS_PF_PULSE_PHI_LINEAR]];
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `ns_Edom c g lab` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON; SUBSET; FORALL_IN_IMAGE] THEN
    X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                   `p:real^(3,2)finite_sum`; `s:real^1`] NS_PF_PULSE_LINE_IN) THEN
    ASM_SIMP_TAC[]]);;

let NS_PF_PULSE_LINE_COEF_CONT = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E lab p.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ lab IN ns_labels c g /\ &0 < c1 /\
     ns_slot_system c g /\ open(ns_Edom c g lab) /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\ p IN ns_Edom c g lab
     ==> !i j. (\s. lift(ns_pf_pulse_lcoef c g us lab p s$i$j)) continuous_on
               ns_pf_pulse_ival c g lab p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PULSE_STRONG_LABEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pf_pulse_lcoef] THEN
  MP_TAC(ISPECL
    [`\s:real^1. ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart(p:real^(3,2)finite_sum))`;
     `\s. ns_lnorm c g us lab (ns_pf_pulse_ell c g lab p s)`;
     `\s. ns_lnormd c g us lab (ns_pf_pulse_ell c g lab p s)`;
     `\s. ns_ldamp c g us lab (ns_pf_pulse_ell c g lab p s)`;
     `ns_pf_pulse_ival c g lab p`] NS_PF_PULSE_AMAT_CONT) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_LIFT_COMPONENT_COMPOSE THEN
    MATCH_MP_TAC NS_PF_PULSE_ELL_CONT THEN ASM_REWRITE_TAC[ETA_AX];
    GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_LIFT_COMPONENT_COMPOSE THEN
    MATCH_MP_TAC NS_PF_PULSE_ELL_CONT THEN ASM_REWRITE_TAC[ETA_AX];
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                   `p:real^(3,2)finite_sum`; `\p. lift(ns_ldamp c g us lab p)`] NS_PF_PULSE_ELL_CONT) THEN
    ASM_SIMP_TAC[NS_PF_PULSE_LDAMP_SMOOTH];
    X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                   `p:real^(3,2)finite_sum`; `s:real^1`] NS_PF_PULSE_LINE_IN) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                   `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                   `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                   `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                   `lab:num#(int#int#int)#bool`; `ns_pf_pulse_ell c g lab p s`]
           NS_PF_PULSE_FRAME_NONDEG) THEN
    ASM_SIMP_TAC[]]);;
let NS_PF_PULSE_LTH_END = prove
 (`!(c:ns69ctx) (g:ns69geo) Bf zf lab p.
     ns_pf_pulse_lth c g Bf zf lab p (lift(ns_vcoord c g lab (sndcart p))) =
     ns_pf_pulse_th c g Bf zf lab p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_pulse_lth; ns_pf_pulse_ell; ns_pf_pulse_th] THEN
  SUBGOAL_THEN
   `pastecart (fstcart(ns_pf_pulse_psi c g lab p)) (lift(ns_vcoord c g lab (sndcart p))) =
    ns_pf_pulse_psi c g lab p`
  (fun th -> REWRITE_TAC[th; NS_PF_PULSE_PHI_PSI]) THEN
  REWRITE_TAC[ns_pf_pulse_psi; FSTCART_PASTECART]);;

let NS_PF_PULSE_LCOEF_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab p p' s.
     ns_slot_system c g /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\
     p IN ns_Edom c g lab /\ p' IN ns_Edom c g lab /\ fstcart p = fstcart p' /\
     ns_vcoord c g lab (sndcart p) = ns_vcoord c g lab (sndcart p') /\
     s IN ns_pf_pulse_ival c g lab p
     ==> ns_pf_pulse_lcoef c g us lab p' s = ns_pf_pulse_lcoef c g us lab p s /\
         ns_lnorm c g us lab (ns_pf_pulse_ell c g lab p' s) =
         ns_lnorm c g us lab (ns_pf_pulse_ell c g lab p s) /\
         ns_pf_pulse_mu c g us lab (ns_pf_pulse_ell c g lab p' s) =
         ns_pf_pulse_mu c g us lab (ns_pf_pulse_ell c g lab p s)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `s IN ns_pf_pulse_ival c g lab p'` ASSUME_TAC THENL
   [UNDISCH_TAC `s IN ns_pf_pulse_ival c g lab p` THEN REWRITE_TAC[ns_pf_pulse_ival] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                 `p:real^(3,2)finite_sum`; `s:real^1`] NS_PF_PULSE_LINE_IN) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                 `p':real^(3,2)finite_sum`; `s:real^1`] NS_PF_PULSE_LINE_IN) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                 `ns_pf_pulse_ell c g lab p s`; `ns_pf_pulse_ell c g lab p' s`] NS_PF_PULSE_XV_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[ns_pf_pulse_lcoef]);;

let NS_PF_PULSE_TH_XI = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E lab zf p p'.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ lab IN ns_labels c g /\ &0 < c1 /\
     ns_slot_system c g /\ open(ns_Edom c g lab) /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\ ~(ns_cfac (ns69_h c) (ns_lband lab) = &0) /\
     ns_pf_pulse_zsol c g us E lab (zf lab) /\
     p IN ns_Edom c g lab /\ p' IN ns_Edom c g lab /\ fstcart p = fstcart p' /\
     ns_vcoord c g lab (sndcart p) = ns_vcoord c g lab (sndcart p')
     ==> ns_pf_pulse_th c g Bf zf lab p = ns_pf_pulse_th c g Bf zf lab p'`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns_pf_pulse_zsol c g us E lab (zf lab)`) THEN
  REWRITE_TAC[ns_pf_pulse_zsol] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PULSE_STRONG_LABEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_pf_pulse_ival c g lab p' = ns_pf_pulse_ival c g lab p` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pf_pulse_ival] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_pf_pulse_lcoef c g us lab p`; `(\s. vec 0):real^1->real^3`;
                 `lift(min (&0) (ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum))))`;
                 `lift(max (&0) (ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum))))`;
                 `vec 0:real^1`;
                 `ns_pf_pulse_lth c g Bf zf lab p`; `ns_pf_pulse_lth c g Bf zf lab p'`]
         NS_PF_PULSE_LINODE_UNIQUE2) THEN
  REWRITE_TAC[GSYM ns_pf_pulse_ival; VECTOR_ADD_RID] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ns_pf_pulse_ival; IN_INTERVAL_1; DROP_VEC; LIFT_DROP] THEN REAL_ARITH_TAC;
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                     `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                     `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                     `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                     `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`]
             NS_PF_PULSE_LINE_COEF_CONT) THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                       `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                       `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                       `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                       `lab:num#(int#int#int)#bool`;
                       `zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                       `p:real^(3,2)finite_sum`; `s:real^1`] NS_PF_PULSE_LINE_ODE) THEN
        ASM_REWRITE_TAC[];
        MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                       `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                       `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                       `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                       `lab:num#(int#int#int)#bool`;
                       `zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                       `p':real^(3,2)finite_sum`; `s:real^1`] NS_PF_PULSE_LINE_ODE) THEN
        MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                       `p:real^(3,2)finite_sum`; `p':real^(3,2)finite_sum`; `s:real^1`]
               NS_PF_PULSE_LCOEF_EQ) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[]];
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                     `p:real^(3,2)finite_sum`; `p':real^(3,2)finite_sum`; `vec 0:real^1`]
             NS_PF_PULSE_LCOEF_EQ) THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                     `p:real^(3,2)finite_sum`; `vec 0:real^1`] NS_PF_PULSE_LINE_IN) THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                     `p':real^(3,2)finite_sum`; `vec 0:real^1`] NS_PF_PULSE_LINE_IN) THEN
      SUBGOAL_THEN `vec 0 IN ns_pf_pulse_ival c g lab p` ASSUME_TAC THENL
       [REWRITE_TAC[ns_pf_pulse_ival; IN_INTERVAL_1; DROP_VEC; LIFT_DROP] THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      REWRITE_TAC[ns_pf_pulse_lth] THEN
      SUBGOAL_THEN
       `!pp. pastecart (fstcart(ns_pf_pulse_psi c g lab pp)) (vec 0:real^1) IN ns_pf_pulse_W c g lab
             ==> (zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab
                   (pastecart (fstcart(ns_pf_pulse_psi c g lab pp)) (vec 0)) =
                 vector[ns_lenv c g us lab (&0); &0]`
      ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
        ASM_REWRITE_TAC[SNDCART_PASTECART; DROP_VEC];
        ALL_TAC] THEN
      ASM_SIMP_TAC[] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      SUBGOAL_THEN
       `!x. x IN ns_Edom c g lab
            ==> (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab x =
                ns_pf_pulse_bf (ns_lnorm c g us lab x) (ns_pf_pulse_mu c g us lab x)`
      ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `lift(ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum)))`) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ns_pf_pulse_ival; IN_INTERVAL_1; LIFT_DROP] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[NS_PF_PULSE_LTH_END] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_REWRITE_TAC[NS_PF_PULSE_LTH_END]);;
(* The envelope as exp of a primitive of the net rate.                     *)
let NS_PF_PULSE_LRATE_CONT = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab s. ns_lrate c g us lab real_continuous_on s`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `ns_lslope c g us lab real_continuous_on s` ASSUME_TAC THENL
   [SUBGOAL_THEN
     `ns_lslope c g us lab =
      (\w. ns_lsign lab * us * inv(&2) + (ns_lsign lab * us * inv(ns_Ls c g lab)) * w)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_lslope; real_div] THEN CONV_TAC REAL_RING; ALL_TAC] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN REWRITE_TAC[REAL_CONTINUOUS_ON_CONST] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN REWRITE_TAC[REAL_CONTINUOUS_ON_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\w. &1 + ns_lslope c g us lab w pow 2) real_continuous_on s` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD THEN REWRITE_TAC[REAL_CONTINUOUS_ON_CONST] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_POW THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_lrate c g us lab =
    (\w. ns_llam0 c g lab / (sqrt o (\w. &1 + ns_lslope c g us lab w pow 2)) w -
         (ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2 *
          ns_lBs c g us lab pow 2) * (\w. &1 + ns_lslope c g us lab w pow 2) w)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_lrate; o_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_DIV THEN REWRITE_TAC[REAL_CONTINUOUS_ON_CONST] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN
      ASM_REWRITE_TAC[REAL_CONTINUOUS_ON_SQRT];
      X_GEN_TAC `w:real` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
      MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC SQRT_POS_LT THEN
      MP_TAC(SPEC `ns_lslope c g us lab w` REAL_LE_POW_2) THEN REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_CONTINUOUS_ON_LMUL THEN ASM_REWRITE_TAC[ETA_AX]]);;

let NS_PF_PULSE_LENV_EXP = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab w.
     &0 <= ns_Ls c g lab /\ &0 <= w /\ w <= ns_Ls c g lab
     ==> ns_lenv c g us lab w =
         exp(real_integral(real_interval[&0,w]) (ns_lrate c g us lab) -
             real_integral(real_interval[&0,ns_Ls c g lab / &2]) (ns_lrate c g us lab))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_lenv] THEN COND_CASES_TAC THENL
   [MP_TAC(ISPECL [`ns_lrate c g us lab`; `&0`; `w:real`; `ns_Ls c g lab / &2`]
           REAL_INTEGRAL_COMBINE) THEN
    SIMP_TAC[REAL_INTEGRABLE_CONTINUOUS; NS_PF_PULSE_LRATE_CONT] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    MP_TAC(ISPECL [`ns_lrate c g us lab`; `&0`; `ns_Ls c g lab / &2`; `w:real`]
           REAL_INTEGRAL_COMBINE) THEN
    SIMP_TAC[REAL_INTEGRABLE_CONTINUOUS; NS_PF_PULSE_LRATE_CONT] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN REAL_ARITH_TAC]);;

let NS_PF_PULSE_LAM_DERIV = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab L w.
     &0 <= L /\ L <= ns_Ls c g lab /\ w IN real_interval[&0,L]
     ==> ((\w. real_integral(real_interval[&0,w]) (ns_lrate c g us lab) -
               real_integral(real_interval[&0,ns_Ls c g lab / &2]) (ns_lrate c g us lab))
          has_real_derivative ns_lrate c g us lab w) (atreal w within real_interval[&0,L])`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_WITHIN_SUBSET THEN
  EXISTS_TAC `real_interval[&0,ns_Ls c g lab]` THEN CONJ_TAC THENL
   [ALL_TAC;
    REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC] THEN
  GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM REAL_SUB_RZERO] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN
  MP_TAC(ISPECL [`ns_lrate c g us lab`; `&0`; `ns_Ls c g lab`] REAL_INTEGRAL_HAS_REAL_DERIVATIVE) THEN
  REWRITE_TAC[NS_PF_PULSE_LRATE_CONT] THEN DISCH_THEN MATCH_MP_TAC THEN
  UNDISCH_TAC `w IN real_interval[&0,L]` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC);;
(* Barrier and growth combined for the 2x2 frame system.                  *)
let NS_PF_PULSE_BARRIER = prove
 (`!(u1:real->real) u2 m11 m12 m21 m22 (Lam:real->real) r L lam0 eps a B c0.
     &0 <= L /\ &0 < lam0 /\ &0 < eps /\ &8 * eps <= lam0 /\ &0 < a /\ &0 <= B /\ &0 <= c0 /\
     u1(&0) = a /\ u2(&0) = &0 /\
     (!w. w IN real_interval[&0,L]
          ==> (u1 has_real_derivative (m11 w * u1 w + m12 w * u2 w))
                (atreal w within real_interval[&0,L]) /\
              (u2 has_real_derivative (m21 w * u1 w + m22 w * u2 w))
                (atreal w within real_interval[&0,L]) /\
              (Lam has_real_derivative r w) (atreal w within real_interval[&0,L]) /\
              abs(m12 w) <= eps /\ abs(m21 w) <= eps /\
              &2 * lam0 - &2 * eps <= m11 w - m22 w /\ abs(m11 w) <= B /\
              abs(m11 w - r w) <= c0)
     ==> !w. w IN real_interval[&0,L]
             ==> &0 < u1 w /\ abs(u2 w) <= (&2 * eps / lam0) * u1 w /\
                 abs((log(u1 w) - Lam w) - (log a - Lam(&0))) <= (c0 + eps) * w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `L = &0` THENL
   [X_GEN_TAC `w:real` THEN
    ASM_REWRITE_TAC[IN_REAL_INTERVAL; REAL_ARITH `&0 <= w /\ w <= &0 <=> w = &0`] THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[REAL_ABS_0; REAL_MUL_RZERO; REAL_SUB_REFL;
                                               REAL_LE_REFL] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < L` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`u1:real->real`; `u2:real->real`; `m11:real->real`; `m12:real->real`;
                 `m21:real->real`; `m22:real->real`; `L:real`; `lam0:real`; `eps:real`;
                 `a:real`; `B:real`] NS_PF_PULSE_RICCATI) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "ric") THEN
  SUBGOAL_THEN `&2 * eps / lam0 <= &1` ASSUME_TAC THENL
   [SUBGOAL_THEN `eps / lam0 <= &1 / &8` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`u1:real->real`; `u2:real->real`; `m11:real->real`; `m12:real->real`;
                 `Lam:real->real`; `r:real->real`; `L:real`; `c0 + eps`] NS_PF_PULSE_GROWTH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `w:real` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o SPEC `w:real` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `m21:real->real`)) (concl th))) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    USE_THEN "ric" (MP_TAC o SPEC `w:real`) THEN
    ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `abs((m12:real->real) w * (u2:real->real) w / (u1:real->real) w) <= eps`
    MP_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_DIV] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
      ASM_SIMP_TAC[REAL_LE_DIV; REAL_ABS_POS; REAL_LT_IMP_LE; REAL_LE_LDIV_EQ] THEN
      TRANS_TAC REAL_LE_TRANS `(&2 * eps / lam0) * (u1:real->real) w` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "gro") THEN X_GEN_TAC `w:real` THEN DISCH_TAC THEN
  USE_THEN "ric" (MP_TAC o SPEC `w:real`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; STRIP_TAC] THEN
  USE_THEN "gro" (MP_TAC o SPEC `w:real`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[]);;
(* Shifting a point of the closed rectangle along vt within the window.   *)
let NS_PF_PULSE_RECT_SHIFT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab H w.
     ns_slot_system c g /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\ H IN ns_rect c g (ns69g_r0 g) lab /\
     &0 <= ns_vcoord c g lab H + w /\ ns_vcoord c g lab H + w <= ns_Ls c g lab
     ==> H + (ns_cfac (ns69_h c) (ns_lband lab) * w) % ns_vt IN ns_rect c g (ns69g_r0 g) lab`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  UNDISCH_TAC `H IN ns_rect c g (ns69g_r0 g) lab` THEN REWRITE_TAC[ns_rect; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `xi:real` (X_CHOOSE_THEN `et:real`
    (X_CHOOSE_THEN `k:real^2` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `ns_rpair c g lab H = (xi,et)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_PH_RPAIR_EQ THEN EXISTS_TAC `k:real^2` THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `&0 <= et + ns69g_r0 g + ns_cband (ns69_h c) (ns_lband lab) * w /\
    et + ns69g_r0 g + ns_cband (ns69_h c) (ns_lband lab) * w <= &2 * ns69g_r0 g`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`&0 <= ns_vcoord c g lab H + w`; `ns_vcoord c g lab H + w <= ns_Ls c g lab`] THEN
    ASM_REWRITE_TAC[ns_vcoord; ns_Ls] THEN
    ABBREV_TAC `cb = ns_cband (ns69_h c) (ns_lband lab)` THEN
    SUBGOAL_THEN `(et + ns69g_r0 g) / cb + w = (et + ns69g_r0 g + cb * w) / cb /\
                  &2 * ns69g_r0 g / cb = (&2 * ns69g_r0 g) / cb` (fun th -> REWRITE_TAC[th]) THENL
     [UNDISCH_TAC `&0 < cb` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_LE_RDIV_EQ; REAL_MUL_LZERO] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`xi:real`; `et + ns_cband (ns69_h c) (ns_lband lab) * w`; `k:real^2`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[NS_PF_PULSE_PH_JPOW_ADD; NS_PF_PULSE_PH_JPOW_CMUL; NS_PF_PULSE_PH_JPOW_VT;
                  VECTOR_MUL_ASSOC] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_PULSE_PH_CFAC_CBAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN VECTOR_ARITH_TAC);;
let NS_PF_PULSE_ELL_EXPLICIT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab p s.
     ns_pf_pulse_ell c g lab p s =
     pastecart (fstcart p)
       (sndcart p + (ns_cfac (ns69_h c) (ns_lband lab) *
                     (drop s - ns_vcoord c g lab (sndcart p))) % ns_vt)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_pf_pulse_ell; ns_pf_pulse_phi; ns_pf_pulse_psi; FSTCART_PASTECART;
              SNDCART_PASTECART] THEN
  AP_TERM_TAC THEN VECTOR_ARITH_TAC);;

let NS_PF_PULSE_GOOD_LINE = prove
 (`!(c:ns69ctx) (g:ns69geo) lab p w.
     ns_slot_system c g /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\
     p IN ns_Ecl c g lab /\ &0 <= ns_vcoord c g lab (sndcart p) /\
     ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab /\
     &0 <= w /\ w <= ns_vcoord c g lab (sndcart p)
     ==> ns_pf_pulse_ell c g lab p (lift w) IN ns_Ecl c g lab /\
         ns_pf_pulse_ell c g lab p (lift w) IN ns_Edom c g lab /\
         lift w IN ns_pf_pulse_ival c g lab p /\
         fstcart(ns_pf_pulse_ell c g lab p (lift w)) = fstcart p /\
         ns_vcoord c g lab (sndcart(ns_pf_pulse_ell c g lab p (lift w))) = w /\
         &0 <= w /\ w <= ns_Ls c g lab`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_Edom c g lab` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PULSE_PH_ECL_EDOM) THEN
    ASM_SIMP_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `lift w IN ns_pf_pulse_ival c g lab p` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pf_pulse_ival; IN_INTERVAL_1; LIFT_DROP] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                 `p:real^(3,2)finite_sum`; `lift w`] NS_PF_PULSE_LINE_IN) THEN
  ASM_REWRITE_TAC[LIFT_DROP] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  REWRITE_TAC[NS_PF_PULSE_ELL_EXPLICIT; LIFT_DROP] THEN
  UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_Ecl c g lab` THEN
  REWRITE_TAC[ns_Ecl; ns_ldom; IN_ELIM_THM; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_PULSE_RECT_SHIFT THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;
let NS_PF_PULSE_M2_ENTRIES = prove
 (`!(c:ns69ctx) (g:ns69geo) us E lab y.
     ns_pf_pulse_M2 c g us E lab (&1) y$1$1 =
       ns_llam0 c g lab / sqrt(&1 + ns_lslope c g us lab (drop(sndcart y)) pow 2) +
       E lab (ns_pf_pulse_phi c lab y)$1$1 - ns_ldamp c g us lab (ns_pf_pulse_phi c lab y) /\
     ns_pf_pulse_M2 c g us E lab (&1) y$1$2 = E lab (ns_pf_pulse_phi c lab y)$1$2 /\
     ns_pf_pulse_M2 c g us E lab (&1) y$2$1 = E lab (ns_pf_pulse_phi c lab y)$2$1 /\
     ns_pf_pulse_M2 c g us E lab (&1) y$2$2 =
       --(ns_llam0 c g lab / sqrt(&1 + ns_lslope c g us lab (drop(sndcart y)) pow 2)) +
       E lab (ns_pf_pulse_phi c lab y)$2$2 - ns_ldamp c g us lab (ns_pf_pulse_phi c lab y)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[ns_pf_pulse_M2; ns_pf_pulse_lam; MATRIX_ADD_COMPONENT; MATRIX_SUB_COMPONENT;
           MATRIX_CMUL_COMPONENT; MAT_COMPONENT; LAMBDA_BETA; DIMINDEX_2; ARITH] THEN
  REAL_ARITH_TAC);;

let NS_PF_PULSE_LINE_REAL_ODE = prove
 (`!(c:ns69ctx) (g:ns69geo) us (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2)
    lab zf p w.
     ns_slot_system c g /\ open(ns_Edom c g lab) /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\
     ns_pf_pulse_zsol c g us E lab (zf lab) /\ p IN ns_Edom c g lab /\
     &0 <= ns_vcoord c g lab (sndcart p) /\
     w IN real_interval[&0,ns_vcoord c g lab (sndcart p)]
     ==> ((\w. zf lab (pastecart (fstcart(ns_pf_pulse_psi c g lab p)) (lift w))$1)
          has_real_derivative
          (ns_pf_pulse_M2 c g us E lab (&1) (pastecart (fstcart(ns_pf_pulse_psi c g lab p)) (lift w))$1$1 *
           zf lab (pastecart (fstcart(ns_pf_pulse_psi c g lab p)) (lift w))$1 +
           ns_pf_pulse_M2 c g us E lab (&1) (pastecart (fstcart(ns_pf_pulse_psi c g lab p)) (lift w))$1$2 *
           zf lab (pastecart (fstcart(ns_pf_pulse_psi c g lab p)) (lift w))$2))
         (atreal w within real_interval[&0,ns_vcoord c g lab (sndcart p)]) /\
         ((\w. zf lab (pastecart (fstcart(ns_pf_pulse_psi c g lab p)) (lift w))$2)
          has_real_derivative
          (ns_pf_pulse_M2 c g us E lab (&1) (pastecart (fstcart(ns_pf_pulse_psi c g lab p)) (lift w))$2$1 *
           zf lab (pastecart (fstcart(ns_pf_pulse_psi c g lab p)) (lift w))$1 +
           ns_pf_pulse_M2 c g us E lab (&1) (pastecart (fstcart(ns_pf_pulse_psi c g lab p)) (lift w))$2$2 *
           zf lab (pastecart (fstcart(ns_pf_pulse_psi c g lab p)) (lift w))$2))
         (atreal w within real_interval[&0,ns_vcoord c g lab (sndcart p)])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns_pf_pulse_zsol c g us E lab (zf lab)`) THEN
  REWRITE_TAC[ns_pf_pulse_zsol] THEN STRIP_TAC THEN
  ABBREV_TAC `v = ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum))` THEN
  ABBREV_TAC `q = fstcart(ns_pf_pulse_psi c g lab p)` THEN
  SUBGOAL_THEN `ns_pf_pulse_ival c g lab p = interval[lift(&0),lift v]` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_pf_pulse_ival] THEN
    SUBGOAL_THEN `min (&0) v = &0 /\ max (&0) v = v` (fun th -> REWRITE_TAC[th]) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `lift w IN ns_pf_pulse_ival c g lab p` ASSUME_TAC THENL
   [UNDISCH_TAC `w IN real_interval[&0,v]` THEN
    ASM_REWRITE_TAC[IN_REAL_INTERVAL; IN_INTERVAL_1; LIFT_DROP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                 `p:real^(3,2)finite_sum`; `lift w`] NS_PF_PULSE_LINE_IN) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_pf_pulse_W c g lab)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_W_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((\s. (zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab (pastecart q s))
     has_vector_derivative
     (ns_pf_pulse_M2 c g us E lab (&1) (pastecart q (lift w)) ** zf lab (pastecart q (lift w))))
    (at (lift w) within interval[lift(&0),lift v])`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
    FIRST_ASSUM((fun th -> SUBST1_TAC(SYM(MATCH_MP th
      (ASSUME `pastecart (q:real^(3,2)finite_sum) (lift w) IN ns_pf_pulse_W c g lab`)))) o
      check (fun th -> is_forall(concl th) && can (find_term ((=) `ns_pf_pulse_M2`)) (concl th))) THEN
    MATCH_MP_TAC NS_PF_PULSE_LINE_VDERIV THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_pf_pulse_W c g lab` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. 1 <= i /\ i <= 2
                    ==> ((\x. (zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab
                                (pastecart q (lift x))$i) has_real_derivative
                         (ns_pf_pulse_M2 c g us E lab (&1) (pastecart q (lift w)) **
                          zf lab (pastecart q (lift w)))$i)
                        (atreal w within real_interval[&0,v])`
  (LABEL_TAC "comp") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`\s. (zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab
                          (pastecart q s)$i`;
                   `\s. (ns_pf_pulse_M2 c g us E lab (&1) (pastecart q s) **
                         (zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab
                           (pastecart q s))$i`;
                   `lift(&0)`; `lift v`; `w:real`] NS_PF_PULSE_VDERIV_TO_REAL) THEN
    REWRITE_TAC[LIFT_DROP; o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_LIFT_COMPONENT_WITHIN THEN
    ASM_REWRITE_TAC[DIMINDEX_2];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [USE_THEN "comp" (MP_TAC o SPEC `1`); USE_THEN "comp" (MP_TAC o SPEC `2`)] THEN
  SIMP_TAC[ARITH; MATRIX_VECTOR_MUL_COMPONENT; DIMINDEX_2; DOT_2]);;
let NS_PF_PULSE_LENV_POS = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab v. &0 < ns_lenv c g us lab v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_lenv] THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_EXP_POS_LT]);;

let NS_PF_PULSE_LSLOPE_SQ_LE = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab w.
     &0 < us /\ &0 < ns_Ls c g lab /\ &0 <= w /\ w <= ns_Ls c g lab
     ==> ns_lslope c g us lab w pow 2 <= (&3 * us / &2) pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= w / ns_Ls c g lab /\ w / ns_Ls c g lab <= &1` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE; REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= us * w / ns_Ls c g lab /\ us * w / ns_Ls c g lab <= us`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(us / &2 + us * w / ns_Ls c g lab) pow 2 <= (&3 * us / &2) pow 2` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_lslope; ns_lsign] THEN COND_CASES_TAC THEN
  REWRITE_TAC[REAL_MUL_LID; REAL_MUL_LNEG; REAL_POW_NEG; ARITH]);;

let NS_PF_PULSE_DIV_MONO = prove
 (`!a b x y. &0 < x /\ x <= y /\ &0 <= a /\ a <= b ==> a / y <= b / x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[]]);;

let NS_PF_PULSE_LAMW_BOUNDS = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab w c1 C.
     &0 < us /\ &0 < ns_Ls c g lab /\ &0 <= w /\ w <= ns_Ls c g lab /\ &0 < c1 /\
     c1 <= ns_llam0 c g lab /\ ns_llam0 c g lab <= C
     ==> c1 / sqrt(&1 + (&3 * us / &2) pow 2) <=
         ns_llam0 c g lab / sqrt(&1 + ns_lslope c g us lab w pow 2) /\
         ns_llam0 c g lab / sqrt(&1 + ns_lslope c g us lab w pow 2) <= C /\
         &0 <= ns_llam0 c g lab / sqrt(&1 + ns_lslope c g us lab w pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `w:real`]
         NS_PF_PULSE_LSLOPE_SQ_LE) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= sqrt(&1 + ns_lslope c g us lab w pow 2)` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM SQRT_1] THEN MATCH_MP_TAC SQRT_MONO_LE THEN
    MP_TAC(SPEC `ns_lslope c g us lab w` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_DIV_MONO THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    SUBGOAL_THEN `&0 < sqrt(&1 + ns_lslope c g us lab w pow 2)` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    TRANS_TAC REAL_LE_TRANS `ns_llam0 c g lab * &1` THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `C * &1` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC]);;
let NS_PF_PULSE_STRONG_BOUNDS = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E lab p.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\
     fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
     &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab
     ==> norm(ns_lnorm c g us lab p -
              ns_lBs c g us lab %
              vector[ns_lslope c g us lab (ns_vcoord c g lab (sndcart p));
                     ns_lK c g lab$1; ns_lK c g lab$2]) +
         norm(ns_lnormd c g us lab p)
         <= C / ns_bS (ns_lband lab) /\
         abs(ns_ldamp c g us lab p -
             ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2 *
             ns_lBs c g us lab pow 2 *
             (&1 + ns_lslope c g us lab (ns_vcoord c g lab (sndcart p)) pow 2))
         <= C / ns_bS (ns_lband lab) /\
         onorm(\v. Bf lab p ** v) <= C /\ onorm(\v. Bl lab p ** v) <= C /\
         onorm(\v. E lab p ** v) <= C / ns_bS (ns_lband lab)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_pulse_strong] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 MATCH_MP_TAC (K ALL_TAC))) ASSUME_TAC) THEN
  ASM_REWRITE_TAC[]);;
let NS_PF_PULSE_LOG_LENV = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab x.
     &0 <= ns_Ls c g lab /\ &0 <= x /\ x <= ns_Ls c g lab
     ==> log(ns_lenv c g us lab x) =
         real_integral(real_interval[&0,x]) (ns_lrate c g us lab) -
         real_integral(real_interval[&0,ns_Ls c g lab / &2]) (ns_lrate c g us lab)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `x:real`]
         NS_PF_PULSE_LENV_EXP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LOG_EXP]);;

let NS_PF_PULSE_ABS_MUL_LE = prove
 (`!k x y. &0 <= x /\ x <= y ==> abs(k * x) <= abs k * y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]);;

let NS_PF_PULSE_LINE_Z_BOUNDS = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E lab zf p.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ lab IN ns_labels c g /\ &0 < c1 /\ &0 < us /\
     ns_slot_system c g /\ open(ns_Edom c g lab) /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\ &0 < ns_bS (ns_lband lab) /\
     &8 * (C / ns_bS (ns_lband lab)) <= c1 / sqrt(&1 + (&3 * us / &2) pow 2) /\
     ns_pf_pulse_zsol c g us E lab (zf lab) /\
     p IN ns_Ecl c g lab /\ fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
     &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab
     ==> !w. w IN real_interval[&0,ns_vcoord c g lab (sndcart p)]
             ==> &0 < zf lab (pastecart (fstcart(ns_pf_pulse_psi c g lab p)) (lift w))$1 /\
                 abs(zf lab (pastecart (fstcart(ns_pf_pulse_psi c g lab p)) (lift w))$2) <=
                 (&2 * (C / ns_bS (ns_lband lab)) / (c1 / sqrt(&1 + (&3 * us / &2) pow 2))) *
                 zf lab (pastecart (fstcart(ns_pf_pulse_psi c g lab p)) (lift w))$1 /\
                 abs(log(zf lab (pastecart (fstcart(ns_pf_pulse_psi c g lab p)) (lift w))$1) -
                     log(ns_lenv c g us lab w)) <= (&3 * (C / ns_bS (ns_lband lab))) * w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns_pf_pulse_zsol c g us E lab (zf lab)`) THEN
  REWRITE_TAC[ns_pf_pulse_zsol] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PULSE_STRONG_LABEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_Ls c g lab` ASSUME_TAC THENL
   [REWRITE_TAC[ns_Ls] THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
     [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_Edom c g lab` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PULSE_PH_ECL_EDOM) THEN
    ASM_SIMP_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < C` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `v = ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum))` THEN
  ABBREV_TAC `q = fstcart(ns_pf_pulse_psi c g lab p)` THEN
  ABBREV_TAC `eps = C / ns_bS (ns_lband lab)` THEN
  ABBREV_TAC `lam0 = c1 / sqrt(&1 + (&3 * us / &2) pow 2)` THEN
  SUBGOAL_THEN `&0 < eps /\ &0 < lam0` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["eps"; "lam0"] THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LT_DIV THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SQRT_POS_LT THEN
    MP_TAC(SPEC `&3 * us / &2` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. &0 <= x /\ x <= ns_Ls c g lab
        ==> log(ns_lenv c g us lab x) =
            real_integral(real_interval[&0,x]) (ns_lrate c g us lab) -
            real_integral(real_interval[&0,ns_Ls c g lab / &2]) (ns_lrate c g us lab)`
  (LABEL_TAC "loglenv") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_PULSE_LOG_LENV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\w. (zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab
           (pastecart q (lift w))$1`;
    `\w. (zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab
           (pastecart q (lift w))$2`;
    `\w. ns_pf_pulse_M2 c g us E lab (&1) (pastecart q (lift w))$1$1`;
    `\w. ns_pf_pulse_M2 c g us E lab (&1) (pastecart q (lift w))$1$2`;
    `\w. ns_pf_pulse_M2 c g us E lab (&1) (pastecart q (lift w))$2$1`;
    `\w. ns_pf_pulse_M2 c g us E lab (&1) (pastecart q (lift w))$2$2`;
    `\w. real_integral(real_interval[&0,w]) (ns_lrate c g us lab) -
         real_integral(real_interval[&0,ns_Ls c g lab / &2]) (ns_lrate c g us lab)`;
    `ns_lrate c g us lab`; `v:real`; `lam0:real`; `eps:real`; `ns_lenv c g us lab (&0)`;
    `C + &2 * eps +
     abs(ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2 *
         ns_lBs c g us lab pow 2) * (&1 + (&3 * us / &2) pow 2)`;
    `&2 * eps`] NS_PF_PULSE_BARRIER) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ALL_TAC; ALL_TAC] THENL
   [ASM_REWRITE_TAC[NS_PF_PULSE_LENV_POS] THEN
    SUBGOAL_THEN `ns_pf_pulse_ival c g lab p = interval[lift(&0),lift v]` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[ns_pf_pulse_ival] THEN
      SUBGOAL_THEN `min (&0) v = &0 /\ max (&0) v = v` (fun th -> REWRITE_TAC[th]) THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                   `p:real^(3,2)finite_sum`; `lift(&0)`] NS_PF_PULSE_LINE_IN) THEN
    ASM_REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP; REAL_LE_REFL] THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `(zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab
        (pastecart q (lift(&0))) = vector[ns_lenv c g us lab (&0); &0]`
    ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `ns_lenv`)) (concl th))) THEN
      ASM_REWRITE_TAC[SNDCART_PASTECART; LIFT_DROP];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[VECTOR_2] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MP_TAC(SPEC `&3 * us / &2` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `w:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 <= w /\ w <= v` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `w IN real_interval[&0,v]` THEN REWRITE_TAC[IN_REAL_INTERVAL]; ALL_TAC] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                   `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                   `lab:num#(int#int#int)#bool`;
                   `zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                   `p:real^(3,2)finite_sum`; `w:real`] NS_PF_PULSE_LINE_REAL_ODE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                   `v:real`; `w:real`] NS_PF_PULSE_LAM_DERIV) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC THEN ASM_REWRITE_TAC[]] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                   `p:real^(3,2)finite_sum`; `w:real`] NS_PF_PULSE_GOOD_LINE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                   `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                   `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                   `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                   `lab:num#(int#int#int)#bool`; `ns_pf_pulse_ell c g lab p (lift w)`]
           NS_PF_PULSE_STRONG_BOUNDS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `w:real`;
                   `c1:real`; `C:real`] NS_PF_PULSE_LAMW_BOUNDS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[]] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `w:real`]
           NS_PF_PULSE_LSLOPE_SQ_LE) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN
     `abs(ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2 *
          ns_lBs c g us lab pow 2 * (&1 + ns_lslope c g us lab w pow 2)) <=
      abs(ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2 *
          ns_lBs c g us lab pow 2) * (&1 + (&3 * us / &2) pow 2)`
    ASSUME_TAC THENL
     [SUBGOAL_THEN
       `ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2 *
        ns_lBs c g us lab pow 2 * (&1 + ns_lslope c g us lab w pow 2) =
        (ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2 *
         ns_lBs c g us lab pow 2) * (&1 + ns_lslope c g us lab w pow 2)`
      SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC NS_PF_PULSE_ABS_MUL_LE THEN
      MP_TAC(SPEC `ns_lslope c g us lab w` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN
     `ns_pf_pulse_phi c lab (pastecart q (lift w)) = ns_pf_pulse_ell c g lab p (lift w)`
    ASSUME_TAC THENL [REWRITE_TAC[ns_pf_pulse_ell] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `!i j. abs((E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2) lab
                  (ns_pf_pulse_ell c g lab p (lift w))$i$j) <= eps`
    (LABEL_TAC "Eij") THENL
     [REPEAT GEN_TAC THEN
      TRANS_TAC REAL_LE_TRANS
       `onorm(\v. (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2) lab
                    (ns_pf_pulse_ell c g lab p (lift w)) ** v)` THEN
      ASM_REWRITE_TAC[MATRIX_COMPONENT_LE_ONORM];
      ALL_TAC] THEN
    REWRITE_TAC[NS_PF_PULSE_M2_ENTRIES] THEN
    ASM_REWRITE_TAC[SNDCART_PASTECART; LIFT_DROP; ns_lrate] THEN
    USE_THEN "Eij" (fun th -> MP_TAC(SPECL [`1`; `1`] th) THEN MP_TAC(SPECL [`1`; `2`] th) THEN
                              MP_TAC(SPECL [`2`; `1`] th) THEN MP_TAC(SPECL [`2`; `2`] th)) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "bar") THEN X_GEN_TAC `w:real` THEN DISCH_TAC THEN
  USE_THEN "bar" (MP_TAC o SPEC `w:real`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= w /\ w <= v` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `w IN real_interval[&0,v]` THEN REWRITE_TAC[IN_REAL_INTERVAL]; ALL_TAC] THEN
  USE_THEN "loglenv" (MP_TAC o SPEC `w:real`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  USE_THEN "loglenv" (MP_TAC o SPEC `&0`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
  REAL_ARITH_TAC);;
(* Algebra of the explicit frame at a good point.                          *)
let NS_PF_PULSE_ABS_SUB_NORM = prove
 (`!x y:real^N. abs(norm x - norm y) <= norm(x - y)`,
  REWRITE_TAC[REAL_ABS_SUB_NORM]);;

let NS_PF_PULSE_TAU_NEAR = prove
 (`!(n:real^3) B s k1 k2.
     &0 <= B /\ k1 pow 2 + k2 pow 2 = &1
     ==> abs(sqrt(n$2 pow 2 + n$3 pow 2) - B) <= norm(n - B % vector[s; k1; k2])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`vector[(n:real^3)$2; n$3]:real^2`; `B % vector[k1; k2]:real^2`]
         NS_PF_PULSE_ABS_SUB_NORM) THEN
  SUBGOAL_THEN `norm(vector[(n:real^3)$2; n$3]:real^2) = sqrt(n$2 pow 2 + n$3 pow 2) /\
                norm(B % vector[k1; k2]:real^2) = B`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[NORM_MUL; vector_norm; DOT_2; VECTOR_2; GSYM REAL_POW_2] THEN
    ASM_REWRITE_TAC[SQRT_1; REAL_MUL_RID] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_TRANS) THEN
  REWRITE_TAC[vector_norm] THEN MATCH_MP_TAC SQRT_MONO_LE THEN
  REWRITE_TAC[DOT_2; DOT_3; VECTOR_2; VECTOR_3; VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  MP_TAC(SPEC `(n:real^3)$1 - B * s` REAL_LE_SQUARE) THEN
  MP_TAC(SPEC `(n:real^3)$2 - B * k1` REAL_LE_SQUARE) THEN
  MP_TAC(SPEC `(n:real^3)$3 - B * k2` REAL_LE_SQUARE) THEN REAL_ARITH_TAC);;

let NS_PF_PULSE_LK_UNIT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     &0 < ns_llam0 c g lab ==> ns_lK c g lab$1 pow 2 + ns_lK c g lab$2 pow 2 = &1`,
  REPEAT GEN_TAC THEN
  ASM_CASES_TAC `ns_shear c (ns_lband lab) (ns69g_x0 g lab) = vec 0` THENL
   [ASM_REWRITE_TAC[ns_llam0; ns_lN; VECTOR_MUL_RZERO; VEC_COMPONENT; NORM_0] THEN
    REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID; REAL_NEG_0; REAL_MUL_LZERO; SQRT_0; REAL_LT_REFL];
    ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[ns_lK; VECTOR_2; ns_lN; VECTOR_MUL_COMPONENT; VECTOR_NEG_COMPONENT] THEN
  ABBREV_TAC `sh = ns_shear c (ns_lband lab) (ns69g_x0 g lab)` THEN
  SUBGOAL_THEN `norm(sh:real^2) pow 2 = sh$1 pow 2 + sh$2 pow 2` ASSUME_TAC THENL
   [REWRITE_TAC[NORM_POW_2; DOT_2] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(norm(sh:real^2) = &0)` ASSUME_TAC THENL [ASM_REWRITE_TAC[NORM_EQ_0]; ALL_TAC] THEN
  UNDISCH_TAC `norm(sh:real^2) pow 2 = sh$1 pow 2 + sh$2 pow 2` THEN
  UNDISCH_TAC `~(norm(sh:real^2) = &0)` THEN CONV_TAC REAL_FIELD);;

let NS_PF_PULSE_BF_COMPONENTS = prove
 (`!(n:real^3) mu (z:real^2).
     (ns_pf_pulse_bf n mu ** z)$1 = (n$2 pow 2 + n$3 pow 2) * (z$1 + z$2) /\
     (ns_pf_pulse_bf n mu ** z)$2 * n$3 - (ns_pf_pulse_bf n mu ** z)$3 * n$2 =
     mu * (n$2 pow 2 + n$3 pow 2) * (z$1 - z$2)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[ns_pf_pulse_bf; MATRIX_VECTOR_MUL_COMPONENT; DIMINDEX_3; ARITH; DOT_2; VECTOR_2;
           VECTOR_3] THEN
  CONJ_TAC THEN CONV_TAC REAL_RING);;

let NS_PF_PULSE_MU_TAU_BOUND = prove
 (`!(n:real^3) mu C.
     onorm(\v. ns_pf_pulse_bf n mu ** v) <= C
     ==> abs(mu) * sqrt(n$2 pow 2 + n$3 pow 2) <= &2 * C`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i j. abs(ns_pf_pulse_bf n mu$i$j) <= C` MP_TAC THENL
   [REPEAT GEN_TAC THEN TRANS_TAC REAL_LE_TRANS `onorm(\v. ns_pf_pulse_bf n mu ** v)` THEN
    ASM_REWRITE_TAC[MATRIX_COMPONENT_LE_ONORM];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(SPECL [`2`; `1`] th) THEN MP_TAC(SPECL [`2`; `2`] th) THEN
                       MP_TAC(SPECL [`3`; `1`] th) THEN MP_TAC(SPECL [`3`; `2`] th)) THEN
  REWRITE_TAC[ns_pf_pulse_bf; VECTOR_2; VECTOR_3] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `abs(mu * (n:real^3)$3) <= C /\ abs(mu * n$2) <= C` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs(mu) * sqrt((n:real^3)$2 pow 2 + n$3 pow 2) =
                sqrt((mu * n$2) pow 2 + (mu * n$3) pow 2)` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_MUL; GSYM REAL_ADD_LDISTRIB] THEN
    SIMP_TAC[SQRT_MUL; REAL_LE_POW_2; REAL_LE_ADD; POW_2_SQRT_ABS];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LSQRT THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(mu * (n:real^3)$2) pow 2 <= C pow 2 /\ (mu * n$3) pow 2 <= C pow 2` MP_TAC THENL
   [REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC;
    MP_TAC(SPEC `C:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC]);;
let NS_PF_PULSE_TH1_ARITH = prove
 (`!u1 u2 rho t Bs eps c1 C.
     &0 < u1 /\ abs u2 <= rho * u1 /\ rho <= &1 / &4 /\ &0 <= t /\ abs(t - Bs) <= eps /\
     c1 <= Bs /\ Bs <= C /\ &0 < c1 /\ eps <= c1 / &2
     ==> &3 / &16 * c1 pow 2 * u1 <= t pow 2 * (u1 + u2) /\
         t pow 2 * (u1 + u2) <= &5 * C pow 2 * u1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `c1 / &2 <= t /\ t <= &2 * C` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(c1 / &2) pow 2 <= t pow 2 /\ t pow 2 <= (&2 * C) pow 2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&3 / &4 * u1 <= u1 + u2 /\ u1 + u2 <= &5 / &4 * u1` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `rho * u1 <= &1 / &4 * u1` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(c1 / &2) pow 2 * (&3 / &4 * u1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EQ_IMP_LE THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC];
    TRANS_TAC REAL_LE_TRANS `(&2 * C) pow 2 * (&5 / &4 * u1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN REAL_ARITH_TAC]]);;

let NS_PF_PULSE_RATIO_ARITH = prove
 (`!u1 u2 rho t Bs eps c1 C mu.
     &0 < u1 /\ abs u2 <= rho * u1 /\ &0 <= rho /\ &0 <= t /\ abs(t - Bs) <= eps /\
     c1 <= Bs /\ Bs <= C /\ &0 < c1 /\ eps <= c1 / &2 /\ abs(mu) * t <= &2 * C
     ==> abs(mu * t * (u1 - u2) - mu / Bs * t pow 2 * (u1 + u2)) <=
         ((&2 * C) / c1) * (eps + &3 * C * rho) * u1`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Bs` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `mu * t * (u1 - u2) - mu / Bs * t pow 2 * (u1 + u2) =
    ((mu * t) / Bs) * ((Bs - t) * u1 - (Bs + t) * u2)`
  SUBST1_TAC THENL [UNDISCH_TAC `&0 < Bs` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN
  SUBGOAL_THEN `abs((mu * t) / Bs) <= (&2 * C) / c1` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_DIV; REAL_ABS_MUL] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= t ==> abs t = t`; REAL_ARITH `&0 < b ==> abs b = b`] THEN
    MATCH_MP_TAC NS_PF_PULSE_DIV_MONO THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((Bs - t) * u1 - (Bs + t) * u2) <= (eps + &3 * C * rho) * u1` ASSUME_TAC THENL
   [SUBGOAL_THEN `abs((Bs - t) * u1) <= eps * u1` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL] THEN ASM_SIMP_TAC[REAL_ARITH `&0 < u ==> abs u = u`] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `abs((Bs + t) * u2) <= (&3 * C) * (rho * u1)` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS]);;
let NS_PF_PULSE_BAND_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     &0 <= ns69_h c /\ ns69_h c <= &1 /\ 6 <= ns_lband lab /\ &0 < ns69g_r0 g
     ==> ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
         &0 < ns_cband (ns69_h c) (ns_lband lab) /\ &0 < ns_cfac (ns69_h c) (ns_lband lab) /\
         &1 <= ns_bS (ns_lband lab) /\ &0 < ns_Ls c g lab /\
         ns_Ls c g lab <= &2 * ns69g_r0 g * ns_Tg * ns_bS (ns_lband lab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_PULSE_PH_CLEV_LE) THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_PULSE_PH_CBAND) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PULSE_PH_LS) THEN
  SUBGOAL_THEN `4 <= ns_lband lab` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [REWRITE_TAC[ns_cfac] THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN MP_TAC NS_PF_PULSE_PH_TG THEN REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_POS_LT THEN REWRITE_TAC[NS_PF_PULSE_PH_BQ]];
    REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 pow 2` THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[REAL_POS; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
    REWRITE_TAC[ns_Ls] THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
     [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[]]]);;

let ns_pf_pulse_lam0 = new_definition
 `ns_pf_pulse_lam0 c1 us = c1 / sqrt(&1 + (&3 * us / &2) pow 2)`;;

let ns_pf_pulse_cG = new_definition
 `ns_pf_pulse_cG C r0 = &6 * C * r0 * ns_Tg`;;

let ns_pf_pulse_clo = new_definition
 `ns_pf_pulse_clo C c1 r0 = &3 / &16 * c1 pow 2 * exp(--(ns_pf_pulse_cG C r0))`;;

let ns_pf_pulse_chi = new_definition
 `ns_pf_pulse_chi C c1 us r0 =
    max (&5 * C pow 2 * exp(ns_pf_pulse_cG C r0))
        (((&2 * C) / c1) * (&1 + &6 * C / ns_pf_pulse_lam0 c1 us) * (&16 / (&3 * c1 pow 2)) * C)`;;
let NS_PF_PULSE_TH_BOUNDS = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E lab zf p.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ lab IN ns_labels c g /\ &0 < c1 /\ &0 < us /\
     ns_slot_system c g /\ open(ns_Edom c g lab) /\
     &0 <= ns69_h c /\ ns69_h c <= &1 /\ 6 <= ns_lband lab /\
     &8 * (C / ns_bS (ns_lband lab)) <= ns_pf_pulse_lam0 c1 us /\
     ns_pf_pulse_zsol c g us E lab (zf lab) /\
     p IN ns_Ecl c g lab /\ fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
     &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab
     ==> ns_pf_pulse_clo C c1 (ns69g_r0 g) *
         ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)) <=
         ns_pf_pulse_th c g Bf zf lab p$1 /\
         ns_pf_pulse_th c g Bf zf lab p$1 <=
         ns_pf_pulse_chi C c1 us (ns69g_r0 g) *
         ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)) /\
         abs((ns_pf_pulse_th c g Bf zf lab p$2 * ns_lnorm c g us lab p$3 -
              ns_pf_pulse_th c g Bf zf lab p$3 * ns_lnorm c g us lab p$2) /
             sqrt(ns_lnorm c g us lab p$2 pow 2 + ns_lnorm c g us lab p$3 pow 2) -
             ns_lc0 c g lab *
             sqrt(&1 + ns_lslope c g us lab (ns_vcoord c g lab (sndcart p)) pow 2) *
             ns_pf_pulse_th c g Bf zf lab p$1)
         <= ns_pf_pulse_chi C c1 us (ns69g_r0 g) / ns_bS (ns_lband lab) *
            ns_pf_pulse_th c g Bf zf lab p$1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PULSE_BAND_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PULSE_STRONG_LABEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_Edom c g lab` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PULSE_PH_ECL_EDOM) THEN
    ASM_SIMP_TAC[SUBSET];
    ALL_TAC] THEN
  (* the line bounds at the end point w = v *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`;
                 `zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                 `p:real^(3,2)finite_sum`] NS_PF_PULSE_LINE_Z_BOUNDS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM ns_pf_pulse_lam0] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum))`) THEN
  ANTS_TAC THENL [REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `pastecart (fstcart(ns_pf_pulse_psi c g lab p))
              (lift(ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum)))) =
    ns_pf_pulse_psi c g lab p`
  SUBST1_TAC THENL [REWRITE_TAC[ns_pf_pulse_psi; FSTCART_PASTECART]; ALL_TAC] THEN
  REWRITE_TAC[GSYM ns_pf_pulse_lam0] THEN
  ABBREV_TAC `v = ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum))` THEN
  ABBREV_TAC `u1 = (zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab
                     (ns_pf_pulse_psi c g lab p)$1` THEN
  ABBREV_TAC `u2 = (zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab
                     (ns_pf_pulse_psi c g lab p)$2` THEN
  ABBREV_TAC `eps = C / ns_bS (ns_lband lab)` THEN
  ABBREV_TAC `lam0 = ns_pf_pulse_lam0 c1 us` THEN
  STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_PULSE_STRONG_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab p =
    ns_pf_pulse_bf (ns_lnorm c g us lab p) (ns_pf_pulse_mu c g us lab p)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `n = ns_lnorm c g us lab p` THEN
  ABBREV_TAC `mu = ns_pf_pulse_mu c g us lab p` THEN
  ABBREV_TAC `Bs = ns_lBs c g us lab` THEN
  SUBGOAL_THEN `ns_pf_pulse_th c g Bf zf lab p$1 = ((n:real^3)$2 pow 2 + n$3 pow 2) * (u1 + u2) /\
                ns_pf_pulse_th c g Bf zf lab p$2 * n$3 - ns_pf_pulse_th c g Bf zf lab p$3 * n$2 =
                mu * (n$2 pow 2 + n$3 pow 2) * (u1 - u2)`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_pf_pulse_th; NS_PF_PULSE_BF_COMPONENTS]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* norms near the frame *)
  SUBGOAL_THEN `abs(sqrt((n:real^3)$2 pow 2 + n$3 pow 2) - Bs) <= eps` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `norm((n:real^3) - Bs % vector[ns_lslope c g us lab v; ns_lK c g lab$1; ns_lK c g lab$2])` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_PULSE_TAU_NEAR THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; MATCH_MP_TAC NS_PF_PULSE_LK_UNIT THEN ASM_REAL_ARITH_TAC];
      MP_TAC(ISPEC `ns_lnormd c g us lab p` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(mu) * sqrt((n:real^3)$2 pow 2 + n$3 pow 2) <= &2 * C` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_MU_TAU_BOUND THEN
    UNDISCH_TAC `onorm (\v. (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab p ** v) <= C` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `t = sqrt((n:real^3)$2 pow 2 + n$3 pow 2)` THEN
  SUBGOAL_THEN `&0 <= t /\ (n:real^3)$2 pow 2 + n$3 pow 2 = t pow 2` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[SQRT_POS_LE] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LE THEN MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_LE_POW_2];
      CONV_TAC SYM_CONV THEN MATCH_MP_TAC SQRT_POW_2 THEN
      MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_LE_POW_2]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  (* constants *)
  SUBGOAL_THEN `&0 < lam0 /\ lam0 <= c1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "lam0" THEN REWRITE_TAC[ns_pf_pulse_lam0] THEN
    SUBGOAL_THEN `&1 <= sqrt(&1 + (&3 * us / &2) pow 2)` ASSUME_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM SQRT_1] THEN MATCH_MP_TAC SQRT_MONO_LE THEN
      MP_TAC(SPEC `&3 * us / &2` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 <= x ==> &0 < x`] THEN
      TRANS_TAC REAL_LE_TRANS `c1 * &1` THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < eps /\ eps <= c1 / &2 /\ &2 * eps / lam0 <= &1 / &4 /\ &0 <= &2 * eps / lam0`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < eps` ASSUME_TAC THENL
     [EXPAND_TAC "eps" THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `eps / lam0 <= &1 / &8` MP_TAC THENL
       [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`u1:real`; `u2:real`; `&2 * eps / lam0`; `t:real`; `Bs:real`; `eps:real`;
                `c1:real`; `C:real`] NS_PF_PULSE_TH1_ARITH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ABBREV_TAC `Lv = ns_lenv c g us lab v` THEN
  SUBGOAL_THEN `&0 < Lv` ASSUME_TAC THENL
   [EXPAND_TAC "Lv" THEN REWRITE_TAC[NS_PF_PULSE_LENV_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ns_bS (ns_lband lab) = &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `G = ns_pf_pulse_cG C (ns69g_r0 g)` THEN
  SUBGOAL_THEN `(&3 * eps) * v <= G` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[ns_pf_pulse_cG] THEN
    TRANS_TAC REAL_LE_TRANS `(&3 * eps) * ns_Ls c g lab` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS
     `(&3 * eps) * (&2 * ns69g_r0 g * ns_Tg * ns_bS (ns_lband lab))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN EXPAND_TAC "eps" THEN
    UNDISCH_TAC `~(ns_bS (ns_lband lab) = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(--G) * Lv <= u1 /\ u1 <= exp G * Lv` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `abs(log u1 - log Lv) <= G` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `exp(log Lv - G)` THEN CONJ_TAC THENL
       [ASM_SIMP_TAC[REAL_EXP_SUB; EXP_LOG] THEN REWRITE_TAC[REAL_EXP_NEG; real_div] THEN
        REAL_ARITH_TAC;
        GEN_REWRITE_TAC RAND_CONV [GSYM(MATCH_MP EXP_LOG (ASSUME `&0 < u1`))] THEN
        REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC];
      TRANS_TAC REAL_LE_TRANS `exp(log Lv + G)` THEN CONJ_TAC THENL
       [GEN_REWRITE_TAC LAND_CONV [GSYM(MATCH_MP EXP_LOG (ASSUME `&0 < u1`))] THEN
        REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC;
        ASM_SIMP_TAC[REAL_EXP_ADD; EXP_LOG] THEN REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < c1 pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&3 / &16 * c1 pow 2 * u1` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ns_pf_pulse_clo] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    TRANS_TAC REAL_LE_TRANS `&5 * C pow 2 * u1` THEN ASM_REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS `(&5 * C pow 2 * exp G) * Lv` THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
      MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [REWRITE_TAC[ns_pf_pulse_chi] THEN ASM_REWRITE_TAC[REAL_LE_MAX; REAL_LE_REFL];
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < t /\ &0 < Bs` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_lc0 c g lab * sqrt(&1 + ns_lslope c g us lab v pow 2) = mu / Bs` ASSUME_TAC THENL
   [EXPAND_TAC "mu" THEN REWRITE_TAC[ns_pf_pulse_mu] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&0 < Bs` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(mu * t pow 2 * (u1 - u2)) / t -
    ns_lc0 c g lab * sqrt(&1 + ns_lslope c g us lab v pow 2) * t pow 2 * (u1 + u2) =
    mu * t * (u1 - u2) - mu / Bs * t pow 2 * (u1 + u2)`
  SUBST1_TAC THENL
   [UNDISCH_TAC `ns_lc0 c g lab * sqrt(&1 + ns_lslope c g us lab v pow 2) = mu / Bs` THEN
    MAP_EVERY UNDISCH_TAC [`&0 < t`; `&0 < Bs`] THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPECL [`u1:real`; `u2:real`; `&2 * eps / lam0`; `t:real`; `Bs:real`; `eps:real`;
                `c1:real`; `C:real`; `mu:real`] NS_PF_PULSE_RATIO_ARITH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_TRANS) THEN
  ABBREV_TAC `K1 = ((&2 * C) / c1) * (&1 + &6 * C / lam0)` THEN
  ABBREV_TAC `K2 = &16 / (&3 * c1 pow 2)` THEN
  SUBGOAL_THEN `&0 <= K1 /\ &0 < K2` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["K1"; "K2"] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= &1 + x`) THEN
        MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `((&2 * C) / c1) * (eps + &3 * C * &2 * eps / lam0) * u1 = K1 * eps * u1`
  SUBST1_TAC THENL
   [EXPAND_TAC "K1" THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `u1 <= K2 * (t pow 2 * (u1 + u2))` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `K2 * (&3 / &16 * c1 pow 2 * u1)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EQ_IMP_LE THEN EXPAND_TAC "K2" THEN
      UNDISCH_TAC `&0 < c1 pow 2` THEN CONV_TAC REAL_FIELD;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `K1 * eps * K2 * (t pow 2 * (u1 + u2))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `K1 * eps * K2 * (t pow 2 * (u1 + u2)) =
                (K1 * K2 * C) / ns_bS (ns_lband lab) * t pow 2 * (u1 + u2)`
  SUBST1_TAC THENL
   [EXPAND_TAC "eps" THEN UNDISCH_TAC `~(ns_bS (ns_lband lab) = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
   [ALL_TAC;
    TRANS_TAC REAL_LE_TRANS `&3 / &16 * c1 pow 2 * u1` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC] THEN
  REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
   [ALL_TAC; MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC] THEN
  REWRITE_TAC[ns_pf_pulse_chi; REAL_LE_MAX] THEN DISJ2_TAC THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY EXPAND_TAC ["K1"; "K2"] THEN
  REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN REAL_ARITH_TAC);;

(* ODE_JETS for an index set: dummy data off the set.                      *)
let NS_PF_PULSE_ODE_JETS_SET = prove
 (`!(Ix:I->bool) (W:I->real^(M,1)finite_sum->bool) (A:I->real^(M,1)finite_sum->real^N^N)
    (g:I->real^(M,1)finite_sum->real^N) (z:I->real^(M,1)finite_sum->real^N)
    (X:I->real^M->bool) (L:I->real) (S:I->real) (sg:I->real^M->real) (om:I->real^M->real)
    (Lam:I->real->real) (r:I->real->real) K0 C0.
     (!ix. ix IN Ix
           ==> open(W ix) /\ (!i j. smooth_map_on (W ix) (\y. lift(A ix y$i$j))) /\
               smooth_map_on (W ix) (g ix) /\ smooth_map_on (W ix) (z ix) /\
               (!y. y IN W ix
                    ==> partial_derivative (dimindex(:M) + 1) (z ix) y = A ix y ** z ix y + g ix y)) /\
     (!ix x v. ix IN Ix /\ x IN X ix /\ &0 <= v /\ v <= L ix ==> pastecart x (lift v) IN W ix) /\
     (!ix. ix IN Ix ==> &1 <= S ix /\ &0 <= L ix /\ L ix <= C0 * S ix) /\ &0 <= K0 /\ &0 <= C0 /\
     (!ix x. ix IN Ix /\ x IN X ix ==> S ix <= sg ix x /\ &0 <= om ix x) /\
     (!ix w. ix IN Ix /\ &0 <= w /\ w <= L ix
             ==> (Lam ix has_real_derivative r ix w) (atreal w within real_interval[&0,L ix])) /\
     (!ix x v y. ix IN Ix /\ x IN X ix /\ &0 <= v /\ v <= L ix
                 ==> y dot (A ix (pastecart x (lift v)) ** y) <= (r ix v + K0 / S ix) * (y dot y)) /\
     (!l. ALL (\i. 1 <= i /\ i <= dimindex(:(M,1)finite_sum)) l
          ==> ?C b. !ix x v i j. ix IN Ix /\ x IN X ix /\ &0 <= v /\ v <= L ix
                    ==> norm(iterated_partial l (\y. lift(A ix y$i$j)) (pastecart x (lift v))) <=
                        C * sg ix x pow b) /\
     (!l. ALL (\i. 1 <= i /\ i <= dimindex(:(M,1)finite_sum)) l
          ==> ?C b. !ix x v. ix IN Ix /\ x IN X ix /\ &0 <= v /\ v <= L ix
                    ==> norm(iterated_partial l (g ix) (pastecart x (lift v))) <=
                        C * sg ix x pow b * om ix x * exp(Lam ix v)) /\
     (!l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l
          ==> ?C b. !ix x. ix IN Ix /\ x IN X ix
                    ==> norm(iterated_partial l (z ix) (pastecart x (lift(&0)))) <=
                        C * sg ix x pow b * om ix x * exp(Lam ix (&0)))
     ==> !l. ALL (\i. 1 <= i /\ i <= dimindex(:(M,1)finite_sum)) l
             ==> ?C b. !ix x v. ix IN Ix /\ x IN X ix /\ &0 <= v /\ v <= L ix
                       ==> norm(iterated_partial l (z ix) (pastecart x (lift v))) <=
                           C * sg ix x pow b * om ix x * exp(Lam ix v)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "h1") (CONJUNCTS_THEN2 (LABEL_TAC "h2")
   (CONJUNCTS_THEN2 (LABEL_TAC "h3") (CONJUNCTS_THEN2 (LABEL_TAC "h4")
   (CONJUNCTS_THEN2 (LABEL_TAC "h5") (CONJUNCTS_THEN2 (LABEL_TAC "h6")
   (CONJUNCTS_THEN2 (LABEL_TAC "h7") (CONJUNCTS_THEN2 (LABEL_TAC "h8")
   (CONJUNCTS_THEN2 (LABEL_TAC "h9") (CONJUNCTS_THEN2 (LABEL_TAC "h10")
   (LABEL_TAC "h11"))))))))))) THEN
  MP_TAC(ISPECL [`\ix. if ix IN Ix then (W:I->real^(M,1)finite_sum->bool) ix else {}`;
                 `A:I->real^(M,1)finite_sum->real^N^N`; `g:I->real^(M,1)finite_sum->real^N`;
                 `z:I->real^(M,1)finite_sum->real^N`;
                 `\ix. if ix IN Ix then (X:I->real^M->bool) ix else {}`;
                 `\ix. if ix IN Ix then (L:I->real) ix else &0`;
                 `\ix. if ix IN Ix then (S:I->real) ix else &1`;
                 `sg:I->real^M->real`; `om:I->real^M->real`;
                 `\ix. if ix IN Ix then (Lam:I->real->real) ix else (\w. &0)`;
                 `\ix. if ix IN Ix then (r:I->real->real) ix else (\w. &0)`;
                 `K0:real`; `C0:real`] NS_PF_PULSE_ODE_JETS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [GEN_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[OPEN_EMPTY; NS_PF_CLASSES_SMOOTH_EMPTY; NOT_IN_EMPTY];
      REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[NOT_IN_EMPTY];
      GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[];
      ASM_REWRITE_TAC[];
      REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[NOT_IN_EMPTY];
      REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_CONST];
      REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[NOT_IN_EMPTY];
      X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
      USE_THEN "h9" (MP_TAC o SPEC `l:num list`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `Cc:real` (X_CHOOSE_TAC `bb:num`)) THEN
      MAP_EVERY EXISTS_TAC [`Cc:real`; `bb:num`] THEN
      REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[NOT_IN_EMPTY];
      X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
      USE_THEN "h10" (MP_TAC o SPEC `l:num list`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `Cc:real` (X_CHOOSE_TAC `bb:num`)) THEN
      MAP_EVERY EXISTS_TAC [`Cc:real`; `bb:num`] THEN
      REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[NOT_IN_EMPTY];
      X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
      USE_THEN "h11" (MP_TAC o SPEC `l:num list`) THEN
      ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `Cc:real` (X_CHOOSE_TAC `bb:num`)) THEN
      MAP_EVERY EXISTS_TAC [`Cc:real`; `bb:num`] THEN
      REPEAT GEN_TAC THEN COND_CASES_TAC THEN ASM_SIMP_TAC[NOT_IN_EMPTY]];
    ALL_TAC] THEN
  DISCH_TAC THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cc:real` (X_CHOOSE_TAC `bb:num`)) THEN
  MAP_EVERY EXISTS_TAC [`Cc:real`; `bb:num`] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`ix:I`; `x:real^M`; `v:real`]) THEN ASM_REWRITE_TAC[]);;
(* Base points of good points: the set X of the jets argument.            *)
let ns_pf_pulse_X = new_definition
 `ns_pf_pulse_X (c:ns69ctx) (g:ns69geo) lab =
    {q:real^(3,2)finite_sum |
       fstcart q IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
       !w. &0 <= w /\ w <= ns_Ls c g lab
           ==> ns_pf_pulse_phi c lab (pastecart q (lift w)) IN ns_Ecl c g lab /\
               ns_vcoord c g lab (sndcart(ns_pf_pulse_phi c lab (pastecart q (lift w)))) = w}`;;

let NS_PF_PULSE_X_GOOD = prove
 (`!(c:ns69ctx) (g:ns69geo) lab q w.
     q IN ns_pf_pulse_X c g lab /\ &0 <= w /\ w <= ns_Ls c g lab
     ==> ns_pf_pulse_phi c lab (pastecart q (lift w)) IN ns_Ecl c g lab /\
         fstcart(ns_pf_pulse_phi c lab (pastecart q (lift w))) IN
           ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
         ns_vcoord c g lab (sndcart(ns_pf_pulse_phi c lab (pastecart q (lift w)))) = w`,
  REWRITE_TAC[ns_pf_pulse_X; IN_ELIM_THM] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[ns_pf_pulse_phi; FSTCART_PASTECART] THEN ASM_REWRITE_TAC[]);;

let NS_PF_PULSE_X_IN_W = prove
 (`!(c:ns69ctx) (g:ns69geo) lab q w.
     &0 < ns69g_r0 g /\ q IN ns_pf_pulse_X c g lab /\ &0 <= w /\ w <= ns_Ls c g lab
     ==> pastecart q (lift w) IN ns_pf_pulse_W c g lab`,
  REWRITE_TAC[ns_pf_pulse_X; ns_pf_pulse_W; IN_ELIM_THM; FSTCART_PASTECART; SNDCART_PASTECART;
              LIFT_DROP] THEN
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PULSE_PH_ECL_EDOM) THEN
  ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `drop(s:real^1) * w`) THEN
  UNDISCH_TAC `s IN interval[vec 0:real^1,vec 1]` THEN REWRITE_TAC[IN_INTERVAL_1; DROP_VEC] THEN
  STRIP_TAC THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      TRANS_TAC REAL_LE_TRANS `&1 * w` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC]];
    SIMP_TAC[]]);;

let NS_PF_PULSE_RECT_SHIFT_V = prove
 (`!(c:ns69ctx) (g:ns69geo) lab H w.
     ns_slot_system c g /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\ H IN ns_rect c g (ns69g_r0 g) lab /\
     &0 <= ns_vcoord c g lab H + w /\ ns_vcoord c g lab H + w <= ns_Ls c g lab
     ==> ns_vcoord c g lab (H + (ns_cfac (ns69_h c) (ns_lband lab) * w) % ns_vt) =
         ns_vcoord c g lab H + w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `H:real^2`; `w:real`]
         NS_PF_PULSE_VCOORD_PATH) THEN
  ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PULSE_PH_RECT_SUB) THEN
    ASM_SIMP_TAC[SUBSET];
    ALL_TAC] THEN
  UNDISCH_TAC `H IN ns_rect c g (ns69g_r0 g) lab` THEN REWRITE_TAC[ns_rect; IN_ELIM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `xi:real` (X_CHOOSE_THEN `et:real`
    (X_CHOOSE_THEN `k:real^2` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `ns_rpair c g lab H = (xi,et)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_PH_RPAIR_EQ THEN EXISTS_TAC `k:real^2` THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC [`&0 <= ns_vcoord c g lab H + w`; `ns_vcoord c g lab H + w <= ns_Ls c g lab`] THEN
  ASM_REWRITE_TAC[ns_vcoord; ns_Ls] THEN
  ABBREV_TAC `cb = ns_cband (ns69_h c) (ns_lband lab)` THEN
  SUBGOAL_THEN `(et + ns69g_r0 g) / cb + w = (et + ns69g_r0 g + cb * w) / cb /\
                &2 * ns69g_r0 g / cb = (&2 * ns69g_r0 g) / cb` (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `&0 < cb` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_LE_RDIV_EQ; REAL_MUL_LZERO] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_PULSE_GOOD_BASE = prove
 (`!(c:ns69ctx) (g:ns69geo) lab p.
     ns_slot_system c g /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     &0 < ns_cband (ns69_h c) (ns_lband lab) /\
     p IN ns_Ecl c g lab /\ fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
     &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab
     ==> fstcart(ns_pf_pulse_psi c g lab p) IN ns_pf_pulse_X c g lab`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pf_pulse_X; IN_ELIM_THM] THEN
  REWRITE_TAC[GSYM ns_pf_pulse_ell; NS_PF_PULSE_ELL_EXPLICIT; LIFT_DROP] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[ns_pf_pulse_psi; FSTCART_PASTECART]; ALL_TAC] THEN
  X_GEN_TAC `w:real` THEN STRIP_TAC THEN
  UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_Ecl c g lab` THEN
  REWRITE_TAC[ns_Ecl; ns_ldom; IN_ELIM_THM; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_RECT_SHIFT THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                   `sndcart(p:real^(3,2)finite_sum)`;
                   `w - ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum))`] NS_PF_PULSE_RECT_SHIFT_V) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REAL_ARITH_TAC]);;
(* The log-norm of the frame system on base lines of good points.          *)
let NS_PF_PULSE_M2_LOGNORM = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E lab q w (y:real^2).
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ lab IN ns_labels c g /\ &0 < c1 /\
     q IN ns_pf_pulse_X c g lab /\ &0 <= w /\ w <= ns_Ls c g lab
     ==> y dot (ns_pf_pulse_M2 c g us E lab (&1) (pastecart q (lift w)) ** y) <=
         (ns_lrate c g us lab w + (&2 * C) / ns_bS (ns_lband lab)) * (y dot y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`;
                 `w:real`] NS_PF_PULSE_X_GOOD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `pw = ns_pf_pulse_phi c lab (pastecart q (lift w))` THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`; `pw:real^(3,2)finite_sum`] NS_PF_PULSE_STRONG_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PULSE_STRONG_LABEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= ns_llam0 c g lab / sqrt(&1 + ns_lslope c g us lab w pow 2)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC SQRT_POS_LE THEN MP_TAC(SPEC `ns_lslope c g us lab w` REAL_LE_POW_2) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `lam = ns_llam0 c g lab / sqrt(&1 + ns_lslope c g us lab w pow 2)` THEN
  SUBGOAL_THEN
   `(y:real^2) dot (ns_pf_pulse_M2 c g us E lab (&1) (pastecart q (lift w)) ** y) =
    lam * (y$1 * y$1) - lam * (y$2 * y$2) + y dot ((E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2) lab pw ** y) -
    ns_ldamp c g us lab pw * (y dot y)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_pf_pulse_M2; MATRIX_VECTOR_MUL_ADD_RDISTRIB; MATRIX_VECTOR_MUL_SUB_RDISTRIB;
                MATRIX_VECTOR_LMUL; MATRIX_VECTOR_MUL_LID; DOT_RADD; DOT_RSUB; DOT_RMUL] THEN
    ASM_REWRITE_TAC[SNDCART_PASTECART; LIFT_DROP] THEN
    SIMP_TAC[dot; SUM_2; DIMINDEX_2; MATRIX_VECTOR_MUL_COMPONENT; ns_pf_pulse_lam; LAMBDA_BETA;
             ARITH] THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(y:real^2) dot ((E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2) lab pw ** y) <=
    (C / ns_bS (ns_lband lab)) * (y dot y)`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `norm(y:real^2) * norm((E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2) lab pw ** y)` THEN
    REWRITE_TAC[NORM_CAUCHY_SCHWARZ] THEN
    TRANS_TAC REAL_LE_TRANS
     `norm(y:real^2) * onorm(\v. (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2) lab pw ** v) *
      norm y` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
      MP_TAC(ISPEC `\v. (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2) lab pw ** v` ONORM) THEN
      REWRITE_TAC[MATRIX_VECTOR_MUL_LINEAR] THEN SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM NORM_POW_2] THEN
    MATCH_MP_TAC(REAL_ARITH `a * b * a = b * a pow 2 /\ b * a pow 2 <= c * a pow 2 ==> a * b * a <= c * a pow 2`) THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2 *
     ns_lBs c g us lab pow 2 * (&1 + ns_lslope c g us lab w pow 2) - C / ns_bS (ns_lband lab)) *
    ((y:real^2) dot y) <= ns_ldamp c g us lab pw * (y dot y)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[DOT_POS_LE] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= lam * ((y:real^2)$2 * y$2)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_SQUARE]; ALL_TAC] THEN
  REWRITE_TAC[ns_lrate] THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2 *
     ns_lBs c g us lab pow 2 * (&1 + ns_lslope c g us lab w pow 2) - C / ns_bS (ns_lband lab)) *
    ((y:real^2) dot y) <= ns_ldamp c g us lab pw * (y dot y)` THEN
  UNDISCH_TAC `(y:real^2) dot ((E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2) lab pw ** y) <=
    (C / ns_bS (ns_lband lab)) * (y dot y)` THEN
  UNDISCH_TAC `&0 <= lam * ((y:real^2)$2 * y$2)` THEN
  REWRITE_TAC[DOT_2] THEN
  ABBREV_TAC `X = ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2 *
                  ns_lBs c g us lab pow 2 * (&1 + ns_lslope c g us lab w pow 2)` THEN
  ABBREV_TAC `ey = (y:real^2) dot ((E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2) lab pw ** y)` THEN
  ABBREV_TAC `d = ns_ldamp c g us lab pw` THEN
  ABBREV_TAC `eps = C / ns_bS (ns_lband lab)` THEN
  SUBGOAL_THEN `(&2 * C) / ns_bS (ns_lband lab) = &2 * eps` SUBST1_TAC THENL
   [EXPAND_TAC "eps" THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REAL_ARITH_TAC);;
(* Jets: generic entry bounds and the eigenvalue entries of the frame system. *)
let NS_PF_PULSE_BASIS_NORM_LE = prove
 (`!i. norm(basis i:real^N) <= &1`,
  GEN_TAC THEN ASM_CASES_TAC `i IN 1..dimindex(:N)` THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[IN_NUMSEG]) THEN ASM_SIMP_TAC[NORM_BASIS; REAL_LE_REFL];
    MP_TAC(ISPEC `i:num` (INST_TYPE [`:N`,`:N`] BASIS_EQ_0)) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NORM_0] THEN REAL_ARITH_TAC]);;

let NS_PF_PULSE_LINEAR_ENTRY = prove
 (`!(L:real^M->real^N) i k. linear L ==> abs(L(basis i)$k) <= onorm L`,
  REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `norm((L:real^M->real^N)(basis i))` THEN
  REWRITE_TAC[COMPONENT_LE_NORM] THEN
  TRANS_TAC REAL_LE_TRANS `onorm(L:real^M->real^N) * norm(basis i:real^M)` THEN
  ASM_SIMP_TAC[ONORM] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[ONORM_POS_LE; NS_PF_PULSE_BASIS_NORM_LE]);;

let NS_PF_PULSE_PHI_ONORM = prove
 (`!(c:ns69ctx) lab.
     &0 <= ns_cfac (ns69_h c) (ns_lband lab) /\ ns_cfac (ns69_h c) (ns_lband lab) <= &1
     ==> onorm(ns_pf_pulse_phi c lab) <= &1 + norm(ns_vt)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `ns_pf_pulse_phi c lab` ONORM) THEN REWRITE_TAC[NS_PF_PULSE_PHI_LINEAR] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN X_GEN_TAC `y:real^((3,2)finite_sum,1)finite_sum` THEN
  SUBGOAL_THEN
   `ns_pf_pulse_phi c lab y =
    fstcart y + pastecart (vec 0) ((ns_cfac (ns69_h c) (ns_lband lab) * drop(sndcart y)) % ns_vt)`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_pf_pulse_phi] THEN
    GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [GSYM PASTECART_FST_SND] THEN
    REWRITE_TAC[PASTECART_ADD; VECTOR_ADD_RID];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `norm(fstcart(y:real^((3,2)finite_sum,1)finite_sum)) +
    norm(pastecart (vec 0:real^3) ((ns_cfac (ns69_h c) (ns_lband lab) * drop(sndcart y)) % ns_vt))` THEN
  REWRITE_TAC[NORM_TRIANGLE] THEN
  REWRITE_TAC[NORM_PASTECART; NORM_0; REAL_POW_2; REAL_MUL_LZERO; REAL_ADD_LID] THEN
  REWRITE_TAC[GSYM REAL_POW_2; POW_2_SQRT_ABS; REAL_ABS_NORM] THEN
  REWRITE_TAC[NORM_MUL; REAL_ABS_MUL] THEN
  SUBGOAL_THEN `abs(drop(sndcart(y:real^((3,2)finite_sum,1)finite_sum))) <= norm y` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `norm(sndcart(y:real^((3,2)finite_sum,1)finite_sum))` THEN
    REWRITE_TAC[NORM_SNDCART; GSYM NORM_1; LE_REFL] THEN REWRITE_TAC[NORM_1; REAL_LE_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPEC `y:real^((3,2)finite_sum,1)finite_sum` NORM_FSTCART) THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ns_cfac (ns69_h c) (ns_lband lab) * abs(drop(sndcart(y:real^((3,2)finite_sum,1)finite_sum))) *
    norm ns_vt <= &1 * norm y * norm ns_vt`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;
let NS_PF_PULSE_CFAC_LE1 = prove
 (`!h n. &0 <= h /\ h <= &1 /\ 6 <= n ==> &0 < ns_cfac h n /\ ns_cfac h n <= &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_cfac h n` ASSUME_TAC THENL
   [REWRITE_TAC[ns_cfac] THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN MP_TAC NS_PF_PULSE_PH_TG THEN REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_POS_LT THEN REWRITE_TAC[NS_PF_PULSE_PH_BQ]];
    ASM_REWRITE_TAC[]] THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_PULSE_PH_CLEV_LE) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_PULSE_PH_CFAC_CBAND) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(LABEL_TAC "cc") THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_PULSE_PH_CBAND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&1 <= ns_bS n` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 pow 2` THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[REAL_POS; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= ns_Tg pow (ns_ilev h n - ns_clev h n)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE_1 THEN MP_TAC NS_PF_PULSE_PH_TG THEN REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `ns_cband h n` THEN CONJ_TAC THENL
   [USE_THEN "cc" (SUBST1_TAC o SYM) THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REAL_ARITH_TAC;
    TRANS_TAC REAL_LE_TRANS `inv(ns_bS n)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_INV_LE_1 THEN ASM_REWRITE_TAC[]]);;

let NS_PF_PULSE_PHI_JETS = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (F0:real^(3,2)finite_sum->real^N) m A y0.
     open(ns_Edom c g lab) /\ smooth_map_on (ns_Edom c g lab) F0 /\
     y0 IN ns_pf_pulse_W c g lab /\ &0 <= A /\
     &0 <= ns_cfac (ns69_h c) (ns_lband lab) /\ ns_cfac (ns69_h c) (ns_lband lab) <= &1 /\
     (!l. ALL (\k. 1 <= k /\ k <= 5) l /\ LENGTH l <= m
          ==> norm(iterated_partial l F0 (ns_pf_pulse_phi c lab y0)) <= A)
     ==> !l. ALL (\k. 1 <= k /\ k <= 6) l /\ LENGTH l <= m
             ==> norm(iterated_partial l (\y. F0(ns_pf_pulse_phi c lab y)) y0) <=
                 (&5 * (&1 + norm ns_vt)) pow (LENGTH l) * A`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `open(ns_pf_pulse_W c g lab) /\ open(ns_Edom c g lab) /\
    y0 IN ns_pf_pulse_W c g lab /\ linear(ns_pf_pulse_phi c lab) /\ &0 <= &1 + norm(ns_vt) /\
    (!y. y IN ns_pf_pulse_W c g lab
         ==> ns_pf_pulse_phi c lab y IN ns_Edom c g lab /\
             ns_pf_pulse_phi c lab y - ns_pf_pulse_phi c lab y0 = ns_pf_pulse_phi c lab (y - y0)) /\
    (!i k. abs(ns_pf_pulse_phi c lab (basis i)$k) <= &1 + norm(ns_vt))`
  ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_PULSE_W_OPEN; NS_PF_PULSE_PHI_LINEAR; NS_PF_PULSE_PHI_IN_EDOM] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPEC `ns_vt` NORM_POS_LE) THEN REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
      MATCH_MP_TAC LINEAR_SUB THEN REWRITE_TAC[NS_PF_PULSE_PHI_LINEAR];
      REPEAT GEN_TAC THEN TRANS_TAC REAL_LE_TRANS `onorm(ns_pf_pulse_phi c lab)` THEN
      ASM_SIMP_TAC[NS_PF_PULSE_LINEAR_ENTRY; NS_PF_PULSE_PHI_LINEAR; NS_PF_PULSE_PHI_ONORM]];
    ALL_TAC] THEN
  FIRST_X_ASSUM((fun th -> MP_TAC(ISPECL [`F0:real^(3,2)finite_sum->real^N`; `A:real`]
    (MATCH_MP (ISPECL [`m:num`; `ns_pf_pulse_W c g lab`; `ns_Edom c g lab`; `ns_pf_pulse_phi c lab`;
                       `ns_pf_pulse_phi c lab`; `y0:real^((3,2)finite_sum,1)finite_sum`;
                       `ns_pf_pulse_phi c lab y0`; `&1 + norm(ns_vt)`] NS_PF_PULSE_JET_AFFINE_AT) th))) o
    check (fun th -> can (find_term ((=) `linear(ns_pf_pulse_phi c lab)`)) (concl th))) THEN
  REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2; DIMINDEX_1; ARITH] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[o_DEF]]);;
(* Jets of the eigenvalue entries lam(w): a fixed function of the slope.   *)
let NS_PF_PULSE_G0_SMOOTH = prove
 (`smooth_map_on (:real^1) (\t. lift(&1 / sqrt(&1 + drop t pow 2)))`,
  MATCH_MP_TAC NS_PF_PULSE_PH_SM_DIV THEN REWRITE_TAC[OPEN_UNIV; NS_PF_PULSE_PH_SM_CONST] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_PH_SM_SQRT THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_PULSE_PH_SM_ADD THEN REWRITE_TAC[OPEN_UNIV; NS_PF_PULSE_PH_SM_CONST] THEN
      MATCH_MP_TAC NS_PF_PULSE_PH_SM_POW THEN REWRITE_TAC[OPEN_UNIV; LIFT_DROP] THEN
      MATCH_MP_TAC NS_PF_PULSE_PH_SMOOTH_LINEAR THEN REWRITE_TAC[OPEN_UNIV; LINEAR_ID];
      X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN MP_TAC(SPEC `drop(t:real^1)` REAL_LE_POW_2) THEN
      REAL_ARITH_TAC];
    X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
    MATCH_MP_TAC SQRT_POS_LT THEN
    MP_TAC(SPEC `drop(t:real^1)` REAL_LE_POW_2) THEN REAL_ARITH_TAC]);;

let NS_PF_PULSE_G0_JETS = prove
 (`!m R. ?A. &0 <= A /\
             !l t. ALL (\k. 1 <= k /\ k <= 1) l /\ LENGTH l <= m /\ abs(drop t) <= R
                   ==> norm(iterated_partial l (\t:real^1. lift(&1 / sqrt(&1 + drop t pow 2))) t) <= A`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`m:num`; `(:real^1)`; `\t:real^1. lift(&1 / sqrt(&1 + drop t pow 2))`;
                 `interval[lift(--R),lift R]`] NS_PF_PULSE_JET_BOUND_COMPACT) THEN
  REWRITE_TAC[OPEN_UNIV; COMPACT_INTERVAL; SUBSET_UNIV; NS_PF_PULSE_G0_SMOOTH] THEN
  DISCH_THEN(X_CHOOSE_THEN `A0:real` (LABEL_TAC "jb")) THEN EXISTS_TAC `max A0 (&0)` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; REPEAT STRIP_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= A0 ==> x <= max A0 (&0)`) THEN
  USE_THEN "jb" (MP_TAC o REWRITE_RULE[ns_jet_bound]) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[DIMINDEX_1; IN_INTERVAL_1; LIFT_DROP] THEN
  ASM_REAL_ARITH_TAC);;

let NS_PF_PULSE_LSLOPE_AFFINE = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab.
     linear (\y:real^((3,2)finite_sum,1)finite_sum.
               lift((ns_lsign lab * us / ns_Ls c g lab) * drop(sndcart y))) /\
     !y y0:real^((3,2)finite_sum,1)finite_sum.
        lift(ns_lslope c g us lab (drop(sndcart y))) =
        lift(ns_lslope c g us lab (drop(sndcart y0))) +
        lift((ns_lsign lab * us / ns_Ls c g lab) * drop(sndcart(y - y0)))`,
  REPEAT GEN_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[linear] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[SNDCART_ADD; SNDCART_CMUL; DROP_ADD; DROP_CMUL] THEN
    REWRITE_TAC[GSYM LIFT_ADD; GSYM LIFT_CMUL] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    REPEAT GEN_TAC THEN REWRITE_TAC[GSYM LIFT_ADD; ns_lslope; SNDCART_SUB; DROP_SUB] THEN
    AP_TERM_TAC THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

let NS_PF_PULSE_LAM_JETS = prove
 (`!m R B0. ?A. &0 <= A /\
      !(c:ns69ctx) (g:ns69geo) us lab i j l (y:real^((3,2)finite_sum,1)finite_sum).
        1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 /\
        abs(ns_lslope c g us lab (drop(sndcart y))) <= R /\
        abs(ns_lsign lab * us / ns_Ls c g lab) <= B0 /\
        ALL (\k. 1 <= k /\ k <= 6) l /\ LENGTH l <= m
        ==> norm(iterated_partial l
                  (\y. lift(ns_pf_pulse_lam c g us lab (drop(sndcart y))$i$j)) y) <=
            abs(ns_llam0 c g lab) * B0 pow (LENGTH l) * A`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`m:num`; `R:real`] NS_PF_PULSE_G0_JETS) THEN
  DISCH_THEN(X_CHOOSE_THEN `A:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `A:real` THEN ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= B0` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[ns_pf_pulse_lam; LAMBDA_BETA; DIMINDEX_2] THEN
  ASM_CASES_TAC `i:num = j` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    REWRITE_TAC[LIFT_NUM; NS_PF_CLASSES_ITERATED_PARTIAL_CONST] THEN
    COND_CASES_TAC THEN REWRITE_TAC[NORM_0; REAL_LE_REFL] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_ABS_POS; REAL_POW_LE]] THEN
  ABBREV_TAC `sgn = if j = 1 then &1 else --(&1)` THEN
  SUBGOAL_THEN `abs(sgn) = &1` ASSUME_TAC THENL
   [EXPAND_TAC "sgn" THEN COND_CASES_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `gg = \y:real^((3,2)finite_sum,1)finite_sum. lift(ns_lslope c g us lab (drop(sndcart y)))` THEN
  ABBREV_TAC `LL = \y:real^((3,2)finite_sum,1)finite_sum.
                     lift((ns_lsign lab * us / ns_Ls c g lab) * drop(sndcart y))` THEN
  SUBGOAL_THEN `linear(LL:real^((3,2)finite_sum,1)finite_sum->real^1) /\
                !y' y0. (gg:real^((3,2)finite_sum,1)finite_sum->real^1) y' - gg y0 = LL(y' - y0)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["gg"; "LL"] THEN
    REWRITE_TAC[CONJUNCT1(SPEC_ALL NS_PF_PULSE_LSLOPE_AFFINE)] THEN REPEAT GEN_TAC THEN
    MATCH_MP_TAC(VECTOR_ARITH `a = b + c ==> a - b = c:real^1`) THEN
    MATCH_ACCEPT_TAC(CONJUNCT2(SPEC_ALL NS_PF_PULSE_LSLOPE_AFFINE));
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (:real^((3,2)finite_sum,1)finite_sum) (gg:real^((3,2)finite_sum,1)finite_sum->real^1)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_AFFINE_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`LL:real^((3,2)finite_sum,1)finite_sum->real^1`;
                          `vec 0:real^((3,2)finite_sum,1)finite_sum`;
                          `(gg:real^((3,2)finite_sum,1)finite_sum->real^1) (vec 0)`] THEN
    ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN GEN_TAC THEN
    MATCH_MP_TAC(VECTOR_ARITH `a - b = c ==> a = b + c:real^1`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\y:real^((3,2)finite_sum,1)finite_sum.
       lift(sgn * ns_llam0 c g lab / sqrt(&1 + ns_lslope c g us lab (drop(sndcart y)) pow 2))) =
    (\y. (sgn * ns_llam0 c g lab) %
         ((\t:real^1. lift(&1 / sqrt(&1 + drop t pow 2))) o gg) y)`
  SUBST1_TAC THENL
   [EXPAND_TAC "gg" THEN
    REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP; GSYM LIFT_CMUL] THEN GEN_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:num list`; `(:real^((3,2)finite_sum,1)finite_sum)`; `sgn * ns_llam0 c g lab`;
                 `(\t:real^1. lift(&1 / sqrt(&1 + drop t pow 2))) o
                  (gg:real^((3,2)finite_sum,1)finite_sum->real^1)`]
         NS_PF_CLASSES_ITERATED_PARTIAL_CMUL) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[OPEN_UNIV] THEN MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
    EXISTS_TAC `(:real^1)` THEN ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV; NS_PF_PULSE_G0_SMOOTH];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `y:real^((3,2)finite_sum,1)finite_sum`) THEN
  REWRITE_TAC[IN_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NORM_MUL; REAL_ABS_MUL] THEN ASM_REWRITE_TAC[REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
  MP_TAC(INST_TYPE [`:1`,`:P`]
         (ISPECL [`m:num`; `(:real^((3,2)finite_sum,1)finite_sum)`; `(:real^1)`;
                  `gg:real^((3,2)finite_sum,1)finite_sum->real^1`;
                  `LL:real^((3,2)finite_sum,1)finite_sum->real^1`;
                  `y:real^((3,2)finite_sum,1)finite_sum`;
                  `(gg:real^((3,2)finite_sum,1)finite_sum->real^1) y`;
                  `B0:real`] NS_PF_PULSE_JET_AFFINE_AT)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN
    MAP_EVERY X_GEN_TAC [`i1:num`; `k1:num`] THEN EXPAND_TAC "LL" THEN REWRITE_TAC[] THEN
    TRANS_TAC REAL_LE_TRANS
     `norm(lift((ns_lsign lab * us / ns_Ls c g lab) *
                drop(sndcart(basis i1:real^((3,2)finite_sum,1)finite_sum))))` THEN
    REWRITE_TAC[COMPONENT_LE_NORM; NORM_LIFT] THEN
    ONCE_REWRITE_TAC[REAL_ABS_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
    REWRITE_TAC[GSYM NORM_1] THEN
    TRANS_TAC REAL_LE_TRANS `norm(basis i1:real^((3,2)finite_sum,1)finite_sum)` THEN
    REWRITE_TAC[NORM_SNDCART; NS_PF_PULSE_BASIS_NORM_LE];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o ISPECL [`\t:real^1. lift(&1 / sqrt(&1 + drop t pow 2))`; `A:real`]) THEN
  ASM_REWRITE_TAC[NS_PF_PULSE_G0_SMOOTH; DIMINDEX_1; DIMINDEX_FINITE_SUM; DIMINDEX_2; DIMINDEX_3;
                  ARITH; REAL_MUL_LID] THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN EXPAND_TAC "gg" THEN
    ASM_REWRITE_TAC[LIFT_DROP];
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;
(* Uniform-in-order jet bounds from the strong Lemma 7.1.                  *)
let NS_PF_PULSE_STRONG_JETS_UNIF = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\
     (!lab. lab IN ns_labels c g ==> &1 <= ns_bS (ns_lband lab))
     ==> !m. ?Cs bs. &0 <= Cs /\
             !l lab p i j.
               ALL (\k. 1 <= k /\ k <= 5) l /\ LENGTH l <= m /\
               lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\
               fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
               &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab
               ==> norm(iterated_partial l (ns_lnorm c g us lab) p) <=
                   Cs * ns_bS (ns_lband lab) pow bs /\
                   norm(iterated_partial l (\q. lift(Bf lab q$i$j)) p) <=
                   Cs * ns_bS (ns_lband lab) pow bs /\
                   norm(iterated_partial l (\q. lift(E lab q$i$j)) p) <=
                   Cs * ns_bS (ns_lband lab) pow bs`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`\l (ix:(num#(int#int#int)#bool)#num#num) (x:real^(3,2)finite_sum) (v:real).
       max (norm(iterated_partial l (ns_lnorm c g us (FST ix)) x))
           (max (norm(iterated_partial l
                   (\q. lift((Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) (FST ix) q$
                              (FST(SND ix))$(SND(SND ix)))) x))
                (norm(iterated_partial l
                   (\q. lift((E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2) (FST ix) q$
                              (FST(SND ix))$(SND(SND ix)))) x)))`;
    `\(ix:(num#(int#int#int)#bool)#num#num) (x:real^(3,2)finite_sum). ns_bS (ns_lband (FST ix))`;
    `\(ix:(num#(int#int#int)#bool)#num#num) (x:real^(3,2)finite_sum) (v:real). &1`;
    `\(ix:(num#(int#int#int)#bool)#num#num) (x:real^(3,2)finite_sum) (v:real).
       FST ix IN ns_labels c g /\ x IN ns_Ecl c g (FST ix) /\
       fstcart x IN ns_sbox (&2) (ns_lband (FST ix)) (ns_lbox (FST ix)) /\
       &0 <= ns_vcoord c g (FST ix) (sndcart x) /\
       ns_vcoord c g (FST ix) (sndcart x) <= ns_Ls c g (FST ix)`;
    `5`] NS_PF_PULSE_UNIF) THEN
  REWRITE_TAC[REAL_MUL_RID] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [ASM_SIMP_TAC[REAL_POS]; ALL_TAC] THEN
    X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
    UNDISCH_TAC `ns_pf_pulse_strong c g us C c1 Bf Bl E` THEN
    REWRITE_TAC[ns_pf_pulse_strong] THEN
    DISCH_THEN(MP_TAC o SPEC `l:num list` o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `Cc:real` (X_CHOOSE_THEN `bb:num` (LABEL_TAC "jb"))) THEN
    MAP_EVERY EXISTS_TAC [`Cc:real`; `bb:num`] THEN
    MAP_EVERY X_GEN_TAC [`ix:(num#(int#int#int)#bool)#num#num`; `x:real^(3,2)finite_sum`] THEN
    STRIP_TAC THEN
    USE_THEN "jb" (MP_TAC o SPECL [`FST(ix:(num#(int#int#int)#bool)#num#num)`; `x:real^(3,2)finite_sum`;
                                   `FST(SND(ix:(num#(int#int#int)#bool)#num#num))`;
                                   `SND(SND(ix:(num#(int#int#int)#bool)#num#num))`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_TAC THEN X_GEN_TAC `m:num` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `Cs:real` (X_CHOOSE_THEN `bs:num` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`Cs:real`; `bs:num`] THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:num list`; `(lab:num#(int#int#int)#bool,i:num,j:num)`;
                                `p:real^(3,2)finite_sum`]) THEN
  REWRITE_TAC[FST; SND] THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN REAL_ARITH_TAC);;
let NS_PF_PULSE_EPSK_BOUND = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab c1 C.
     &0 < c1 /\ c1 <= ns_llam0 c g lab /\ ns_llam0 c g lab <= C /\ c1 <= ns_lBs c g us lab
     ==> &0 < ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2 /\
         ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2 <=
         C / c1 pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_lBs c g us lab =
    sqrt(ns_llam0 c g lab /
         ((ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2) *
          (&1 + us pow 2) rpow (&3 / &2)))`
  ASSUME_TAC THENL [REWRITE_TAC[ns_lBs; REAL_MUL_ASSOC]; ALL_TAC] THEN
  ABBREV_TAC `ek = ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2` THEN
  ABBREV_TAC `R = (&1 + us pow 2) rpow (&3 / &2)` THEN
  ABBREV_TAC `Q = ns_llam0 c g lab / (ek * R)` THEN
  SUBGOAL_THEN `&1 <= R` ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN MATCH_MP_TAC RPOW_LE_1 THEN
    MP_TAC(SPEC `us:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Q` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM SQRT_LT_0] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) &&
      can (find_term ((=) `ns_lBs c g us lab`)) (concl th))) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ek * R = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `&0 < Q` THEN EXPAND_TAC "Q" THEN
    REWRITE_TAC[ASSUME `ek * R = &0`; real_div; REAL_INV_0; REAL_MUL_RZERO; REAL_LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `ek * R = ns_llam0 c g lab / Q` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN MAP_EVERY UNDISCH_TAC [`~(ek * R = &0)`; `&0 < c1`; `c1 <= ns_llam0 c g lab`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ek` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < ek * R` MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_MUL_EQ; REAL_ARITH `&1 <= R ==> &0 < R`] THEN
    DISCH_TAC THEN MATCH_MP_TAC(REAL_ARITH `~(x <= &0) ==> &0 < x`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `ek * R <= &0` MP_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `&0 <= --x ==> x <= &0`) THEN REWRITE_TAC[GSYM REAL_MUL_LNEG] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `ns_lBs c g us lab pow 2 = Q` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ek = ns_llam0 c g lab / (ns_lBs c g us lab pow 2 * R)` SUBST1_TAC THENL
   [UNDISCH_TAC `ns_lBs c g us lab pow 2 = Q` THEN EXPAND_TAC "Q" THEN
    MAP_EVERY UNDISCH_TAC [`&0 < ek`; `&1 <= R`; `&0 < c1`; `c1 <= ns_llam0 c g lab`;
                           `c1 <= ns_lBs c g us lab`] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_PULSE_DIV_MONO THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[];
    TRANS_TAC REAL_LE_TRANS `ns_lBs c g us lab pow 2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[REAL_LE_POW_2]];
    ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[]]);;

let NS_PF_PULSE_LDAMP_JETS = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E lab p m An.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ lab IN ns_labels c g /\ &0 < c1 /\
     open(ns_Edom c g lab) /\ p IN ns_Edom c g lab /\ &0 <= An /\
     (!l. ALL (\k. 1 <= k /\ k <= 5) l /\ LENGTH l <= m
          ==> norm(iterated_partial l (ns_lnorm c g us lab) p) <= An)
     ==> !l. ALL (\k. 1 <= k /\ k <= 5) l /\ LENGTH l <= m
             ==> norm(iterated_partial l (\q. lift(ns_ldamp c g us lab q)) p) <=
                 C / c1 pow 2 * (&2 pow m * &1 * An * An)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PULSE_STRONG_LABEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `c1:real`;
                 `C:real`] NS_PF_PULSE_EPSK_BOUND) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  X_GEN_TAC `l:num list` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\q. lift(ns_ldamp c g us lab q)) =
    (\q. (ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2) %
         (\q. lift(ns_lnorm c g us lab q dot ns_lnorm c g us lab q)) q)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_ldamp; GSYM LIFT_CMUL; REAL_MUL_ASSOC]; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (ns_Edom c g lab)
      (\q. lift(ns_lnorm c g us lab q dot ns_lnorm c g us lab q))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_Edom c g lab`; `ns_lnorm c g us lab`; `ns_lnorm c g us lab`]
           SMOOTH_MAP_ON_DOT_OPEN) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:num list`; `ns_Edom c g lab`;
                 `ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2`;
                 `\q. lift(ns_lnorm c g us lab q dot ns_lnorm c g us lab q)`]
         NS_PF_CLASSES_ITERATED_PARTIAL_CMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `p:real^(3,2)finite_sum`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[NORM_MUL] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; NORM_POS_LE] THEN
  MP_TAC(ISPECL [`m:num`; `\u v:real^3. lift(u dot v)`; `&1`; `ns_Edom c g lab`;
                 `p:real^(3,2)finite_sum`] NS_PF_CLASSES_LEIBNIZ_AT) THEN
  ASM_REWRITE_TAC[BILINEAR_DOT; REAL_POS; NORM_LIFT; REAL_MUL_LID; NORM_CAUCHY_SCHWARZ_ABS] THEN
  DISCH_THEN(MP_TAC o ISPECL [`ns_lnorm c g us lab`; `ns_lnorm c g us lab`; `An:real`; `An:real`]) THEN
  REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2; ARITH] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;
let NS_PF_PULSE_ENTRIES_ALL_P = prove
 (`!(P:(real^K->real^1)->bool) (A:real^K->real^M^N).
     (!i j. 1 <= i /\ i <= dimindex(:N) /\ 1 <= j /\ j <= dimindex(:M) ==> P(\v. lift(A v$i$j)))
     ==> !i j. P(\v. lift(A v$i$j))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `i:num` (INST_TYPE [`:real^M`,`:A`] FINITE_INDEX_INRANGE)) THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPEC `j:num` (INST_TYPE [`:real`,`:A`; `:M`,`:N`] FINITE_INDEX_INRANGE)) THEN
  DISCH_THEN(X_CHOOSE_THEN `l:num` STRIP_ASSUME_TAC) THEN
  ASM_SIMP_TAC[]);;

let NS_PF_PULSE_JET_SUM3 = prove
 (`!l (U:real^M->bool) (f1:real^M->real^N) f2 f3 c3 y0.
     open U /\ y0 IN U /\ smooth_map_on U f1 /\ smooth_map_on U f2 /\ smooth_map_on U f3
     ==> norm(iterated_partial l (\y. f1 y + (f2 y + c3 % f3 y)) y0) <=
         norm(iterated_partial l f1 y0) + norm(iterated_partial l f2 y0) +
         abs c3 * norm(iterated_partial l f3 y0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on U (\y. c3 % (f3:real^M->real^N) y)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on U (\y. (f2:real^M->real^N) y + c3 % f3 y)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:num list`; `U:real^M->bool`; `f1:real^M->real^N`;
                 `\y. (f2:real^M->real^N) y + c3 % f3 y`] NS_JET_ITERATED_PARTIAL_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `y0:real^M`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `U:real^M->bool`; `f2:real^M->real^N`;
                 `\y. c3 % (f3:real^M->real^N) y`] NS_JET_ITERATED_PARTIAL_ADD) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN DISCH_THEN(MP_TAC o SPEC `y0:real^M`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `U:real^M->bool`; `c3:real`; `f3:real^M->real^N`]
         NS_PF_CLASSES_ITERATED_PARTIAL_CMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `y0:real^M`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[GSYM NORM_MUL] THEN
  MATCH_ACCEPT_TAC(NORM_ARITH `!a b c:real^N. norm(a + b + c) <= norm a + norm b + norm c`));;

let NS_PF_PULSE_M2_ENTRY_DECOMP = prove
 (`!(c:ns69ctx) (g:ns69geo) us (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2) lab i j.
     1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
     ==> (\y. lift(ns_pf_pulse_M2 c g us E lab (&1) y$i$j)) =
         (\y. lift(ns_pf_pulse_lam c g us lab (drop(sndcart y))$i$j) +
              (lift(E lab (ns_pf_pulse_phi c lab y)$i$j) +
               (--(if i = j then &1 else &0)) % lift(ns_ldamp c g us lab (ns_pf_pulse_phi c lab y))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
  ASM_SIMP_TAC[ns_pf_pulse_M2; MATRIX_ADD_COMPONENT; MATRIX_SUB_COMPONENT; MATRIX_CMUL_COMPONENT;
               MAT_COMPONENT; DIMINDEX_2] THEN
  REWRITE_TAC[GSYM LIFT_ADD; GSYM LIFT_CMUL] THEN AP_TERM_TAC THEN
  COND_CASES_TAC THEN REAL_ARITH_TAC);;
let NS_PF_PULSE_POLY_COMBINE = prove
 (`!a b d tt. &0 <= a /\ &0 <= b /\ &0 <= d /\ &1 <= tt
             ==> a + b * tt + d * tt pow 2 <= (a + b + d) * tt pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= tt pow 2 /\ tt <= tt pow 2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_POW_2] THEN GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `a * &1 <= a * tt pow 2 /\ b * tt <= b * tt pow 2` MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC]);;

let NS_PF_PULSE_LSLOPE_ABS_LE = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab w.
     &0 < us /\ &0 < ns_Ls c g lab /\ &0 <= w /\ w <= ns_Ls c g lab
     ==> abs(ns_lslope c g us lab w) <= &3 * us / &2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `w:real`]
         NS_PF_PULSE_LSLOPE_SQ_LE) THEN
  ASM_REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN
  SUBGOAL_THEN `abs(&3 * us / &2) = &3 * us / &2` (fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> abs x = x`) THEN
  MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC);;
let NS_PF_PULSE_M2_JETS = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ &0 < c1 /\ &0 < us /\ &0 < ns69g_r0 g /\
     &0 <= ns69_h c /\ ns69_h c <= &1 /\ (!lab. open(ns_Edom c g lab)) /\
     (!lab. lab IN ns_labels c g ==> 6 <= ns_lband lab)
     ==> !l. ALL (\i. 1 <= i /\ i <= 6) l
             ==> ?Cm bm. !lab x v i j.
                   lab IN ns_labels c g /\ x IN ns_pf_pulse_X c g lab /\ &0 <= v /\
                   v <= ns_Ls c g lab
                   ==> norm(iterated_partial l
                              (\y. lift(ns_pf_pulse_M2 c g us E lab (&1) y$i$j))
                              (pastecart x (lift v))) <=
                       Cm * ns_bS (ns_lband lab) pow bm`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  ABBREV_TAC `m = LENGTH(l:num list)` THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`]
         NS_PF_PULSE_STRONG_JETS_UNIF) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PULSE_BAND_FACTS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `m:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `Cs:real` (X_CHOOSE_THEN `bs:num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`m:num`; `&3 * us / &2`; `us / (&2 * ns69g_r0 g)`] NS_PF_PULSE_LAM_JETS) THEN
  DISCH_THEN(X_CHOOSE_THEN `Al:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `Kp = &5 * (&1 + norm ns_vt)` THEN
  SUBGOAL_THEN `&0 <= Kp` ASSUME_TAC THENL
   [EXPAND_TAC "Kp" THEN MP_TAC(ISPEC `ns_vt` NORM_POS_LE) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`C * (us / (&2 * ns69g_r0 g)) pow m * Al + Kp pow m * Cs +
     Kp pow m * (C / c1 pow 2 * (&2 pow m * &1 * Cs * Cs))`; `2 * bs`] THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`; `v:real`] THEN
  REWRITE_TAC[RIGHT_FORALL_IMP_THM] THEN STRIP_TAC THEN
  ABBREV_TAC `Kb = (C * (us / (&2 * ns69g_r0 g)) pow m * Al + Kp pow m * Cs +
                    Kp pow m * (C / c1 pow 2 * (&2 pow m * &1 * Cs * Cs))) *
                   ns_bS (ns_lband lab) pow (2 * bs)` THEN
  MP_TAC(ISPECL [`\f:real^((3,2)finite_sum,1)finite_sum->real^1.
                    norm(iterated_partial l f (pastecart x (lift v))) <= Kb`;
                 `ns_pf_pulse_M2 c g us E lab (&1)`] NS_PF_PULSE_ENTRIES_ALL_P) THEN
  REWRITE_TAC[DIMINDEX_2] THEN DISCH_THEN MATCH_MP_TAC THEN
  MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PULSE_BAND_FACTS) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PULSE_PH_LS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `6 <= ns_lband lab` MP_TAC THENL [ASM_SIMP_TAC[]; ARITH_TAC];
    STRIP_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_PULSE_CFAC_LE1) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PULSE_STRONG_LABEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `pastecart x (lift v) IN ns_pf_pulse_W c g lab` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_X_IN_W THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`;
                 `v:real`] NS_PF_PULSE_X_GOOD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `p0 = ns_pf_pulse_phi c lab (pastecart x (lift v))` THEN
  SUBGOAL_THEN `(p0:real^(3,2)finite_sum) IN ns_Edom c g lab` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PULSE_PH_ECL_EDOM) THEN
    ASM_SIMP_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `open(ns_pf_pulse_W c g lab)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_W_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN ns_pf_pulse_W c g lab ==> ns_pf_pulse_phi c lab y IN ns_Edom c g lab`
  ASSUME_TAC THENL [REWRITE_TAC[NS_PF_PULSE_PHI_IN_EDOM]; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_PULSE_M2_ENTRY_DECOMP] THEN
  ABBREV_TAC `T0 = ns_bS (ns_lband lab) pow bs` THEN
  SUBGOAL_THEN `&1 <= T0` ASSUME_TAC THENL
   [EXPAND_TAC "T0" THEN MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(iterated_partial l
           (\y:real^((3,2)finite_sum,1)finite_sum. lift(ns_pf_pulse_lam c g us lab (drop(sndcart y))$i$j))
           (pastecart (x:real^(3,2)finite_sum) (lift v))) <=
    C * (us / (&2 * ns69g_r0 g)) pow m * Al`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `abs(ns_llam0 c g lab) * (us / (&2 * ns69g_r0 g)) pow LENGTH(l:num list) * Al` THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `ns_pf_pulse_lam`)) (concl th))) THEN
      ASM_REWRITE_TAC[SNDCART_PASTECART; LIFT_DROP; LE_REFL] THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_PULSE_LSLOPE_ABS_LE THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_DIV] THEN
        SUBGOAL_THEN `abs(ns_lsign lab) = &1` SUBST1_TAC THENL
         [REWRITE_TAC[ns_lsign] THEN COND_CASES_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
        REWRITE_TAC[REAL_MUL_LID] THEN
        ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
        MATCH_MP_TAC NS_PF_PULSE_DIV_MONO THEN ASM_REWRITE_TAC[REAL_LE_REFL] THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
        TRANS_TAC REAL_LE_TRANS `&2 * ns69g_r0 g * ns_bS (ns_lband lab)` THEN
        ASM_REWRITE_TAC[] THEN
        GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
        REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l'. ALL (\k. 1 <= k /\ k <= 5) l' /\ LENGTH l' <= m
         ==> norm(iterated_partial l'
                    (\q. lift((E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2) lab q$i$j))
                    p0) <= Cs * T0 /\
             norm(iterated_partial l' (ns_lnorm c g us lab) p0) <= Cs * T0`
  (LABEL_TAC "u0") THENL
   [X_GEN_TAC `l':num list` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`l':num list`; `lab:num#(int#int#int)#bool`;
                                  `p0:real^(3,2)finite_sum`; `i:num`; `j:num`] o
      check (fun th -> is_forall(concl th) && can (find_term ((=) `Cs:real`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Cs * T0` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(iterated_partial l
           (\y. lift((E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2) lab
                       (ns_pf_pulse_phi c lab y)$i$j))
           (pastecart (x:real^(3,2)finite_sum) (lift v))) <=
    Kp pow m * (Cs * T0)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                   `\q. lift((E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2) lab q$i$j)`;
                   `m:num`; `Cs * T0`; `pastecart (x:real^(3,2)finite_sum) (lift v)`]
           NS_PF_PULSE_PHI_JETS) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_IMP_LE];
      DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[LE_REFL]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l'. ALL (\k. 1 <= k /\ k <= 5) l' /\ LENGTH l' <= m
         ==> norm(iterated_partial l' (\q. lift(ns_ldamp c g us lab q)) p0) <=
             C / c1 pow 2 * (&2 pow m * &1 * (Cs * T0) * (Cs * T0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_LDAMP_JETS THEN
    MAP_EVERY EXISTS_TAC [`Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                          `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                          `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN USE_THEN "u0" (MP_TAC o SPEC `l':num list`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= C / c1 pow 2 * (&2 pow m * &1 * (Cs * T0) * (Cs * T0))` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      SIMP_TAC[REAL_POW_LE; REAL_POS] THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `norm(iterated_partial l
           (\y. lift(ns_ldamp c g us lab (ns_pf_pulse_phi c lab y)))
           (pastecart (x:real^(3,2)finite_sum) (lift v))) <=
    Kp pow m * (C / c1 pow 2 * (&2 pow m * &1 * (Cs * T0) * (Cs * T0)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                   `\q. lift(ns_ldamp c g us lab q)`;
                   `m:num`; `C / c1 pow 2 * (&2 pow m * &1 * (Cs * T0) * (Cs * T0))`;
                   `pastecart (x:real^(3,2)finite_sum) (lift v)`]
           NS_PF_PULSE_PHI_JETS) THEN
    ASM_SIMP_TAC[NS_PF_PULSE_LDAMP_SMOOTH; REAL_LT_IMP_LE] THEN
    DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[LE_REFL];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `norm(iterated_partial l
           (\y:real^((3,2)finite_sum,1)finite_sum.
              lift(ns_pf_pulse_lam c g us lab (drop(sndcart y))$i$j)) (pastecart x (lift v))) +
    norm(iterated_partial l
           (\y. lift((E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2) lab
                       (ns_pf_pulse_phi c lab y)$i$j)) (pastecart x (lift v))) +
    abs(--(if i = j then &1 else &0)) *
    norm(iterated_partial l
           (\y. lift(ns_ldamp c g us lab (ns_pf_pulse_phi c lab y))) (pastecart x (lift v)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_JET_SUM3 THEN EXISTS_TAC `ns_pf_pulse_W c g lab` THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_PULSE_LAM_SMOOTH THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                     `ns_pf_pulse_W c g lab`;
                     `\p. lift((E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2) lab p$i$j)`]
             NS_PF_PULSE_COMPOSE_PHI_SMOOTH) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                     `ns_pf_pulse_W c g lab`; `\p. lift(ns_ldamp c g us lab p)`]
             NS_PF_PULSE_COMPOSE_PHI_SMOOTH) THEN
      ASM_SIMP_TAC[NS_PF_PULSE_LDAMP_SMOOTH]];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(--(if (i:num) = j then &1 else &0)) <= &1` ASSUME_TAC THENL
   [COND_CASES_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  EXPAND_TAC "Kb" THEN
  SUBGOAL_THEN `ns_bS (ns_lband lab) pow (2 * bs) = T0 pow 2` SUBST1_TAC THENL
   [EXPAND_TAC "T0" THEN REWRITE_TAC[REAL_POW_POW] THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`C * (us / (&2 * ns69g_r0 g)) pow m * Al`; `Kp pow m * Cs`;
                `Kp pow m * (C / c1 pow 2 * (&2 pow m * &1 * Cs * Cs))`; `T0:real`]
         NS_PF_PULSE_POLY_COMBINE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LE THEN
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POW_LE];
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POW_LE] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL THEN
        SIMP_TAC[REAL_POW_LE; REAL_POS] THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `abs(--(if (i:num) = j then &1 else &0)) *
    norm(iterated_partial l
           (\y. lift(ns_ldamp c g us lab (ns_pf_pulse_phi c lab y))) (pastecart (x:real^(3,2)finite_sum) (lift v))) <=
    norm(iterated_partial l
           (\y. lift(ns_ldamp c g us lab (ns_pf_pulse_phi c lab y))) (pastecart x (lift v)))`
  ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;
(* Initial jets of the frame solution: constant data on the base level.    *)
let NS_PF_PULSE_INIT_JETS = prove
 (`!(c:ns69ctx) (g:ns69geo) us (E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2) lab zf
    (x:real^(3,2)finite_sum) l.
     &0 < ns69g_r0 g /\ open(ns_Edom c g lab) /\ ns_pf_pulse_zsol c g us E lab (zf lab) /\
     x IN ns_pf_pulse_X c g lab /\ &0 <= ns_Ls c g lab /\ ALL (\i. 1 <= i /\ i <= 5) l
     ==> norm(iterated_partial l (zf lab) (pastecart x (lift(&0)))) <= ns_lenv c g us lab (&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns_pf_pulse_zsol c g us E lab (zf lab)`) THEN
  REWRITE_TAC[ns_pf_pulse_zsol] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_pf_pulse_W c g lab)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_W_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `pastecart x (lift(&0)) IN ns_pf_pulse_W c g lab` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_X_IN_W THEN ASM_REWRITE_TAC[REAL_LE_REFL]; ALL_TAC] THEN
  MP_TAC(ISPECL [`l:num list`; `ns_pf_pulse_W c g lab`;
                 `(zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab`; `&0`]
         NS_PF_PULSE_SLICE_PARTIAL) THEN
  ASM_REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2; ARITH] THEN
  DISCH_THEN(MP_TAC o SPEC `x:real^(3,2)finite_sum`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `{q:real^(3,2)finite_sum | pastecart q (lift(&0)) IN ns_pf_pulse_W c g lab}`;
                 `\q. (zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab
                        (pastecart q (lift(&0)))`;
                 `\q:real^(3,2)finite_sum. vector[ns_lenv c g us lab (&0); &0]:real^2`;
                 `x:real^(3,2)finite_sum`] NS_JET_ITERATED_PARTIAL_LOCAL_AT) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN ASM_REWRITE_TAC[] THEN GEN_TAC THEN
      MATCH_MP_TAC CONTINUOUS_PASTECART THEN REWRITE_TAC[CONTINUOUS_CONST; CONTINUOUS_AT_ID];
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[SNDCART_PASTECART; LIFT_DROP]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[NS_PF_CLASSES_ITERATED_PARTIAL_CONST] THEN COND_CASES_TAC THEN
  REWRITE_TAC[NORM_0] THENL
   [REWRITE_TAC[vector_norm; DOT_2; VECTOR_2; REAL_MUL_RZERO; REAL_ADD_RID] THEN
    REWRITE_TAC[GSYM REAL_POW_2; POW_2_SQRT_ABS] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `&0`]
           NS_PF_PULSE_LENV_POS) THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LT_IMP_LE THEN REWRITE_TAC[NS_PF_PULSE_LENV_POS]]);;
let NS_PF_PULSE_Z_JETS = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E zf.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ &0 < c1 /\ &0 < us /\ &0 < ns69g_r0 g /\
     &0 <= ns69_h c /\ ns69_h c <= &1 /\ (!lab. open(ns_Edom c g lab)) /\
     (!lab. lab IN ns_labels c g ==> 6 <= ns_lband lab) /\
     (!lab. lab IN ns_labels c g ==> ns_pf_pulse_zsol c g us E lab (zf lab))
     ==> !l. ALL (\i. 1 <= i /\ i <= 6) l
             ==> ?Cz bz. !lab x v. lab IN ns_labels c g /\ x IN ns_pf_pulse_X c g lab /\
                                   &0 <= v /\ v <= ns_Ls c g lab
                                   ==> norm(iterated_partial l (zf lab) (pastecart x (lift v))) <=
                                       Cz * ns_bS (ns_lband lab) pow bz * ns_lenv c g us lab v`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL
   [`ns_labels c g`; `\ix:num#(int#int#int)#bool. ns_pf_pulse_W c g ix`; `\ix:num#(int#int#int)#bool. ns_pf_pulse_M2 c g us E ix (&1)`;
    `\(ix:num#(int#int#int)#bool) (y:real^((3,2)finite_sum,1)finite_sum). vec 0:real^2`;
    `zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
    `\ix:num#(int#int#int)#bool. ns_pf_pulse_X c g ix`; `\ix:num#(int#int#int)#bool. ns_Ls c g ix`; `\ix:num#(int#int#int)#bool. ns_bS (ns_lband ix)`;
    `\(ix:num#(int#int#int)#bool) (x:real^(3,2)finite_sum). ns_bS (ns_lband ix)`; `\(ix:num#(int#int#int)#bool) (x:real^(3,2)finite_sum). &1`;
    `\(ix:num#(int#int#int)#bool) w. real_integral(real_interval[&0,w]) (ns_lrate c g us ix) -
            real_integral(real_interval[&0,ns_Ls c g ix / &2]) (ns_lrate c g us ix)`;
    `\ix:num#(int#int#int)#bool. ns_lrate c g us ix`; `&2 * abs C`; `&2 * ns69g_r0 g * ns_Tg`] NS_PF_PULSE_ODE_JETS_SET) THEN
  REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2; DIMINDEX_1; ARITH; REAL_MUL_RID] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [X_GEN_TAC `ix:num#(int#int#int)#bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                     `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                     `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                     `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                     `ix:num#(int#int#int)#bool`] NS_PF_PULSE_STRONG_LABEL) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      SUBGOAL_THEN `ns_pf_pulse_zsol c g us E ix ((zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) ix)`
      MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[ns_pf_pulse_zsol; DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2; ARITH] THEN
      STRIP_TAC THEN
      SUBGOAL_THEN `open(ns_pf_pulse_W c g ix)` ASSUME_TAC THENL
       [MATCH_MP_TAC NS_PF_PULSE_W_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[VECTOR_ADD_RID; SMOOTH_MAP_ON_CONST] THEN
      MATCH_MP_TAC NS_PF_PULSE_M2_SMOOTH THEN ASM_SIMP_TAC[NS_PF_PULSE_PHI_IN_EDOM];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_PULSE_X_IN_W THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `ix:num#(int#int#int)#bool` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ix:num#(int#int#int)#bool`] NS_PF_PULSE_BAND_FACTS) THEN
      ASM_SIMP_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[GSYM REAL_MUL_ASSOC]];
      REAL_ARITH_TAC;
      MP_TAC NS_PF_PULSE_PH_TG THEN STRIP_TAC THEN
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_LE_REFL; REAL_POS];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_PULSE_LAM_DERIV THEN
      ASM_REWRITE_TAC[IN_REAL_INTERVAL; REAL_LE_REFL] THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ix:num#(int#int#int)#bool`] NS_PF_PULSE_BAND_FACTS) THEN
      ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
      REPEAT STRIP_TAC THEN
      TRANS_TAC REAL_LE_TRANS
       `(ns_lrate c g us ix v + (&2 * C) / ns_bS (ns_lband ix)) * ((y:real^2) dot y)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_PULSE_M2_LOGNORM THEN
        MAP_EVERY EXISTS_TAC [`c1:real`; `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                              `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`] THEN
        ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[DOT_POS_LE; REAL_LE_LADD] THEN
        MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ix:num#(int#int#int)#bool`] NS_PF_PULSE_BAND_FACTS) THEN
        ASM_SIMP_TAC[] THEN STRIP_TAC THEN
        ASM_SIMP_TAC[REAL_LE_DIV2_EQ; REAL_ARITH `&1 <= x ==> &0 < x`] THEN REAL_ARITH_TAC];
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                     `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                     `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                     `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`] NS_PF_PULSE_M2_JETS) THEN
      ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`&0`; `0`] THEN
      REWRITE_TAC[NS_PF_CLASSES_ITERATED_PARTIAL_CONST; REAL_MUL_LZERO] THEN
      REPEAT STRIP_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[NORM_0; REAL_LE_REFL];
      REPEAT STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`&1`; `0`] THEN
      REWRITE_TAC[real_pow; REAL_MUL_LID] THEN REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ix:num#(int#int#int)#bool`] NS_PF_PULSE_BAND_FACTS) THEN
      ASM_SIMP_TAC[] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `ix:num#(int#int#int)#bool`; `&0`]
             NS_PF_PULSE_LENV_EXP) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
      MATCH_MP_TAC NS_PF_PULSE_INIT_JETS THEN EXISTS_TAC `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2` THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  DISCH_TAC THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN
  ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cz:real` (X_CHOOSE_THEN `bz:num` (LABEL_TAC "zj"))) THEN
  MAP_EVERY EXISTS_TAC [`Cz:real`; `bz:num`] THEN REPEAT STRIP_TAC THEN
  USE_THEN "zj" (MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`; `v:real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `v:real`]
         NS_PF_PULSE_LENV_EXP) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  REWRITE_TAC[REAL_MUL_LID]);;
let NS_PF_PULSE_TG_GT4 = prove
 (`&4 < ns_Tg`,
  REWRITE_TAC[ns_Tg] THEN MP_TAC(SPEC `&2` SQRT_POS_LT) THEN REAL_ARITH_TAC);;

let NS_PF_PULSE_LEV_DIFF = prove
 (`!h n. &0 <= h /\ h <= &1 /\ 6 <= n ==> ns_ilev h n - ns_clev h n <= 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `?k. n = k + 2 /\ 4 <= k` (X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `n - 2` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_clev; ADD_SUB] THEN
  MP_TAC(SPECL [`h:real`; `k + 2`] NS_PF_PULSE_PH_ILEV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `k:num`] NS_PF_PULSE_PH_ILEV) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(SPEC `h:real` NS_PF_PULSE_PH_GAMMA_BOUNDS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `gm = &2 rpow (&1 + h)` THEN
  SUBGOAL_THEN
   `ns_bQ (k + 2) rpow (--(&1 + h)) / ns_bS (k + 2) <=
    &16 * (ns_bQ k rpow (--(&1 + h)) / ns_bS k)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NS_PF_PULSE_PH_BQ_RPOW; ns_bS; REAL_POW_ADD] THEN
    SUBGOAL_THEN `&0 < &k pow 2 /\ &k pow 2 <= &(k + 2) pow 2` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[REAL_POS; REAL_OF_NUM_LE] THEN ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < gm pow k` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `gm pow 2 <= &16` ASSUME_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `&4 pow 2` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN REWRITE_TAC[GSYM real_div] THEN
    MATCH_MP_TAC NS_PF_PULSE_PH_DIV_LE THEN
    REPEAT CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[]; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `(gm pow k * &16) * &k pow 2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
      SUBGOAL_THEN `(gm pow k * &16) * &k pow 2 = (&16 * gm pow k) * &k pow 2`
      SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_Tg pow (ns_ilev h (k + 2)) < ns_Tg pow (ns_ilev h k + 3)` ASSUME_TAC THENL
   [TRANS_TAC REAL_LET_TRANS `&16 * (ns_bQ k rpow (--(&1 + h)) / ns_bS k)` THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LT_TRANS `&16 * ns_Tg pow (SUC(ns_ilev h k))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `ns_Tg pow (ns_ilev h k + 3) = ns_Tg pow 2 * ns_Tg pow (SUC(ns_ilev h k))`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_POW_ADD] THEN AP_TERM_TAC THEN ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_RMUL THEN CONJ_TAC THENL
     [MP_TAC NS_PF_PULSE_TG_GT4 THEN
      REWRITE_TAC[REAL_POW_2] THEN DISCH_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `&16 = &4 * &4 /\ &4 * &4 < t * t ==> &16 < t * t`) THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LT_MUL2 THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_POW_LT THEN MP_TAC NS_PF_PULSE_TG_GT4 THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_ilev h (k + 2) < ns_ilev h k + 3` MP_TAC THENL
   [REWRITE_TAC[GSYM NOT_LE] THEN DISCH_TAC THEN
    SUBGOAL_THEN `ns_Tg pow (ns_ilev h k + 3) <= ns_Tg pow (ns_ilev h (k + 2))` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN
      MP_TAC NS_PF_PULSE_TG_GT4 THEN REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ARITH_TAC]);;
(* psi is locally affine; its linear part and an entry bound.             *)
let ns_pf_pulse_ell1 = new_definition
 `ns_pf_pulse_ell1 (c:ns69ctx) (lab:num#(int#int#int)#bool) (h:real^2) =
    ns_pf_pulse_ph_cb
      (ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) h) /
    ns_cband (ns69_h c) (ns_lband lab)`;;

let ns_pf_pulse_Lpsi = new_definition
 `ns_pf_pulse_Lpsi (c:ns69ctx) (lab:num#(int#int#int)#bool) (d:real^(3,2)finite_sum) =
    pastecart (pastecart (fstcart d)
                         (sndcart d - (ns_cfac (ns69_h c) (ns_lband lab) *
                                       ns_pf_pulse_ell1 c lab (sndcart d)) % ns_vt))
              (lift(ns_pf_pulse_ell1 c lab (sndcart d))):real^((3,2)finite_sum,1)finite_sum`;;

let NS_PF_PULSE_ELL1_LINEAR = prove
 (`!(c:ns69ctx) lab.
     (!x y. ns_pf_pulse_ell1 c lab (x + y) = ns_pf_pulse_ell1 c lab x + ns_pf_pulse_ell1 c lab y) /\
     (!k x. ns_pf_pulse_ell1 c lab (k % x) = k * ns_pf_pulse_ell1 c lab x)`,
  REWRITE_TAC[ns_pf_pulse_ell1; NS_PF_PULSE_PH_JPOW_ADD; NS_PF_PULSE_PH_JPOW_CMUL;
              NS_PF_PULSE_PH_CACB_LINEAR] THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let NS_PF_PULSE_LPSI_LINEAR = prove
 (`!(c:ns69ctx) lab. linear(ns_pf_pulse_Lpsi c lab)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[linear; ns_pf_pulse_Lpsi] THEN
  REWRITE_TAC[FSTCART_ADD; SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL; NS_PF_PULSE_ELL1_LINEAR] THEN
  REWRITE_TAC[PASTECART_ADD; GSYM PASTECART_CMUL; LIFT_ADD; LIFT_CMUL; PASTECART_INJ] THEN
  REPEAT STRIP_TAC THEN VECTOR_ARITH_TAC);;

let NS_PF_PULSE_ELL1_BOUND = prove
 (`!(c:ns69ctx) lab (h:real^2).
     &0 <= ns69_h c /\ ns69_h c <= &1 /\ 6 <= ns_lband lab
     ==> abs(ns_pf_pulse_ell1 c lab h) <= (&72 * norm h) / ns_cband (ns69_h c) (ns_lband lab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_PULSE_PH_CBAND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_PULSE_LEV_DIFF) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  ABBREV_TAC `mm = ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)` THEN
  REWRITE_TAC[ns_pf_pulse_ell1] THEN ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`] THEN
  REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC] THEN
  MP_TAC(ISPECL [`mm:num`; `h:real^2`; `norm(h:real^2)`] NS_PF_PULSE_PH_JPOW_BOUND) THEN
  REWRITE_TAC[COMPONENT_LE_NORM] THEN STRIP_TAC THEN
  MP_TAC(SPEC `ns_Jpow mm (h:real^2)` NS_PF_PULSE_PH_CACB_BOUND) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&6 pow mm <= &36` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `&6 pow 2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&6 pow mm * norm(h:real^2) <= &36 * norm h` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let NS_PF_PULSE_LPSI_ENTRY = prove
 (`!(c:ns69ctx) (g:ns69geo) lab i k.
     &0 <= ns69_h c /\ ns69_h c <= &1 /\ 6 <= ns_lband lab
     ==> abs(ns_pf_pulse_Lpsi c lab (basis i)$k) <=
         (&2 + &72 * (&1 + norm ns_vt) * ns_Tg) * ns_bS (ns_lband lab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_PULSE_PH_CBAND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_PULSE_CFAC_LE1) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= ns_bS (ns_lband lab)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 pow 2` THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[REAL_POS; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `inv(ns_cband (ns69_h c) (ns_lband lab)) <= ns_Tg * ns_bS (ns_lband lab)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_IMP_LE THEN
    SUBGOAL_THEN `ns_Tg * ns_bS (ns_lband lab) = inv(inv(ns_Tg * ns_bS (ns_lband lab)))`
    SUBST1_TAC THENL [REWRITE_TAC[REAL_INV_INV]; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_INV2 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_INV THEN MATCH_MP_TAC REAL_LT_MUL THEN
    MP_TAC NS_PF_PULSE_PH_TG THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `b = basis i:real^(3,2)finite_sum` THEN
  SUBGOAL_THEN `norm(b:real^(3,2)finite_sum) <= &1` ASSUME_TAC THENL
   [EXPAND_TAC "b" THEN REWRITE_TAC[NS_PF_PULSE_BASIS_NORM_LE]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `lab:num#(int#int#int)#bool`; `sndcart(b:real^(3,2)finite_sum)`]
         NS_PF_PULSE_ELL1_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `e1 = ns_pf_pulse_ell1 c lab (sndcart(b:real^(3,2)finite_sum))` THEN
  SUBGOAL_THEN `abs e1 <= &72 * ns_Tg * ns_bS (ns_lband lab)` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(&72 * norm(sndcart(b:real^(3,2)finite_sum))) / ns_cband (ns69_h c) (ns_lband lab)` THEN
    ASM_REWRITE_TAC[real_div] THEN REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN
    CONJ_TAC THENL
     [TRANS_TAC REAL_LE_TRANS `norm(b:real^(3,2)finite_sum)` THEN ASM_REWRITE_TAC[NORM_SNDCART];
      ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `norm(ns_pf_pulse_Lpsi c lab b)` THEN REWRITE_TAC[COMPONENT_LE_NORM] THEN
  REWRITE_TAC[ns_pf_pulse_Lpsi] THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS
   `norm(pastecart (fstcart(b:real^(3,2)finite_sum))
                   (sndcart b - (ns_cfac (ns69_h c) (ns_lband lab) * e1) % ns_vt)) + norm(lift e1)` THEN
  REWRITE_TAC[NORM_PASTECART_LE] THEN
  TRANS_TAC REAL_LE_TRANS
   `(norm(fstcart(b:real^(3,2)finite_sum)) + norm(sndcart b - (ns_cfac (ns69_h c) (ns_lband lab) * e1) % ns_vt)) +
    norm(lift e1)` THEN
  CONJ_TAC THENL [REWRITE_TAC[REAL_LE_RADD; NORM_PASTECART_LE]; ALL_TAC] THEN
  REWRITE_TAC[NORM_LIFT] THEN
  SUBGOAL_THEN
   `norm(sndcart(b:real^(3,2)finite_sum) - (ns_cfac (ns69_h c) (ns_lband lab) * e1) % ns_vt) <=
    norm(sndcart b) + abs e1 * norm ns_vt`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS
     `norm(sndcart(b:real^(3,2)finite_sum)) + norm((ns_cfac (ns69_h c) (ns_lband lab) * e1) % ns_vt)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[NORM_ARITH `!x y:real^2. norm(x - y) <= norm x + norm y`]; ALL_TAC] THEN
    REWRITE_TAC[REAL_LE_LADD; NORM_MUL; REAL_ABS_MUL] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `b:real^(3,2)finite_sum` NORM_FSTCART) THEN
  MP_TAC(ISPEC `b:real^(3,2)finite_sum` NORM_SNDCART) THEN
  SUBGOAL_THEN `abs e1 * norm ns_vt <= (&72 * ns_Tg * ns_bS (ns_lband lab)) * norm ns_vt` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[NORM_POS_LE]; ALL_TAC] THEN
  MP_TAC(ISPEC `ns_vt` NORM_POS_LE) THEN
  ASM_REAL_ARITH_TAC);;
let NS_PF_PULSE_PSI_LOCAL = prove
 (`!(c:ns69ctx) (g:ns69geo) lab p0.
     ns_slot_system c g /\ open(ns_Edom c g lab) /\ p0 IN ns_Edom c g lab
     ==> ?U. open U /\ p0 IN U /\ U SUBSET ns_Edom c g lab /\
             !p. p IN U
                 ==> ns_pf_pulse_psi c g lab p - ns_pf_pulse_psi c g lab p0 =
                     ns_pf_pulse_Lpsi c lab (p - p0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                 `sndcart(p0:real^(3,2)finite_sum)`] NS_PF_PULSE_PH_ORECT_LOCAL) THEN
  ANTS_TAC THENL
   [UNDISCH_TAC `(p0:real^(3,2)finite_sum) IN ns_Edom c g lab` THEN
    REWRITE_TAC[ns_Edom; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `ball(p0:real^(3,2)finite_sum,e) INTER ns_Edom c g lab` THEN
  ASM_SIMP_TAC[OPEN_INTER; OPEN_BALL; IN_INTER; CENTRE_IN_BALL; INTER_SUBSET] THEN
  X_GEN_TAC `p:real^(3,2)finite_sum` THEN REWRITE_TAC[IN_BALL] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `sndcart(p:real^(3,2)finite_sum)`) THEN
  ANTS_TAC THENL
   [TRANS_TAC REAL_LET_TRANS `norm(p - p0:real^(3,2)finite_sum)` THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM SNDCART_SUB; NORM_SNDCART];
      UNDISCH_TAC `dist(p0:real^(3,2)finite_sum,p) < e` THEN REWRITE_TAC[dist] THEN
      CONV_TAC NORM_ARITH];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pf_pulse_psi; ns_pf_pulse_Lpsi; ns_pf_pulse_ell1; PASTECART_SUB; FSTCART_SUB;
              SNDCART_SUB; PASTECART_INJ] THEN
  ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `dl = ns_pf_pulse_ph_cb
                     (ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))
                              (sndcart(p:real^(3,2)finite_sum) - sndcart(p0:real^(3,2)finite_sum))) /
                   ns_cband (ns69_h c) (ns_lband lab)` THEN
  REWRITE_TAC[GSYM LIFT_SUB] THEN CONJ_TAC THENL
   [VECTOR_ARITH_TAC; AP_TERM_TAC THEN REAL_ARITH_TAC]);;
let NS_PF_PULSE_TH_JETS = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E zf.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ &0 < c1 /\ &0 < us /\
     ns_slot_system c g /\ &0 <= ns69_h c /\ ns69_h c <= &1 /\ (!lab. open(ns_Edom c g lab)) /\
     (!lab. lab IN ns_labels c g ==> 6 <= ns_lband lab) /\
     (!lab. lab IN ns_labels c g ==> ns_pf_pulse_zsol c g us E lab (zf lab))
     ==> !l. ALL (\i. 1 <= i /\ i <= 5) l
             ==> ?C' b. !lab p. lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\
                                fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
                                &0 <= ns_vcoord c g lab (sndcart p) /\
                                ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab
                                ==> norm(iterated_partial l (ns_pf_pulse_th c g Bf zf lab) p) <=
                                    C' * ns_bS (ns_lband lab) pow b *
                                    ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  ABBREV_TAC `m = LENGTH(l:num list)` THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  (* uniform z jets *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`]
         NS_PF_PULSE_Z_JETS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL
   [`\l (ix:num#(int#int#int)#bool) (x:real^(3,2)finite_sum) (v:real).
       norm(iterated_partial l
              ((zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) ix)
              (pastecart x (lift v)))`;
    `\(ix:num#(int#int#int)#bool) (x:real^(3,2)finite_sum). ns_bS (ns_lband ix)`;
    `\(ix:num#(int#int#int)#bool) (x:real^(3,2)finite_sum) (v:real). ns_lenv c g us ix v`;
    `\(ix:num#(int#int#int)#bool) (x:real^(3,2)finite_sum) (v:real).
       ix IN ns_labels c g /\ x IN ns_pf_pulse_X c g ix /\ &0 <= v /\ v <= ns_Ls c g ix`;
    `6`] NS_PF_PULSE_UNIF) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THENL
       [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ix:num#(int#int#int)#bool`] NS_PF_PULSE_BAND_FACTS) THEN
        ASM_SIMP_TAC[];
        MATCH_MP_TAC REAL_LT_IMP_LE THEN REWRITE_TAC[NS_PF_PULSE_LENV_POS]];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `m:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `Cz:real` (X_CHOOSE_THEN `bz:num` STRIP_ASSUME_TAC)) THEN
  (* uniform strong jets *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`]
         NS_PF_PULSE_STRONG_JETS_UNIF) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PULSE_BAND_FACTS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `m:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `Cs:real` (X_CHOOSE_THEN `bs:num` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `cpsi = &2 + &72 * (&1 + norm ns_vt) * ns_Tg` THEN
  SUBGOAL_THEN `&1 <= cpsi` ASSUME_TAC THENL
   [EXPAND_TAC "cpsi" THEN MP_TAC NS_PF_PULSE_PH_TG THEN MP_TAC(ISPEC `ns_vt` NORM_POS_LE) THEN
    STRIP_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &1 <= &2 + x`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`&2 * &2 pow m * &1 * ((&6 * cpsi) pow m * Cz) * &3 * Cs`; `(m:num) + bz + bs`] THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PULSE_BAND_FACTS) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_PULSE_CFAC_LE1) THEN ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PULSE_STRONG_LABEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_Edom c g lab` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PULSE_PH_ECL_EDOM) THEN
    ASM_SIMP_TAC[SUBSET];
    ALL_TAC] THEN
  SUBGOAL_THEN `open(ns_pf_pulse_W c g lab)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_W_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_pf_pulse_zsol c g us E lab
                  ((zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab)`
  MP_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ns_pf_pulse_zsol] THEN STRIP_TAC THEN
  SUBGOAL_THEN `fstcart(ns_pf_pulse_psi c g lab p) IN ns_pf_pulse_X c g lab` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_GOOD_BASE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_pf_pulse_psi c g lab p =
    pastecart (fstcart(ns_pf_pulse_psi c g lab p)) (lift(ns_vcoord c g lab (sndcart p)))`
  ASSUME_TAC THENL [REWRITE_TAC[ns_pf_pulse_psi; FSTCART_PASTECART]; ALL_TAC] THEN
  ABBREV_TAC `Az = Cz * ns_bS (ns_lband lab) pow bz *
                   ns_lenv c g us lab (ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum)))` THEN
  SUBGOAL_THEN `&0 <= Az` ASSUME_TAC THENL
   [EXPAND_TAC "Az" THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_IMP_LE THEN REWRITE_TAC[NS_PF_PULSE_LENV_POS]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l'. ALL (\k. 1 <= k /\ k <= 6) l' /\ LENGTH l' <= m
         ==> norm(iterated_partial l'
                    ((zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab)
                    (ns_pf_pulse_psi c g lab p)) <= Az`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "Az" THEN
    FIRST_ASSUM(SUBST1_TAC o
      check (fun th -> is_eq(concl th) &&
        (try fst(dest_const(fst(strip_comb(lhs(concl th))))) = "ns_pf_pulse_psi"
         with Failure _ -> false))) THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `Cz:real`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`]
         NS_PF_PULSE_PSI_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `U:real^(3,2)finite_sum->bool` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `Bp = cpsi * ns_bS (ns_lband lab)` THEN
  SUBGOAL_THEN `&1 <= &6 * Bp` ASSUME_TAC THENL
   [EXPAND_TAC "Bp" THEN
    SUBGOAL_THEN `&1 <= cpsi * ns_bS (ns_lband lab)` MP_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(INST_TYPE [`:2`,`:P`]
    (ISPECL [`m:num`; `U:real^(3,2)finite_sum->bool`; `ns_pf_pulse_W c g lab`;
             `ns_pf_pulse_psi c g lab`; `ns_pf_pulse_Lpsi c lab`; `p:real^(3,2)finite_sum`;
             `ns_pf_pulse_psi c g lab p`; `Bp:real`] NS_PF_PULSE_JET_AFFINE_AT)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NS_PF_PULSE_LPSI_LINEAR] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      X_GEN_TAC `p':real^(3,2)finite_sum` THEN DISCH_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC NS_PF_PULSE_PSI_IN_W THEN ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
      REPEAT GEN_TAC THEN EXPAND_TAC "Bp" THEN EXPAND_TAC "cpsi" THEN
      MATCH_MP_TAC NS_PF_PULSE_LPSI_ENTRY THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL
    [`(zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab`; `Az:real`]) THEN
  ASM_REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2; DIMINDEX_1; ARITH] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `!l'. ALL (\k. 1 <= k /\ k <= 5) l' /\ LENGTH l' <= m
         ==> norm(iterated_partial l'
                    ((zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab o
                     ns_pf_pulse_psi c g lab) p) <= (&6 * Bp) pow m * Az`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS `(&6 * Bp) pow LENGTH(l':num list) * Az` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_MONO THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (ns_Edom c g lab)
      ((zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab o
       ns_pf_pulse_psi c g lab)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_pf_pulse_W c g lab` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN CONJ_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NS_PF_PULSE_PSI_IN_W THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
      EXISTS_TAC `{p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}` THEN
      ASM_SIMP_TAC[NS_PF_PULSE_PSI_SMOOTH] THEN
      REWRITE_TAC[SUBSET; ns_Edom; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_pf_pulse_th c g Bf zf lab =
    (\x. (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab x **
         ((zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab o
          ns_pf_pulse_psi c g lab) x)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_pf_pulse_th; o_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`m:num`; `ns_Edom c g lab`; `p:real^(3,2)finite_sum`;
                 `(Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab`;
                 `(zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab o
                  ns_pf_pulse_psi c g lab`;
                 `Cs * ns_bS (ns_lband lab) pow bs`; `(&6 * Bp) pow m * Az`] NS_PF_PULSE_MATVEC_JET) THEN
  SUBGOAL_THEN `&0 <= Cs * ns_bS (ns_lband lab) pow bs /\ &0 <= (&6 * Bp) pow m * Az`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l i j. ALL (\k. 1 <= k /\ k <= 5) l /\ LENGTH l <= m
            ==> norm(iterated_partial l
                       (\x. lift((Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab x$i$j)) p) <=
                Cs * ns_bS (ns_lband lab) pow bs`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`l':num list`; `lab:num#(int#int#int)#bool`;
                                  `p:real^(3,2)finite_sum`; `i:num`; `j:num`] o
      check (fun th -> is_forall(concl th) && can (find_term ((=) `Cs:real`)) (concl th))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2; ARITH] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2; ARITH; LE_REFL];
    ALL_TAC] THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ_ALT] REAL_LE_TRANS) THEN
  REWRITE_TAC[DIMINDEX_2; DIMINDEX_3] THEN
  MATCH_MP_TAC REAL_EQ_IMP_LE THEN EXPAND_TAC "Az" THEN EXPAND_TAC "Bp" THEN
  REWRITE_TAC[REAL_POW_ADD; REAL_POW_MUL] THEN REAL_ARITH_TAC);;
(* Assembly of the strengthened Lemma 7.4 (hpulse).                          *)
let NS_PF_PULSE_SLOT_RAISE = prove
 (`!(c:ns69ctx) (g:ns69geo) n1.
     ns_slot_system c g /\ ns69g_n0 g <= n1 ==> ns_slot_system c (ns69g_with_n0 g n1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!lab. lab IN ns_labels c (ns69g_with_n0 g n1) ==> lab IN ns_labels c g`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_PULSE_LABELS_RAISE THEN EXISTS_TAC `n1:num` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `ns_slot_system c g` THEN
  REWRITE_TAC[ns_slot_system; ns_Kphys; NS_PF_PULSE_WITHN0_DOMS; ns_arect; NS_PF_PULSE_WITHN0_ACCESS] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]);;

let NS_PF_PULSE_THRESHOLD = prove
 (`!C0 lam0. &0 < lam0 ==> ?N. 6 <= N /\ !n. N <= n ==> &8 * (C0 / ns_bS n) <= lam0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `(&8 * abs C0) / lam0` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `k:num`) THEN EXISTS_TAC `MAX 6 k` THEN
  REWRITE_TAC[ARITH_RULE `6 <= MAX 6 k`] THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&k <= &n /\ &1 <= &n` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&n <= ns_bS n` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bS; REAL_POW_2] THEN GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_bS n` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN REWRITE_TAC[GSYM real_div] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  SUBGOAL_THEN `&8 * abs C0 <= lam0 * ns_bS n` MP_TAC THENL
   [SUBGOAL_THEN `(&8 * abs C0) / lam0 <= ns_bS n` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;
let NS_PF_PULSE_HPULSE = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_setup c g us
     ==> ?C c1. &0 < c1 /\ ns_eventually_g g (\g'. ?th. ns_pf_cov_hpulse c g' us C c1 th)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_PULSE_STRONG) THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (X_CHOOSE_THEN `c10:real` STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC `ns69_setup c g us` THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`ns_pf_pulse_chi C0 c10 us (ns69g_r0 g)`; `ns_pf_pulse_clo C0 c10 (ns69g_r0 g)`] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ns_pf_pulse_clo] THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
    MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`C0:real`; `ns_pf_pulse_lam0 c10 us`] NS_PF_PULSE_THRESHOLD) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ns_pf_pulse_lam0] THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SQRT_POS_LT THEN MP_TAC(SPEC `&3 * us / &2` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `N1:num` STRIP_ASSUME_TAC)] THEN
  UNDISCH_TAC `ns_eventually_g g (\g'. ?Bf Bl E. ns_pf_pulse_strong c g' us C0 c10 Bf Bl E)` THEN
  REWRITE_TAC[ns_eventually_g] THEN DISCH_THEN(X_CHOOSE_TAC `N0:num`) THEN
  EXISTS_TAC `MAX N0 (MAX N1 (ns69g_n0 g))` THEN X_GEN_TAC `n1:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n1:num`) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`
    (X_CHOOSE_THEN `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`
      (X_CHOOSE_TAC `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`))) THEN
  SUBGOAL_THEN `ns_slot_system c (ns69g_with_n0 g n1)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_SLOT_RAISE THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns69g_r0 (ns69g_with_n0 g n1)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NS_PF_PULSE_WITHN0_ACCESS]; ALL_TAC] THEN
  SUBGOAL_THEN `!lab. lab IN ns_labels c (ns69g_with_n0 g n1) ==> N1 <= ns_lband lab`
  ASSUME_TAC THENL
   [REWRITE_TAC[NS_PF_PULSE_WITHN0_LABELS] THEN REPEAT STRIP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!lab. open(ns_Edom c (ns69g_with_n0 g n1) lab)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ns69_h c /\ ns69_h c <= &1` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `g' = ns69g_with_n0 g n1` THEN
  SUBGOAL_THEN `ns69g_r0 g' = ns69g_r0 g` ASSUME_TAC THENL
   [EXPAND_TAC "g'" THEN REWRITE_TAC[NS_PF_PULSE_WITHN0_ACCESS]; ALL_TAC] THEN
  SUBGOAL_THEN `!lab. lab IN ns_labels c g' ==> 6 <= ns_lband lab /\
                      &8 * (C0 / ns_bS (ns_lband lab)) <= ns_pf_pulse_lam0 c10 us`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `N1 <= ns_lband lab` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?zf. !lab. lab IN ns_labels c g' ==> ns_pf_pulse_zsol c g' us E lab (zf lab)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `!lab. ?z. lab IN ns_labels c g' ==> ns_pf_pulse_zsol c g' us E lab z` MP_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[GSYM RIGHT_IMP_EXISTS_THM] THEN DISCH_TAC THEN
      MATCH_MP_TAC NS_PF_PULSE_ZSOL_EXISTS THEN
      MAP_EVERY EXISTS_TAC [`C0:real`; `c10:real`; `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                            `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SKOLEM_THM]];
    ALL_TAC] THEN
  EXISTS_TAC `ns_pf_pulse_th c g' Bf zf` THEN REWRITE_TAC[ns_pf_cov_hpulse] THEN CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g':ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PULSE_BAND_FACTS) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
    SUBGOAL_THEN `ns_pf_pulse_zsol c g' us E lab ((zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab)`
    ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_PULSE_TH_SMOOTH THEN
      MAP_EVERY EXISTS_TAC [`us:real`; `C0:real`; `c10:real`;
                            `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                            `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`] THEN
      ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_PULSE_TH_XI THEN
      MAP_EVERY EXISTS_TAC [`us:real`; `C0:real`; `c10:real`;
                            `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                            `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`] THEN
      ASM_SIMP_TAC[REAL_LT_IMP_NZ];
      X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN
      SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_Edom c g' lab` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`c:ns69ctx`; `g':ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PULSE_PH_ECL_EDOM) THEN
        ASM_SIMP_TAC[SUBSET];
        ALL_TAC] THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g':ns69geo`; `us:real`; `C0:real`; `c10:real`;
                     `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                     `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                     `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                     `lab:num#(int#int#int)#bool`;
                     `zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                     `p:real^(3,2)finite_sum`] NS_PF_PULSE_TH_ODE) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_NZ]; STRIP_TAC] THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g':ns69geo`; `us:real`; `C0:real`; `c10:real`;
                     `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                     `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                     `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                     `lab:num#(int#int#int)#bool`;
                     `zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                     `p:real^(3,2)finite_sum`] NS_PF_PULSE_TH_BOUNDS) THEN
      ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN SIMP_TAC[]];
    MP_TAC(ISPECL [`c:ns69ctx`; `g':ns69geo`; `us:real`; `C0:real`; `c10:real`;
                   `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                   `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                   `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                   `zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`]
           NS_PF_PULSE_TH_JETS) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[]]]);;
(* The full norm of the pulse at good points, uniform in the label.        *)
let NS_PF_PULSE_TH_NORM = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 Bf Bl E lab zf p.
     ns_pf_pulse_strong c g us C c1 Bf Bl E /\ lab IN ns_labels c g /\ &0 < c1 /\ &0 < us /\
     ns_slot_system c g /\ open(ns_Edom c g lab) /\
     &0 <= ns69_h c /\ ns69_h c <= &1 /\ 6 <= ns_lband lab /\
     &8 * (C / ns_bS (ns_lband lab)) <= ns_pf_pulse_lam0 c1 us /\
     ns_pf_pulse_zsol c g us E lab (zf lab) /\
     p IN ns_Ecl c g lab /\ fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
     &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab
     ==> norm(ns_pf_pulse_th c g Bf zf lab p) <=
         (&2 * C * exp(ns_pf_pulse_cG C (ns69g_r0 g))) *
         ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PULSE_BAND_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`] NS_PF_PULSE_STRONG_LABEL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_PULSE_STRONG_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`;
                 `zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                 `p:real^(3,2)finite_sum`] NS_PF_PULSE_LINE_Z_BOUNDS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM ns_pf_pulse_lam0] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum))`) THEN
  ANTS_TAC THENL [REWRITE_TAC[IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `pastecart (fstcart(ns_pf_pulse_psi c g lab p))
              (lift(ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum)))) =
    ns_pf_pulse_psi c g lab p`
  SUBST1_TAC THENL [REWRITE_TAC[ns_pf_pulse_psi; FSTCART_PASTECART]; ALL_TAC] THEN
  REWRITE_TAC[GSYM ns_pf_pulse_lam0] THEN
  ABBREV_TAC `v = ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum))` THEN
  ABBREV_TAC `zz = (zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab
                     (ns_pf_pulse_psi c g lab p)` THEN
  ABBREV_TAC `eps = C / ns_bS (ns_lband lab)` THEN
  ABBREV_TAC `lam0 = ns_pf_pulse_lam0 c1 us` THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 < lam0 /\ &0 < eps /\ &2 * eps / lam0 <= &1` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < lam0` ASSUME_TAC THENL
     [EXPAND_TAC "lam0" THEN REWRITE_TAC[ns_pf_pulse_lam0] THEN MATCH_MP_TAC REAL_LT_DIV THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SQRT_POS_LT THEN
      MP_TAC(SPEC `&3 * us / &2` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < eps` ASSUME_TAC THENL
     [EXPAND_TAC "eps" THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `eps / lam0 <= &1 / &8` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `Lv = ns_lenv c g us lab v` THEN
  SUBGOAL_THEN `&0 < Lv` ASSUME_TAC THENL
   [EXPAND_TAC "Lv" THEN REWRITE_TAC[NS_PF_PULSE_LENV_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ns_bS (ns_lband lab) = &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `G = ns_pf_pulse_cG C (ns69g_r0 g)` THEN
  SUBGOAL_THEN `(&3 * eps) * v <= G` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[ns_pf_pulse_cG] THEN
    TRANS_TAC REAL_LE_TRANS `(&3 * eps) * ns_Ls c g lab` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS
     `(&3 * eps) * (&2 * ns69g_r0 g * ns_Tg * ns_bS (ns_lband lab))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN EXPAND_TAC "eps" THEN
    UNDISCH_TAC `~(ns_bS (ns_lband lab) = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `(zz:real^2)$1 <= exp G * Lv` ASSUME_TAC THENL
   [SUBGOAL_THEN `abs(log((zz:real^2)$1) - log Lv) <= G` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `exp(log Lv + G)` THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM(MATCH_MP EXP_LOG (ASSUME `&0 < (zz:real^2)$1`))] THEN
      REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_EXP_ADD; EXP_LOG] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(zz:real^2) <= &2 * exp G * Lv` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `abs((zz:real^2)$1) + abs(zz$2)` THEN CONJ_TAC THENL
     [MP_TAC(ISPEC `zz:real^2` NORM_LE_L1) THEN SIMP_TAC[DIMINDEX_2; SUM_2];
      ALL_TAC] THEN
    SUBGOAL_THEN `(&2 * eps / lam0) * (zz:real^2)$1 <= zz$1` ASSUME_TAC THENL
     [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_pf_pulse_th] THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS
   `onorm(\v. (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab p ** v) * norm(zz:real^2)` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPEC `\v. (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab p ** v` ONORM) THEN
    REWRITE_TAC[MATRIX_VECTOR_MUL_LINEAR] THEN SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `C * (&2 * exp G * Lv)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN
    MP_TAC(ISPEC `\v. (Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3) lab p ** v`
           ONORM_POS_LE) THEN REWRITE_TAC[MATRIX_VECTOR_MUL_LINEAR];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN REAL_ARITH_TAC]);;
let NS_LEMMA_7_4 = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
    ns69_setup c g us
    ==> ns_eventually_g g
          (\g'. ?C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3).
             &0 < c1 /\
             !lab p. lab IN ns_labels c g' /\ p IN ns_Ecl c g' lab /\
                     fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
                     &0 <= ns_vcoord c g' lab (sndcart p) /\ ns_vcoord c g' lab (sndcart p) <= ns_Ls c g' lab
                     ==> ns_cfac (ns69_h c) (ns_lband lab) % ns_tdir ns_vt (th lab) p =
                         ns_Amat (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart p))
                                 (ns_lnorm c g' us lab p) (ns_lnormd c g' us lab p) ** th lab p -
                         ns_ldamp c g' us lab p % th lab p /\
                         ns_lnorm c g' us lab p dot th lab p = &0 /\
                         c1 * ns_lenv c g' us lab (ns_vcoord c g' lab (sndcart p)) <= norm(th lab p) /\
                         norm(th lab p) <= C * ns_lenv c g' us lab (ns_vcoord c g' lab (sndcart p)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_PULSE_STRONG) THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (X_CHOOSE_THEN `c10:real` STRIP_ASSUME_TAC)) THEN
  UNDISCH_TAC `ns69_setup c g us` THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  MP_TAC(SPECL [`C0:real`; `ns_pf_pulse_lam0 c10 us`] NS_PF_PULSE_THRESHOLD) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[ns_pf_pulse_lam0] THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SQRT_POS_LT THEN MP_TAC(SPEC `&3 * us / &2` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `N1:num` STRIP_ASSUME_TAC)] THEN
  UNDISCH_TAC `ns_eventually_g g (\g'. ?Bf Bl E. ns_pf_pulse_strong c g' us C0 c10 Bf Bl E)` THEN
  REWRITE_TAC[ns_eventually_g] THEN DISCH_THEN(X_CHOOSE_TAC `N0:num`) THEN
  EXISTS_TAC `MAX N0 (MAX N1 (ns69g_n0 g))` THEN X_GEN_TAC `n1:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n1:num`) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`
    (X_CHOOSE_THEN `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`
      (X_CHOOSE_TAC `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`))) THEN
  SUBGOAL_THEN `ns_slot_system c (ns69g_with_n0 g n1)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PULSE_SLOT_RAISE THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns69g_r0 (ns69g_with_n0 g n1)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[NS_PF_PULSE_WITHN0_ACCESS]; ALL_TAC] THEN
  SUBGOAL_THEN `!lab. lab IN ns_labels c (ns69g_with_n0 g n1) ==> N1 <= ns_lband lab`
  ASSUME_TAC THENL
   [REWRITE_TAC[NS_PF_PULSE_WITHN0_LABELS] THEN REPEAT STRIP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!lab. open(ns_Edom c (ns69g_with_n0 g n1) lab)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ns69_h c /\ ns69_h c <= &1` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `g' = ns69g_with_n0 g n1` THEN
  SUBGOAL_THEN `ns69g_r0 g' = ns69g_r0 g` ASSUME_TAC THENL
   [EXPAND_TAC "g'" THEN REWRITE_TAC[NS_PF_PULSE_WITHN0_ACCESS]; ALL_TAC] THEN
  SUBGOAL_THEN `!lab. lab IN ns_labels c g' ==> 6 <= ns_lband lab /\
                      &8 * (C0 / ns_bS (ns_lband lab)) <= ns_pf_pulse_lam0 c10 us`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `N1 <= ns_lband lab` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `?zf. !lab. lab IN ns_labels c g' ==> ns_pf_pulse_zsol c g' us E lab (zf lab)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `!lab. ?z. lab IN ns_labels c g' ==> ns_pf_pulse_zsol c g' us E lab z` MP_TAC THENL
     [GEN_TAC THEN REWRITE_TAC[GSYM RIGHT_IMP_EXISTS_THM] THEN DISCH_TAC THEN
      MATCH_MP_TAC NS_PF_PULSE_ZSOL_EXISTS THEN
      MAP_EVERY EXISTS_TAC [`C0:real`; `c10:real`; `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                            `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[SKOLEM_THM]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`&2 * C0 * exp(ns_pf_pulse_cG C0 (ns69g_r0 g'))`;
                        `ns_pf_pulse_clo C0 c10 (ns69g_r0 g')`; `ns_pf_pulse_th c g' Bf zf`] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ns_pf_pulse_clo] THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
    MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g':ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PULSE_BAND_FACTS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `ns_pf_pulse_zsol c g' us E lab ((zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2) lab)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_Edom c g' lab` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g':ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PULSE_PH_ECL_EDOM) THEN
    ASM_SIMP_TAC[SUBSET];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g':ns69geo`; `us:real`; `C0:real`; `c10:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`;
                 `zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                 `p:real^(3,2)finite_sum`] NS_PF_PULSE_TH_ODE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_NZ]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g':ns69geo`; `us:real`; `C0:real`; `c10:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`;
                 `zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                 `p:real^(3,2)finite_sum`] NS_PF_PULSE_TH_BOUNDS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g':ns69geo`; `us:real`; `C0:real`; `c10:real`;
                 `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`;
                 `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`;
                 `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`;
                 `lab:num#(int#int#int)#bool`;
                 `zf:num#(int#int#int)#bool->real^((3,2)finite_sum,1)finite_sum->real^2`;
                 `p:real^(3,2)finite_sum`] NS_PF_PULSE_TH_NORM) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS `ns_pf_pulse_th c g' Bf zf lab p$1` THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term ((=) `ns_pf_pulse_clo`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC(REAL_ARITH `abs x <= y ==> x <= y`) THEN REWRITE_TAC[COMPONENT_LE_NORM]]);;

(* The second conjunct of NS_PROP_7_2 as a closed theorem.                   *)
let NS_PF_PULSE_P72_CONJ2 = prove
 (`!a b (nn:real^1->real^3) nn' (K:real^1->real^3^3) (dd:real^1->real) (f:real^1->real^3) x0.
    drop a <= drop b /\
    (!v. v IN interval[a,b] ==> (nn has_vector_derivative nn' v) (at v within interval[a,b])) /\
    (!v. v IN interval[a,b] ==> ~(nn v = vec 0)) /\
    nn' continuous_on interval[a,b] /\ f continuous_on interval[a,b] /\
    (!i j. (\v. lift(K v$i$j)) continuous_on interval[a,b]) /\
    (lift o dd) continuous_on interval[a,b] /\ nn a dot x0 = &0
    ==> ?u. u a = x0 /\
            (!v. v IN interval[a,b]
                 ==> (u has_vector_derivative
                       (ns_Amat (K v) (nn v) (nn' v) ** u v - dd v % u v -
                        (f v - ((nn v dot f v) / (nn v dot nn v)) % nn v))) (at v within interval[a,b]) /\
                     nn v dot u v = &0) /\
            (!w. w a = x0 /\
                 (!v. v IN interval[a,b]
                      ==> (w has_vector_derivative
                            (ns_Amat (K v) (nn v) (nn' v) ** w v - dd v % w v -
                             (f v - ((nn v dot f v) / (nn v dot nn v)) % nn v))) (at v within interval[a,b]))
                 ==> !v. v IN interval[a,b] ==> w v = u v)`,
  MATCH_ACCEPT_TAC NS_PF_PULSE_PROJ_ODE);;

print_string "NS_PF_PULSE_L74_LOADED\n";;
