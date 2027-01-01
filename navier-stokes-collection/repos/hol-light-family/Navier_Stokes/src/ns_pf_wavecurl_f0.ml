(* ========================================================================= *)
(* Unit ns_pf_wavecurl_f0: every wave is a curl (7.37)-(7.38),               *)
(* NS_PF_WAVE_CURL (F0), with its graph-calculus helpers.  The rest of unit  *)
(* ns_pf_wavecurl (Prop 9.1, field-level Lemma 9.2) loads this file.         *)
(*                                                                           *)
(* Fragment f0: generic graph calculus.  The graph partials of a jointly    *)
(* differentiable lifted field are values of its joint derivative; graph    *)
(* partials and graph curls are linear over finite sums and constant        *)
(* multiples, and local (they only depend on the field near the point).     *)
(* ========================================================================= *)

needs "src/ns_sec69_base.ml";;
needs "src/ns_pf_polar.ml";;
needs "src/ns_pf_labels.ml";;
needs "src/ns_pf_stagebounds_l97.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Graph partials as values of the joint derivative.                         *)
(* ------------------------------------------------------------------------- *)

let NS_PF_WC_GPARTIAL_JOINT = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^N) z y i.
     (\w. U (fstcart w) (sndcart w)) differentiable (at (pastecart z y))
     ==> ns_gpartial h i U z y =
         frechet_derivative (\w. U (fstcart w) (sndcart w)) (at (pastecart z y))
                            (pastecart (basis i) (ns_ygrad h i z))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_gpartial] THEN
  ASM_SIMP_TAC[NS_PF_GRAPH_SLICE_PD; NS_PF_GRAPH_SLICE_FD] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_POLAR_FD_LINEAR) THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP LINEAR_ADD th)]) THEN
  REWRITE_TAC[PASTECART_ADD; VECTOR_ADD_LID; VECTOR_ADD_RID]);;

let NS_PF_WC_FD_VSUM = prove
 (`!(f:A->real^M->real^N) s x v.
     FINITE s /\ (!k. k IN s ==> f k differentiable (at x))
     ==> frechet_derivative (\x. vsum s (\k. f k x)) (at x) v =
         vsum s (\k. frechet_derivative (f k) (at x) v)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `((\x. vsum s (\k. (f:A->real^M->real^N) k x)) has_derivative
     (\v. vsum s (\k. frechet_derivative (f k) (at x) v))) (at x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_VSUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `k:A` THEN DISCH_TAC THEN REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS; ETA_AX] THEN
    ASM_SIMP_TAC[];
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP HAS_FRECHET_DERIVATIVE_UNIQUE_AT th])]);;

let NS_PF_WC_GPARTIAL_VSUM = prove
 (`!h (U:A->real^(3,1)finite_sum->real^2->real^N) s z y i.
     FINITE s /\
     (!k. k IN s ==> (\w. U k (fstcart w) (sndcart w)) differentiable (at (pastecart z y)))
     ==> ns_gpartial h i (\z y. vsum s (\k. U k z y)) z y =
         vsum s (\k. ns_gpartial h i (U k) z y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\w. (\z y. vsum s (\k. (U:A->real^(3,1)finite_sum->real^2->real^N) k z y))
                       (fstcart w) (sndcart w)) differentiable (at (pastecart z y))`
  ASSUME_TAC THENL
   [REWRITE_TAC[] THEN MATCH_MP_TAC DIFFERENTIABLE_VSUM THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP NS_PF_WC_GPARTIAL_JOINT th]) THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`\k:A. \w:real^((3,1)finite_sum,2)finite_sum.
                    (U:A->real^(3,1)finite_sum->real^2->real^N) k (fstcart w) (sndcart w)`;
                 `s:A->bool`; `pastecart (z:real^(3,1)finite_sum) (y:real^2)`;
                 `pastecart (basis i) (ns_ygrad h i z):real^((3,1)finite_sum,2)finite_sum`]
                NS_PF_WC_FD_VSUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_PF_WC_GPARTIAL_JOINT THEN ASM_SIMP_TAC[]);;

let NS_PF_WC_GPARTIAL_CMUL = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^N) a z y i.
     (\w. U (fstcart w) (sndcart w)) differentiable (at (pastecart z y))
     ==> ns_gpartial h i (\z y. a % U z y) z y = a % ns_gpartial h i U z y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\w. (\z y. a % (U:real^(3,1)finite_sum->real^2->real^N) z y)
                       (fstcart w) (sndcart w)) differentiable (at (pastecart z y))`
  ASSUME_TAC THENL
   [REWRITE_TAC[] THEN MATCH_MP_TAC DIFFERENTIABLE_CMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP NS_PF_WC_GPARTIAL_JOINT th]) THEN
  ASM_SIMP_TAC[NS_PF_WC_GPARTIAL_JOINT] THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `((\w. a % (U:real^(3,1)finite_sum->real^2->real^N) (fstcart w) (sndcart w)) has_derivative
     (\v. a % frechet_derivative (\w. U (fstcart w) (sndcart w)) (at (pastecart z y)) v))
    (at (pastecart z y))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_CMUL THEN ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS; ETA_AX];
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP HAS_FRECHET_DERIVATIVE_UNIQUE_AT th])]);;

let NS_PF_WC_GCURL_VSUM = prove
 (`!h (U:A->real^(3,1)finite_sum->real^2->real^3) s z y.
     FINITE s /\
     (!k. k IN s ==> (\w. U k (fstcart w) (sndcart w)) differentiable (at (pastecart z y)))
     ==> ns_gcurl h (\z y. vsum s (\k. U k z y)) z y = vsum s (\k. ns_gcurl h (U k) z y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_gcurl] THEN
  ASM_SIMP_TAC[NS_PF_WC_GPARTIAL_VSUM] THEN
  SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VSUM_COMPONENT] THEN
  ASM_SIMP_TAC[GSYM SUM_SUB; VSUM_COMPONENT; DIMINDEX_3; ARITH; VECTOR_3]);;

let NS_PF_WC_GCURL_CMUL = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^3) a z y.
     (\w. U (fstcart w) (sndcart w)) differentiable (at (pastecart z y))
     ==> ns_gcurl h (\z y. a % U z y) z y = a % ns_gcurl h U z y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_gcurl] THEN
  ASM_SIMP_TAC[NS_PF_WC_GPARTIAL_CMUL] THEN
  SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Locality.                                                                 *)
(* ------------------------------------------------------------------------- *)

let NS_PF_WC_OPEN_SLICES = prove
 (`!O (z:real^M) (y:real^P).
     open (O:real^(M,P)finite_sum->bool)
     ==> open {w | pastecart w y IN O} /\ open {v | pastecart z v IN O}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  ASM_REWRITE_TAC[] THEN GEN_TAC THEN
  MATCH_MP_TAC CONTINUOUS_PASTECART THEN REWRITE_TAC[CONTINUOUS_AT_ID; CONTINUOUS_CONST]);;

let NS_PF_WC_GPARTIAL_LOCAL = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^N) V O z y i.
     open O /\ pastecart z y IN O /\
     (!w. w IN O ==> U (fstcart w) (sndcart w) = V (fstcart w) (sndcart w))
     ==> ns_gpartial h i U z y = ns_gpartial h i V z y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_gpartial] THEN BINOP_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `{w:real^(3,1)finite_sum | pastecart w (y:real^2) IN O}` THEN
    ASM_SIMP_TAC[NS_PF_WC_OPEN_SLICES; IN_ELIM_THM] THEN
    X_GEN_TAC `w:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `pastecart (w:real^(3,1)finite_sum) (y:real^2)`) THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART];
    AP_THM_TAC THEN
    SUBGOAL_THEN `open {v:real^2 | pastecart (z:real^(3,1)finite_sum) v IN O}` MP_TAC THENL
     [ASM_SIMP_TAC[NS_PF_WC_OPEN_SLICES]; ALL_TAC] THEN
    REWRITE_TAC[OPEN_CONTAINS_BALL] THEN DISCH_THEN(MP_TAC o SPEC `y:real^2`) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; SUBSET; IN_BALL] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC FRECHET_DERIVATIVE_LOCAL THEN EXISTS_TAC `d:real` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `v:real^2` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `v:real^2`) THEN ONCE_REWRITE_TAC[DIST_SYM] THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `pastecart (z:real^(3,1)finite_sum) (v:real^2)`) THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART]]);;

let NS_PF_WC_GCURL_LOCAL = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^3) V O z y.
     open O /\ pastecart z y IN O /\
     (!w. w IN O ==> U (fstcart w) (sndcart w) = V (fstcart w) (sndcart w))
     ==> ns_gcurl h U z y = ns_gcurl h V z y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_gcurl] THEN
  SUBGOAL_THEN `!i. ns_gpartial h i (U:real^(3,1)finite_sum->real^2->real^3) z y =
                    ns_gpartial h i V z y` (fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN MATCH_MP_TAC NS_PF_WC_GPARTIAL_LOCAL THEN
  EXISTS_TAC `O:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_REWRITE_TAC[]);;

let NS_PF_WC_GCURL_ZERO = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^3) O z y.
     open O /\ pastecart z y IN O /\
     (!w. w IN O ==> U (fstcart w) (sndcart w) = vec 0)
     ==> ns_gcurl h U z y = vec 0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `U:real^(3,1)finite_sum->real^2->real^3`;
                 `\z:real^(3,1)finite_sum. \y:real^2. vec 0:real^3`;
                 `O:real^((3,1)finite_sum,2)finite_sum->bool`;
                 `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_WC_GCURL_LOCAL) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ns_gcurl; ns_gpartial; PARTIAL_DERIVATIVE_CONST; FRECHET_DERIVATIVE_CONST_AT] THEN
  REWRITE_TAC[VECTOR_ADD_LID; VEC_COMPONENT; REAL_SUB_REFL] THEN
  SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VEC_COMPONENT]);;

print_string "NS_PF_WC_F0_LOADED\n";;

(* ========================================================================= *)
(* Fragment f1: calculus tools for the wave curl.  Complex exponentials of  *)
(* real phases, the real part, integer angular modes in polar coordinates, *)
(* the chart reading along a graph as a function of polar coordinates and  *)
(* its partials as chart operators, the chart operators of a modulated     *)
(* amplitude C e^(i crem), and the chart operators of the phase remainder  *)
(* (the phase normal: cop_r crem = k m n_1, cop_z crem = k m n_3).         *)
(* ========================================================================= *)

let NS_PF_WC_PD_CEXP = prove
 (`!(phi:real^M->real^1) x i.
     phi differentiable (at x)
     ==> (\x. cexp(ii * Cx(drop(phi x)))) differentiable (at x) /\
         partial_derivative i (\x. cexp(ii * Cx(drop(phi x)))) x =
         (ii * Cx(drop(partial_derivative i phi x))) * cexp(ii * Cx(drop(phi x)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\x. cexp(ii * Cx(drop((phi:real^M->real^1) x)))) =
                cexp o ((\v. ii * Cx(drop v)) o phi)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `linear (\v:real^1. ii * Cx(drop v))` ASSUME_TAC THENL
   [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; CX_ADD; CX_MUL; COMPLEX_CMUL] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `((\v:real^1. ii * Cx(drop v)) o (phi:real^M->real^1)) differentiable (at x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN ASM_SIMP_TAC[DIFFERENTIABLE_LINEAR]; ALL_TAC] THEN
  SUBGOAL_THEN `!z. cexp differentiable (at z) /\ frechet_derivative cexp (at z) = (\h. cexp z * h)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MP_TAC(SPEC `z:complex` HAS_COMPLEX_DERIVATIVE_CEXP) THEN
    REWRITE_TAC[has_complex_derivative] THEN DISCH_TAC THEN CONJ_TAC THENL
     [ASM_MESON_TAC[differentiable];
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP HAS_FRECHET_DERIVATIVE_UNIQUE_AT th])];
    ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CHAIN] THEN
  SUBGOAL_THEN `frechet_derivative (\v:real^1. ii * Cx(drop v)) (at ((phi:real^M->real^1) x)) =
                (\v. ii * Cx(drop v))` ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_FRECHET_DERIVATIVE_UNIQUE_AT THEN ASM_SIMP_TAC[HAS_DERIVATIVE_LINEAR];
    ALL_TAC] THEN
  SUBGOAL_THEN `(phi:real^M->real^1) differentiable (at x) /\
                (\v:real^1. ii * Cx(drop v)) differentiable (at (phi x))` MP_TAC THENL
   [ASM_SIMP_TAC[DIFFERENTIABLE_LINEAR]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP PARTIAL_DERIVATIVE_CHAIN th]) THEN
  ASM_REWRITE_TAC[o_THM] THEN CONV_TAC COMPLEX_RING);;

let NS_PF_WC_PD_RE = prove
 (`!(f:real^M->complex) x i.
     f differentiable (at x)
     ==> (\x. lift(Re(f x))) differentiable (at x) /\
         partial_derivative i (\x. lift(Re(f x))) x = lift(Re(partial_derivative i f x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[RE_DEF] THEN ASM_SIMP_TAC[PARTIAL_DERIVATIVE_COMPONENT] THEN
  SUBGOAL_THEN `(\x. lift((f:real^M->complex) x$1)) = (\v:complex. lift(v$1)) o f` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN ASM_REWRITE_TAC[DIFFERENTIABLE_LIFT_COMPONENT]);;

let NS_PF_WC_PD_CMUL_COMPLEX = prove
 (`!(f:real^M->complex) g x i.
     f differentiable (at x) /\ g differentiable (at x)
     ==> (\x. f x * g x) differentiable (at x) /\
         partial_derivative i (\x. f x * g x) x =
         partial_derivative i f x * g x + f x * partial_derivative i g x`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`( * ):complex->complex->complex`; `f:real^M->complex`; `g:real^M->complex`;
                   `frechet_derivative (f:real^M->complex) (at x)`;
                   `frechet_derivative (g:real^M->complex) (at x)`; `x:real^M`]
                  HAS_DERIVATIVE_BILINEAR_AT) THEN
    ASM_REWRITE_TAC[BILINEAR_COMPLEX_MUL; GSYM FRECHET_DERIVATIVE_WORKS] THEN
    DISCH_THEN(fun th -> REWRITE_TAC[differentiable] THEN
                         EXISTS_TAC (rand(rator(concl th))) THEN ACCEPT_TAC th);
    MP_TAC(ISPECL [`( * ):complex->complex->complex`; `f:real^M->complex`; `g:real^M->complex`;
                   `i:num`; `x:real^M`] NS_PF_CLASSES_PARTIAL_BILINEAR) THEN
    ASM_REWRITE_TAC[BILINEAR_COMPLEX_MUL] THEN DISCH_THEN SUBST1_TAC THEN
    CONV_TAC COMPLEX_RING]);;

print_string "NS_PF_WC_F1A_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Integer angular modes: e^(i N Arg(r e^(i th))) = e^(i N th), r > 0.       *)
(* ------------------------------------------------------------------------- *)

let NS_PF_WC_ARG_MODE = prove
 (`!N r th. integer N /\ &0 < r
     ==> cexp(ii * Cx(N * Arg(complex(r * cos th, r * sin th)))) = cexp(ii * Cx(N * th))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `complex(r * cos th, r * sin th) = Cx r * cexp(ii * Cx th)` ASSUME_TAC THENL
   [REWRITE_TAC[NS_PF_SB_CEXP_II_REAL; COMPLEX_EQ; RE_MUL_CX; IM_MUL_CX; RE; IM]; ALL_TAC] THEN
  ABBREV_TAC `t = Arg(complex(r * cos th, r * sin th))` THEN
  SUBGOAL_THEN `cexp(ii * Cx t) = cexp(ii * Cx th)` ASSUME_TAC THENL
   [MP_TAC(SPEC `complex(r * cos th, r * sin th)` ARG) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_CX; NORM_CEXP_II; REAL_MUL_RID] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < r ==> abs r = r`] THEN
    REWRITE_TAC[COMPLEX_EQ_MUL_LCANCEL; CX_INJ] THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?n. integer n /\ t = th + &2 * n * pi` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `ii * Cx(t - th)` CEXP_EQ_1) THEN
    REWRITE_TAC[RE_MUL_II; IM_MUL_II; RE_CX; IM_CX; REAL_NEG_0] THEN
    REWRITE_TAC[CX_SUB; COMPLEX_SUB_LDISTRIB; CEXP_SUB] THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[COMPLEX_DIV_REFL; CEXP_NZ] THEN
    MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ii * Cx(N * (th + &2 * n * pi)) = ii * Cx(N * th) + Cx(&2 * (N * n) * pi) * ii`
  SUBST1_TAC THENL
   [REWRITE_TAC[CX_MUL; CX_ADD] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  REWRITE_TAC[CEXP_ADD] THEN
  SUBGOAL_THEN `integer(N * n)` (fun th -> REWRITE_TAC[MATCH_MP CEXP_INTEGER_2PI th]) THENL
   [MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 INTEGER_CLOSED)))) THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[COMPLEX_MUL_RID]]);;

(* The angle of a polar point.                                               *)
let NS_PF_WC_ANGLE_POL = prove
 (`!N (w:real^(3,1)finite_sum).
     integer N /\ &0 < fstcart w$1
     ==> cexp(ii * Cx(N * ns_angle (ns_pfpol_pol w))) = cexp(ii * Cx(N * drop(sndcart w)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_angle; NS_PF_POLAR_POL_COMPONENTS] THEN
  MATCH_MP_TAC NS_PF_WC_ARG_MODE THEN ASM_REWRITE_TAC[]);;

print_string "NS_PF_WC_F1B_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* The chart reading along a graph as a function of polar coordinates       *)
(* w = (r, z, t; theta): partials in r and z are the chart operators cop_r  *)
(* and cop_z with the factor Q^(-1/2); there is no theta dependence.        *)
(* ------------------------------------------------------------------------- *)

let NS_PF_WC_CHART_FST_PD = prove
 (`!h n (w:real^(3,1)finite_sum).
     (\w. ns_chart h n (fstcart w)) differentiable (at w) /\
     partial_derivative 1 (\w. ns_chart h n (fstcart w)) w = inv(sqrt(ns_bQ n)) % basis 1 /\
     partial_derivative 2 (\w. ns_chart h n (fstcart w)) w = inv(ns_bQ n rpow ns_dexp h) % basis 2 /\
     partial_derivative 4 (\w. ns_chart h n (fstcart w)) w = vec 0`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `(\w:real^(3,1)finite_sum. ns_chart h n (fstcart w)) =
                (\w. vector[&0; &0; inv(ns_bQ n)] +
                     (\w. vector[inv(sqrt(ns_bQ n)) * fstcart w$1; inv(ns_bQ n rpow ns_dexp h) * fstcart w$2;
                                 --inv(ns_bQ n) * fstcart w$3]:real^3) w)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_chart; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `linear (\w:real^(3,1)finite_sum.
                  vector[inv(sqrt(ns_bQ n)) * fstcart w$1; inv(ns_bQ n rpow ns_dexp h) * fstcart w$2;
                         --inv(ns_bQ n) * fstcart w$3]:real^3)` ASSUME_TAC THENL
   [REWRITE_TAC[linear; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT; FSTCART_ADD; FSTCART_CMUL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[DIFFERENTIABLE_ADD; DIFFERENTIABLE_CONST; DIFFERENTIABLE_LINEAR; PARTIAL_DERIVATIVE_ADD;
               PARTIAL_DERIVATIVE_CONST; PARTIAL_DERIVATIVE_LINEAR; VECTOR_ADD_LID; ETA_AX] THEN
  SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_MUL_COMPONENT; BASIS_COMPONENT; ARITH;
           VEC_COMPONENT; NS_PF_SB_FSTCART_BASIS; LE_REFL] THEN
  REAL_ARITH_TAC);;

let NS_PF_WC_RPOW_DEXP_EPS = prove
 (`!h n. ns_bQ n rpow ns_dexp h * ns_beps h n = sqrt(ns_bQ n)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_beps; ns_dexp] THEN
  MP_TAC(SPEC `n:num` NS_PF_POLAR_BQ_POS) THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM RPOW_ADD; GSYM RPOW_SQRT; REAL_LT_IMP_LE] THEN
  AP_TERM_TAC THEN REAL_ARITH_TAC);;

let NS_PF_WC_GR_POLAR_PD = prove
 (`!h n (a:real^2) (f:real^(3,2)finite_sum->real^N) (w:real^(3,1)finite_sum).
     &0 < fstcart w$1 /\
     f differentiable (at (ns_pfpol_gr h n a (ns_chart h n (fstcart w))))
     ==> (\w. f(ns_pfpol_gr h n a (ns_chart h n (fstcart w)))) differentiable (at w) /\
         partial_derivative 1 (\w. f(ns_pfpol_gr h n a (ns_chart h n (fstcart w)))) w =
           inv(sqrt(ns_bQ n)) % ns_cop_r h n f (ns_pfpol_gr h n a (ns_chart h n (fstcart w))) /\
         partial_derivative 2 (\w. f(ns_pfpol_gr h n a (ns_chart h n (fstcart w)))) w =
           inv(sqrt(ns_bQ n)) % ns_cop_z h n f (ns_pfpol_gr h n a (ns_chart h n (fstcart w))) /\
         partial_derivative 4 (\w. f(ns_pfpol_gr h n a (ns_chart h n (fstcart w)))) w = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `x = ns_chart h n (fstcart(w:real^(3,1)finite_sum))` THEN
  MP_TAC(SPEC `n:num` NS_PF_POLAR_BQ_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < (x:real^3)$1` ASSUME_TAC THENL
   [EXPAND_TAC "x" THEN REWRITE_TAC[ns_chart; VECTOR_3] THEN
    ASM_SIMP_TAC[REAL_LT_DIV; SQRT_POS_LT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `a:real^2`; `x:real^3`] NS_PF_POLAR_GR_PD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `((f:real^(3,2)finite_sum->real^N) o ns_pfpol_gr h n a) differentiable (at x)`
  ASSUME_TAC THENL [MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `a:real^2`; `f:real^(3,2)finite_sum->real^N`; `x:real^3`]
                NS_PF_POLAR_GR_CHAIN) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(\x. (f:real^(3,2)finite_sum->real^N) (ns_pfpol_gr h n a x)) = f o ns_pfpol_gr h n a`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `n:num`; `w:real^(3,1)finite_sum`] NS_PF_WC_CHART_FST_PD) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(\w:real^(3,1)finite_sum. (f:real^(3,2)finite_sum->real^N) (ns_pfpol_gr h n a (ns_chart h n (fstcart w)))) =
                (f o ns_pfpol_gr h n a) o (\w:real^(3,1)finite_sum. ns_chart h n (fstcart w))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(\w:real^(3,1)finite_sum. ns_chart h n (fstcart w)) differentiable (at w) /\
                ((f:real^(3,2)finite_sum->real^N) o ns_pfpol_gr h n a) differentiable
                  (at ((\w:real^(3,1)finite_sum. ns_chart h n (fstcart w)) w))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP PARTIAL_DERIVATIVE_CHAIN th]) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`(f:real^(3,2)finite_sum->real^N) o ns_pfpol_gr h n a`; `x:real^3`]
                NS_PF_POLAR_FD_LINEAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[LINEAR_CMUL; LINEAR_0; GSYM partial_derivative] THEN
  REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN `~(ns_beps h n = &0) /\ ~(ns_bQ n rpow ns_dexp h = &0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_beps] THEN ASM_SIMP_TAC[RPOW_POS_LT; REAL_LT_IMP_NZ]; ALL_TAC] THEN
  SUBGOAL_THEN `partial_derivative 2 ((f:real^(3,2)finite_sum->real^N) o ns_pfpol_gr h n a) x =
                inv(ns_beps h n) % ns_cop_z h n f (ns_pfpol_gr h n a x)` SUBST1_TAC THENL
   [UNDISCH_TAC `ns_beps h n % partial_derivative 2 ((f:real^(3,2)finite_sum->real^N) o ns_pfpol_gr h n a) x =
                 ns_cop_z h n f (ns_pfpol_gr h n a x)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    ASM_SIMP_TAC[VECTOR_MUL_ASSOC; REAL_MUL_LINV; VECTOR_MUL_LID];
    ALL_TAC] THEN
  REWRITE_TAC[VECTOR_MUL_ASSOC; GSYM REAL_INV_MUL; NS_PF_WC_RPOW_DEXP_EPS] THEN
  UNDISCH_TAC `linear (frechet_derivative ((f:real^(3,2)finite_sum->real^N) o ns_pfpol_gr h n a) (at x))` THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP LINEAR_0 th]));;

print_string "NS_PF_WC_F1C_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Chart operators of a modulated amplitude C e^(i phi).                     *)
(* ------------------------------------------------------------------------- *)

let NS_PF_WC_PD_MOD = prove
 (`!(C:real^M->complex) (phi:real^M->real^1) x i.
     C differentiable (at x) /\ phi differentiable (at x)
     ==> (\x. C x * cexp(ii * Cx(drop(phi x)))) differentiable (at x) /\
         partial_derivative i (\x. C x * cexp(ii * Cx(drop(phi x)))) x =
         (partial_derivative i C x + C x * ii * Cx(drop(partial_derivative i phi x))) *
         cexp(ii * Cx(drop(phi x)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`phi:real^M->real^1`; `x:real^M`; `i:num`] NS_PF_WC_PD_CEXP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`C:real^M->complex`; `\x:real^M. cexp(ii * Cx(drop((phi:real^M->real^1) x)))`;
                 `x:real^M`; `i:num`] NS_PF_WC_PD_CMUL_COMPLEX) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

let NS_PF_WC_COP_MOD = prove
 (`!h n (C:real^(3,2)finite_sum->complex) (phi:real^(3,2)finite_sum->real^1) p.
     C differentiable (at p) /\ phi differentiable (at p)
     ==> (\p. C p * cexp(ii * Cx(drop(phi p)))) differentiable (at p) /\
         ns_cop_r h n (\p. C p * cexp(ii * Cx(drop(phi p)))) p =
         (ns_cop_r h n C p + C p * ii * Cx(drop(ns_cop_r h n phi p))) * cexp(ii * Cx(drop(phi p))) /\
         ns_cop_z h n (\p. C p * cexp(ii * Cx(drop(phi p)))) p =
         (ns_cop_z h n C p + C p * ii * Cx(drop(ns_cop_z h n phi p))) * cexp(ii * Cx(drop(phi p)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(GEN `i:num` (ISPECL [`C:real^(3,2)finite_sum->complex`; `phi:real^(3,2)finite_sum->real^1`;
                              `p:real^(3,2)finite_sum`; `i:num`] NS_PF_WC_PD_MOD)) THEN
  ASM_REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_cop_r; ns_cop_z; ns_tdir] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[COMPLEX_CMUL; DROP_ADD; DROP_CMUL; CX_ADD; CX_MUL] THEN
  CONV_TAC COMPLEX_RING);;

print_string "NS_PF_WC_F1D_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* Compositions with the slow and torus parts of a lifted point.            *)
(* ------------------------------------------------------------------------- *)

let NS_PF_WC_BASIS32 = prove
 (`fstcart(basis 1:real^(3,2)finite_sum) = basis 1 /\
   fstcart(basis 2:real^(3,2)finite_sum) = basis 2 /\
   fstcart(basis 3:real^(3,2)finite_sum) = basis 3 /\
   fstcart(basis 4:real^(3,2)finite_sum) = vec 0 /\
   fstcart(basis 5:real^(3,2)finite_sum) = vec 0 /\
   sndcart(basis 1:real^(3,2)finite_sum) = vec 0 /\
   sndcart(basis 2:real^(3,2)finite_sum) = vec 0 /\
   sndcart(basis 3:real^(3,2)finite_sum) = vec 0 /\
   sndcart(basis 4:real^(3,2)finite_sum) = basis 1 /\
   sndcart(basis 5:real^(3,2)finite_sum) = basis 2`,
  REWRITE_TAC[CART_EQ; DIMINDEX_3; DIMINDEX_2; FORALL_3; FORALL_2] THEN
  SIMP_TAC[fstcart; sndcart; LAMBDA_BETA; DIMINDEX_3; DIMINDEX_2; ARITH; BASIS_COMPONENT;
           DIMINDEX_FINITE_SUM; VEC_COMPONENT]);;

let NS_PF_WC_PD_FSTCART = prove
 (`!(f:real^M->real^N) (p:real^(M,P)finite_sum) i.
     f differentiable (at (fstcart p))
     ==> (\p. f(fstcart p)) differentiable (at p) /\
         partial_derivative i (\p. f(fstcart p)) p =
         frechet_derivative f (at (fstcart p)) (fstcart(basis i:real^(M,P)finite_sum))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\p. (f:real^M->real^N)(fstcart p)) = f o (fstcart:real^(M,P)finite_sum->real^M)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(fstcart:real^(M,P)finite_sum->real^M) differentiable (at p) /\
                (f:real^M->real^N) differentiable (at (fstcart p))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIFFERENTIABLE_LINEAR; LINEAR_FSTCART]; ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP PARTIAL_DERIVATIVE_CHAIN th]) THEN
  SIMP_TAC[PARTIAL_DERIVATIVE_LINEAR; LINEAR_FSTCART]);;

let NS_PF_WC_PD_SNDCART = prove
 (`!(f:real^P->real^N) (p:real^(M,P)finite_sum) i.
     f differentiable (at (sndcart p))
     ==> (\p. f(sndcart p)) differentiable (at p) /\
         partial_derivative i (\p. f(sndcart p)) p =
         frechet_derivative f (at (sndcart p)) (sndcart(basis i:real^(M,P)finite_sum))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\p. (f:real^P->real^N)(sndcart p)) = f o (sndcart:real^(M,P)finite_sum->real^P)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(sndcart:real^(M,P)finite_sum->real^P) differentiable (at p) /\
                (f:real^P->real^N) differentiable (at (sndcart p))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIFFERENTIABLE_LINEAR; LINEAR_SNDCART]; ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP PARTIAL_DERIVATIVE_CHAIN th]) THEN
  SIMP_TAC[PARTIAL_DERIVATIVE_LINEAR; LINEAR_SNDCART]);;

(* The pulse coordinate does not move along v_r (shifting H along v_r       *)
(* changes xi, not eta).                                                     *)
let NS_PF_WC_VCOORD_FD = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H0:real^2).
     ns_slot_system c g /\ H0 IN ns_orect c g (&2 * ns69g_r0 g) lab
     ==> (\H. lift(ns_vcoord c g lab H)) differentiable (at H0) /\
         frechet_derivative (\H. lift(ns_vcoord c g lab H)) (at H0) ns_vr = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_SB_PH_ORECT_LOCAL) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `d = ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)` THEN
  ABBREV_TAC `cb = ns_cband (ns69_h c) (ns_lband lab)` THEN
  ABBREV_TAC `L = \u:real^2. lift(ns_pf_sb_cb (ns_Jpow d u) / cb)` THEN
  SUBGOAL_THEN `linear (L:real^2->real^1)` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN
    REWRITE_TAC[linear; NS_PF_SB_PH_JPOW_ADD; NS_PF_SB_PH_JPOW_CMUL; NS_PF_SB_PH_CACB_LINEAR;
                GSYM LIFT_ADD; GSYM LIFT_CMUL] THEN
    REPEAT STRIP_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[real_div] THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  SUBGOAL_THEN `((\H. lift(ns_vcoord c g lab H)) has_derivative L) (at H0)` ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_AT THEN
    EXISTS_TAC `\y:real^2. (lift(ns_vcoord c g lab H0) - L H0) + (L:real^2->real^1) y` THEN
    EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `y:real^2` THEN REWRITE_TAC[dist] THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `y:real^2`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[VECTOR_ARITH `(a - b) + c:real^1 = a + (c - b)`;
                                         GSYM(MATCH_MP LINEAR_SUB th)]) THEN
      EXPAND_TAC "L" THEN REWRITE_TAC[LIFT_ADD];
      MP_TAC(ISPECL [`\y:real^2. lift(ns_vcoord c g lab H0) - (L:real^2->real^1) H0`;
                     `\h:real^2. vec 0:real^1`; `L:real^2->real^1`; `L:real^2->real^1`;
                     `at (H0:real^2)`] HAS_DERIVATIVE_ADD) THEN
      ASM_SIMP_TAC[HAS_DERIVATIVE_CONST; HAS_DERIVATIVE_LINEAR; VECTOR_ADD_LID; ETA_AX]];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[differentiable]; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP HAS_FRECHET_DERIVATIVE_UNIQUE_AT th]) THEN
  EXPAND_TAC "L" THEN REWRITE_TAC[NS_PF_POLAR_JPOW_EIGEN; NS_PF_SB_PH_CACB_LINEAR] THEN
  REWRITE_TAC[ns_pf_sb_cb; ns_vr; VECTOR_2; GSYM LIFT_NUM; LIFT_EQ] THEN
  REWRITE_TAC[REAL_ARITH `ns_bg * &1 + --ns_bg = &0`; real_div; REAL_MUL_LZERO; REAL_MUL_RZERO]);;

print_string "NS_PF_WC_F1E_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* The phase normal is the chart gradient of the phase remainder:           *)
(* cop_r crem = k m n_1 and cop_z crem = k m n_3 (n = ns_lnorm).            *)
(* ------------------------------------------------------------------------- *)

let NS_PF_WC_CREM_COP = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab m (p:real^(3,2)finite_sum).
     ns69_fixed c /\ ns_slot_system c g /\ &0 < (fstcart p)$1 /\ &0 < (fstcart p)$3 /\
     sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab
     ==> (\p. lift(ns_pf_sb_crem c g us lab m p)) differentiable (at p) /\
         drop(ns_cop_r (ns69_h c) (ns_lband lab) (\p. lift(ns_pf_sb_crem c g us lab m p)) p) =
           ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m * ns_lnorm c g us lab p$1 /\
         drop(ns_cop_z (ns69_h c) (ns_lband lab) (\p. lift(ns_pf_sb_crem c g us lab m p)) p) =
           ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m * ns_lnorm c g us lab p$3`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `K = ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m` THEN
  ABBREV_TAC `e = ns_beps (ns69_h c) (ns_lband lab)` THEN
  ABBREV_TAC `P = ns_lp c g us lab` THEN
  ABBREV_TAC `Pz = ns_lpz c g us lab` THEN
  ABBREV_TAC `X0 = ns_lx0 c g us lab` THEN
  ABBREV_TAC `Fb = ns_bF c (ns_lband lab)` THEN
  ABBREV_TAC `Gb = ns_bG c (ns_lband lab)` THEN
  ABBREV_TAC `x = fstcart(p:real^(3,2)finite_sum)` THEN
  ABBREV_TAC `H = sndcart(p:real^(3,2)finite_sum)` THEN
  SUBGOAL_THEN `~(e = &0)` ASSUME_TAC THENL
   [EXPAND_TAC "e" THEN REWRITE_TAC[ns_beps] THEN
    MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC RPOW_POS_LT THEN REWRITE_TAC[NS_PF_POLAR_BQ_POS];
    ALL_TAC] THEN
  ABBREV_TAC `A1 = \q:real^(3,2)finite_sum. lift(K * (Pz / e * (fstcart q)$2 + X0 * (fstcart q)$1))` THEN
  ABBREV_TAC `A2 = \q:real^(3,2)finite_sum. K % lift(ns_vcoord c g lab (sndcart q))` THEN
  ABBREV_TAC `A3 = \q:real^(3,2)finite_sum. P % (lift o Fb) (fstcart q) + Pz % (lift o Gb) (fstcart q)` THEN
  SUBGOAL_THEN `(\q. lift(ns_pf_sb_crem c g us lab m q)) =
                (\q:real^(3,2)finite_sum. A1 q - drop(A2 q) % A3 q)` SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A1"; "A2"; "A3"; "K"; "e"; "P"; "Pz"; "X0"; "Fb"; "Gb"] THEN
    REWRITE_TAC[FUN_EQ_THM; ns_pf_sb_crem; o_THM; DROP_CMUL; LIFT_DROP; GSYM LIFT_CMUL;
                GSYM LIFT_ADD; GSYM LIFT_SUB] THEN
    GEN_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* linear part A1 *)
  SUBGOAL_THEN `linear (A1:real^(3,2)finite_sum->real^1)` ASSUME_TAC THENL
   [EXPAND_TAC "A1" THEN
    REWRITE_TAC[linear; FSTCART_ADD; FSTCART_CMUL; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                GSYM LIFT_ADD; GSYM LIFT_CMUL] THEN
    REPEAT STRIP_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(A1:real^(3,2)finite_sum->real^1) differentiable (at p) /\
                partial_derivative 1 A1 p = lift(K * X0) /\
                partial_derivative 2 A1 p = lift(K * Pz / e) /\
                partial_derivative 4 A1 p = vec 0 /\ partial_derivative 5 A1 p = vec 0`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[DIFFERENTIABLE_LINEAR; PARTIAL_DERIVATIVE_LINEAR] THEN
    EXPAND_TAC "A1" THEN REWRITE_TAC[NS_PF_WC_BASIS32; VEC_COMPONENT] THEN
    SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH; GSYM LIFT_NUM; LIFT_EQ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the pulse coordinate part A2 *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `H:real^2`]
                NS_PF_WC_VCOORD_FD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(A2:real^(3,2)finite_sum->real^1) differentiable (at p) /\
                partial_derivative 1 A2 p = vec 0 /\ partial_derivative 2 A2 p = vec 0 /\
                ns_vr$1 % partial_derivative 4 A2 p + ns_vr$2 % partial_derivative 5 A2 p = vec 0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(GEN `i:num` (ISPECL [`\H:real^2. lift(ns_vcoord c g lab H)`; `p:real^(3,2)finite_sum`; `i:num`]
                                NS_PF_WC_PD_SNDCART)) THEN
    ASM_REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `!i. partial_derivative i (A2:real^(3,2)finite_sum->real^1) p =
                      K % partial_derivative i (\q:real^(3,2)finite_sum. lift(ns_vcoord c g lab (sndcart q))) p`
    ASSUME_TAC THENL
     [GEN_TAC THEN EXPAND_TAC "A2" THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_CMUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[NS_PF_WC_BASIS32] THEN
    MP_TAC(ISPECL [`\H:real^2. lift(ns_vcoord c g lab H)`; `H:real^2`] NS_PF_POLAR_FD_LINEAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP LINEAR_0 th]) THEN
    REWRITE_TAC[VECTOR_MUL_RZERO] THEN CONJ_TAC THENL
     [EXPAND_TAC "A2" THEN MATCH_MP_TAC DIFFERENTIABLE_CMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ABBREV_TAC `D = frechet_derivative (\H:real^2. lift(ns_vcoord c g lab H)) (at H)` THEN
    SUBGOAL_THEN `ns_vr$1 % (D:real^2->real^1) (basis 1) + ns_vr$2 % D (basis 2) = vec 0` MP_TAC THENL
     [SUBGOAL_THEN `ns_vr$1 % basis 1 + ns_vr$2 % basis 2 = ns_vr` MP_TAC THENL
       [SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                 BASIS_COMPONENT; ARITH] THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      UNDISCH_TAC `linear (D:real^2->real^1)` THEN
      UNDISCH_TAC `(D:real^2->real^1) ns_vr = vec 0` THEN
      SPEC_TAC(`ns_vr`,`v:real^2`) THEN SPEC_TAC(`D:real^2->real^1`,`D:real^2->real^1`) THEN
      REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP LINEAR_CMUL th); GSYM(MATCH_MP LINEAR_ADD th)]) THEN
      ASM_REWRITE_TAC[];
      DISCH_TAC THEN REWRITE_TAC[VECTOR_MUL_ASSOC] THEN ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
      REWRITE_TAC[GSYM VECTOR_MUL_ASSOC; GSYM VECTOR_ADD_LDISTRIB] THEN
      ASM_REWRITE_TAC[VECTOR_MUL_RZERO]];
    ALL_TAC] THEN
  (* the base part A3 *)
  SUBGOAL_THEN `(lift o Fb) differentiable (at (x:real^3)) /\ (lift o Gb) differentiable (at x)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `{x:real^3 | &0 < x$1 /\ &0 < x$3}` THEN
    REWRITE_TAC[NS_PF_SB_OPEN_TPOS2; IN_ELIM_THM; o_DEF] THEN
    MAP_EVERY EXPAND_TAC ["Fb"; "Gb"; "x"] THEN
    ASM_SIMP_TAC[NS_PF_SB_BF_SMOOTH; NS_PF_SB_BG_SMOOTH];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\x:real^3. P % (lift o Fb) x + Pz % (lift o Gb) x) differentiable (at x)` ASSUME_TAC THENL
   [MATCH_MP_TAC DIFFERENTIABLE_ADD THEN CONJ_TAC THEN MATCH_MP_TAC DIFFERENTIABLE_CMUL THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `(A3:real^(3,2)finite_sum->real^1) differentiable (at p) /\
                partial_derivative 1 A3 p = lift(P * ns_d1 1 Fb x + Pz * ns_d1 1 Gb x) /\
                partial_derivative 2 A3 p = lift(P * ns_d1 2 Fb x + Pz * ns_d1 2 Gb x) /\
                partial_derivative 4 A3 p = vec 0 /\ partial_derivative 5 A3 p = vec 0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(GEN `i:num` (ISPECL [`\x:real^3. P % (lift o Fb) x + Pz % (lift o Gb) x`;
                                `p:real^(3,2)finite_sum`; `i:num`] NS_PF_WC_PD_FSTCART)) THEN
    ASM_REWRITE_TAC[FORALL_AND_THM] THEN
    SUBGOAL_THEN `(\q:real^(3,2)finite_sum. (\x:real^3. P % (lift o Fb) x + Pz % (lift o Gb) x) (fstcart q)) = A3`
    (fun th -> REWRITE_TAC[th]) THENL
     [EXPAND_TAC "A3" THEN REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[NS_PF_WC_BASIS32] THEN
    MP_TAC(ISPECL [`\x:real^3. P % (lift o Fb) x + Pz % (lift o Gb) x`; `x:real^3`] NS_PF_POLAR_FD_LINEAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP LINEAR_0 th]) THEN
    REWRITE_TAC[GSYM partial_derivative] THEN
    SUBGOAL_THEN `!i. partial_derivative i (\x:real^3. P % (lift o Fb) x + Pz % (lift o Gb) x) x =
                      P % partial_derivative i (lift o Fb) x + Pz % partial_derivative i (lift o Gb) x`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`i:num`; `\x:real^3. P % (lift o Fb) x`; `\x:real^3. Pz % (lift o Gb) x`; `x:real^3`]
                    PARTIAL_DERIVATIVE_ADD) THEN
      ASM_SIMP_TAC[DIFFERENTIABLE_CMUL; ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
      BINOP_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_CMUL THEN ASM_REWRITE_TAC[ETA_AX];
      ALL_TAC] THEN
    REWRITE_TAC[ns_d1; GSYM DROP_EQ; DROP_ADD; DROP_CMUL; LIFT_DROP];
    ALL_TAC] THEN
  (* assemble *)
  SUBGOAL_THEN `(\q:real^(3,2)finite_sum. drop((A2:real^(3,2)finite_sum->real^1) q) % (A3:real^(3,2)finite_sum->real^1) q)
                differentiable (at p)` ASSUME_TAC THENL
   [MATCH_MP_TAC DIFFERENTIABLE_MUL_AT THEN ASM_REWRITE_TAC[o_DEF; LIFT_DROP; ETA_AX]; ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC DIFFERENTIABLE_SUB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. partial_derivative i (\q:real^(3,2)finite_sum. (A1:real^(3,2)finite_sum->real^1) q -
                                            drop((A2:real^(3,2)finite_sum->real^1) q) % (A3:real^(3,2)finite_sum->real^1) q) p =
                    partial_derivative i A1 p -
                    (drop(A2 p) % partial_derivative i A3 p + drop(partial_derivative i A2 p) % A3 p)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`i:num`; `A1:real^(3,2)finite_sum->real^1`;
                   `\q:real^(3,2)finite_sum. drop((A2:real^(3,2)finite_sum->real^1) q) % (A3:real^(3,2)finite_sum->real^1) q`;
                   `p:real^(3,2)finite_sum`] PARTIAL_DERIVATIVE_SUB) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    AP_TERM_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_vr$1 % partial_derivative 4 (\q:real^(3,2)finite_sum. (A1:real^(3,2)finite_sum->real^1) q -
                  drop((A2:real^(3,2)finite_sum->real^1) q) % (A3:real^(3,2)finite_sum->real^1) q) p +
                ns_vr$2 % partial_derivative 5 (\q:real^(3,2)finite_sum. A1 q - drop(A2 q) % A3 q) p = vec 0`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[VECTOR_MUL_RZERO; VECTOR_ADD_LID; VECTOR_SUB_LZERO; DROP_VEC; VECTOR_MUL_LZERO] THEN
    REWRITE_TAC[VECTOR_ARITH `v1 % --(a % x) + v2 % --(b % x):real^N = --((v1 * a + v2 * b) % x)`] THEN
    UNDISCH_TAC `ns_vr$1 % partial_derivative 4 (A2:real^(3,2)finite_sum->real^1) p +
                 ns_vr$2 % partial_derivative 5 A2 p = vec 0` THEN
    REWRITE_TAC[GSYM DROP_EQ; DROP_ADD; DROP_CMUL; DROP_VEC] THEN
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_NEG_0];
    ALL_TAC] THEN
  REWRITE_TAC[ns_cop_r; ns_cop_z; ns_tdir] THEN ASM_REWRITE_TAC[VECTOR_MUL_RZERO; VECTOR_ADD_RID] THEN
  REWRITE_TAC[ns_lnorm; ns_pnormal; VECTOR_3] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[DROP_SUB; DROP_ADD; DROP_CMUL; DROP_VEC; LIFT_DROP] THEN
  EXPAND_TAC "A2" THEN REWRITE_TAC[DROP_CMUL; LIFT_DROP] THEN ASM_REWRITE_TAC[] THEN
  EXPAND_TAC "K" THEN UNDISCH_TAC `~(e = &0)` THEN CONV_TAC REAL_FIELD);;

print_string "NS_PF_WC_F1F_LOADED\n";;

(* ========================================================================= *)
(* Fragment f2: the curl of one wave term (one label, one harmonic) of a     *)
(* potential amplitude C, read through the graph at a lifted point whose     *)
(* label chart point lies in E+.  The graph curl is computed as the physical *)
(* curl of the shifted restriction (NS_PF_POLAR_SHIFT_CURL), in polar        *)
(* coordinates (NS_PF_POLAR_K_CURL); the chart operators appear through the *)
(* graph chain rule, and the phase gradient is k m n (NS_PF_WC_CREM_COP).    *)
(* ========================================================================= *)

let NS_PF_WC_UNCHART_CHART = prove
 (`!h n m:real^3. ns_unchart h n (ns_chart h n m) = m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_unchart; ns_chart; VECTOR_3] THEN
  MP_TAC(SPEC `n:num` NS_PF_POLAR_BQ_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(sqrt(ns_bQ n) = &0) /\ ~(ns_bQ n rpow ns_dexp h = &0) /\ ~(ns_bQ n = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_NZ; SQRT_POS_LT; RPOW_POS_LT]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_ARITH `&1 - (&1 - a) = a`] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3]);;

(* The lifted chart point along the shifted graph is the graph map.         *)
let NS_PF_WC_LPT2_GR = prove
 (`!h n (a:real^2) (z:real^(3,1)finite_sum).
     ns_lpt2 h n z (ns_yph h (ns_mer z) + a) = ns_pfpol_gr h n a (ns_chart h n (ns_mer z))`,
  REWRITE_TAC[ns_lpt2; ns_pfpol_gr; NS_PF_WC_UNCHART_CHART]);;

(* A polar point from the meridional point and the angle.                    *)
let NS_PF_WC_POL_MER_ANGLE = prove
 (`!z:real^(3,1)finite_sum.
     &0 < ns_rr2 z ==> ns_pfpol_pol (pastecart (ns_mer z) (lift(ns_angle z))) = z`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_pfpol_pol; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP; ns_mer; VECTOR_3;
              ns_angle] THEN
  ABBREV_TAC `w = complex(fstcart(z:real^(3,1)finite_sum)$1,fstcart z$2)` THEN
  SUBGOAL_THEN `norm(w:complex) = sqrt(ns_rr2 z)` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[complex_norm; RE; IM; ns_rr2] THEN
    AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `w:complex` ARG) THEN
  DISCH_THEN(MP_TAC o AP_TERM `\v:complex. (Re v, Im v)` o last o CONJUNCTS) THEN
  REWRITE_TAC[PAIR_EQ; NS_PF_SB_CEXP_II_REAL; RE_MUL_CX; IM_MUL_CX; RE; IM] THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "w" THEN REWRITE_TAC[RE; IM] THEN
  DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM PASTECART_FST_SND] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3]);;

(* The cylindrical components of one Cartesian wave term at a polar point.  *)
let NS_PF_WC_WAVE_TERM_CYL = prove
 (`!Phi (b:num->complex) (w:real^(3,1)finite_sum).
     &0 < fstcart w$1
     ==> ns_wave_term Phi b (fstcart(ns_pfpol_pol w)) dot ns_pfpol_er(drop(sndcart w)) =
           Re(b 1 * cexp(ii * Cx Phi)) /\
         ns_wave_term Phi b (fstcart(ns_pfpol_pol w)) dot ns_pfpol_eth(drop(sndcart w)) =
           Re(b 2 * cexp(ii * Cx Phi)) /\
         ns_wave_term Phi b (fstcart(ns_pfpol_pol w))$3 = Re(b 3 * cexp(ii * Cx Phi))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`fstcart(w:real^(3,1)finite_sum)`; `drop(sndcart(w:real^(3,1)finite_sum))`]
                NS_PF_POLAR_ER_POL) THEN
  ASM_REWRITE_TAC[LIFT_DROP; PASTECART_FST_SND] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[NS_PF_SB_WAVE_TERM_EQ; LIFT_DROP] THEN
  REWRITE_TAC[ns_pfpol_er; ns_pfpol_eth; DOT_3; VECTOR_3; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT; BASIS_COMPONENT] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH; DOT_3; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
           VECTOR_3] THEN
  MP_TAC(SPEC `drop(sndcart(w:real^(3,1)finite_sum))` SIN_CIRCLE) THEN CONV_TAC REAL_RING);;

(* A vector is determined by its cylindrical components.                     *)
let NS_PF_WC_CYL_EQ = prove
 (`!(v:real^3) w th.
     v dot ns_pfpol_er th = w dot ns_pfpol_er th /\
     v dot ns_pfpol_eth th = w dot ns_pfpol_eth th /\ v$3 = w$3
     ==> v = w`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pfpol_er; ns_pfpol_eth; DOT_3; VECTOR_3] THEN STRIP_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3] THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `th:real` SIN_CIRCLE) THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_RING);;

print_string "NS_PF_WC_F2A_LOADED\n";;

(* The cylindrical components of the shifted physical restriction of one     *)
(* wave term, as functions of polar coordinates.                             *)
let NS_PF_WC_TERM_CYL = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int) (C:num->real^(3,2)finite_sum->complex) (a:real^2)
    (w:real^(3,1)finite_sum).
     &0 < fstcart w$1
     ==> ns_pfpol_cyl
           (ns_phys (ns69_h c)
              (\z y. ns_wave_term (ns_kmphase c g us lab m z (y + a))
                       (\i. C i (ns_lpt2 (ns69_h c) (ns_lband lab) z (y + a))) (fstcart z))) w =
         vector[Re((C 1 (ns_pfpol_gr (ns69_h c) (ns_lband lab) a (ns_chart (ns69_h c) (ns_lband lab) (fstcart w))) *
                    cexp(ii * Cx(ns_pf_sb_crem c g us lab m
                       (ns_pfpol_gr (ns69_h c) (ns_lband lab) a (ns_chart (ns69_h c) (ns_lband lab) (fstcart w)))))) *
                   cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart w))));
                Re((C 2 (ns_pfpol_gr (ns69_h c) (ns_lband lab) a (ns_chart (ns69_h c) (ns_lband lab) (fstcart w))) *
                    cexp(ii * Cx(ns_pf_sb_crem c g us lab m
                       (ns_pfpol_gr (ns69_h c) (ns_lband lab) a (ns_chart (ns69_h c) (ns_lband lab) (fstcart w)))))) *
                   cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart w))));
                Re((C 3 (ns_pfpol_gr (ns69_h c) (ns_lband lab) a (ns_chart (ns69_h c) (ns_lband lab) (fstcart w))) *
                    cexp(ii * Cx(ns_pf_sb_crem c g us lab m
                       (ns_pfpol_gr (ns69_h c) (ns_lband lab) a (ns_chart (ns69_h c) (ns_lband lab) (fstcart w)))))) *
                   cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart w))))]:real^3`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_mer (ns_pfpol_pol w) = fstcart(w:real^(3,1)finite_sum)` ASSUME_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [GSYM PASTECART_FST_SND] THEN
    MATCH_MP_TAC NS_PF_POLAR_MER_POL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pfpol_cyl; ns_phys; NS_PF_SB_KMPHASE_SPLIT; NS_PF_WC_LPT2_GR] THEN
  ASM_SIMP_TAC[NS_PF_WC_WAVE_TERM_CYL] THEN
  REWRITE_TAC[NS_PF_SB_CEXP_SPLIT] THEN
  MP_TAC(ISPECL [`ns_pf_sb_aint c g us lab m`; `w:real^(3,1)finite_sum`] NS_PF_WC_ANGLE_POL) THEN
  ASM_REWRITE_TAC[NS_PF_SB_AINT_INTEGER] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

print_string "NS_PF_WC_F2B_LOADED\n";;

(* Polar partials of Re(K(graph point) e^(i N theta)) for a chart function K. *)
let NS_PF_WC_MOD_POLAR_PD = prove
 (`!h n (a:real^2) (Kf:real^(3,2)finite_sum->complex) N (w:real^(3,1)finite_sum).
     &0 < fstcart w$1 /\
     Kf differentiable (at (ns_pfpol_gr h n a (ns_chart h n (fstcart w))))
     ==> (\w. lift(Re(Kf (ns_pfpol_gr h n a (ns_chart h n (fstcart w))) *
                      cexp(ii * Cx(N * drop(sndcart w)))))) differentiable (at w) /\
         drop(partial_derivative 1
                (\w. lift(Re(Kf (ns_pfpol_gr h n a (ns_chart h n (fstcart w))) *
                             cexp(ii * Cx(N * drop(sndcart w)))))) w) =
         Re(Cx(inv(sqrt(ns_bQ n))) * ns_cop_r h n Kf (ns_pfpol_gr h n a (ns_chart h n (fstcart w))) *
            cexp(ii * Cx(N * drop(sndcart w)))) /\
         drop(partial_derivative 2
                (\w. lift(Re(Kf (ns_pfpol_gr h n a (ns_chart h n (fstcart w))) *
                             cexp(ii * Cx(N * drop(sndcart w)))))) w) =
         Re(Cx(inv(sqrt(ns_bQ n))) * ns_cop_z h n Kf (ns_pfpol_gr h n a (ns_chart h n (fstcart w))) *
            cexp(ii * Cx(N * drop(sndcart w)))) /\
         drop(partial_derivative 4
                (\w. lift(Re(Kf (ns_pfpol_gr h n a (ns_chart h n (fstcart w))) *
                             cexp(ii * Cx(N * drop(sndcart w)))))) w) =
         Re(Kf (ns_pfpol_gr h n a (ns_chart h n (fstcart w))) *
            (ii * Cx N) * cexp(ii * Cx(N * drop(sndcart w))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `a:real^2`; `Kf:real^(3,2)finite_sum->complex`;
                 `w:real^(3,1)finite_sum`] NS_PF_WC_GR_POLAR_PD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `phi = \w:real^(3,1)finite_sum. N % sndcart w` THEN
  SUBGOAL_THEN `(phi:real^(3,1)finite_sum->real^1) differentiable (at w) /\
                (!i. partial_derivative i phi w = if i = 4 then lift N else vec 0)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "phi" THEN
    SIMP_TAC[DIFFERENTIABLE_CMUL; DIFFERENTIABLE_LINEAR; LINEAR_SNDCART; ETA_AX] THEN
    GEN_TAC THEN
    MP_TAC(ISPECL [`i:num`; `N:real`; `sndcart:real^(3,1)finite_sum->real^1`; `w:real^(3,1)finite_sum`]
                  PARTIAL_DERIVATIVE_CMUL) THEN
    SIMP_TAC[DIFFERENTIABLE_LINEAR; LINEAR_SNDCART; ETA_AX; NS_PF_GRAPH_SNDCART_PD] THEN
    DISCH_TAC THEN COND_CASES_TAC THEN
    REWRITE_TAC[VECTOR_MUL_RZERO; GSYM LIFT_CMUL; REAL_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^(3,1)finite_sum. cexp(ii * Cx(N * drop(sndcart w))) =
                                         cexp(ii * Cx(drop((phi:real^(3,1)finite_sum->real^1) w)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "phi" THEN REWRITE_TAC[DROP_CMUL]; ALL_TAC] THEN
  MP_TAC(GEN `i:num` (ISPECL [`phi:real^(3,1)finite_sum->real^1`; `w:real^(3,1)finite_sum`; `i:num`]
                             NS_PF_WC_PD_CEXP)) THEN
  ASM_REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
  MP_TAC(GEN `i:num`
    (ISPECL [`\w:real^(3,1)finite_sum. (Kf:real^(3,2)finite_sum->complex) (ns_pfpol_gr h n a (ns_chart h n (fstcart w)))`;
             `\w:real^(3,1)finite_sum. cexp(ii * Cx(drop((phi:real^(3,1)finite_sum->real^1) w)))`;
             `w:real^(3,1)finite_sum`; `i:num`] NS_PF_WC_PD_CMUL_COMPLEX)) THEN
  ASM_REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
  MP_TAC(GEN `i:num`
    (ISPECL [`\w:real^(3,1)finite_sum. (Kf:real^(3,2)finite_sum->complex) (ns_pfpol_gr h n a (ns_chart h n (fstcart w))) *
                                       cexp(ii * Cx(drop((phi:real^(3,1)finite_sum->real^1) w)))`;
             `w:real^(3,1)finite_sum`; `i:num`] NS_PF_WC_PD_RE)) THEN
  ASM_REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[LIFT_DROP] THEN
  ASM_REWRITE_TAC[ARITH_EQ; DROP_VEC; LIFT_DROP; COMPLEX_CMUL; CX_DEF; COMPLEX_VEC_0] THEN
  REWRITE_TAC[GSYM CX_DEF] THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO; COMPLEX_ADD_RID; COMPLEX_ADD_LID] THEN
  REWRITE_TAC[COMPLEX_MUL_AC]);;

print_string "NS_PF_WC_F2C_LOADED\n";;

(* The integer angular wave number is k m n_2 R (n_2 = p / R).               *)
let NS_PF_WC_AINT_NORMAL = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab m (p:real^(3,2)finite_sum).
     ~((fstcart p)$1 = &0)
     ==> ns_pf_sb_aint c g us lab m =
         (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) * ns_lnorm c g us lab p$2 * (fstcart p)$1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_sb_aint; ns_lnorm; ns_pnormal; VECTOR_3; ns_lp] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_SB_KFREQ_POS) THEN
  UNDISCH_TAC `~((fstcart(p:real^(3,2)finite_sum))$1 = &0)` THEN CONV_TAC REAL_FIELD);;

(* Polar derivatives of the cylindrical components given by a formula on   *)
(* the open set r > 0.                                                       *)
let NS_PF_WC_CD_FORMULA = prove
 (`!(u:real^(3,1)finite_sum->real^3) (f1:real^(3,1)finite_sum->complex) f2 f3 w j.
     &0 < fstcart w$1 /\
     (!w'. &0 < fstcart w'$1 ==> ns_pfpol_cyl u w' = vector[Re(f1 w'); Re(f2 w'); Re(f3 w')])
     ==> ns_pfpol_cd u j 1 w = drop(partial_derivative j (\w'. lift(Re(f1 w'))) w) /\
         ns_pfpol_cd u j 2 w = drop(partial_derivative j (\w'. lift(Re(f2 w'))) w) /\
         ns_pfpol_cd u j 3 w = drop(partial_derivative j (\w'. lift(Re(f3 w'))) w) /\
         ns_pfpol_cyl u w$1 = Re(f1 w) /\ ns_pfpol_cyl u w$2 = Re(f2 w) /\ ns_pfpol_cyl u w$3 = Re(f3 w)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open {w':real^(3,1)finite_sum | &0 < fstcart w'$1}` ASSUME_TAC THENL
   [SUBGOAL_THEN `{w':real^(3,1)finite_sum | &0 < fstcart w'$1} =
                  {w' | fstcart w' IN {x:real^3 | x$1 > &0}}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; real_gt]; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_SB_OPEN_FST_PRE THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[VECTOR_3] THEN REWRITE_TAC[ns_pfpol_cd] THEN REPEAT CONJ_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
  EXISTS_TAC `{w':real^(3,1)finite_sum | &0 < fstcart w'$1}` THEN
  ASM_SIMP_TAC[IN_ELIM_THM; VECTOR_3]);;

print_string "NS_PF_WC_F2D_LOADED\n";;

(* ========================================================================= *)
(* Fragment f3: the curl of one wave term in polar coordinates.  At a polar  *)
(* point whose label chart point G lies in E+, the physical curl of the     *)
(* shifted restriction of the term Re(C e^(i k m Phi)) (cylindrical frame) *)
(* is Q^(-1/2) Re((i k m n x C + r(C)) e^(i k m Phi)), with r the curl       *)
(* remainder of (7.38).                                                       *)
(* ========================================================================= *)

(* Real parts of complex combinations (the three cylindrical rows).         *)
let NS_PF_WC_RE_EQ1 = prove
 (`!A B C r s. A * Cx(inv r) - B = Cx s * C ==> Re A / r - Re B = s * Re C`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
  REWRITE_TAC[RE_SUB; RE_MUL_CX; real_div]);;

let NS_PF_WC_RE_EQ2 = prove
 (`!A B C s. A - B = Cx s * C ==> Re A - Re B = s * Re C`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
  REWRITE_TAC[RE_SUB; RE_MUL_CX]);;

let NS_PF_WC_RE_EQ3 = prove
 (`!A B D C r s. A + B * Cx(inv r) - D * Cx(inv r) = Cx s * C
                 ==> Re A + Re B / r - Re D / r = s * Re C`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o AP_TERM `Re`) THEN
  REWRITE_TAC[RE_SUB; RE_ADD; RE_MUL_CX; real_div] THEN REAL_ARITH_TAC);;

let NS_PF_WC_TERM_CURL_POLAR = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int) (C:num->real^(3,2)finite_sum->complex) (a:real^2)
    (w:real^(3,1)finite_sum) G.
     ns69_fixed c /\ ns_slot_system c g /\ &0 < fstcart w$1 /\
     ns_pfpol_gr (ns69_h c) (ns_lband lab) a (ns_chart (ns69_h c) (ns_lband lab) (fstcart w)) = G /\
     G IN ns_Edom c g lab /\
     (!i. 1 <= i /\ i <= 3 ==> C i differentiable (at G)) /\
     ns_phys (ns69_h c)
       (\z y. ns_wave_term (ns_kmphase c g us lab m z (y + a))
                (\i. C i (ns_lpt2 (ns69_h c) (ns_lband lab) z (y + a))) (fstcart z))
       differentiable (at (ns_pfpol_pol w))
     ==> ns_curl (ns_phys (ns69_h c)
                    (\z y. ns_wave_term (ns_kmphase c g us lab m z (y + a))
                             (\i. C i (ns_lpt2 (ns69_h c) (ns_lband lab) z (y + a))) (fstcart z)))
                 (ns_pfpol_pol w) =
         inv(sqrt(ns_bQ (ns_lband lab))) %
         ns_wave_term
           (ns_pf_sb_aint c g us lab m * drop(sndcart w) + ns_pf_sb_crem c g us lab m G)
           (\i. ii * Cx(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) *
                ns_ccross (ns_lnorm c g us lab G) (\k. C k G) i +
                ns_curlrem (ns69_h c) (ns_lband lab) C i G)
           (fstcart(ns_pfpol_pol w))`,
  REPEAT GEN_TAC THEN
  ABBREV_TAC `u = ns_phys (ns69_h c)
       (\z y. ns_wave_term (ns_kmphase c g us lab m z (y + a))
                (\i. (C:num->real^(3,2)finite_sum->complex) i (ns_lpt2 (ns69_h c) (ns_lband lab) z (y + a)))
                (fstcart z))` THEN
  STRIP_TAC THEN
  (* the cylindrical components of u near w *)
  SUBGOAL_THEN
   `!w':real^(3,1)finite_sum. &0 < fstcart w'$1
       ==> ns_pfpol_cyl u w' =
           vector[Re((\w'. ((\p. C 1 p * cexp(ii * Cx(ns_pf_sb_crem c g us lab m p)))
                             (ns_pfpol_gr (ns69_h c) (ns_lband lab) a (ns_chart (ns69_h c) (ns_lband lab) (fstcart w')))) *
                            cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart w')))) w');
                  Re((\w'. ((\p. C 2 p * cexp(ii * Cx(ns_pf_sb_crem c g us lab m p)))
                             (ns_pfpol_gr (ns69_h c) (ns_lband lab) a (ns_chart (ns69_h c) (ns_lband lab) (fstcart w')))) *
                            cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart w')))) w');
                  Re((\w'. ((\p. C 3 p * cexp(ii * Cx(ns_pf_sb_crem c g us lab m p)))
                             (ns_pfpol_gr (ns69_h c) (ns_lband lab) a (ns_chart (ns69_h c) (ns_lband lab) (fstcart w')))) *
                            cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart w')))) w')]`
  ASSUME_TAC THENL
   [X_GEN_TAC `w':real^(3,1)finite_sum` THEN DISCH_TAC THEN EXPAND_TAC "u" THEN
    ASM_SIMP_TAC[NS_PF_WC_TERM_CYL];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th ->
    MP_TAC(GEN `j:num` (MATCH_MP NS_PF_WC_CD_FORMULA
                         (CONJ (ASSUME `&0 < fstcart(w:real^(3,1)finite_sum)$1`) th)))) THEN
  REWRITE_TAC[FORALL_AND_THM] THEN STRIP_TAC THEN
  (* facts about G *)
  SUBGOAL_THEN `G IN ns_ldom (ns69_h c) /\ &0 < (fstcart G)$1 /\ &0 < (fstcart G)$3 /\
                sndcart G IN ns_orect c g (&2 * ns69g_r0 g) lab`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(G:real^(3,2)finite_sum) IN ns_Edom c g lab` THEN
    REWRITE_TAC[ns_Edom; ns_ldom; ns_cdom; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `m:int`;
                 `G:real^(3,2)finite_sum`] NS_PF_WC_CREM_COP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the modulated amplitudes K_k = C_k e^(i crem) at G *)
  SUBGOAL_THEN
   `!k. 1 <= k /\ k <= 3
        ==> (\p. C k p * cexp(ii * Cx(ns_pf_sb_crem c g us lab m p))) differentiable (at G) /\
            ns_cop_r (ns69_h c) (ns_lband lab) (\p. C k p * cexp(ii * Cx(ns_pf_sb_crem c g us lab m p))) G =
            (ns_cop_r (ns69_h c) (ns_lband lab) (C k) G +
             C k G * ii * Cx(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m * ns_lnorm c g us lab G$1)) *
            cexp(ii * Cx(ns_pf_sb_crem c g us lab m G)) /\
            ns_cop_z (ns69_h c) (ns_lband lab) (\p. C k p * cexp(ii * Cx(ns_pf_sb_crem c g us lab m p))) G =
            (ns_cop_z (ns69_h c) (ns_lband lab) (C k) G +
             C k G * ii * Cx(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m * ns_lnorm c g us lab G$3)) *
            cexp(ii * Cx(ns_pf_sb_crem c g us lab m G))`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`ns69_h c`; `ns_lband lab`; `(C:num->real^(3,2)finite_sum->complex) k`;
                   `\p:real^(3,2)finite_sum. lift(ns_pf_sb_crem c g us lab m p)`;
                   `G:real^(3,2)finite_sum`] NS_PF_WC_COP_MOD) THEN
    ASM_SIMP_TAC[LIFT_DROP];
    ALL_TAC] THEN
  (* polar partials of the cylindrical components *)
  SUBGOAL_THEN
   `!k. 1 <= k /\ k <= 3
        ==> drop(partial_derivative 1
                   (\w'. lift(Re((C k (ns_pfpol_gr (ns69_h c) (ns_lband lab) a
                                         (ns_chart (ns69_h c) (ns_lband lab) (fstcart w'))) *
                                  cexp(ii * Cx(ns_pf_sb_crem c g us lab m
                                    (ns_pfpol_gr (ns69_h c) (ns_lband lab) a
                                       (ns_chart (ns69_h c) (ns_lband lab) (fstcart w')))))) *
                                 cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart w')))))) w) =
            Re(Cx(inv(sqrt(ns_bQ (ns_lband lab)))) *
               ns_cop_r (ns69_h c) (ns_lband lab) (\p. C k p * cexp(ii * Cx(ns_pf_sb_crem c g us lab m p))) G *
               cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart w)))) /\
            drop(partial_derivative 2
                   (\w'. lift(Re((C k (ns_pfpol_gr (ns69_h c) (ns_lband lab) a
                                         (ns_chart (ns69_h c) (ns_lband lab) (fstcart w'))) *
                                  cexp(ii * Cx(ns_pf_sb_crem c g us lab m
                                    (ns_pfpol_gr (ns69_h c) (ns_lband lab) a
                                       (ns_chart (ns69_h c) (ns_lband lab) (fstcart w')))))) *
                                 cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart w')))))) w) =
            Re(Cx(inv(sqrt(ns_bQ (ns_lband lab)))) *
               ns_cop_z (ns69_h c) (ns_lband lab) (\p. C k p * cexp(ii * Cx(ns_pf_sb_crem c g us lab m p))) G *
               cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart w)))) /\
            drop(partial_derivative 4
                   (\w'. lift(Re((C k (ns_pfpol_gr (ns69_h c) (ns_lband lab) a
                                         (ns_chart (ns69_h c) (ns_lband lab) (fstcart w'))) *
                                  cexp(ii * Cx(ns_pf_sb_crem c g us lab m
                                    (ns_pfpol_gr (ns69_h c) (ns_lband lab) a
                                       (ns_chart (ns69_h c) (ns_lband lab) (fstcart w')))))) *
                                 cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart w')))))) w) =
            Re((C k G * cexp(ii * Cx(ns_pf_sb_crem c g us lab m G))) *
               (ii * Cx(ns_pf_sb_aint c g us lab m)) * cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart w))))`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`ns69_h c`; `ns_lband lab`; `a:real^2`;
                   `\p:real^(3,2)finite_sum. (C:num->real^(3,2)finite_sum->complex) k p *
                                              cexp(ii * Cx(ns_pf_sb_crem c g us lab m p))`;
                   `ns_pf_sb_aint c g us lab m`; `w:real^(3,1)finite_sum`] NS_PF_WC_MOD_POLAR_PD)) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the curl in cylindrical components *)
  MP_TAC(ISPECL [`u:real^(3,1)finite_sum->real^3`; `w:real^(3,1)finite_sum`] NS_PF_POLAR_K_CURL) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_WC_CYL_EQ THEN EXISTS_TAC `drop(sndcart(w:real^(3,1)finite_sum))` THEN
  ASM_REWRITE_TAC[DOT_LMUL; VECTOR_MUL_COMPONENT] THEN
  ASM_SIMP_TAC[NS_PF_WC_WAVE_TERM_CYL; ARITH] THEN
  REWRITE_TAC[ns_ccross; ns_curlrem; ARITH] THEN ASM_REWRITE_TAC[NS_PF_SB_CEXP_SPLIT] THEN
  (* the scale relations *)
  SUBGOAL_THEN `fstcart(w:real^(3,1)finite_sum)$1 = sqrt(ns_bQ (ns_lband lab)) * (fstcart(G:real^(3,2)finite_sum))$1 /\
                ~(sqrt(ns_bQ (ns_lband lab)) = &0) /\ ~((fstcart(G:real^(3,2)finite_sum))$1 = &0)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `ns_lband lab` NS_PF_POLAR_BQ_POS) THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < sqrt(ns_bQ (ns_lband lab))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
    UNDISCH_TAC `ns_pfpol_gr (ns69_h c) (ns_lband lab) a
                   (ns_chart (ns69_h c) (ns_lband lab) (fstcart(w:real^(3,1)finite_sum))) = G` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[NS_PF_POLAR_GR; ns_chart; VECTOR_3] THEN
    UNDISCH_TAC `&0 < sqrt(ns_bQ (ns_lband lab))` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `m:int`;
                 `G:real^(3,2)finite_sum`] NS_PF_WC_AINT_NORMAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_WC_RE_EQ1; MATCH_MP_TAC NS_PF_WC_RE_EQ2; MATCH_MP_TAC NS_PF_WC_RE_EQ3] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CX_MUL; CX_INV; COMPLEX_CMUL] THEN
  UNDISCH_TAC `~(sqrt(ns_bQ (ns_lband lab)) = &0)` THEN
  UNDISCH_TAC `~((fstcart(G:real^(3,2)finite_sum))$1 = &0)` THEN
  REWRITE_TAC[GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD);;

print_string "NS_PF_WC_F3_LOADED\n";;

(* The shifted physical restriction of a jointly smooth lifted field is     *)
(* differentiable.                                                           *)
let NS_PF_WC_PHYS_SHIFT_DIFF = prove
 (`!h O (U:real^(3,1)finite_sum->real^2->real^N) (a:real^2) z.
     open O /\ smooth_map_on O (\w. U (fstcart w) (sndcart w)) /\ &0 < ns_rr2 z /\
     pastecart z (ns_yph h (ns_mer z) + a) IN O
     ==> ns_phys h (\z y. U z (y + a)) differentiable (at z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_phys h (\z y. (U:real^(3,1)finite_sum->real^2->real^N) z (y + a)) =
                (\w. U (fstcart w) (sndcart w)) o (\z. pastecart z (ns_yph h (ns_mer z) + a))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_phys; o_THM; FSTCART_PASTECART; SNDCART_PASTECART]; ALL_TAC] THEN
  MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_POLAR_DIFF_PASTECART THEN REWRITE_TAC[DIFFERENTIABLE_ID] THEN
    MATCH_MP_TAC DIFFERENTIABLE_ADD THEN ASM_SIMP_TAC[NS_PF_GRAPH_YPH_DIFF; DIFFERENTIABLE_CONST];
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `O:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_REWRITE_TAC[]]);;

(* The graph curl of one wave term at a lifted point with label chart point *)
(* in E+.                                                                    *)
let NS_PF_WC_TERM_CURL = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int) (C:num->real^(3,2)finite_sum->complex) z y O.
     ns69_fixed c /\ ns_slot_system c g /\ &0 < ns_rr2 z /\
     ns_lpt2 (ns69_h c) (ns_lband lab) z y IN ns_Edom c g lab /\
     (!i. 1 <= i /\ i <= 3 ==> C i differentiable (at (ns_lpt2 (ns69_h c) (ns_lband lab) z y))) /\
     open O /\ pastecart z y IN O /\
     smooth_map_on O (\w. ns_wave_term (ns_kmphase c g us lab m (fstcart w) (sndcart w))
                            (\i. C i (ns_lpt2 (ns69_h c) (ns_lband lab) (fstcart w) (sndcart w)))
                            (fstcart(fstcart w)))
     ==> ns_gcurl (ns69_h c)
           (\w y'. ns_wave_term (ns_kmphase c g us lab m w y')
                     (\i. C i (ns_lpt2 (ns69_h c) (ns_lband lab) w y')) (fstcart w)) z y =
         inv(sqrt(ns_bQ (ns_lband lab))) %
         ns_wave_term (ns_kmphase c g us lab m z y)
           (\i. ii * Cx(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) *
                ns_ccross (ns_lnorm c g us lab (ns_lpt2 (ns69_h c) (ns_lband lab) z y))
                          (\k. C k (ns_lpt2 (ns69_h c) (ns_lband lab) z y)) i +
                ns_curlrem (ns69_h c) (ns_lband lab) C i (ns_lpt2 (ns69_h c) (ns_lband lab) z y))
           (fstcart z)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `a = y - ns_yph (ns69_h c) (ns_mer z)` THEN
  SUBGOAL_THEN `y = ns_yph (ns69_h c) (ns_mer z) + a` SUBST_ALL_TAC THENL
   [EXPAND_TAC "a" THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`ns69_h c`; `O:real^((3,1)finite_sum,2)finite_sum->bool`;
                 `\w y'. ns_wave_term (ns_kmphase c g us lab m w y')
                           (\i. (C:num->real^(3,2)finite_sum->complex) i (ns_lpt2 (ns69_h c) (ns_lband lab) w y'))
                           (fstcart w)`;
                 `a:real^2`; `z:real^(3,1)finite_sum`] NS_PF_POLAR_SHIFT_CURL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MP_TAC(ISPECL [`ns69_h c`; `O:real^((3,1)finite_sum,2)finite_sum->bool`;
                 `\w y'. ns_wave_term (ns_kmphase c g us lab m w y')
                           (\i. (C:num->real^(3,2)finite_sum->complex) i (ns_lpt2 (ns69_h c) (ns_lband lab) w y'))
                           (fstcart w)`;
                 `a:real^2`; `z:real^(3,1)finite_sum`] NS_PF_WC_PHYS_SHIFT_DIFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `z:real^(3,1)finite_sum` NS_PF_WC_POL_MER_ANGLE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `m:int`;
                 `C:num->real^(3,2)finite_sum->complex`; `a:real^2`;
                 `pastecart (ns_mer z) (lift(ns_angle z)):real^(3,1)finite_sum`;
                 `ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z) + a)`]
                NS_PF_WC_TERM_CURL_POLAR) THEN
  ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP; GSYM NS_PF_WC_LPT2_GR] THEN
  ANTS_TAC THENL [REWRITE_TAC[ns_mer; VECTOR_3] THEN ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NS_PF_SB_KMPHASE_SPLIT]);;

print_string "NS_PF_WC_F3B_LOADED\n";;

(* ========================================================================= *)
(* Fragment f4: every wave is a curl (F0, NS_PF_WAVE_CURL).  Near a point,  *)
(* the wave potential is a finite sum of jointly smooth label terms; the    *)
(* graph curl is linear; labels whose E+ contains the lifted point give the *)
(* velocity amplitudes (NS_PF_WC_TERM_CURL), the other labels vanish near   *)
(* the point (cut amplitudes are supported in the closed rectangle and the  *)
(* slow support, inside E+).                                                 *)
(* ========================================================================= *)

(* A term of a label whose E+ misses the lifted point vanishes near it.     *)
(* Adapted from the S0 branch of NS_PF_SB_WTERM_SMOOTH.                     *)
let NS_PF_WC_TERM_VANISH = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (b:num->real^(3,2)finite_sum->complex)
    (z:real^(3,1)finite_sum) (y:real^2) qb.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\
     (!i. 1 <= i /\ i <= 3
          ==> !p. ~(b i p = vec 0)
                  ==> p IN ns_ldom (ns69_h c) /\ sndcart p IN ns_rect c g (ns69g_r0 g) lab /\
                      fstcart p IN ns_Kstar c g lab) /\
     &0 < ns_rr2 z /\ z IN ns_local_domain (ns69_h c) qb /\
     ~(ns_lpt2 (ns69_h c) (ns_lband lab) z y IN ns_Edom c g lab)
     ==> ?O. open O /\ pastecart z y IN O /\
             O SUBSET {w | &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb} /\
             !w i. w IN O /\ 1 <= i /\ i <= 3
                   ==> b i (ns_lpt2 (ns69_h c) (ns_lband lab) (fstcart w) (sndcart w)) = vec 0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  ABBREV_TAC `S = {w:real^((3,1)finite_sum,2)finite_sum |
                     &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}` THEN
  SUBGOAL_THEN `open (S:real^((3,1)finite_sum,2)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_LIFT]; ALL_TAC] THEN
  SUBGOAL_THEN `pastecart (z:real^(3,1)finite_sum) (y:real^2) IN S` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART]; ALL_TAC] THEN
  MP_TAC(SPEC `ns_lband lab` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
  ASM_CASES_TAC `sndcart(ns_lpt2 (ns69_h c) (ns_lband lab) z y) IN ns_rect c g (ns69g_r0 g) lab` THENL
   [(* the slow chart point leaves the chart domain: q is outside the band *)
    EXISTS_TAC `{w:real^((3,1)finite_sum,2)finite_sum |
                   w IN S /\ drop(lift(ns_qq (ns69_h c) (fstcart w))) < ns_bQ (ns_lband lab) / &2} UNION
                {w | w IN S /\ &2 * ns_bQ (ns_lband lab) < drop(lift(ns_qq (ns69_h c) (fstcart w)))}` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_UNION THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_LOC_OPEN_LT; MATCH_MP_TAC NS_LOC_OPEN_GT] THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "S" THEN MATCH_MP_TAC NS_PF_SB_LIFT_QQ_CONT THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_UNION; IN_ELIM_THM; LIFT_DROP; FSTCART_PASTECART] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `~(ns_lpt2 (ns69_h c) (ns_lband lab) z y IN ns_Edom c g lab)` THEN
      REWRITE_TAC[ns_Edom; IN_ELIM_THM] THEN
      SUBGOAL_THEN `sndcart(ns_lpt2 (ns69_h c) (ns_lband lab) z y) IN ns_orect c g (&2 * ns69g_r0 g) lab`
      (fun th -> REWRITE_TAC[th]) THENL
       [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_RECT_ORECT) THEN
        ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      UNDISCH_TAC `(z:real^(3,1)finite_sum) IN ns_local_domain (ns69_h c) qb` THEN
      REWRITE_TAC[ns_local_domain; IN_ELIM_THM] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[NS_PF_SB_LPT2_LDOM] THEN ASM_REAL_ARITH_TAC;
      EXPAND_TAC "S" THEN SET_TAC[];
      MAP_EVERY X_GEN_TAC [`w:real^((3,1)finite_sum,2)finite_sum`; `i:num`] THEN
      REWRITE_TAC[IN_UNION; IN_ELIM_THM; LIFT_DROP] THEN STRIP_TAC THEN
      (FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
       DISCH_THEN(MP_TAC o SPEC `ns_lpt2 (ns69_h c) (ns_lband lab) (fstcart(w:real^((3,1)finite_sum,2)finite_sum)) (sndcart w)`) THEN
       ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN DISCH_TAC THEN REWRITE_TAC[DE_MORGAN_THM] THEN
       UNDISCH_TAC `(w:real^((3,1)finite_sum,2)finite_sum) IN S` THEN EXPAND_TAC "S" THEN
       REWRITE_TAC[IN_ELIM_THM; ns_local_domain] THEN STRIP_TAC THEN
       ASM_CASES_TAC `ns_lpt2 (ns69_h c) (ns_lband lab) (fstcart(w:real^((3,1)finite_sum,2)finite_sum)) (sndcart w)
                      IN ns_ldom (ns69_h c)` THEN ASM_REWRITE_TAC[] THEN
       REWRITE_TAC[DE_MORGAN_THM] THEN DISJ2_TAC THEN DISCH_TAC THEN
       MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                      `fstcart(ns_lpt2 (ns69_h c) (ns_lband lab) (fstcart(w:real^((3,1)finite_sum,2)finite_sum))
                                       (sndcart w))`] NS_PF_SB_KSTAR_QS) THEN
       ASM_REWRITE_TAC[] THEN
       UNDISCH_TAC `ns_lpt2 (ns69_h c) (ns_lband lab) (fstcart(w:real^((3,1)finite_sum,2)finite_sum)) (sndcart w)
                    IN ns_ldom (ns69_h c)` THEN
       REWRITE_TAC[ns_ldom; ns_cdom; IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
       ASM_SIMP_TAC[NS_PF_SB_LPT2_PARTS; NS_PF_SB_QS_CHART] THEN
       ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC)];
    (* the torus point leaves the closed rectangle *)
    EXISTS_TAC `{w:real^((3,1)finite_sum,2)finite_sum |
                   w IN S /\ sndcart(ns_lpt2 (ns69_h c) (ns_lband lab) (fstcart w) (sndcart w)) IN
                             (:real^2) DIFF ns_rect c g (ns69g_r0 g) lab}` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN ASM_REWRITE_TAC[GSYM closed] THEN
      REWRITE_TAC[NS_PF_CLASSES_CLOSED_RECT; NS_PF_SB_LPT2_PARTS] THEN
      MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
      REWRITE_TAC[o_DEF; ETA_AX] THEN
      MATCH_MP_TAC(REWRITE_RULE[o_DEF] LINEAR_COMPOSE) THEN
      REWRITE_TAC[LINEAR_SNDCART; NS_PF_CLASSES_JPOW_LINEAR];
      ASM_REWRITE_TAC[IN_ELIM_THM; IN_DIFF; IN_UNIV; FSTCART_PASTECART; SNDCART_PASTECART];
      SET_TAC[];
      MAP_EVERY X_GEN_TAC [`w:real^((3,1)finite_sum,2)finite_sum`; `i:num`] THEN
      REWRITE_TAC[IN_ELIM_THM; IN_DIFF; IN_UNIV] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MP_TAC o SPEC `ns_lpt2 (ns69_h c) (ns_lband lab) (fstcart(w:real^((3,1)finite_sum,2)finite_sum)) (sndcart w)`) THEN
      ASM_MESON_TAC[]]]);;

print_string "NS_PF_WC_F4A_LOADED\n";;

(* Near a point of the lifted space, a wave field is a finite label sum of  *)
(* its (label, harmonic) terms (adapted from NS_PF_SB_WAVE_FIELD_LIFT_SMOOTH).*)
let NS_PF_WC_WAVE_LOCAL = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) e
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (z:real^(3,1)finite_sum) (y:real^2) qb.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\
     (!lab m i. lab IN ns_labels c g /\ m IN Hs /\ 1 <= i /\ i <= 3
                ==> !p. ~(f lab m i p = vec 0)
                        ==> p IN ns_ldom (ns69_h c) /\ sndcart p IN ns_rect c g (ns69g_r0 g) lab) /\
     &0 < ns_rr2 z /\ z IN ns_local_domain (ns69_h c) qb
     ==> ?O L. open O /\ pastecart z y IN O /\
               O SUBSET {w | &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb} /\
               FINITE L /\ L SUBSET ns_labels c g /\
               (!w. w IN O ==> ns_labs_at c g (fstcart w) (sndcart w) SUBSET L) /\
               (!w. w IN O
                    ==> ns_wave_field c g us Hs e f (fstcart w) (sndcart w) =
                        vsum L (\lab. ns_bQ (ns_lband lab) rpow (--e) %
                                      vsum Hs (\m. ns_wave_term (ns_kmphase c g us lab m (fstcart w) (sndcart w))
                                                     (\i. f lab m i (ns_lpt2 (ns69_h c) (ns_lband lab)
                                                                       (fstcart w) (sndcart w)))
                                                     (fstcart(fstcart w)))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g /\ 1 <= ns69g_n0 g` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system];
      UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base] THEN ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `S = {w:real^((3,1)finite_sum,2)finite_sum |
                     &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}` THEN
  SUBGOAL_THEN `open (S:real^((3,1)finite_sum,2)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC NS_PF_SB_OPEN_LIFT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `q0 = ns_qq (ns69_h c) z` THEN
  SUBGOAL_THEN `&0 < q0` ASSUME_TAC THENL
   [EXPAND_TAC "q0" THEN MATCH_MP_TAC NS_PF_SB_QQ_POS THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(z:real^(3,1)finite_sum) IN ns_local_domain (ns69_h c) qb` THEN
    REWRITE_TAC[ns_local_domain; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `{w:real^((3,1)finite_sum,2)finite_sum |
                 w IN S /\ q0 / &2 < drop(lift(ns_qq (ns69_h c) (fstcart w)))}` THEN
  EXISTS_TAC `{lab | lab IN ns_labels c g /\ q0 / &8 < ns_bQ (ns_lband lab)}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_LOC_OPEN_GT THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "S" THEN MATCH_MP_TAC NS_PF_SB_LIFT_QQ_CONT THEN ASM_REWRITE_TAC[];
    EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM; LIFT_DROP; FSTCART_PASTECART] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    EXPAND_TAC "S" THEN SET_TAC[];
    MATCH_MP_TAC NS_PF_SB_LABELS_NEAR_FINITE THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    SET_TAC[];
    X_GEN_TAC `w:real^((3,1)finite_sum,2)finite_sum` THEN
    EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM; LIFT_DROP; ns_local_domain] THEN STRIP_TAC THEN
    MATCH_MP_TAC NS_PF_SB_LABS_AT_NEAR THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `w:real^((3,1)finite_sum,2)finite_sum` THEN
    EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM; LIFT_DROP; ns_local_domain] THEN STRIP_TAC THEN
    REWRITE_TAC[ns_wave_field] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_SUPERSET THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_SB_LABS_AT_NEAR THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
    REWRITE_TAC[IN_ELIM_THM; ns_labs_at] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (is_neg o concl)) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    REWRITE_TAC[VECTOR_MUL_EQ_0] THEN DISJ2_TAC THEN
    MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `m:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_SB_WAVE_TERM_ZERO THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `m:int`; `i:num`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `ns_lpt2 (ns69_h c) (ns_lband lab) (fstcart(w:real^((3,1)finite_sum,2)finite_sum))
                                       (sndcart w)`) THEN
    UNDISCH_TAC `~(ns_lpt2 (ns69_h c) (ns_lband lab) (fstcart(w:real^((3,1)finite_sum,2)finite_sum)) (sndcart w)
                   IN ns_Edom c g lab)` THEN
    REWRITE_TAC[ns_Edom; IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_RECT_ORECT) THEN
    ASM_REWRITE_TAC[SUBSET] THEN MESON_TAC[]]);;

print_string "NS_PF_WC_F4B_LOADED\n";;

(* Band factors: Q^(-(A - 1/2)) Q^(-1/2) = Q^(-A).                          *)
let NS_PF_WC_BQ_RPOW_HALF = prove
 (`!n e. ns_bQ n rpow (--(e - &1 / &2)) * inv(sqrt(ns_bQ n)) = ns_bQ n rpow (--e)`,
  REPEAT GEN_TAC THEN MP_TAC(SPEC `n:num` NS_PF_POLAR_BQ_POS) THEN DISCH_TAC THEN
  ASM_SIMP_TAC[GSYM RPOW_SQRT; REAL_LT_IMP_LE; GSYM RPOW_NEG; GSYM RPOW_ADD] THEN
  AP_TERM_TAC THEN REAL_ARITH_TAC);;

(* The graph curl of the contribution of one label to the wave potential.  *)
let NS_PF_WC_LABEL_CURL = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab
    (z:real^(3,1)finite_sum) (y:real^2) qb.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ FINITE Hs /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3
            ==> smooth_map_on (ns_ldom (ns69_h c)) (wpot lab m i) /\
                (!p. ~(wpot lab m i p = vec 0)
                     ==> p IN ns_ldom (ns69_h c) /\ sndcart p IN ns_rect c g (ns69g_r0 g) lab /\
                         fstcart p IN ns_Kstar c g lab)) /\
     &0 < ns_rr2 z /\ z IN ns_local_domain (ns69_h c) qb
     ==> ns_gcurl (ns69_h c)
           (\z y. ns_bQ (ns_lband lab) rpow (--(ns_aexp (ns69_h c) - &1 / &2)) %
                  vsum Hs (\m. ns_wave_term (ns_kmphase c g us lab m z y)
                                 (\i. wpot lab m i (ns_lpt2 (ns69_h c) (ns_lband lab) z y)) (fstcart z))) z y =
         if ns_lpt2 (ns69_h c) (ns_lband lab) z y IN ns_Edom c g lab
         then ns_bQ (ns_lband lab) rpow (--(ns_aexp (ns69_h c))) %
              vsum Hs (\m. ns_wave_term (ns_kmphase c g us lab m z y)
                             (\i. ns_vamp c g us wpot lab m i (ns_lpt2 (ns69_h c) (ns_lband lab) z y))
                             (fstcart z))
         else vec 0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  ABBREV_TAC `S = {w:real^((3,1)finite_sum,2)finite_sum |
                     &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}` THEN
  SUBGOAL_THEN `open (S:real^((3,1)finite_sum,2)finite_sum->bool) /\ pastecart z y IN S`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_LIFT; IN_ELIM_THM; FSTCART_PASTECART]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m IN Hs
        ==> smooth_map_on S
              (\w. ns_wave_term (ns_kmphase c g us lab m (fstcart w) (sndcart w))
                     (\i. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i
                            (ns_lpt2 (ns69_h c) (ns_lband lab) (fstcart w) (sndcart w)))
                     (fstcart(fstcart w)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "S" THEN MATCH_MP_TAC NS_PF_SB_WAVE_VEC_SMOOTH THEN
    REWRITE_TAC[ETA_AX] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. m IN Hs
        ==> (\w. ns_wave_term (ns_kmphase c g us lab m (fstcart w) (sndcart w))
                   (\i. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i
                          (ns_lpt2 (ns69_h c) (ns_lband lab) (fstcart w) (sndcart w)))
                   (fstcart(fstcart w))) differentiable (at (pastecart z y))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns69_h c`;
                 `\z:real^(3,1)finite_sum. \y:real^2.
                    vsum Hs (\m. ns_wave_term (ns_kmphase c g us lab m z y)
                                   (\i. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i
                                          (ns_lpt2 (ns69_h c) (ns_lband lab) z y)) (fstcart z))`;
                 `ns_bQ (ns_lband lab) rpow (--(ns_aexp (ns69_h c) - &1 / &2))`;
                 `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_WC_GCURL_CMUL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [MATCH_MP_TAC DIFFERENTIABLE_VSUM THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`ns69_h c`;
                 `\m:int. \z:real^(3,1)finite_sum. \y:real^2.
                    ns_wave_term (ns_kmphase c g us lab m z y)
                      (\i. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i
                             (ns_lpt2 (ns69_h c) (ns_lband lab) z y)) (fstcart z)`;
                 `Hs:int->bool`; `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_WC_GCURL_VSUM) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  COND_CASES_TAC THENL
   [(* E+ contains the lifted point: the velocity amplitudes *)
    SUBGOAL_THEN
     `!m. m IN Hs
          ==> ns_gcurl (ns69_h c)
                (\z y. ns_wave_term (ns_kmphase c g us lab m z y)
                         (\i. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i
                                (ns_lpt2 (ns69_h c) (ns_lband lab) z y)) (fstcart z)) z y =
              inv(sqrt(ns_bQ (ns_lband lab))) %
              ns_wave_term (ns_kmphase c g us lab m z y)
                (\i. ns_vamp c g us wpot lab m i (ns_lpt2 (ns69_h c) (ns_lband lab) z y)) (fstcart z)`
    ASSUME_TAC THENL
     [X_GEN_TAC `m:int` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `m:int`;
                     `(wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m`;
                     `z:real^(3,1)finite_sum`; `y:real^2`; `S:real^((3,1)finite_sum,2)finite_sum->bool`]
                    NS_PF_WC_TERM_CURL) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN
        X_GEN_TAC `i:num` THEN STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
        EXISTS_TAC `ns_ldom (ns69_h c)` THEN ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM] THEN
        MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_EDOM_LDOM) THEN
        ASM SET_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[FUN_EQ_THM; ns_vamp; ns_lnorm; ETA_AX];
      ALL_TAC] THEN
    ASM_SIMP_TAC[VSUM_LMUL; VECTOR_MUL_ASSOC; NS_PF_WC_BQ_RPOW_HALF] THEN
    MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[];
    (* E+ misses the lifted point: every term vanishes near it *)
    REWRITE_TAC[VECTOR_MUL_EQ_0] THEN DISJ2_TAC THEN
    MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `m:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                   `(wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m`;
                   `z:real^(3,1)finite_sum`; `y:real^2`; `qb:real`] NS_PF_WC_TERM_VANISH) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `O:real^((3,1)finite_sum,2)finite_sum->bool` STRIP_ASSUME_TAC) THEN
    MATCH_MP_TAC NS_PF_WC_GCURL_ZERO THEN EXISTS_TAC `O:real^((3,1)finite_sum,2)finite_sum->bool` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:real^((3,1)finite_sum,2)finite_sum` THEN DISCH_TAC THEN
    MATCH_MP_TAC NS_PF_SB_WAVE_TERM_ZERO THEN ASM_SIMP_TAC[]]);;

print_string "NS_PF_WC_F4C_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* F0: every wave is a curl, (7.37)-(7.38).                                  *)
(* ------------------------------------------------------------------------- *)

let NS_PF_WAVE_CURL = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
    ns69_setup c g us
    ==> !(Hs:int->bool) (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
         (z:real^(3,1)finite_sum) (y:real^2).
          FINITE Hs /\ ~(&0 IN Hs) /\
          (!m i. m IN Hs /\ 1 <= i /\ i <= 3
                 ==> ?alpha. ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. wpot lab m i)) /\
          &0 < ns_rr2 z /\ drop(sndcart z) < &1
          ==> ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs wpot) z y =
              ns_wave_field c g us Hs (ns_aexp (ns69_h c))
                (\lab m i p. ns_vamp c g us wpot lab m i p) z y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  (* smoothness and supports of the potential amplitudes *)
  SUBGOAL_THEN
   `!lab m i. lab IN ns_labels c g /\ m IN (Hs:int->bool) /\ 1 <= i /\ i <= 3
              ==> smooth_map_on (ns_ldom (ns69_h c))
                    ((wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i) /\
                  (!p. ~(wpot lab m i p = vec 0)
                       ==> p IN ns_ldom (ns69_h c) /\ sndcart p IN ns_rect c g (ns69g_r0 g) lab /\
                           fstcart p IN ns_Kstar c g lab)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`m:int`; `i:num`] o check (is_forall o concl)) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `alpha:real`) THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `alpha:real`;
                   `\lab. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i`;
                   `lab:num#(int#int#int)#bool`] NS_PF_SB_SUPPORT_OF_CUT) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `qb = ns_qq (ns69_h c) z + &1` THEN
  SUBGOAL_THEN `(z:real^(3,1)finite_sum) IN ns_local_domain (ns69_h c) qb` ASSUME_TAC THENL
   [REWRITE_TAC[ns_local_domain; IN_ELIM_THM] THEN EXPAND_TAC "qb" THEN
    CONJ_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* localization of the potential *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `ns_aexp (ns69_h c) - &1 / &2`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `z:real^(3,1)finite_sum`; `y:real^2`; `qb:real`] NS_PF_WC_WAVE_LOCAL) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `O:real^((3,1)finite_sum,2)finite_sum->bool`
    (X_CHOOSE_THEN `L:(num#(int#int#int)#bool)->bool` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `S = {w:real^((3,1)finite_sum,2)finite_sum |
                     &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}` THEN
  SUBGOAL_THEN `open (S:real^((3,1)finite_sum,2)finite_sum->bool) /\ pastecart z y IN S`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_LIFT; IN_ELIM_THM; FSTCART_PASTECART]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs wpot) z y =
    ns_gcurl (ns69_h c)
      (\z y. vsum L (\lab. ns_bQ (ns_lband lab) rpow (--(ns_aexp (ns69_h c) - &1 / &2)) %
                           vsum Hs (\m. ns_wave_term (ns_kmphase c g us lab m z y)
                                          (\i. wpot lab m i (ns_lpt2 (ns69_h c) (ns_lband lab) z y))
                                          (fstcart z)))) z y`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_WC_GCURL_LOCAL THEN
    EXISTS_TAC `O:real^((3,1)finite_sum,2)finite_sum->bool` THEN
    ASM_SIMP_TAC[ns_wave_pot];
    ALL_TAC] THEN
  (* the label terms are jointly differentiable *)
  SUBGOAL_THEN
   `!lab. lab IN L
          ==> (\w. ns_bQ (ns_lband lab) rpow (--(ns_aexp (ns69_h c) - &1 / &2)) %
                   vsum Hs (\m. ns_wave_term (ns_kmphase c g us lab m (fstcart w) (sndcart w))
                                  (\i. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i
                                         (ns_lpt2 (ns69_h c) (ns_lband lab) (fstcart w) (sndcart w)))
                                  (fstcart(fstcart w)))) differentiable (at (pastecart z y))`
  ASSUME_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `m:int` THEN DISCH_TAC THEN EXPAND_TAC "S" THEN
    MATCH_MP_TAC NS_PF_SB_WAVE_VEC_SMOOTH THEN REWRITE_TAC[ETA_AX] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns69_h c`;
                 `\lab:num#(int#int#int)#bool. \z:real^(3,1)finite_sum. \y:real^2.
                    ns_bQ (ns_lband lab) rpow (--(ns_aexp (ns69_h c) - &1 / &2)) %
                    vsum Hs (\m. ns_wave_term (ns_kmphase c g us lab m z y)
                                   (\i. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i
                                          (ns_lpt2 (ns69_h c) (ns_lband lab) z y)) (fstcart z))`;
                 `L:(num#(int#int#int)#bool)->bool`; `z:real^(3,1)finite_sum`; `y:real^2`]
                NS_PF_WC_GCURL_VSUM) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ns_wave_field] THEN
  SUBGOAL_THEN `ns_labs_at c g z y =
                {lab | lab IN L /\ ns_lpt2 (ns69_h c) (ns_lband lab) z y IN ns_Edom c g lab}`
  SUBST1_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `pastecart (z:real^(3,1)finite_sum) (y:real^2)` o
      check (fun th -> can (find_term ((=) `ns_labs_at`)) (concl th))) THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
    UNDISCH_TAC `(L:(num#(int#int#int)#bool)->bool) SUBSET ns_labels c g` THEN
    REWRITE_TAC[ns_labs_at] THEN SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[VSUM_RESTRICT_SET] THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_WC_LABEL_CURL THEN EXISTS_TAC `qb:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `m:int` THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term ((=) `ns_Kstar`)) (concl th) &&
                                                 is_forall (concl th))) THEN
  ASM SET_TAC[]);;

print_string "NS_PF_WC_F4D_LOADED\n";;

