(* ========================================================================= *)
(* ns_pf_state_res.ml: part of unit ns_pf_state.                             *)
(*                                                                           *)
(* Contents: NS_PF_STATE_RES_SMOOTH (smoothness on the local domain of the   *)
(* physical residual of a state minus its angular mean minus a cut wave      *)
(* field), with helpers: smoothness of physical angular means (r1, copied    *)
(* from ns_pf_step_tools.ml), W-class exponent monotonicity and a uniform    *)
(* exponent (r2, partly copied from ns_pf_wavecurl_p91a.ml), the graph       *)
(* residual of torus-independent fields, the near-axis vanishing of the      *)
(* state residual and the assembly (r3).  Needs only ns_pf_state_p81.ml.     *)
(* ========================================================================= *)

needs "src/ns_pf_state_p81.ml";;

prioritize_real();;

type_invention_error := true;;

(* ========================================================================= *)
(* Fragment r1: the physical angular mean of a field smooth on the local     *)
(* domain is smooth there (axis included).  The block NS_PF_STATE_AM_COS_SIN *)
(* .. NS_PF_STATE_AM_AMEAN_REP is copied, renamed, from ns_pf_step_tools.ml  *)
(* (NS_PF_TOOLS_COS_SIN .. NS_PF_TOOLS_AMEAN_REP), which this file does not  *)
(* load; NS_PF_STATE_AM_CYLC_LINEAR is NS_PF_CORE_CYLC_LINEAR of             *)
(* ns_pf_cycle_core.ml.  NS_PF_STATE_AM_SMOOTH is the smoothness half of     *)
(* NS_PF_TOOLS_AMEAN_FLAT.                                                   *)
(* ========================================================================= *)

let NS_PF_STATE_AM_CYLC_LINEAR = prove
 (`!x:real^3. linear (ns_cylc x)`,
  GEN_TAC THEN REWRITE_TAC[linear; ns_cylc; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3;
                           VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; DOT_LADD; DOT_LMUL] THEN
  REAL_ARITH_TAC);;

let NS_PF_STATE_AM_COS_SIN = prove
 (`!t. cos t pow 2 + sin t pow 2 = &1`,
  MESON_TAC[SIN_CIRCLE; REAL_ADD_SYM]);;

let NS_PF_STATE_AM_ROT_FST = prove
 (`!cc ss (z:real^(3,1)finite_sum). fstcart(ns_rot cc ss z) = ns_rot3 cc ss (fstcart z)`,
  REWRITE_TAC[ns_rot; ns_rot3; FSTCART_PASTECART]);;

let NS_PF_STATE_AM_ROT_SND = prove
 (`!cc ss (z:real^(3,1)finite_sum). sndcart(ns_rot cc ss z) = sndcart z`,
  REWRITE_TAC[ns_rot; SNDCART_PASTECART]);;

let NS_PF_STATE_AM_CYLC_ROT3 = prove
 (`!cc ss (x:real^3) (v:real^3).
     cc pow 2 + ss pow 2 = &1 ==> ns_cylc (ns_rot3 cc ss x) (ns_rot3 cc ss v) = ns_cylc x v`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(ns_rot3 cc ss x)$1 pow 2 + (ns_rot3 cc ss x)$2 pow 2 = (x:real^3)$1 pow 2 + x$2 pow 2`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_rot3; VECTOR_3] THEN UNDISCH_TAC `cc pow 2 + ss pow 2 = &1` THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  REWRITE_TAC[ns_cylc; ns_er; ns_eth] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_rot3; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; DOT_3; VECTOR_MUL_COMPONENT] THEN
  UNDISCH_TAC `cc pow 2 + ss pow 2 = &1` THEN CONV_TAC REAL_RING);;

let NS_PF_STATE_AM_CYL2CART_CYLC = prove
 (`!(x:real^3) (v:real^3). &0 < x$1 pow 2 + x$2 pow 2 ==> ns_cyl2cart x (ns_cylc x v) = v`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `inv(sqrt((x:real^3)$1 pow 2 + x$2 pow 2)) pow 2 * (x$1 pow 2 + x$2 pow 2) = &1` MP_TAC THENL
   [REWRITE_TAC[REAL_POW_INV] THEN ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_MUL_LINV THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  REWRITE_TAC[ns_cylc; ns_cyl2cart; ns_er; ns_eth; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3;
              DOT_3; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN CONV_TAC REAL_RING);;

let NS_PF_STATE_AM_CYL2CART_CYLC_AXIS = prove
 (`!(x:real^3) (v:real^3).
     x$1 pow 2 + x$2 pow 2 = &0 ==> ns_cyl2cart x (ns_cylc x v) = (v$3) % basis 3`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_cylc; ns_cyl2cart; ns_er; ns_eth; SQRT_0; REAL_INV_0; VECTOR_MUL_LZERO;
                  VECTOR_3; VECTOR_MUL_RZERO; VECTOR_ADD_LID]);;

let NS_PF_STATE_AM_QQ_ROT = prove
 (`!h cc ss (z:real^(3,1)finite_sum). ns_qq h (ns_rot cc ss z) = ns_qq h z`,
  REWRITE_TAC[ns_qq; NS_PF_STATE_AM_ROT_FST; NS_PF_STATE_AM_ROT_SND; ns_rot3; VECTOR_3]);;

let NS_PF_STATE_AM_LD_ROT = prove
 (`!h qb cc ss (z:real^(3,1)finite_sum).
     z IN ns_local_domain h qb ==> ns_rot cc ss z IN ns_local_domain h qb`,
  REWRITE_TAC[ns_local_domain; IN_ELIM_THM; NS_PF_STATE_AM_QQ_ROT; NS_PF_STATE_AM_ROT_SND]);;

let NS_PF_STATE_AM_OPEN_FSTPRE = prove
 (`!(S:real^(3,1)finite_sum->bool). open S ==> open {w:real^((3,1)finite_sum,1)finite_sum | fstcart w IN S}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  ASM_SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART]);;

let NS_PF_STATE_AM_SM_COMPONENT = prove
 (`!s (f:real^M->real^N) k. open s /\ smooth_map_on s f ==> smooth_map_on s (\x. lift(f x$k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `f:real^M->real^N`; `\v:real^N. lift(v$k)`] SMOOTH_MAP_ON_LINEAR_O) THEN
  ASM_REWRITE_TAC[LINEAR_LIFT_COMPONENT; o_DEF]);;

let NS_PF_STATE_AM_GROT_SMOOTH = prove
 (`!h qb (F0:real^(3,1)finite_sum->real^3).
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_local_domain h qb) F0
     ==> smooth_map_on {w:real^((3,1)finite_sum,1)finite_sum | fstcart w IN ns_local_domain h qb}
           (\w. ns_rot3 (cos(drop(sndcart w))) (--(sin(drop(sndcart w))))
                  (F0(ns_rot (cos(drop(sndcart w))) (sin(drop(sndcart w))) (fstcart w))))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `Wd = {w:real^((3,1)finite_sum,1)finite_sum | fstcart w IN ns_local_domain h qb}` THEN
  SUBGOAL_THEN `open(ns_local_domain h qb) /\ open(Wd:real^((3,1)finite_sum,1)finite_sum->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN] THEN EXPAND_TAC "Wd" THEN
    MATCH_MP_TAC NS_PF_STATE_AM_OPEN_FSTPRE THEN ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on Wd (\w:real^((3,1)finite_sum,1)finite_sum. lift(cos(drop(sndcart w)))) /\
                smooth_map_on Wd (\w:real^((3,1)finite_sum,1)finite_sum. lift(sin(drop(sndcart w))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COS; MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_SIN] THEN
    ASM_SIMP_TAC[NS_PF_POLAR_SMOOTH_LINEAR; LINEAR_SNDCART];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. smooth_map_on Wd (\w:real^((3,1)finite_sum,1)finite_sum. lift((fstcart(fstcart w))$k))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_POLAR_SMOOTH_LINEAR THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[linear; FSTCART_ADD; FSTCART_CMUL; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                LIFT_ADD; LIFT_CMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on Wd (\w:real^((3,1)finite_sum,1)finite_sum.
       ns_rot (cos(drop(sndcart w))) (sin(drop(sndcart w))) (fstcart w))` ASSUME_TAC THENL
   [REWRITE_TAC[ns_rot] THEN MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_SB_SMOOTH_VECTOR3 THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      FIRST [MATCH_MP_TAC NS_PF_SB_SM_SUB; MATCH_MP_TAC NS_PF_SB_SM_ADD; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_PF_SB_SM_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_POLAR_SMOOTH_LINEAR THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(\w:real^((3,1)finite_sum,1)finite_sum. sndcart(fstcart w)) = sndcart o fstcart`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC LINEAR_COMPOSE THEN REWRITE_TAC[LINEAR_FSTCART; LINEAR_SNDCART]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on Wd (\w:real^((3,1)finite_sum,1)finite_sum.
       (F0:real^(3,1)finite_sum->real^3) (ns_rot (cos(drop(sndcart w))) (sin(drop(sndcart w))) (fstcart w)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Wd:real^((3,1)finite_sum,1)finite_sum->bool`; `ns_local_domain h qb`;
                   `\w:real^((3,1)finite_sum,1)finite_sum.
                      ns_rot (cos(drop(sndcart w))) (sin(drop(sndcart w))) (fstcart w)`;
                   `F0:real^(3,1)finite_sum->real^3`] SMOOTH_MAP_ON_COMPOSE_OPEN) THEN
    ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    EXPAND_TAC "Wd" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; NS_PF_STATE_AM_LD_ROT];
    ALL_TAC] THEN
  REWRITE_TAC[ns_rot3] THEN MATCH_MP_TAC NS_PF_SB_SMOOTH_VECTOR3 THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  FIRST [MATCH_MP_TAC NS_PF_SB_SM_SUB; MATCH_MP_TAC NS_PF_SB_SM_ADD; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_STATE_AM_SM_COMPONENT] THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC NS_PF_SB_SM_MUL THEN ASM_SIMP_TAC[NS_PF_STATE_AM_SM_COMPONENT] THEN
  REWRITE_TAC[LIFT_NEG] THEN MATCH_MP_TAC SMOOTH_MAP_ON_NEG_OPEN THEN ASM_REWRITE_TAC[]);;

let NS_PF_STATE_AM_ROT3_INV = prove
 (`!cc ss (w:real^3). cc pow 2 + ss pow 2 = &1 ==> ns_rot3 cc ss (ns_rot3 cc (--ss) w) = w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_rot3; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN
  UNDISCH_TAC `cc pow 2 + ss pow 2 = &1` THEN CONV_TAC REAL_RING);;

let NS_PF_STATE_AM_CYL2CART_CMUL = prove
 (`!(x:real^3) a (c:real^3). ns_cyl2cart x (a % c) = a % ns_cyl2cart x c`,
  REWRITE_TAC[ns_cyl2cart; VECTOR_MUL_COMPONENT] THEN VECTOR_ARITH_TAC);;

let NS_PF_STATE_AM_TWOPI_CONTENT = prove
 (`content(interval[lift(&0),lift(&2 * pi)]) = &2 * pi`,
  SIMP_TAC[CONTENT_1; LIFT_DROP; REAL_LE_MUL; REAL_POS; PI_POS_LE] THEN REAL_ARITH_TAC);;

let NS_PF_STATE_AM_COS_HAS = prove
 (`((\t:real^1. lift(cos(drop t))) has_integral vec 0) (interval[lift(&0),lift(&2 * pi)]) /\
   ((\t:real^1. lift(sin(drop t))) has_integral vec 0) (interval[lift(&0),lift(&2 * pi)])`,
  CONJ_TAC THEN MATCH_MP_TAC HAS_INTEGRAL_EQ THENL
   [EXISTS_TAC `\s:real^1. lift(Re(Cx(&1) * cexp(ii * Cx(&1 * drop s))))`;
    EXISTS_TAC `\s:real^1. lift(Re(--ii * cexp(ii * Cx(&1 * drop s))))`] THEN
  (CONJ_TAC THENL
    [X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
     REWRITE_TAC[REAL_MUL_LID; CEXP_EULER; GSYM CX_COS; GSYM CX_SIN; COMPLEX_MUL_LID] THEN
     TRY(SUBGOAL_THEN `!a b. --ii * (Cx a + ii * Cx b) = Cx b - ii * Cx a` (fun th -> REWRITE_TAC[th]) THENL
         [REPEAT GEN_TAC THEN MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING; ALL_TAC]) THEN
     REWRITE_TAC[RE_ADD; RE_SUB; RE_CX; RE_MUL_II; IM_CX] THEN REAL_ARITH_TAC;
     MATCH_MP_TAC NS_PF_STATE_RE_ANGULAR_HAS THEN REWRITE_TAC[INTEGER_CLOSED] THEN REAL_ARITH_TAC]));;

let NS_PF_STATE_AM_ROT3_AVG = prove
 (`!w:real^3. ((\t:real^1. ns_rot3 (cos(drop t)) (--(sin(drop t))) w) has_integral
               ((&2 * pi) % (w$3 % basis 3))) (interval[lift(&0),lift(&2 * pi)])`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `(\t:real^1. ns_rot3 (cos(drop t)) (--(sin(drop t))) w) =
    (\t. ((\y:real^1. drop y % vector[(w:real^3)$1; w$2; &0]) o (\t. lift(cos(drop t)))) t +
         ((\y:real^1. drop y % vector[w$2; --(w$1); &0]) o (\t. lift(sin(drop t)))) t +
         (\t. w$3 % basis 3:real^3) t)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP] THEN GEN_TAC THEN
    REWRITE_TAC[ns_rot3; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT] THEN
    SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&2 * pi) % ((w:real^3)$3 % basis 3:real^3) =
                (\y:real^1. drop y % vector[w$1; w$2; &0]) (vec 0) +
                (\y:real^1. drop y % vector[w$2; --(w$1); &0]) (vec 0) +
                content(interval[lift(&0),lift(&2 * pi)]) % (w$3 % basis 3)` SUBST1_TAC THENL
   [REWRITE_TAC[DROP_VEC; VECTOR_MUL_LZERO; VECTOR_ADD_LID; NS_PF_STATE_AM_TWOPI_CONTENT]; ALL_TAC] THEN
  MATCH_MP_TAC HAS_INTEGRAL_ADD THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`\t:real^1. lift(cos(drop t))`; `vec 0:real^1`; `interval[lift(&0),lift(&2 * pi)]`;
                   `\y:real^1. drop y % (vector[(w:real^3)$1; w$2; &0]:real^3)`] HAS_INTEGRAL_LINEAR) THEN
    REWRITE_TAC[NS_PF_STATE_AM_COS_HAS; ETA_AX] THEN ANTS_TAC THENL
     [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC; REWRITE_TAC[]];
    MATCH_MP_TAC HAS_INTEGRAL_ADD THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`\t:real^1. lift(sin(drop t))`; `vec 0:real^1`; `interval[lift(&0),lift(&2 * pi)]`;
                     `\y:real^1. drop y % (vector[(w:real^3)$2; --(w$1); &0]:real^3)`] HAS_INTEGRAL_LINEAR) THEN
      REWRITE_TAC[NS_PF_STATE_AM_COS_HAS; ETA_AX] THEN ANTS_TAC THENL
       [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC; REWRITE_TAC[]];
      REWRITE_TAC[ETA_AX; HAS_INTEGRAL_CONST]]]);;

let NS_PF_STATE_AM_ROT_AXIS = prove
 (`!cc ss (z:real^(3,1)finite_sum).
     (fstcart z)$1 pow 2 + (fstcart z)$2 pow 2 = &0 ==> ns_rot cc ss z = z`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(fstcart (z:real^(3,1)finite_sum))$1 pow 2 = &0 /\ (fstcart z)$2 pow 2 = &0` MP_TAC THENL
   [MP_TAC(SPEC `(fstcart (z:real^(3,1)finite_sum))$1` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `(fstcart (z:real^(3,1)finite_sum))$2` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_POW_EQ_0; ARITH] THEN STRIP_TAC] THEN
  ONCE_REWRITE_TAC[PASTECART_EQ] THEN REWRITE_TAC[NS_PF_STATE_AM_ROT_FST; NS_PF_STATE_AM_ROT_SND] THEN
  ASM_REWRITE_TAC[ns_rot3; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN REAL_ARITH_TAC);;

let NS_PF_STATE_AM_GSLICE_INTEGRABLE = prove
 (`!h qb (F0:real^(3,1)finite_sum->real^3) (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_local_domain h qb) F0 /\ z IN ns_local_domain h qb
     ==> (\t. ns_rot3 (cos(drop t)) (--(sin(drop t))) (F0 (ns_rot (cos(drop t)) (sin(drop t)) z)))
           integrable_on interval[lift(&0),lift(&2 * pi)]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
  MP_TAC(ISPECL [`h:real`; `qb:real`; `F0:real^(3,1)finite_sum->real^3`] NS_PF_STATE_AM_GROT_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP SMOOTH_MAP_ON_CONTINUOUS) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\t:real^1. ns_rot3 (cos(drop t)) (--(sin(drop t))) ((F0:real^(3,1)finite_sum->real^3)
                  (ns_rot (cos(drop t)) (sin(drop t)) z))) =
    (\w:real^((3,1)finite_sum,1)finite_sum. ns_rot3 (cos(drop(sndcart w))) (--(sin(drop(sndcart w))))
          (F0 (ns_rot (cos(drop(sndcart w))) (sin(drop(sndcart w))) (fstcart w)))) o (\t. pastecart z t)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] CONTINUOUS_ON_SUBSET)) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; FSTCART_PASTECART]]);;

let NS_PF_STATE_AM_AMEAN_REP = prove
 (`!h qb (V:real^(3,1)finite_sum->real^2->real^3) (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_local_domain h qb) (ns_phys h V) /\
     z IN ns_local_domain h qb
     ==> ns_phys h (ns_amean V) z =
         inv(&2 * pi) %
         integral (interval[lift(&0),lift(&2 * pi)])
           (\t. ns_rot3 (cos(drop t)) (--(sin(drop t)))
                  (ns_phys h V (ns_rot (cos(drop t)) (sin(drop t)) z)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!t:real^1. (V:real^(3,1)finite_sum->real^2->real^3)
                             (ns_rot (cos(drop t)) (sin(drop t)) z) (ns_yph h (ns_mer z)) =
                           ns_phys h V (ns_rot (cos(drop t)) (sin(drop t)) z)` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ns_phys] THEN SIMP_TAC[NS_PF_STATE_MER_ROT; NS_PF_STATE_AM_COS_SIN]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [ns_phys] THEN REWRITE_TAC[ns_amean] THEN ASM_REWRITE_TAC[NS_PF_STATE_AM_ROT_FST] THEN
  ABBREV_TAC `F0 = ns_phys h (V:real^(3,1)finite_sum->real^2->real^3)` THEN
  SUBGOAL_THEN `&0 < &2 * pi` ASSUME_TAC THENL [MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `&0 < (fstcart (z:real^(3,1)finite_sum))$1 pow 2 + (fstcart z)$2 pow 2` THENL
   [SUBGOAL_THEN
     `!t:real^1. ns_cylc (ns_rot3 (cos(drop t)) (sin(drop t)) (fstcart z))
                         ((F0:real^(3,1)finite_sum->real^3) (ns_rot (cos(drop t)) (sin(drop t)) z)) =
                 ns_cylc (fstcart z) (ns_rot3 (cos(drop t)) (--(sin(drop t)))
                                       (F0 (ns_rot (cos(drop t)) (sin(drop t)) z)))`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`cos(drop t)`; `sin(drop t)`; `fstcart(z:real^(3,1)finite_sum)`;
                     `ns_rot3 (cos(drop t)) (--(sin(drop t)))
                        ((F0:real^(3,1)finite_sum->real^3) (ns_rot (cos(drop t)) (sin(drop t)) z))`]
             NS_PF_STATE_AM_CYLC_ROT3) THEN
      SIMP_TAC[NS_PF_STATE_AM_COS_SIN; NS_PF_STATE_AM_ROT3_INV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\t. ns_rot3 (cos(drop t)) (--(sin(drop t)))
                          ((F0:real^(3,1)finite_sum->real^3) (ns_rot (cos(drop t)) (sin(drop t)) z))`;
                   `interval[lift(&0),lift(&2 * pi)]`; `ns_cylc (fstcart(z:real^(3,1)finite_sum))`]
           INTEGRAL_LINEAR) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[NS_PF_STATE_AM_CYLC_LINEAR] THEN EXPAND_TAC "F0" THEN
      MATCH_MP_TAC NS_PF_STATE_AM_GSLICE_INTEGRABLE THEN MAP_EVERY EXISTS_TAC [`h:real`; `qb:real`] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[o_DEF] THEN DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[NS_PF_STATE_AM_CYL2CART_CMUL; NS_PF_STATE_AM_CYL2CART_CYLC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(fstcart (z:real^(3,1)finite_sum))$1 pow 2 + (fstcart z)$2 pow 2 = &0` ASSUME_TAC THENL
   [MP_TAC(SPEC `(fstcart (z:real^(3,1)finite_sum))$1` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `(fstcart (z:real^(3,1)finite_sum))$2` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_STATE_AM_ROT_AXIS] THEN
  SUBGOAL_THEN `!cc ss. ns_rot3 cc ss (fstcart (z:real^(3,1)finite_sum)) = fstcart z`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[GSYM NS_PF_STATE_AM_ROT_FST] THEN ASM_SIMP_TAC[NS_PF_STATE_AM_ROT_AXIS];
    ALL_TAC] THEN
  REWRITE_TAC[INTEGRAL_CONST; NS_PF_STATE_AM_TWOPI_CONTENT] THEN
  ASM_SIMP_TAC[NS_PF_STATE_AM_CYL2CART_CMUL; NS_PF_STATE_AM_CYL2CART_CYLC_AXIS] THEN
  MP_TAC(SPEC `(F0:real^(3,1)finite_sum->real^3) z` NS_PF_STATE_AM_ROT3_AVG) THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
  SUBGOAL_THEN `ns_cylc (fstcart (z:real^(3,1)finite_sum)) ((F0:real^(3,1)finite_sum->real^3) z)$3 =
                (F0 z)$3` SUBST1_TAC THENL [REWRITE_TAC[ns_cylc; VECTOR_3]; ALL_TAC] THEN
  REWRITE_TAC[VECTOR_MUL_ASSOC] THEN ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ; VECTOR_MUL_LID]);;

(* The smoothness half of NS_PF_TOOLS_AMEAN_FLAT.                            *)
let NS_PF_STATE_AM_SMOOTH = prove
 (`!h qb (V:real^(3,1)finite_sum->real^2->real^3).
    &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_local_domain h qb) (ns_phys h V)
    ==> smooth_map_on (ns_local_domain h qb) (ns_phys h (ns_amean V))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "sm"))) THEN
  ABBREV_TAC `G = \w:real^((3,1)finite_sum,1)finite_sum.
                    ns_rot3 (cos(drop(sndcart w))) (--(sin(drop(sndcart w))))
                      (ns_phys h (V:real^(3,1)finite_sum->real^2->real^3)
                         (ns_rot (cos(drop(sndcart w))) (sin(drop(sndcart w))) (fstcart w)))` THEN
  ABBREV_TAC `Wd = {w:real^((3,1)finite_sum,1)finite_sum | fstcart w IN ns_local_domain h qb}` THEN
  SUBGOAL_THEN `open(ns_local_domain h qb)` (LABEL_TAC "F1") THENL
   [ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN `open(Wd:real^((3,1)finite_sum,1)finite_sum->bool)` (LABEL_TAC "F2") THENL
   [EXPAND_TAC "Wd" THEN MATCH_MP_TAC NS_PF_STATE_AM_OPEN_FSTPRE THEN ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on Wd (G:real^((3,1)finite_sum,1)finite_sum->real^3)` (LABEL_TAC "F3") THENL
   [MAP_EVERY EXPAND_TAC ["Wd"; "G"] THEN MATCH_MP_TAC NS_PF_STATE_AM_GROT_SMOOTH THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ETA_AX] THEN USE_THEN "sm" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!w t. w IN ns_local_domain h qb /\ t IN interval[lift(&0),lift(&2 * pi)]
                      ==> pastecart w t IN (Wd:real^((3,1)finite_sum,1)finite_sum->bool)` (LABEL_TAC "F4") THENL
   [EXPAND_TAC "Wd" THEN REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART] THEN SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_local_domain h qb`; `Wd:real^((3,1)finite_sum,1)finite_sum->bool`;
                 `lift(&0)`; `lift(&2 * pi)`; `G:real^((3,1)finite_sum,1)finite_sum->real^3`]
         NS_PARAM_INTEGRAL_SMOOTH) THEN
  ANTS_TAC THENL
   [USE_THEN "F1" (fun t1 -> USE_THEN "F2" (fun t2 -> USE_THEN "F3" (fun t3 -> USE_THEN "F4" (fun t4 ->
      REWRITE_TAC[t1; t2; t3; t4]))));
    DISCH_THEN(LABEL_TAC "F5" o CONJUNCT1)] THEN
  SUBGOAL_THEN `!z. z IN ns_local_domain h qb
                ==> ns_phys h (ns_amean (V:real^(3,1)finite_sum->real^2->real^3)) z =
                    inv(&2 * pi) %
                    integral (interval[lift(&0),lift(&2 * pi)])
                      (\t. (G:real^((3,1)finite_sum,1)finite_sum->real^3) (pastecart z t))` (LABEL_TAC "rep") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "G" THEN REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
    MATCH_MP_TAC NS_PF_STATE_AM_AMEAN_REP THEN EXISTS_TAC `qb:real` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ETA_AX] THEN USE_THEN "sm" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_local_domain h qb)
                  (\z. inv(&2 * pi) % integral (interval[lift(&0),lift(&2 * pi)])
                                        (\t. (G:real^((3,1)finite_sum,1)finite_sum->real^3) (pastecart z t)))`
  (LABEL_TAC "F6") THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN USE_THEN "F1" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "F5" ACCEPT_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC `\z. inv(&2 * pi) % integral (interval[lift(&0),lift(&2 * pi)])
                                   (\t. (G:real^((3,1)finite_sum,1)finite_sum->real^3) (pastecart z t))` THEN
  USE_THEN "F1" (fun th -> REWRITE_TAC[th]) THEN USE_THEN "F6" (fun th -> REWRITE_TAC[th]) THEN
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN USE_THEN "rep" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Fragment r2: the physical residual of a state vanishes near the axis and *)
(* is smooth on the local domain; a uniform exponent for finitely many cut  *)
(* amplitudes.  NS_PF_STATE_WDOM .. NS_PF_STATE_WCLS_CUT_ALPHA are copied,   *)
(* renamed, from ns_pf_wavecurl_p91a.ml (NS_PF_WC_WDOM .. _WCLS_CUT_ALPHA).  *)
(* ========================================================================= *)

let NS_PF_STATE_WDOM = prove
 (`!(c:ns69ctx) (g:ns69geo) P lab p.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ (!lab v. &0 <= P lab v) /\
     p IN {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
               &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}
     ==> lab IN ns_labels c g /\ ns69g_n0 g <= ns_lband lab /\ p IN ns_cshell c /\
         p IN ns_Ecl c g lab /\ &1 <= ns_bS (ns_lband lab) * ns_shelld c p /\
         &0 <= sqrt(ns_shellw c p) * P lab (ns_vcoord c g lab (sndcart p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `\(lab:num#(int#int#int)#bool) (v:real). &1`;
                 `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_WDOM) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
  ASM_SIMP_TAC[SQRT_POS_LE]);;

let NS_PF_STATE_WDOM_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) P.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ (!lab v. &0 <= P lab v)
     ==> (!lab p. p IN {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                            &0 <= ns_vcoord c g lab (sndcart p) /\
                            ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}
                  ==> &1 <= ns_bS (ns_lband lab) * ns_shelld c p /\
                      &0 <= sqrt(ns_shellw c p) * P lab (ns_vcoord c g lab (sndcart p))) /\
         (!lab. &0 < ns_beps (ns69_h c) (ns_lband lab) /\ ns_beps (ns69_h c) (ns_lband lab) <= &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`;
                   `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_STATE_WDOM) THEN
    ASM_SIMP_TAC[];
    GEN_TAC THEN MATCH_MP_TAC NS_PF_CLASSES_BEPS THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN ASM_REWRITE_TAC[]]);;

let NS_PF_STATE_WCLS_ALPHA = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha beta (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ (!lab v. &0 <= P lab v) /\
     beta <= alpha /\ ns_wcls c g P alpha a
     ==> ns_wcls c g P beta a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wcls] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`]
    NS_PF_STATE_WDOM_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_ALPHA THEN EXISTS_TAC `alpha:real` THEN
  ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]);;

let NS_PF_STATE_WCLS_CUT_ALPHA = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha beta (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ (!lab v. &0 <= P lab v) /\
     beta <= alpha /\ ns_wcls_cut c g P alpha a
     ==> ns_wcls_cut c g P beta a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wcls_cut] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_STATE_WCLS_ALPHA THEN EXISTS_TAC `alpha:real` THEN ASM_REWRITE_TAC[]);;

(* Finitely many cut amplitudes, each in some class, share one exponent.    *)
let NS_PF_STATE_UNIFORM_ALPHA = prove
 (`!(c:ns69ctx) (g:ns69geo) P (Hs:int->bool)
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ (!lab v. &0 <= P lab v) /\ FINITE Hs /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ?beta. ns_wcls_cut c g P beta (\lab. f lab m i))
     ==> ?alpha. !m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g P alpha (\lab. f lab m i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(X_CHOOSE_TAC `B:int->num->real` o REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM]) THEN
  ASM_CASES_TAC `Hs:int->bool = {}` THENL [ASM_REWRITE_TAC[NOT_IN_EMPTY]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE {(B:int->num->real) m i | m IN Hs /\ i IN 1..3} /\
                ~({(B:int->num->real) m i | m IN Hs /\ i IN 1..3} = {})` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC FINITE_PRODUCT_DEPENDENT THEN ASM_REWRITE_TAC[FINITE_NUMSEG];
      REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_ELIM_THM] THEN
      FIRST_X_ASSUM(X_CHOOSE_TAC `m0:int` o REWRITE_RULE[GSYM MEMBER_NOT_EMPTY]) THEN
      MAP_EVERY EXISTS_TAC [`(B:int->num->real) m0 1`; `m0:int`; `1`] THEN
      ASM_REWRITE_TAC[IN_NUMSEG] THEN ARITH_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `inf {(B:int->num->real) m i | m IN Hs /\ i IN 1..3}` THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_STATE_WCLS_CUT_ALPHA THEN
  EXISTS_TAC `(B:int->num->real) m i` THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPEC `{(B:int->num->real) m i | m IN Hs /\ i IN 1..3}` INF_FINITE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN
  REWRITE_TAC[IN_ELIM_THM] THEN MAP_EVERY EXISTS_TAC [`m:int`; `i:num`] THEN
  ASM_REWRITE_TAC[IN_NUMSEG]);;

(* The base stress profiles vanish off the active region; the base flat     *)
(* error is the base residual on the axis.                                   *)
let NS_PF_STATE_BASE_AXIS_FACTS = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> (!z. drop(sndcart z) < &1 /\
              (ns_XX (ns69_h c) z < ns69_Xa c \/ ns69_Xb c < ns_XX (ns69_h c) z)
              ==> ns69_Tth c z = vec 0 /\ ns69_Tz c z = vec 0) /\
         (!z. drop(sndcart z) < &1 /\ fstcart z$1 pow 2 + fstcart z$2 pow 2 = &0
              ==> ns_residual (&1) (ns69_uB c) (ns69_pB c) z = ns69_EB c z)`,
  GEN_TAC THEN REWRITE_TAC[ns69_fixed; ns_base_field] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_uB c = (\z. ns_curl (ns69_AB c) z + ns69_BB c z)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns69_uB]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

(* The graph residual of fields that are locally independent of the torus  *)
(* variable is the ordinary residual.                                       *)
let NS_PF_STATE_GRES_ZFIELD = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^3) (P:real^(3,1)finite_sum->real^2->real^1)
    (A:real^(3,1)finite_sum->real^3) (B:real^(3,1)finite_sum->real^1) s z y.
     open s /\ z IN s /\ (!w y. w IN s ==> U w y = A w /\ P w y = B w)
     ==> ns_gresidual h U P z y = ns_residual (&1) A B z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. ns_gpartial h i (U:real^(3,1)finite_sum->real^2->real^3) z y = partial_derivative i A z`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_SB_GPARTIAL_LOCAL THEN EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. ns_gpartial h i (P:real^(3,1)finite_sum->real^2->real^1) z y = partial_derivative i B z`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_SB_GPARTIAL_LOCAL THEN EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. ns_gpartial h j (ns_gpartial h j (U:real^(3,1)finite_sum->real^2->real^3)) z y =
                    partial_derivative j (partial_derivative j A) z`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_SB_GPARTIAL_LOCAL THEN EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_SB_GPARTIAL_LOCAL THEN
    EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(U:real^(3,1)finite_sum->real^2->real^3) z y = A z` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_gresidual; ns_residual; ns_laplacian; ns_grad; VECTOR_MUL_LID]);;

(* The stress divergence vanishes where the stresses vanish nearby.         *)
let NS_PF_STATE_STRESS_ZERO = prove
 (`!(Tth:real^(3,1)finite_sum->real^1) (Tz:real^(3,1)finite_sum->real^1) s z.
     open s /\ z IN s /\ (!w. w IN s ==> Tth w = vec 0 /\ Tz w = vec 0)
     ==> ns_stress_div Tth Tz z = vec 0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!i. partial_derivative i (Tth:real^(3,1)finite_sum->real^1) z = vec 0 /\
                    partial_derivative i (Tz:real^(3,1)finite_sum->real^1) z = vec 0`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THEN
    (TRANS_TAC EQ_TRANS `partial_derivative i (\w:real^(3,1)finite_sum. vec 0:real^1) z` THEN
     CONJ_TAC THENL
      [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
       EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN ASM_SIMP_TAC[];
       REWRITE_TAC[PARTIAL_DERIVATIVE_CONST]]);
    ALL_TAC] THEN
  SUBGOAL_THEN `(Tth:real^(3,1)finite_sum->real^1) z = vec 0 /\ (Tz:real^(3,1)finite_sum->real^1) z = vec 0`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_stress_div; ns_radial_d; DROP_VEC] THEN
  REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_LID; REAL_ADD_RID; real_div; REAL_MUL_LZERO; REAL_NEG_0;
              VECTOR_MUL_LZERO; VECTOR_SUB_REFL]);;

(* ========================================================================= *)
(* Fragment r3: RES_SMOOTH.  Near the axis (X < Xa) the mean fields, the    *)
(* waves and the base stresses vanish, so the lifted state residual is the  *)
(* base residual minus the base flat error, which is the (zero) stress      *)
(* divergence off the axis and zero on it; off the axis the physical        *)
(* residual is smooth (RES_LIFT_SMOOTH).  Glued (NS_PF_SB_AXIS_GLUE), the   *)
(* physical residual is smooth on the local domain, hence so is its angular *)
(* mean (NS_PF_STATE_AM_SMOOTH); the wave field is smooth there by           *)
(* NS_PF_SB_WAVE_PHYS_SMOOTH with a uniform exponent.                        *)
(* ========================================================================= *)

(* The lifted state residual vanishes near the axis.                        *)
let NS_PF_STATE_RES_NEAR_AXIS = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm a1 b1 a2 b2 a3 b3 (z:real^(3,1)finite_sum) (y:real^2).
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     (!p. (fstcart p)$1 = &0 ==> Psi p = vec 0 /\ vth p = vec 0 /\ pm p = vec 0) /\
     ns_Mcls c (ns69g_n0 g) a1 b1 Psi /\ ns_Mcls c (ns69g_n0 g) a2 b2 vth /\ ns_Mcls c (ns69g_n0 g) a3 b3 pm /\
     z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2) /\ ns_XX (ns69_h c) z < ns69_Xa c
     ==> ns_st_res c g us Hs wpot wpr Psi vth pm z y = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN
   `(!m i. m IN (Hs:int->bool) /\ 1 <= i /\ i <= 3
           ==> ns_wcls_cut c g (ns_lenv c g us) (&0)
                 (\lab. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i)) /\
    (!m. m IN Hs ==> ns_wcls_cut c g (ns_lenv c g us) (&0)
                       (\lab. (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m))`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_st_regular c g us Hs wpot wpr Psi vth pm` THEN REWRITE_TAC[ns_st_regular] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `s = {w:real^(3,1)finite_sum | w IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2) /\
                                           ns_XX (ns69_h c) w < ns69_Xa c}` THEN
  SUBGOAL_THEN `open (s:real^(3,1)finite_sum->bool) /\ z IN s` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_DOM_XLT; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!w:real^(3,1)finite_sum. w IN s
                  ==> drop(sndcart w) < &1 /\ ns_qq (ns69_h c) w < ns_bQ (ns69g_n0 g) / &2 /\
                      ns_XX (ns69_h c) w < ns69_Xa c`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN SIMP_TAC[IN_ELIM_THM; ns_local_domain]; ALL_TAC] THEN
  (* the mean fields vanish on s *)
  SUBGOAL_THEN
   `!w y. w IN s ==> (Psi:real^(3,2)finite_sum->real^1) (pastecart (ns_mer w) y) = vec 0 /\
                     (vth:real^(3,2)finite_sum->real^1) (pastecart (ns_mer w) y) = vec 0 /\
                     (pm:real^(3,2)finite_sum->real^1) (pastecart (ns_mer w) y) = vec 0`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP th (ASSUME `(w:real^(3,1)finite_sum) IN s`)) THEN
                            ASSUME_TAC th) THEN
    STRIP_TAC THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_PF_SB_MEAN_ZERO THENL
     [MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `ns69g_n0 g`; `a1:real`; `b1:real`];
      MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `ns69g_n0 g`; `a2:real`; `b2:real`];
      MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `ns69g_n0 g`; `a3:real`; `b3:real`]] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  (* the lifted potential, velocity and pressure on s *)
  SUBGOAL_THEN `!w y. w IN s ==> ns_st_pot c g us Hs wpot Psi w y = ns69_AB c w` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_st_pot; ns_wave_pot] THEN
    SUBGOAL_THEN `ns_wave_field c g us Hs (ns_aexp (ns69_h c) - &1 / &2) wpot w y = vec 0` SUBST1_TAC THENL
     [MATCH_MP_TAC NS_PF_SB_WAVE_FIELD_ZERO THEN MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `&0`] THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[DROP_VEC; VECTOR_MUL_LZERO; VECTOR_ADD_RID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w y. w IN s ==> ns_st_vel c g us Hs wpot Psi vth w y = ns69_uB c w /\
                                 ns_st_pr c g us Hs wpr pm w y = ns69_pB c w`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [REWRITE_TAC[ns_st_vel] THEN
      MP_TAC(ISPECL [`ns69_h c`; `ns_st_pot c g us Hs wpot Psi`; `ns69_AB c`; `s:real^(3,1)finite_sum->bool`;
                     `w:real^(3,1)finite_sum`; `y:real^2`] NS_PF_SB_GCURL_LOCAL) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      ASM_SIMP_TAC[DROP_VEC; VECTOR_MUL_LZERO; VECTOR_ADD_RID; ns69_uB];
      REWRITE_TAC[ns_st_pr] THEN
      SUBGOAL_THEN `ns_wave_pr c g us Hs wpr w y = vec 0` SUBST1_TAC THENL
       [MATCH_MP_TAC NS_PF_SB_WAVE_PR_ZERO THEN MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `&0`] THEN
        ASM_SIMP_TAC[];
        ASM_SIMP_TAC[VECTOR_ADD_RID]]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_st_res] THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns_st_vel c g us Hs wpot Psi vth`; `ns_st_pr c g us Hs wpr pm`;
                 `ns69_uB c`; `ns69_pB c`; `s:real^(3,1)finite_sum->bool`; `z:real^(3,1)finite_sum`; `y:real^2`]
                NS_PF_STATE_GRES_ZFIELD) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_STATE_BASE_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_STATE_BASE_AXIS_FACTS) THEN
  SUBGOAL_THEN `drop(sndcart (z:real^(3,1)finite_sum)) < &1` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_CASES_TAC `&0 < fstcart (z:real^(3,1)finite_sum)$1 pow 2 + fstcart z$2 pow 2` THENL
   [ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `ns_stress_div (ns69_Tth c) (ns69_Tz c) z = vec 0` (fun th -> REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC NS_PF_STATE_STRESS_ZERO THEN EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
      ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term ((=) `ns69_Tth c`)) (concl th) &&
                                                     is_forall (concl th))) THEN
      ASM_SIMP_TAC[];
      VECTOR_ARITH_TAC];
    SUBGOAL_THEN `fstcart (z:real^(3,1)finite_sum)$1 pow 2 + fstcart z$2 pow 2 = &0` ASSUME_TAC THENL
     [MP_TAC(SPEC `fstcart (z:real^(3,1)finite_sum)$1` REAL_LE_POW_2) THEN
      MP_TAC(SPEC `fstcart (z:real^(3,1)finite_sum)$2` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[VECTOR_SUB_REFL]]]);;

(* The physical residual of a state is smooth on the local domain.         *)
let NS_PF_STATE_PHYS_RES_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm a1 b1 a2 b2 a3 b3.
     ns69_setup c g us /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
     (!p. (fstcart p)$1 = &0 ==> Psi p = vec 0 /\ vth p = vec 0 /\ pm p = vec 0) /\
     ns_Mcls c (ns69g_n0 g) a1 b1 Psi /\ ns_Mcls c (ns69g_n0 g) a2 b2 vth /\ ns_Mcls c (ns69g_n0 g) a3 b3 pm
     ==> smooth_map_on (ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2))
           (ns_phys (ns69_h c) (ns_st_res c g us Hs wpot wpr Psi vth pm))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MATCH_MP_TAC NS_PF_SB_AXIS_GLUE THEN EXISTS_TAC `ns69_Xa c` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_PHYS_ON_LIFT THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{w:real^((3,1)finite_sum,2)finite_sum | fstcart w IN ns_pfst_D c g}` THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM; ns_pfst_D; ns_pfst_qb; ns_local_domain] THEN
      MP_TAC(SPEC `ns69g_n0 g` NS_PF_POLAR_BQ_POS) THEN REAL_ARITH_TAC;
      MP_TAC(SPEC_ALL NS_PF_STATE_RES_LIFT_SMOOTH) THEN ASM_REWRITE_TAC[]];
    REWRITE_TAC[ns_phys] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_STATE_RES_NEAR_AXIS THEN
    MAP_EVERY EXISTS_TAC [`a1:real`; `b1:real`; `a2:real`; `b2:real`; `a3:real`; `b3:real`] THEN
    ASM_REWRITE_TAC[]]);;

let NS_PF_STATE_LENV_POS = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab v. &0 <= ns_lenv c g us lab v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_lenv] THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_EXP_POS_LE]);;

(* RES_SMOOTH, the result of this file.                                      *)
let NS_PF_STATE_RES_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
    (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1)
    (pm:real^(3,2)finite_sum->real^1)
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex).
    ns69_setup c g us /\
    ns_st_regular c g us Hs wpot wpr Psi vth pm /\
    (!p. (fstcart p)$1 = &0 ==> Psi p = vec 0 /\ vth p = vec 0 /\ pm p = vec 0) /\
    ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) (&9 / &10) Psi /\
    ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) (&9 / &10) vth /\
    ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) (&9 / &10) pm /\
    (!m i. m IN Hs /\ 1 <= i /\ i <= 3
           ==> ?beta. ns_wcls_cut c g (ns_lenv c g us) beta (\lab. f lab m i))
    ==> smooth_map_on (ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2))
          (ns_phys (ns69_h c)
             (\z y. ns_st_res c g us Hs wpot wpr Psi vth pm z y -
                    ns_amean (ns_st_res c g us Hs wpot wpr Psi vth pm) z y -
                    ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2) f z y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `FINITE (Hs:int->bool) /\ 1 <= ns69g_n0 g` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[ns_st_regular];
      UNDISCH_TAC `ns_geo_base c g` THEN REWRITE_TAC[ns_geo_base] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `open (ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`;
                 `ns_aexp (ns69_h c) - &1 / &2`; `&9 / &10`; `ns_aexp (ns69_h c)`; `&9 / &10`;
                 `&2 * ns_aexp (ns69_h c)`; `&9 / &10`] NS_PF_STATE_PHYS_RES_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns_bQ (ns69g_n0 g) / &2`; `ns_st_res c g us Hs wpot wpr Psi vth pm`]
                NS_PF_STATE_AM_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `Hs:int->bool`;
                 `f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`]
                NS_PF_STATE_UNIFORM_ALPHA) THEN
  ASM_REWRITE_TAC[NS_PF_STATE_LENV_POS] THEN DISCH_THEN(X_CHOOSE_TAC `alpha:real`) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `&2 * ns_aexp (ns69_h c) + &1 / &2`;
                 `ns_lenv c g us`; `alpha:real`;
                 `f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `ns_bQ (ns69g_n0 g) / &2`] NS_PF_SB_WAVE_PHYS_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ns_phys (ns69_h c)
      (\z y. ns_st_res c g us Hs wpot wpr Psi vth pm z y -
             ns_amean (ns_st_res c g us Hs wpot wpr Psi vth pm) z y -
             ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2) f z y) =
    (\z. ns_phys (ns69_h c) (ns_st_res c g us Hs wpot wpr Psi vth pm) z -
         ns_phys (ns69_h c) (ns_amean (ns_st_res c g us Hs wpot wpr Psi vth pm)) z -
         ns_phys (ns69_h c) (ns_wave_field c g us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2) f) z)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_phys]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[ETA_AX]);;

