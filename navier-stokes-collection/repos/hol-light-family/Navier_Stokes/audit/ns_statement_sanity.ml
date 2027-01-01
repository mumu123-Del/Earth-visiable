(* ========================================================================= *)
(* Unit ns_statement_sanity: sanity theorems that                          *)
(* test the statement definitions of ns_statement.ml and ns_spacetime.ml on *)
(* examples.  Positive examples: the zero solution and the Taylor-Green     *)
(* vortex (period 1) as exact smooth periodic solutions.  Negative          *)
(* examples: infinite energy, non-decaying data, a kink and a square-root   *)
(* singularity, a non-solution, the wrong pressure sign and the             *)
(* anti-viscous mode.  Meaning checks: blowup as t tends to 1, the support  *)
(* of the force of a blowup candidate, and the non-vacuity of the clause   *)
(* excluding global solutions in NS_THEOREM_1_1_FULL_STATEMENT.             *)
(* ========================================================================= *)

needs "src/ns_bridge.ml";;
needs "src/ns_smooth_elem.ml";;
needs "src/ns_thm11_full_impl.ml";;
needs "src/nsr_closure.ml";;

prioritize_real();;

type_invention_error := true;;

(* The Taylor-Green vortex with period 1 (wave number 2 pi), and its        *)
(* pressure.                                                                *)
let ns_tg_u = new_definition
 `ns_tg_u nu (x:real^3) (t:real) =
    exp(--(&8 * pi pow 2 * nu * t)) %
    vector[sin(&2 * pi * x$1) * cos(&2 * pi * x$2);
           --(cos(&2 * pi * x$1) * sin(&2 * pi * x$2));
           &0]:real^3`;;

let ns_tg_p = new_definition
 `ns_tg_p nu (x:real^3) (t:real) =
    exp(--(&16 * pi pow 2 * nu * t)) / &4 * (cos(&4 * pi * x$1) + cos(&4 * pi * x$2))`;;

(* ------------------------------------------------------------------------- *)
(* Generic tools: classical partials from one-variable derivatives, and     *)
(* their dependence on the field only on the closed half-space t >= 0.     *)
(* ------------------------------------------------------------------------- *)

let NS_SANITY_PARTIAL_TIME = prove
 (`!(g:real^3->real->real) x t d.
     &0 <= t /\ ((\s. g x s) has_real_derivative d) (atreal t)
     ==> ns_partial 0 g x t = d`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PARTIAL_UNIQUE THEN
  ASM_REWRITE_TAC[ns_has_partial] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN ASM_REWRITE_TAC[]);;

let NS_SANITY_PARTIAL_SPACE = prove
 (`!k (g:real^3->real->real) x t d.
     &0 <= t /\ ~(k = 0) /\
     ((\s. g (x + s % basis k) t) has_real_derivative d) (atreal (&0))
     ==> ns_partial k g x t = d`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PARTIAL_UNIQUE THEN
  ASM_REWRITE_TAC[ns_has_partial]);;

let NS_SANITY_PARTIAL_CONG = prove
 (`!k (g:real^3->real->real) h x t.
     &0 <= t /\ (!y s. &0 <= s ==> g y s = h y s)
     ==> ns_partial k g x t = ns_partial k h x t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_partial] THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; ns_has_partial] THEN X_GEN_TAC `d:real` THEN
  ASM_CASES_TAC `k = 0` THEN ASM_REWRITE_TAC[] THENL
   [EQ_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_WITHIN THENL
     [EXISTS_TAC `\s:real. (g:real^3->real->real) x s`;
      EXISTS_TAC `\s:real. (h:real^3->real->real) x s`] THEN
    EXISTS_TAC `&1` THEN ASM_REWRITE_TAC[IN_ELIM_THM; REAL_LT_01] THEN
    ASM_MESON_TAC[];
    SUBGOAL_THEN `(\s. (g:real^3->real->real) (x + s % basis k) t) =
                  (\s. h (x + s % basis k) t)` (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[]]);;

let NS_SANITY_PARTIAL_SPACE_CONG = prove
 (`!k (g:real^3->real->real) h x t.
     ~(k = 0) /\ (!y. g y t = h y t)
     ==> ns_partial k g x t = ns_partial k h x t`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ns_partial; ns_has_partial]);;

(* Coordinates along the lines x + s e_k, and under the unit shifts.       *)
let NS_SANITY_LINE = prove
 (`!(x:real^3) s.
     (x + s % basis 1)$1 = x$1 + s /\ (x + s % basis 1)$2 = x$2 /\
     (x + s % basis 1)$3 = x$3 /\
     (x + s % basis 2)$1 = x$1 /\ (x + s % basis 2)$2 = x$2 + s /\
     (x + s % basis 2)$3 = x$3 /\
     (x + s % basis 3)$1 = x$1 /\ (x + s % basis 3)$2 = x$2 /\
     (x + s % basis 3)$3 = x$3 + s`,
  SIMP_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; BASIS_COMPONENT;
           DIMINDEX_3; ARITH] THEN
  REAL_ARITH_TAC);;

let NS_SANITY_SHIFT = prove
 (`!(x:real^3).
     (x + basis 1)$1 = x$1 + &1 /\ (x + basis 1)$2 = x$2 /\
     (x + basis 1)$3 = x$3 /\
     (x + basis 2)$1 = x$1 /\ (x + basis 2)$2 = x$2 + &1 /\
     (x + basis 2)$3 = x$3 /\
     (x + basis 3)$1 = x$1 /\ (x + basis 3)$2 = x$2 /\
     (x + basis 3)$3 = x$3 + &1`,
  SIMP_TAC[VECTOR_ADD_COMPONENT; BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN
  REAL_ARITH_TAC);;

(* Tactics for goals !... &0 <= t ==> ns_partial k g x t = D with explicit *)
(* elementary g: reduce to a one-variable derivative and compute it with   *)
(* REAL_DIFF_TAC; ths unfolds g (and earlier partials, as conditional       *)
(* rewrites discharged by the assumption &0 <= t).                          *)
let NS_SANITY_DT_SPACE ths =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_SANITY_PARTIAL_SPACE THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  ASM_SIMP_TAC ths THEN
  REWRITE_TAC[NS_SANITY_LINE] THEN
  REAL_DIFF_TAC THEN
  REWRITE_TAC[REAL_ADD_RID; REAL_ADD_LID; REAL_MUL_LZERO; REAL_MUL_RZERO] THEN
  CONV_TAC REAL_RING;;

let NS_SANITY_DT_TIME ths =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_SANITY_PARTIAL_TIME THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC ths THEN
  REAL_DIFF_TAC THEN
  CONV_TAC REAL_RING;;


(* ------------------------------------------------------------------------- *)
(* The Taylor-Green vortex: components and classical partial derivatives.   *)
(* Abbreviations in the comments: e = exp(-8 pi^2 nu t), S1, C1 = sin, cos  *)
(* of 2 pi x1, and S2, C2 = sin, cos of 2 pi x2.                            *)
(* ------------------------------------------------------------------------- *)

let NS_TG_U_COMPONENTS = prove
 (`!nu (x:real^3) t.
     ns_tg_u nu x t$1 =
       exp(--(&8 * pi pow 2 * nu * t)) * sin(&2 * pi * x$1) * cos(&2 * pi * x$2) /\
     ns_tg_u nu x t$2 =
       --(exp(--(&8 * pi pow 2 * nu * t)) * cos(&2 * pi * x$1) * sin(&2 * pi * x$2)) /\
     ns_tg_u nu x t$3 = &0`,
  REWRITE_TAC[ns_tg_u; VECTOR_MUL_COMPONENT; VECTOR_3; REAL_MUL_RNEG; REAL_MUL_RZERO]);;

let NS_TG_U3_ZERO = prove
 (`!nu. (\(x:real^3) (t:real). ns_tg_u nu x t$3) = (\x t. &0)`,
  REWRITE_TAC[FUN_EQ_THM; NS_TG_U_COMPONENTS]);;

(* First partials of the first component e S1 C2.                           *)
let NS_TG_D0_U1 = prove
 (`!nu (x:real^3) t. &0 <= t
     ==> ns_partial 0 (\x t. ns_tg_u nu x t$1) x t =
         --(&8 * pi pow 2 * nu) * exp(--(&8 * pi pow 2 * nu * t)) *
         sin(&2 * pi * x$1) * cos(&2 * pi * x$2)`,
  NS_SANITY_DT_TIME [NS_TG_U_COMPONENTS]);;

let NS_TG_D1_U1 = prove
 (`!nu (x:real^3) t. &0 <= t
     ==> ns_partial 1 (\x t. ns_tg_u nu x t$1) x t =
         &2 * pi * exp(--(&8 * pi pow 2 * nu * t)) *
         cos(&2 * pi * x$1) * cos(&2 * pi * x$2)`,
  NS_SANITY_DT_SPACE [NS_TG_U_COMPONENTS]);;

let NS_TG_D2_U1 = prove
 (`!nu (x:real^3) t. &0 <= t
     ==> ns_partial 2 (\x t. ns_tg_u nu x t$1) x t =
         --(&2 * pi * exp(--(&8 * pi pow 2 * nu * t)) *
            sin(&2 * pi * x$1) * sin(&2 * pi * x$2))`,
  NS_SANITY_DT_SPACE [NS_TG_U_COMPONENTS]);;

let NS_TG_D3_U1 = prove
 (`!nu (x:real^3) t. &0 <= t
     ==> ns_partial 3 (\x t. ns_tg_u nu x t$1) x t = &0`,
  NS_SANITY_DT_SPACE [NS_TG_U_COMPONENTS]);;

(* First partials of the second component -e C1 S2.                         *)
let NS_TG_D0_U2 = prove
 (`!nu (x:real^3) t. &0 <= t
     ==> ns_partial 0 (\x t. ns_tg_u nu x t$2) x t =
         &8 * pi pow 2 * nu * exp(--(&8 * pi pow 2 * nu * t)) *
         cos(&2 * pi * x$1) * sin(&2 * pi * x$2)`,
  NS_SANITY_DT_TIME [NS_TG_U_COMPONENTS]);;

let NS_TG_D1_U2 = prove
 (`!nu (x:real^3) t. &0 <= t
     ==> ns_partial 1 (\x t. ns_tg_u nu x t$2) x t =
         &2 * pi * exp(--(&8 * pi pow 2 * nu * t)) *
         sin(&2 * pi * x$1) * sin(&2 * pi * x$2)`,
  NS_SANITY_DT_SPACE [NS_TG_U_COMPONENTS]);;

let NS_TG_D2_U2 = prove
 (`!nu (x:real^3) t. &0 <= t
     ==> ns_partial 2 (\x t. ns_tg_u nu x t$2) x t =
         --(&2 * pi * exp(--(&8 * pi pow 2 * nu * t)) *
            cos(&2 * pi * x$1) * cos(&2 * pi * x$2))`,
  NS_SANITY_DT_SPACE [NS_TG_U_COMPONENTS]);;

let NS_TG_D3_U2 = prove
 (`!nu (x:real^3) t. &0 <= t
     ==> ns_partial 3 (\x t. ns_tg_u nu x t$2) x t = &0`,
  NS_SANITY_DT_SPACE [NS_TG_U_COMPONENTS]);;

(* Second partials along the coordinate axes.                               *)
let NS_TG_D11_U1 = prove
 (`!nu (x:real^3) t. &0 <= t
     ==> ns_partial 1 (ns_partial 1 (\x t. ns_tg_u nu x t$1)) x t =
         --(&4 * pi pow 2 * exp(--(&8 * pi pow 2 * nu * t)) *
            sin(&2 * pi * x$1) * cos(&2 * pi * x$2))`,
  NS_SANITY_DT_SPACE [NS_TG_D1_U1]);;

let NS_TG_D22_U1 = prove
 (`!nu (x:real^3) t. &0 <= t
     ==> ns_partial 2 (ns_partial 2 (\x t. ns_tg_u nu x t$1)) x t =
         --(&4 * pi pow 2 * exp(--(&8 * pi pow 2 * nu * t)) *
            sin(&2 * pi * x$1) * cos(&2 * pi * x$2))`,
  NS_SANITY_DT_SPACE [NS_TG_D2_U1]);;

let NS_TG_D33_U1 = prove
 (`!nu (x:real^3) t. &0 <= t
     ==> ns_partial 3 (ns_partial 3 (\x t. ns_tg_u nu x t$1)) x t = &0`,
  NS_SANITY_DT_SPACE [NS_TG_D3_U1]);;

let NS_TG_D11_U2 = prove
 (`!nu (x:real^3) t. &0 <= t
     ==> ns_partial 1 (ns_partial 1 (\x t. ns_tg_u nu x t$2)) x t =
         &4 * pi pow 2 * exp(--(&8 * pi pow 2 * nu * t)) *
         cos(&2 * pi * x$1) * sin(&2 * pi * x$2)`,
  NS_SANITY_DT_SPACE [NS_TG_D1_U2]);;

let NS_TG_D22_U2 = prove
 (`!nu (x:real^3) t. &0 <= t
     ==> ns_partial 2 (ns_partial 2 (\x t. ns_tg_u nu x t$2)) x t =
         &4 * pi pow 2 * exp(--(&8 * pi pow 2 * nu * t)) *
         cos(&2 * pi * x$1) * sin(&2 * pi * x$2)`,
  NS_SANITY_DT_SPACE [NS_TG_D2_U2]);;

let NS_TG_D33_U2 = prove
 (`!nu (x:real^3) t. &0 <= t
     ==> ns_partial 3 (ns_partial 3 (\x t. ns_tg_u nu x t$2)) x t = &0`,
  NS_SANITY_DT_SPACE [NS_TG_D3_U2]);;

(* Spatial partials of the pressure.                                        *)
let NS_TG_DP1 = prove
 (`!nu (x:real^3) t. &0 <= t
     ==> ns_partial 1 (ns_tg_p nu) x t =
         --(pi * exp(--(&16 * pi pow 2 * nu * t)) * sin(&4 * pi * x$1))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_SANITY_PARTIAL_SPACE THEN
  ASM_REWRITE_TAC[ARITH_EQ; ns_tg_p; NS_SANITY_LINE] THEN
  REAL_DIFF_TAC THEN
  REWRITE_TAC[REAL_ADD_RID; REAL_ADD_LID; REAL_MUL_LZERO; REAL_MUL_RZERO] THEN
  CONV_TAC REAL_FIELD);;

let NS_TG_DP2 = prove
 (`!nu (x:real^3) t. &0 <= t
     ==> ns_partial 2 (ns_tg_p nu) x t =
         --(pi * exp(--(&16 * pi pow 2 * nu * t)) * sin(&4 * pi * x$2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_SANITY_PARTIAL_SPACE THEN
  ASM_REWRITE_TAC[ARITH_EQ; ns_tg_p; NS_SANITY_LINE] THEN
  REAL_DIFF_TAC THEN
  REWRITE_TAC[REAL_ADD_RID; REAL_ADD_LID; REAL_MUL_LZERO; REAL_MUL_RZERO] THEN
  CONV_TAC REAL_FIELD);;

let NS_TG_DP3 = prove
 (`!nu (x:real^3) t. &0 <= t ==> ns_partial 3 (ns_tg_p nu) x t = &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_SANITY_PARTIAL_SPACE THEN
  ASM_REWRITE_TAC[ARITH_EQ; ns_tg_p; NS_SANITY_LINE] THEN
  REAL_DIFF_TAC THEN
  REWRITE_TAC[REAL_ADD_RID; REAL_ADD_LID; REAL_MUL_LZERO; REAL_MUL_RZERO] THEN
  CONV_TAC REAL_FIELD);;


(* ------------------------------------------------------------------------- *)
(* The Taylor-Green vortex solves the formal equations with zero force.     *)
(* ------------------------------------------------------------------------- *)

let NS_TG_EXP_DOUBLE = prove
 (`!nu t. exp(--(&16 * pi pow 2 * nu * t)) = exp(--(&8 * pi pow 2 * nu * t)) pow 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[REAL_POW_2; GSYM REAL_EXP_ADD] THEN
  AP_TERM_TAC THEN REAL_ARITH_TAC);;

let NS_TG_SIN_DOUBLE = prove
 (`!a. sin(&4 * pi * a) = &2 * sin(&2 * pi * a) * cos(&2 * pi * a)`,
  GEN_TAC THEN REWRITE_TAC[GSYM SIN_DOUBLE] THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

let NS_TG_EQUATIONS = prove
 (`!nu. ns_equations nu (\x:real^3 t:real. vec 0:real^3) (ns_tg_u nu) (ns_tg_p nu)`,
  GEN_TAC THEN REWRITE_TAC[ns_equations] THEN
  MAP_EVERY X_GEN_TAC [`x:real^3`; `t:real`] THEN DISCH_TAC THEN
  REWRITE_TAC[FORALL_3; SUM_3; VEC_COMPONENT; NS_TG_U3_ZERO] THEN
  ASM_SIMP_TAC[NS_PARTIAL_ZERO; NS_PARTIAL2_ZERO;
               NS_TG_D0_U1; NS_TG_D1_U1; NS_TG_D2_U1; NS_TG_D3_U1;
               NS_TG_D0_U2; NS_TG_D1_U2; NS_TG_D2_U2; NS_TG_D3_U2;
               NS_TG_D11_U1; NS_TG_D22_U1; NS_TG_D33_U1;
               NS_TG_D11_U2; NS_TG_D22_U2; NS_TG_D33_U2;
               NS_TG_DP1; NS_TG_DP2; NS_TG_DP3] THEN
  REWRITE_TAC[NS_TG_U_COMPONENTS; NS_TG_EXP_DOUBLE; NS_TG_SIN_DOUBLE] THEN
  REPEAT CONJ_TAC THEN
  MP_TAC(SPEC `&2 * pi * (x:real^3)$1` SIN_CIRCLE) THEN
  MP_TAC(SPEC `&2 * pi * (x:real^3)$2` SIN_CIRCLE) THEN
  CONV_TAC REAL_RING);;


(* ------------------------------------------------------------------------- *)
(* Smoothness of elementary space-time expressions, in real-function form   *)
(* (smooth_map_on s (\x. lift(f x))), and a tactic that decomposes them.    *)
(* ------------------------------------------------------------------------- *)

let NS_SANITY_SM_CONST = prove
 (`!s c. smooth_map_on s (\x:real^M. lift c)`,
  REWRITE_TAC[SMOOTH_MAP_ON_CONST]);;

let NS_SANITY_SM_MUL = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x * g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`;
                 `\x:real^M. lift((g:real^M->real) x)`] SMOOTH_MAP_ON_LIFT_MUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_SANITY_SM_ADD = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x + g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`;
                 `\x:real^M. lift((g:real^M->real) x)`] SMOOTH_MAP_ON_LIFT_ADD) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_SANITY_SM_SUB = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x - g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`;
                 `\x:real^M. lift((g:real^M->real) x)`] SMOOTH_MAP_ON_LIFT_SUB) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_SANITY_SM_NEG = prove
 (`!s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(--(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`]
    SMOOTH_MAP_ON_LIFT_NEG) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_SANITY_SM_EXP = prove
 (`!s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(exp(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`]
    SMOOTH_MAP_ON_LIFT_EXP) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_SANITY_SM_SIN = prove
 (`!s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(sin(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`]
    SMOOTH_MAP_ON_LIFT_SIN) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_SANITY_SM_COS = prove
 (`!s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(cos(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`]
    SMOOTH_MAP_ON_LIFT_COS) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_SANITY_SM_TIME = prove
 (`!s. open s ==> smooth_map_on s (\z:real^(3,1)finite_sum. lift(drop(sndcart z)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
  MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`; `\z:real^(3,1)finite_sum. z`]
    SMOOTH_MAP_ON_SNDCART_OPEN) THEN
  ASM_REWRITE_TAC[SMOOTH_MAP_ON_ID; o_DEF]);;

let NS_SANITY_SM_SPACE = prove
 (`!s k. open s ==> smooth_map_on s (\z:real^(3,1)finite_sum. lift(fstcart z$k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`; `fstcart:real^(3,1)finite_sum->real^3`;
                 `k:num`] SMOOTH_MAP_ON_LIFT_COMPONENT) THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`; `\z:real^(3,1)finite_sum. z`]
    SMOOTH_MAP_ON_FSTCART_OPEN) THEN
  ASM_REWRITE_TAC[SMOOTH_MAP_ON_ID; o_DEF; ETA_AX]);;

let NS_SANITY_SMOOTH_TAC =
  REWRITE_TAC[real_div] THEN
  REPEAT(FIRST [MATCH_ACCEPT_TAC NS_SANITY_SM_CONST;
                MATCH_ACCEPT_TAC OPEN_UNIV;
                CONJ_TAC;
                MATCH_MP_TAC NS_SANITY_SM_TIME;
                MATCH_MP_TAC NS_SANITY_SM_SPACE;
                MATCH_MP_TAC NS_SANITY_SM_MUL;
                MATCH_MP_TAC NS_SANITY_SM_ADD;
                MATCH_MP_TAC NS_SANITY_SM_SUB;
                MATCH_MP_TAC NS_SANITY_SM_NEG;
                MATCH_MP_TAC NS_SANITY_SM_EXP;
                MATCH_MP_TAC NS_SANITY_SM_SIN;
                MATCH_MP_TAC NS_SANITY_SM_COS]);;

(* ------------------------------------------------------------------------- *)
(* The Taylor-Green fields are curried views of smooth space-time maps.     *)
(* ------------------------------------------------------------------------- *)

let NS_SANITY_SM_COMPONENTS = prove
 (`!f:real^(3,1)finite_sum->real^3.
     (!k. 1 <= k /\ k <= 3 ==> smooth_map_on (:real^(3,1)finite_sum) (\x. lift(f x$k)))
     ==> smooth_map_on (:real^(3,1)finite_sum) f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`(:real^(3,1)finite_sum)`; `f:real^(3,1)finite_sum->real^3`]
    SMOOTH_MAP_ON_COMPONENTWISE) THEN
  ASM_REWRITE_TAC[OPEN_UNIV; DIMINDEX_3]);;

let NS_TG_U_SPACETIME_SMOOTH = prove
 (`!nu. smooth_map_on (:real^(3,1)finite_sum)
          (\z. ns_tg_u nu (fstcart z) (drop(sndcart z)))`,
  GEN_TAC THEN MATCH_MP_TAC NS_SANITY_SM_COMPONENTS THEN
  REWRITE_TAC[FORALL_3; NS_TG_U_COMPONENTS] THEN
  NS_SANITY_SMOOTH_TAC);;

let NS_TG_U0_SPACETIME_SMOOTH = prove
 (`!nu. smooth_map_on (:real^(3,1)finite_sum)
          (\z. ns_tg_u nu (fstcart z) (&0))`,
  GEN_TAC THEN MATCH_MP_TAC NS_SANITY_SM_COMPONENTS THEN
  REWRITE_TAC[FORALL_3; NS_TG_U_COMPONENTS] THEN
  NS_SANITY_SMOOTH_TAC);;

let NS_TG_P_SPACETIME_SMOOTH = prove
 (`!nu. smooth_map_on (:real^(3,1)finite_sum)
          (\z. lift(ns_tg_p nu (fstcart z) (drop(sndcart z))))`,
  GEN_TAC THEN REWRITE_TAC[ns_tg_p] THEN NS_SANITY_SMOOTH_TAC);;

let NS_TG_SMOOTH_FIELD = prove
 (`!nu. ns_smooth_field (ns_tg_u nu)`,
  GEN_TAC THEN
  SUBGOAL_THEN `ns_tg_u nu =
                ns_curry (\z:real^(3,1)finite_sum. ns_tg_u nu (fstcart z) (drop(sndcart z)))`
    SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_curry; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_BRIDGE_SMOOTH_FIELD THEN
  EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
  REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV; NS_TG_U_SPACETIME_SMOOTH]);;

let NS_TG_SMOOTH_FIELD0 = prove
 (`!nu. ns_smooth_field (\x:real^3 t:real. ns_tg_u nu x (&0))`,
  GEN_TAC THEN
  SUBGOAL_THEN `(\x:real^3 t:real. ns_tg_u nu x (&0)) =
                ns_curry (\z:real^(3,1)finite_sum. ns_tg_u nu (fstcart z) (&0))`
    SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_curry; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_BRIDGE_SMOOTH_FIELD THEN
  EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
  REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV; NS_TG_U0_SPACETIME_SMOOTH]);;

let NS_TG_SMOOTH_P = prove
 (`!nu. ns_smooth (ns_tg_p nu)`,
  GEN_TAC THEN
  SUBGOAL_THEN `ns_tg_p nu =
                ns_curry_scalar
                  (\z:real^(3,1)finite_sum. lift(ns_tg_p nu (fstcart z) (drop(sndcart z))))`
    SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_curry_scalar; FSTCART_PASTECART; SNDCART_PASTECART;
                LIFT_DROP];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_BRIDGE_SMOOTH THEN
  EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
  REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV; NS_TG_P_SPACETIME_SMOOTH]);;


(* ------------------------------------------------------------------------- *)
(* The Taylor-Green vortex: initial field, periodicity, and test 3.          *)
(* ------------------------------------------------------------------------- *)

let NS_TG_INITIAL_FIELD = prove
 (`!nu. ns_initial_field (\x:real^3. ns_tg_u nu x (&0))`,
  GEN_TAC THEN REWRITE_TAC[ns_initial_field; NS_TG_SMOOTH_FIELD0] THEN
  X_GEN_TAC `x:real^3` THEN
  TRANS_TAC EQ_TRANS
    `sum(1..3) (\i. ns_partial i (\x:real^3 t:real. ns_tg_u nu x t$i) x (&0))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ_NUMSEG THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC NS_SANITY_PARTIAL_SPACE_CONG THEN
    REWRITE_TAC[] THEN ASM_ARITH_TAC;
    MP_TAC(SPEC `nu:real` NS_TG_EQUATIONS) THEN REWRITE_TAC[ns_equations] THEN
    DISCH_THEN(MP_TAC o SPECL [`x:real^3`; `&0`]) THEN REWRITE_TAC[REAL_LE_REFL] THEN
    MESON_TAC[]]);;

let NS_TG_TRIG_PERIODIC = prove
 (`!a. sin(&2 * pi * (a + &1)) = sin(&2 * pi * a) /\
       cos(&2 * pi * (a + &1)) = cos(&2 * pi * a) /\
       cos(&4 * pi * (a + &1)) = cos(&4 * pi * a)`,
  GEN_TAC THEN
  REWRITE_TAC[REAL_ARITH `&2 * pi * (a + &1) = &2 * pi * a + &2 * pi`;
              REAL_ARITH `&4 * pi * (a + &1) = (&4 * pi * a + &2 * pi) + &2 * pi`;
              SIN_PERIODIC; COS_PERIODIC]);;

let NS_TG_PERIODIC = prove
 (`!nu (x:real^3) t j.
     1 <= j /\ j <= 3
     ==> ns_tg_u nu (x + basis j) t = ns_tg_u nu x t /\
         ns_tg_p nu (x + basis j) t = ns_tg_p nu x t`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ARITH_RULE `1 <= j /\ j <= 3 <=> j = 1 \/ j = 2 \/ j = 3`] THEN
  STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_tg_u; ns_tg_p; NS_SANITY_SHIFT; NS_TG_TRIG_PERIODIC]);;

(* Test 3: the classical Taylor-Green vortex is a smooth, periodic,          *)
(* decaying solution of the formal equations with zero force, at every     *)
(* viscosity.                                                               *)
let NS_SANITY_TAYLOR_GREEN = prove
 (`!nu. ns_smooth_field (ns_tg_u nu) /\ ns_smooth (ns_tg_p nu) /\
        ns_equations nu (\x:real^3 t:real. vec 0:real^3) (ns_tg_u nu) (ns_tg_p nu) /\
        ns_initial_field (\x. ns_tg_u nu x (&0)) /\
        (!x t j. 1 <= j /\ j <= 3 ==> ns_tg_u nu (x + basis j) t = ns_tg_u nu x t /\
                                      ns_tg_p nu (x + basis j) t = ns_tg_p nu x t)`,
  GEN_TAC THEN
  REWRITE_TAC[NS_TG_SMOOTH_FIELD; NS_TG_SMOOTH_P; NS_TG_EQUATIONS; NS_TG_INITIAL_FIELD] THEN
  SIMP_TAC[NS_TG_PERIODIC]);;

(* ------------------------------------------------------------------------- *)
(* Tests 1, 2 and 12: the zero solution lies in the solution classes.        *)
(* ------------------------------------------------------------------------- *)

(* Test 1: the (C) solution class is non-empty for zero data and force.      *)
let NS_SANITY_ZERO_SOLVES_R3 = prove
 (`!nu. ?(u:real^3->real->real^3) (p:real^3->real->real).
      ns_smooth_field u /\ ns_smooth p /\ ns_equations nu (\x:real^3 t:real. vec 0:real^3) u p /\
      (!x. u x (&0) = vec 0) /\ ns_bounded_energy u`,
  GEN_TAC THEN
  MAP_EVERY EXISTS_TAC [`\x:real^3 t:real. vec 0:real^3`; `\x:real^3 t:real. &0`] THEN
  REWRITE_TAC[NS_ZERO_SOLUTION]);;

(* Test 2: the same for the solution clauses of (D).                         *)
let NS_SANITY_ZERO_SOLVES_PERIODIC = prove
 (`!nu. ?(u:real^3->real->real^3) (p:real^3->real->real).
      ns_smooth_field u /\ ns_smooth p /\ ns_equations nu (\x:real^3 t:real. vec 0:real^3) u p /\
      (!x. u x (&0) = vec 0) /\
      (!x t j. 1 <= j /\ j <= 3 /\ &0 <= t ==> u (x + basis j) t = u x t /\ p (x + basis j) t = p x t)`,
  GEN_TAC THEN
  MAP_EVERY EXISTS_TAC [`\x:real^3 t:real. vec 0:real^3`; `\x:real^3 t:real. &0`] THEN
  REWRITE_TAC[NS_ZERO_SOLUTION]);;

(* Test 12: for the zero force the clause excluding global solutions in      *)
(* NS_THEOREM_1_1_FULL_STATEMENT fails, so that clause has content.         *)
let NS_SANITY_FULL_NOT_VACUOUS = prove
 (`!nu. ?(v:real^3->real->real^3) (q:real^3->real->real).
      ns_smooth_field v /\ ns_smooth q /\
      ns_equations nu (ns_curry (\z:real^(3,1)finite_sum. vec 0:real^3)) v q /\
      (!x. v x (&0) = vec 0) /\ ns_bounded_energy v`,
  GEN_TAC THEN
  MAP_EVERY EXISTS_TAC [`\x:real^3 t:real. vec 0:real^3`; `\x:real^3 t:real. &0`] THEN
  REWRITE_TAC[ns_curry; NS_ZERO_SOLUTION]);;


(* ------------------------------------------------------------------------- *)
(* Tests 4 and 5: the signs of the pressure and of the viscous term.         *)
(* ------------------------------------------------------------------------- *)

let NS_TG_DP1_NEG = prove
 (`!nu (x:real^3) t. &0 <= t
     ==> ns_partial 1 (\x t. --(ns_tg_p nu x t)) x t =
         pi * exp(--(&16 * pi pow 2 * nu * t)) * sin(&4 * pi * x$1)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_SANITY_PARTIAL_SPACE THEN
  ASM_REWRITE_TAC[ARITH_EQ; ns_tg_p; NS_SANITY_LINE] THEN
  REAL_DIFF_TAC THEN
  REWRITE_TAC[REAL_ADD_RID; REAL_ADD_LID; REAL_MUL_LZERO; REAL_MUL_RZERO] THEN
  CONV_TAC REAL_FIELD);;

(* Test 4: with the pressure sign reversed, the vortex is no solution.       *)
let NS_SANITY_TG_WRONG_PRESSURE = prove
 (`!nu. ~ns_equations nu (\x:real^3 t:real. vec 0:real^3) (ns_tg_u nu) (\x t. --(ns_tg_p nu x t))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `ns_partial 1 (ns_tg_p nu) (vector[&1 / &8; &0; &0]:real^3) (&0) =
    ns_partial 1 (\x t. --(ns_tg_p nu x t)) (vector[&1 / &8; &0; &0]:real^3) (&0)`
  MP_TAC THENL
   [MP_TAC(SPEC `nu:real` NS_TG_EQUATIONS) THEN
    UNDISCH_TAC `ns_equations nu (\x:real^3 t:real. vec 0:real^3) (ns_tg_u nu)
                   (\x t. --(ns_tg_p nu x t))` THEN
    REWRITE_TAC[ns_equations] THEN
    DISCH_THEN(MP_TAC o SPECL [`vector[&1 / &8; &0; &0]:real^3`; `&0`]) THEN
    REWRITE_TAC[REAL_LE_REFL] THEN
    DISCH_THEN(MP_TAC o SPEC `1` o CONJUNCT1) THEN REWRITE_TAC[ARITH] THEN DISCH_TAC THEN
    DISCH_THEN(MP_TAC o SPECL [`vector[&1 / &8; &0; &0]:real^3`; `&0`]) THEN
    REWRITE_TAC[REAL_LE_REFL] THEN
    DISCH_THEN(MP_TAC o SPEC `1` o CONJUNCT1) THEN REWRITE_TAC[ARITH] THEN
    POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SIMP_TAC[NS_TG_DP1; NS_TG_DP1_NEG; REAL_LE_REFL] THEN
  REWRITE_TAC[VECTOR_3; REAL_MUL_RZERO; REAL_NEG_0; REAL_EXP_0] THEN
  REWRITE_TAC[REAL_ARITH `&4 * pi * &1 / &8 = pi / &2`; SIN_PI2] THEN
  MP_TAC PI_POS THEN REAL_ARITH_TAC);;

(* Test 5: the growing mode (viscosity reversed) is no solution.             *)
let NS_SANITY_TG_ANTIVISCOUS = prove
 (`!nu. ~(nu = &0)
        ==> ~ns_equations nu (\x:real^3 t:real. vec 0:real^3) (ns_tg_u (--nu)) (ns_tg_p (--nu))`,
  GEN_TAC THEN DISCH_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `nu * sum(1..3) (\j. ns_partial j (ns_partial j (\x t. ns_tg_u (--nu) x t$1))
                          (vector[&1 / &4; &0; &0]:real^3) (&0)) =
    --nu * sum(1..3) (\j. ns_partial j (ns_partial j (\x t. ns_tg_u (--nu) x t$1))
                          (vector[&1 / &4; &0; &0]:real^3) (&0))`
  MP_TAC THENL
   [MP_TAC(SPEC `--nu:real` NS_TG_EQUATIONS) THEN
    UNDISCH_TAC `ns_equations nu (\x:real^3 t:real. vec 0:real^3) (ns_tg_u (--nu))
                   (ns_tg_p (--nu))` THEN
    REWRITE_TAC[ns_equations] THEN
    DISCH_THEN(MP_TAC o SPECL [`vector[&1 / &4; &0; &0]:real^3`; `&0`]) THEN
    REWRITE_TAC[REAL_LE_REFL] THEN
    DISCH_THEN(MP_TAC o SPEC `1` o CONJUNCT1) THEN REWRITE_TAC[ARITH] THEN DISCH_TAC THEN
    DISCH_THEN(MP_TAC o SPECL [`vector[&1 / &4; &0; &0]:real^3`; `&0`]) THEN
    REWRITE_TAC[REAL_LE_REFL] THEN
    DISCH_THEN(MP_TAC o SPEC `1` o CONJUNCT1) THEN REWRITE_TAC[ARITH] THEN
    POP_ASSUM MP_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[SUM_3] THEN
  SIMP_TAC[NS_TG_D11_U1; NS_TG_D22_U1; NS_TG_D33_U1; REAL_LE_REFL] THEN
  REWRITE_TAC[VECTOR_3; REAL_MUL_RZERO; REAL_NEG_0; REAL_EXP_0; COS_0] THEN
  REWRITE_TAC[REAL_ARITH `&2 * pi * &1 / &4 = pi / &2`; SIN_PI2] THEN
  MP_TAC(MATCH_MP REAL_LT_IMP_NZ PI_POS) THEN
  UNDISCH_TAC `~(nu = &0)` THEN CONV_TAC REAL_RING);;


(* ------------------------------------------------------------------------- *)
(* Tests 6 and 7: energy and decay conditions reject constant fields.        *)
(* ------------------------------------------------------------------------- *)

(* Test 6: a constant field has infinite energy.                             *)
let NS_SANITY_ENERGY_TEETH = prove
 (`~ns_bounded_energy (\x:real^3 t:real. basis 1:real^3)`,
  REWRITE_TAC[ns_bounded_energy; NOT_EXISTS_THM] THEN X_GEN_TAC `C:real` THEN
  DISCH_THEN(MP_TAC o SPEC `&0`) THEN
  SIMP_TAC[REAL_LE_REFL; NORM_BASIS; DIMINDEX_3; ARITH; REAL_POW_ONE; LIFT_NUM] THEN
  REWRITE_TAC[INTEGRABLE_ON_CONST; NOT_MEASURABLE_UNIV; VEC_EQ; ARITH_EQ]);;

(* Test 7: the decay conditions (4), (5) and (9) reject non-decaying data.   *)
let NS_SANITY_DECAY_TEETH = prove
 (`~ns_initial_decay (\x:real^3. basis 1:real^3) /\
   ~ns_force_decay (\x:real^3 t:real. basis 1:real^3) /\
   ~ns_force_decay_periodic (\x:real^3 t:real. basis 1:real^3)`,
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ns_initial_decay] THEN
    DISCH_THEN(MP_TAC o SPECL [`1`; `[]:num list`; `1`]) THEN
    REWRITE_TAC[ALL; ns_iter_partial; ARITH] THEN
    DISCH_THEN(X_CHOOSE_THEN `C:real` (MP_TAC o SPEC `abs C % basis 1:real^3`)) THEN
    SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH; NORM_MUL; NORM_BASIS; REAL_ABS_ABS;
             REAL_MUL_RID; REAL_ABS_NUM; REAL_POW_1;
             REAL_LE_RDIV_EQ; REAL_ARITH `&0 < &1 + abs C`] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[ns_force_decay] THEN
    DISCH_THEN(MP_TAC o SPECL [`1`; `[]:num list`; `1`]) THEN
    REWRITE_TAC[ALL; ns_iter_partial; ARITH] THEN
    DISCH_THEN(X_CHOOSE_THEN `C:real` (MP_TAC o SPECL [`vec 0:real^3`; `abs C`])) THEN
    SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH; NORM_0; REAL_ABS_POS;
             REAL_ABS_NUM; REAL_POW_1; REAL_ADD_LID;
             REAL_LE_RDIV_EQ; REAL_ARITH `&0 < &1 + abs C`] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[ns_force_decay_periodic] THEN
    DISCH_THEN(MP_TAC o SPECL [`1`; `[]:num list`; `1`]) THEN
    REWRITE_TAC[ALL; ns_iter_partial; ARITH] THEN
    DISCH_THEN(X_CHOOSE_THEN `C:real` (MP_TAC o SPEC `abs C`)) THEN
    SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH; REAL_ABS_POS; REAL_ABS_ABS;
             REAL_ABS_NUM; REAL_POW_1;
             REAL_LE_RDIV_EQ; REAL_ARITH `&0 < &1 + abs C`] THEN
    REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Test 8: smoothness rejects a kink in space and a square-root              *)
(* singularity at t = 0 (one-sided time derivative), and accepts t.         *)
(* ------------------------------------------------------------------------- *)

let NS_SANITY_TRIVIAL_LIMIT_LEFT = prove
 (`~trivial_limit (atreal (&0) within {s | s <= &0})`,
  MP_TAC(ISPECL [`{s:real | s <= &0}`; `&0`] TRIVIAL_LIMIT_WITHIN_REALINTERVAL) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; is_realinterval] THEN REAL_ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING] THEN
    DISCH_THEN(MP_TAC o SPEC `--(&1)`) THEN REAL_ARITH_TAC]);;

let NS_SANITY_ABS_NOT_DIFFERENTIABLE = prove
 (`!d. ~(((\s. abs s) has_real_derivative d) (atreal (&0)))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `d = &1` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_REAL_DERIVATIVE_UNIQUE_WITHIN THEN
    MAP_EVERY EXISTS_TAC [`\s:real. s`; `{s:real | &0 <= s}`; `&0`] THEN
    SIMP_TAC[NS_TRIVIAL_LIMIT_HALFLINE; REAL_LE_REFL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_WITHIN THEN
      MAP_EVERY EXISTS_TAC [`\s:real. abs s`; `&1`] THEN
      ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_ATREAL_WITHIN; IN_ELIM_THM; REAL_LT_01;
                   REAL_LE_REFL] THEN
      REAL_ARITH_TAC;
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      REWRITE_TAC[HAS_REAL_DERIVATIVE_ID]];
    ALL_TAC] THEN
  SUBGOAL_THEN `d = --(&1)` MP_TAC THENL
   [MATCH_MP_TAC NS_REAL_DERIVATIVE_UNIQUE_WITHIN THEN
    MAP_EVERY EXISTS_TAC [`\s:real. --s`; `{s:real | s <= &0}`; `&0`] THEN
    REWRITE_TAC[NS_SANITY_TRIVIAL_LIMIT_LEFT] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_WITHIN THEN
      MAP_EVERY EXISTS_TAC [`\s:real. abs s`; `&1`] THEN
      ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_ATREAL_WITHIN; IN_ELIM_THM; REAL_LT_01;
                   REAL_LE_REFL] THEN
      REAL_ARITH_TAC;
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_NEG THEN
      REWRITE_TAC[HAS_REAL_DERIVATIVE_ID]];
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

let NS_SANITY_SQRT_NOT_DIFFERENTIABLE = prove
 (`!d. ~(((\s. sqrt s) has_real_derivative d) (atreal (&0) within {s | &0 <= s}))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(((\s. sqrt s) o (\s:real. s pow 2)) has_real_derivative d * &0)
      (atreal (&0) within {s | &0 <= s})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_DIFF_CHAIN_WITHIN THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
      REAL_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC;
      CONV_TAC(ONCE_DEPTH_CONV BETA_CONV) THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_WITHIN_SUBSET THEN
      EXISTS_TAC `{s:real | &0 <= s}` THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; REAL_LE_POW_2]];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\s:real. s) has_real_derivative d * &0) (atreal (&0) within {s | &0 <= s})`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_WITHIN THEN
    MAP_EVERY EXISTS_TAC [`(\s. sqrt s) o (\s:real. s pow 2)`; `&1`] THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; REAL_LT_01; REAL_LE_REFL; o_THM; POW_2_SQRT_ABS] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `d * &0 = &1` MP_TAC THENL
   [MATCH_MP_TAC NS_REAL_DERIVATIVE_UNIQUE_WITHIN THEN
    MAP_EVERY EXISTS_TAC [`\s:real. s`; `{s:real | &0 <= s}`; `&0`] THEN
    ASM_SIMP_TAC[NS_TRIVIAL_LIMIT_HALFLINE; REAL_LE_REFL] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_ID];
    REAL_ARITH_TAC]);;

let NS_SANITY_SMOOTH_TEETH = prove
 (`~ns_smooth (\x:real^3 t:real. abs(x$1)) /\ ~ns_smooth (\x:real^3 t:real. sqrt t) /\
   ns_smooth (\x:real^3 t:real. t)`,
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ns_smooth] THEN
    DISCH_THEN(MP_TAC o SPEC `[]:num list`) THEN
    REWRITE_TAC[ALL; ns_iter_partial] THEN
    DISCH_THEN(MP_TAC o SPECL [`1`; `vec 0:real^3`; `&0`] o CONJUNCT2) THEN
    REWRITE_TAC[ARITH; REAL_LE_REFL; ns_has_partial; NS_SANITY_LINE; VEC_COMPONENT;
                REAL_ADD_LID; NS_SANITY_ABS_NOT_DIFFERENTIABLE];
    REWRITE_TAC[ns_smooth] THEN
    DISCH_THEN(MP_TAC o SPEC `[]:num list`) THEN
    REWRITE_TAC[ALL; ns_iter_partial] THEN
    DISCH_THEN(MP_TAC o SPECL [`0`; `vec 0:real^3`; `&0`] o CONJUNCT2) THEN
    REWRITE_TAC[ARITH; REAL_LE_REFL; ns_has_partial; NS_SANITY_SQRT_NOT_DIFFERENTIABLE];
    SUBGOAL_THEN `(\x:real^3 t:real. t) =
                  ns_curry_scalar (\z:real^(3,1)finite_sum. sndcart z)`
      SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_curry_scalar; SNDCART_PASTECART; LIFT_DROP];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_BRIDGE_SMOOTH THEN EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
    REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN
    MP_TAC(SPEC `(:real^(3,1)finite_sum)` NS_SANITY_SM_TIME) THEN
    REWRITE_TAC[OPEN_UNIV; LIFT_DROP]]);;

(* ------------------------------------------------------------------------- *)
(* Test 9: a non-solution (u = t e1, zero pressure, zero force).             *)
(* ------------------------------------------------------------------------- *)

let NS_SANITY_T_DT = prove
 (`!(x:real^3) t. &0 <= t ==> ns_partial 0 (\x:real^3 t:real. t) x t = &1`,
  NS_SANITY_DT_TIME []);;

let NS_SANITY_T_DX = prove
 (`!j (x:real^3) t. &0 <= t /\ ~(j = 0) ==> ns_partial j (\x:real^3 t:real. t) x t = &0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_SANITY_PARTIAL_SPACE THEN
  ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST]);;

let NS_SANITY_T_DXX = prove
 (`!j (x:real^3) t. &0 <= t /\ ~(j = 0)
       ==> ns_partial j (ns_partial j (\x:real^3 t:real. t)) x t = &0`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS `ns_partial j (\x:real^3 t:real. &0) x t` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_SANITY_PARTIAL_CONG THEN ASM_SIMP_TAC[NS_SANITY_T_DX];
    ASM_SIMP_TAC[NS_PARTIAL_ZERO]]);;

let NS_SANITY_EQUATIONS_TEETH = prove
 (`!nu. ~ns_equations nu (\x:real^3 t:real. vec 0:real^3) (\x t. t % basis 1) (\x t. &0)`,
  GEN_TAC THEN REWRITE_TAC[ns_equations] THEN
  DISCH_THEN(MP_TAC o SPECL [`vec 0:real^3`; `&0`]) THEN
  REWRITE_TAC[REAL_LE_REFL] THEN
  DISCH_THEN(MP_TAC o SPEC `1` o CONJUNCT1) THEN
  SIMP_TAC[ARITH; VECTOR_MUL_COMPONENT; BASIS_COMPONENT; DIMINDEX_3; VEC_COMPONENT;
           REAL_MUL_RID; REAL_MUL_LZERO; SUM_0] THEN
  SIMP_TAC[SUM_3; NS_SANITY_T_DT; NS_SANITY_T_DXX; NS_PARTIAL_ZERO; REAL_LE_REFL; ARITH] THEN
  REAL_ARITH_TAC);;


(* ------------------------------------------------------------------------- *)
(* Tests 10 and 11: meaning of the blowup candidate interface.               *)
(* ------------------------------------------------------------------------- *)

(* Test 10: unboundedness on t < 1 means blowup as t tends to 1, since       *)
(* the velocity is continuous on the compact set K x [t0, s] and vanishes  *)
(* for t <= t0 and outside K.                                               *)
let NS_SANITY_BLOWUP_MEANING = prove
 (`!nu (u:real^(3,1)finite_sum->real^3) p f K. ns_blowup_candidate nu u p f K
      ==> !M s. s < &1 ==> ?x t. s < t /\ t < &1 /\ M < norm(u(pastecart x (lift t)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_blowup_candidate] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`M:real`; `s:real`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`u:real^(3,1)finite_sum->real^3`;
                 `(K:real^3->bool) PCROSS interval[lift t0,lift s]`]
    CONTINUOUS_COMPACT_NORM_BOUND) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[COMPACT_PCROSS; COMPACT_INTERVAL] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[SUBSET; FORALL_PASTECART; PASTECART_IN_PCROSS; IN_INTERVAL_1;
                  IN_ELIM_THM; SNDCART_PASTECART; LIFT_DROP] THEN
      ASM_REAL_ARITH_TAC];
    DISCH_THEN(X_CHOOSE_THEN `b:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "b")))] THEN
  SUBGOAL_THEN
   `?z:real^(3,1)finite_sum. drop(sndcart z) < &1 /\
                             max (abs M + &1) b < norm((u:real^(3,1)finite_sum->real^3) z)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `~bounded (IMAGE (u:real^(3,1)finite_sum->real^3)
                                 {z | drop(sndcart z) < &1})` THEN
    REWRITE_TAC[bounded; FORALL_IN_IMAGE; IN_ELIM_THM; NOT_EXISTS_THM] THEN
    DISCH_THEN(MP_TAC o SPEC `max (abs M + &1) b`) THEN
    REWRITE_TAC[NOT_FORALL_THM; NOT_IMP; REAL_NOT_LE] THEN MESON_TAC[];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`fstcart(z:real^(3,1)finite_sum)`; `drop(sndcart(z:real^(3,1)finite_sum))`] THEN
  REWRITE_TAC[LIFT_DROP; PASTECART_FST_SND] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    UNDISCH_TAC `max (abs M + &1) b < norm((u:real^(3,1)finite_sum->real^3) z)` THEN
    REAL_ARITH_TAC] THEN
  REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
  ASM_CASES_TAC `drop(sndcart(z:real^(3,1)finite_sum)) <= t0 \/ ~(fstcart z IN K)` THENL
   [SUBGOAL_THEN `(u:real^(3,1)finite_sum->real^3) z = vec 0` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `max (abs M + &1) b < norm((u:real^(3,1)finite_sum->real^3) z)` THEN
    ASM_REWRITE_TAC[NORM_0] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o REWRITE_RULE[DE_MORGAN_THM; REAL_NOT_LE]) THEN
  SUBGOAL_THEN `norm((u:real^(3,1)finite_sum->real^3)
                  (pastecart (fstcart z) (sndcart z))) <= b` MP_TAC THENL
   [REMOVE_THEN "b" MATCH_MP_TAC THEN
    REWRITE_TAC[PASTECART_IN_PCROSS; IN_INTERVAL_1; LIFT_DROP] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[PASTECART_FST_SND] THEN
    UNDISCH_TAC `max (abs M + &1) b < norm((u:real^(3,1)finite_sum->real^3) z)` THEN
    REAL_ARITH_TAC]);;

(* Test 11: the force of a candidate vanishes for t <= t1 with t1 > 0,       *)
(* so it lies in C_c^oo(R^3 x (0,oo)): on the open set t < min(t0,1) the   *)
(* velocity and the pressure vanish, hence so does the residual.           *)
let NS_SANITY_OPEN_TIME_LT = prove
 (`!a. open {z:real^(3,1)finite_sum | drop(sndcart z) < a}`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`sndcart:real^(3,1)finite_sum->real^1`; `{y:real^1 | y$1 < a}`]
    CONTINUOUS_OPEN_PREIMAGE_UNIV) THEN
  REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; IN_ELIM_THM; drop] THEN
  DISCH_THEN MATCH_MP_TAC THEN MESON_TAC[LINEAR_CONTINUOUS_AT; LINEAR_SNDCART]);;

let NS_SANITY_RESIDUAL_VANISH = prove
 (`!nu (u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1) w z.
     open w /\ z IN w /\ (!y. y IN w ==> u y = vec 0 /\ p y = vec 0)
     ==> ns_residual nu u p z = vec 0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!l. iterated_partial l (u:real^(3,1)finite_sum->real^3) z = vec 0`
    (LABEL_TAC "iu") THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`l:num list`; `u:real^(3,1)finite_sum->real^3`;
                   `w:real^(3,1)finite_sum->bool`] ITERATED_PARTIAL_VANISH_OPEN) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!l. iterated_partial l (p:real^(3,1)finite_sum->real^1) z = vec 0`
    (LABEL_TAC "ip") THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`l:num list`; `p:real^(3,1)finite_sum->real^1`;
                   `w:real^(3,1)finite_sum->bool`] ITERATED_PARTIAL_VANISH_OPEN) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(u:real^(3,1)finite_sum->real^3) z = vec 0 /\
    (!i. partial_derivative i (u:real^(3,1)finite_sum->real^3) z = vec 0) /\
    (!i j. partial_derivative i (partial_derivative j
             (u:real^(3,1)finite_sum->real^3)) z = vec 0) /\
    (!i. partial_derivative i (p:real^(3,1)finite_sum->real^1) z = vec 0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT GEN_TAC THENL
     [USE_THEN "iu" (MP_TAC o SPEC `[]:num list`);
      USE_THEN "iu" (MP_TAC o SPEC `[i:num]`);
      USE_THEN "iu" (MP_TAC o SPEC `[i:num; j]`);
      USE_THEN "ip" (MP_TAC o SPEC `[i:num]`)] THEN
    REWRITE_TAC[iterated_partial];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_residual; ns_laplacian; ns_grad; VECTOR_MUL_RZERO; VSUM_0;
                  DROP_VEC] THEN
  SUBGOAL_THEN `((lambda i. &0):real^3) = vec 0` SUBST1_TAC THENL
   [SIMP_TAC[CART_EQ; LAMBDA_BETA; VEC_COMPONENT]; ALL_TAC] THEN
  VECTOR_ARITH_TAC);;

let NS_SANITY_FORCE_SUPPORT = prove
 (`!nu (u:real^(3,1)finite_sum->real^3) p f K. ns_blowup_candidate nu u p f K
      ==> ?t0. &0 < t0 /\
               !z. drop(sndcart z) <= t0 \/ &2 <= drop(sndcart z) \/ ~(fstcart z IN K)
                   ==> f z = vec 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_blowup_candidate] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `t0:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "up")))
    (CONJUNCTS_THEN2 (LABEL_TAC "f") (CONJUNCTS_THEN2 (LABEL_TAC "res") ASSUME_TAC))))))) THEN
  EXISTS_TAC `min t0 (&1) / &2` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN
  ASM_CASES_TAC `drop(sndcart(z:real^(3,1)finite_sum)) <= min t0 (&1) / &2` THEN
  ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    DISCH_TAC THEN REMOVE_THEN "f" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `(f:real^(3,1)finite_sum->real^3) z = ns_residual nu u p z` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN
    REMOVE_THEN "res" (MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_SANITY_RESIDUAL_VANISH THEN
  EXISTS_TAC `{w:real^(3,1)finite_sum | drop(sndcart w) < min t0 (&1)}` THEN
  REWRITE_TAC[NS_SANITY_OPEN_TIME_LT; IN_ELIM_THM] THEN CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    X_GEN_TAC `y:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    REMOVE_THEN "up" MATCH_MP_TAC THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; DISJ1_TAC THEN ASM_REAL_ARITH_TAC]]);;


(* ========================================================================= *)
(* Phase 2: ten further checks P1-P10 of the conventions in the statements.  *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* P1: the periodic-pressure erratum of (D) excludes a genuine non-zero     *)
(* solution with zero data and zero force: u = t e1 with p = -x1.           *)
(* ------------------------------------------------------------------------- *)

let NS_SANITY_X1_PARTIALS = prove
 (`!(x:real^3) t. &0 <= t
     ==> ns_partial 1 (\x:real^3 t:real. --(x$1)) x t = --(&1) /\
         ns_partial 2 (\x:real^3 t:real. --(x$1)) x t = &0 /\
         ns_partial 3 (\x:real^3 t:real. --(x$1)) x t = &0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC NS_SANITY_PARTIAL_SPACE THEN
  ASM_REWRITE_TAC[ARITH_EQ; NS_SANITY_LINE] THEN
  REAL_DIFF_TAC THEN REAL_ARITH_TAC);;

let NS_SANITY_ERRATUM_BITES = prove
 (`!nu (u:real^3->real->real^3) (p:real^3->real->real).
     u = (\x t. t % basis 1) /\ p = (\x t. --(x$1))
     ==> ns_smooth_field u /\ ns_smooth p /\
         ns_equations nu (\x:real^3 t:real. vec 0:real^3) u p /\
         (!x. u x (&0) = vec 0) /\
         (!x t j. 1 <= j /\ j <= 3 /\ &0 <= t ==> u (x + basis j) t = u x t) /\
         ~(!x t j. 1 <= j /\ j <= 3 /\ &0 <= t ==> p (x + basis j) t = p x t)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `(\x:real^3 t:real. t % basis 1:real^3) =
                  ns_curry (\z:real^(3,1)finite_sum. drop(sndcart z) % basis 1)`
      SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_curry; SNDCART_PASTECART; LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC NS_BRIDGE_SMOOTH_FIELD THEN EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
    REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN
    MATCH_MP_TAC NS_SANITY_SM_COMPONENTS THEN
    SIMP_TAC[FORALL_3; VECTOR_MUL_COMPONENT; BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN
    NS_SANITY_SMOOTH_TAC;
    SUBGOAL_THEN `(\x:real^3 t:real. --(x$1)) =
                  ns_curry_scalar (\z:real^(3,1)finite_sum. lift(--(fstcart z$1)))`
      SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_curry_scalar; FSTCART_PASTECART; LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC NS_BRIDGE_SMOOTH THEN EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
    REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN NS_SANITY_SMOOTH_TAC;
    REWRITE_TAC[ns_equations] THEN MAP_EVERY X_GEN_TAC [`x:real^3`; `t:real`] THEN
    DISCH_TAC THEN
    SIMP_TAC[FORALL_3; SUM_3; VECTOR_MUL_COMPONENT; BASIS_COMPONENT; DIMINDEX_3; ARITH;
             VEC_COMPONENT; REAL_MUL_RID; REAL_MUL_RZERO] THEN
    ASM_SIMP_TAC[NS_SANITY_T_DT; NS_SANITY_T_DX; NS_SANITY_T_DXX; NS_PARTIAL_ZERO;
                 NS_PARTIAL2_ZERO; NS_SANITY_X1_PARTIALS; ARITH] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[VECTOR_MUL_LZERO];
    REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPECL [`vec 0:real^3`; `&0`; `1`]) THEN
    REWRITE_TAC[ARITH; REAL_LE_REFL; NS_SANITY_SHIFT; VEC_COMPONENT] THEN
    REAL_ARITH_TAC]);;


(* ------------------------------------------------------------------------- *)
(* P4: values at negative times are irrelevant, and the time derivative at  *)
(* t = 0 is one-sided.                                                       *)
(* ------------------------------------------------------------------------- *)

let NS_SANITY_HAS_PARTIAL_CONG = prove
 (`!k (g:real^3->real->real) h x t d.
     &0 <= t /\ (!y s. &0 <= s ==> g y s = h y s)
     ==> (ns_has_partial k g x t d <=> ns_has_partial k h x t d)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_has_partial] THEN
  ASM_CASES_TAC `k = 0` THEN ASM_REWRITE_TAC[] THENL
   [EQ_TAC THEN DISCH_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_WITHIN THENL
     [EXISTS_TAC `\s:real. (g:real^3->real->real) x s`;
      EXISTS_TAC `\s:real. (h:real^3->real->real) x s`] THEN
    EXISTS_TAC `&1` THEN ASM_REWRITE_TAC[IN_ELIM_THM; REAL_LT_01] THEN
    ASM_MESON_TAC[];
    SUBGOAL_THEN `(\s. (g:real^3->real->real) (x + s % basis k) t) =
                  (\s. h (x + s % basis k) t)` (fun th -> REWRITE_TAC[th]) THEN
    REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[]]);;

let NS_SANITY_ITER_PARTIAL_CONG = prove
 (`!l (g:real^3->real->real) h.
     (!y s. &0 <= s ==> g y s = h y s)
     ==> !y s. &0 <= s ==> ns_iter_partial l g y s = ns_iter_partial l h y s`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[ns_iter_partial] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_SANITY_PARTIAL_CONG THEN
  ASM_MESON_TAC[]);;

let NS_SANITY_SMOOTH_CONG_IMP = prove
 (`!(g:real^3->real->real) h.
     (!x t. &0 <= t ==> g x t = h x t) /\ ns_smooth g ==> ns_smooth h`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_smooth] THEN STRIP_TAC THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!y s. &0 <= s ==> ns_iter_partial l (g:real^3->real->real) y s =
                                  ns_iter_partial l h y s` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_SANITY_ITER_PARTIAL_CONG THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
    EXISTS_TAC `lift o (\z. ns_iter_partial l (g:real^3->real->real)
                              (fstcart z) (drop(sndcart z)))` THEN
    ASM_SIMP_TAC[IN_ELIM_THM; o_THM];
    MAP_EVERY X_GEN_TAC [`k:num`; `x:real^3`; `t:real`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`k:num`; `x:real^3`; `t:real`]) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN
    MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC NS_SANITY_HAS_PARTIAL_CONG THEN
    ASM_REWRITE_TAC[]]);;

let NS_SANITY_ABS_RIGHT_DERIVATIVE = prove
 (`((\s. abs s) has_real_derivative &1) (atreal (&0) within {s | &0 <= s})`,
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_WITHIN THEN
  MAP_EVERY EXISTS_TAC [`\s:real. s`; `&1`] THEN
  REWRITE_TAC[IN_ELIM_THM; REAL_LT_01; REAL_LE_REFL] THEN CONJ_TAC THENL
   [REAL_ARITH_TAC;
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_ID]]);;

(* P4.                                                                       *)
let NS_SANITY_NEGATIVE_TIMES_IRRELEVANT = prove
 (`(!(g:real^3->real->real) h.
      (!x t. &0 <= t ==> g x t = h x t) ==> (ns_smooth g <=> ns_smooth h)) /\
   (!x:real^3. ns_partial 0 (\x:real^3 t:real. abs t) x (&0) = &1)`,
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN EQ_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC NS_SANITY_SMOOTH_CONG_IMP THENL
     [EXISTS_TAC `g:real^3->real->real`; EXISTS_TAC `h:real^3->real->real`] THEN
    ASM_SIMP_TAC[];
    GEN_TAC THEN MATCH_MP_TAC NS_PARTIAL_UNIQUE THEN
    REWRITE_TAC[REAL_LE_REFL; ns_has_partial; NS_SANITY_ABS_RIGHT_DERIVATIVE]]);;

(* Extra check: a step at t = 0 that is constant on t >= 0 is                *)
(* smooth, because only t >= 0 counts.                                       *)
let NS_SANITY_STEP_SMOOTH = prove
 (`ns_smooth (\x:real^3 t:real. if t < &0 then &1 else &0)`,
  MATCH_MP_TAC NS_SANITY_SMOOTH_CONG_IMP THEN
  EXISTS_TAC `\x:real^3 t:real. &0` THEN REWRITE_TAC[NS_SMOOTH_ZERO] THEN
  SIMP_TAC[GSYM REAL_NOT_LE]);;

(* ------------------------------------------------------------------------- *)
(* P5: index conventions (0 = time, 1, 2, 3 = space) and the divergence.    *)
(* ------------------------------------------------------------------------- *)

let NS_SANITY_X1_D1 = prove
 (`!(x:real^3) t. &0 <= t ==> ns_partial 1 (\x:real^3 t:real. x$1) x t = &1`,
  NS_SANITY_DT_SPACE []);;

let NS_SANITY_X1_D2 = prove
 (`!(x:real^3) t. &0 <= t ==> ns_partial 2 (\x:real^3 t:real. x$1) x t = &0`,
  NS_SANITY_DT_SPACE []);;

let NS_SANITY_X1_D0 = prove
 (`!(x:real^3) t. &0 <= t ==> ns_partial 0 (\x:real^3 t:real. x$1) x t = &0`,
  NS_SANITY_DT_TIME []);;

let NS_SANITY_X2_D1 = prove
 (`!(x:real^3) t. &0 <= t ==> ns_partial 1 (\x:real^3 t:real. x$2) x t = &0`,
  NS_SANITY_DT_SPACE []);;

let NS_SANITY_X3_D2 = prove
 (`!(x:real^3) t. &0 <= t ==> ns_partial 2 (\x:real^3 t:real. x$3) x t = &0`,
  NS_SANITY_DT_SPACE []);;

let NS_SANITY_X1_D3 = prove
 (`!(x:real^3) t. &0 <= t ==> ns_partial 3 (\x:real^3 t:real. x$1) x t = &0`,
  NS_SANITY_DT_SPACE []);;

let NS_SANITY_INDICES = prove
 (`(!(x:real^3) t. &0 <= t
       ==> ns_partial 0 (\x:real^3 t:real. t) x t = &1 /\
           ns_partial 1 (\x:real^3 t:real. x$1) x t = &1 /\
           ns_partial 2 (\x:real^3 t:real. x$1) x t = &0 /\
           ns_partial 0 (\x:real^3 t:real. x$1) x t = &0) /\
   ~ns_initial_field (\x:real^3. x$1 % basis 1:real^3) /\
   ns_initial_field (\x:real^3. vector[x$2; x$3; x$1]:real^3)`,
  REPEAT CONJ_TAC THENL
   [SIMP_TAC[NS_SANITY_T_DT; NS_SANITY_X1_D1; NS_SANITY_X1_D2; NS_SANITY_X1_D0];
    REWRITE_TAC[ns_initial_field] THEN
    DISCH_THEN(MP_TAC o SPEC `vec 0:real^3` o CONJUNCT2) THEN
    SIMP_TAC[SUM_3; VECTOR_MUL_COMPONENT; BASIS_COMPONENT; DIMINDEX_3; ARITH;
             REAL_MUL_RID; REAL_MUL_RZERO] THEN
    SIMP_TAC[NS_SANITY_X1_D1; NS_PARTIAL_ZERO; REAL_LE_REFL] THEN REAL_ARITH_TAC;
    REWRITE_TAC[ns_initial_field] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `(\x:real^3 t:real. vector[x$2; x$3; x$1]:real^3) =
                    ns_curry (\z:real^(3,1)finite_sum.
                                vector[fstcart z$2; fstcart z$3; fstcart z$1]:real^3)`
        SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; ns_curry; FSTCART_PASTECART]; ALL_TAC] THEN
      MATCH_MP_TAC NS_BRIDGE_SMOOTH_FIELD THEN EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
      REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN
      MATCH_MP_TAC NS_SANITY_SM_COMPONENTS THEN
      REWRITE_TAC[FORALL_3; VECTOR_3] THEN NS_SANITY_SMOOTH_TAC;
      GEN_TAC THEN REWRITE_TAC[SUM_3; VECTOR_3] THEN
      SIMP_TAC[NS_SANITY_X2_D1; NS_SANITY_X3_D2; NS_SANITY_X1_D3; REAL_LE_REFL] THEN
      REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* P9: the classical partials of a smooth space-time map are its Frechet    *)
(* partials, time index 0 corresponding to space-time index 4.              *)
(* ------------------------------------------------------------------------- *)

let NS_SANITY_INDEX_BRIDGE = prove
 (`!g:real^(3,1)finite_sum->real^1.
     smooth_map_on (:real^(3,1)finite_sum) g
     ==> ns_smooth (ns_curry_scalar g) /\
         !k x t. k <= 3 /\ &0 <= t
                 ==> ns_partial k (ns_curry_scalar g) x t =
                     drop(partial_derivative (ns_st_index k) g (pastecart x (lift t)))`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC NS_BRIDGE_SMOOTH THEN EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
    ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV];
    MATCH_MP_TAC NS_BRIDGE_PARTIAL_SCALAR THEN EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
    ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV]]);;

(* ------------------------------------------------------------------------- *)
(* P10: no hidden pressure normalization: a time-dependent shift of the     *)
(* pressure keeps the equations, and keeps smoothness when the shift is     *)
(* smooth.                                                                    *)
(* ------------------------------------------------------------------------- *)

let NS_SANITY_HAS_PARTIAL_ADD = prove
 (`!k (g:real^3->real->real) h x t d e.
     ns_has_partial k g x t d /\ ns_has_partial k h x t e
     ==> ns_has_partial k (\x t. g x t + h x t) x t (d + e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_has_partial] THEN
  COND_CASES_TAC THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN ASM_REWRITE_TAC[]);;

let NS_SANITY_PARTIAL_ADD = prove
 (`!k (g:real^3->real->real) h x t d e.
     &0 <= t /\ ns_has_partial k g x t d /\ ns_has_partial k h x t e
     ==> ns_partial k (\x t. g x t + h x t) x t =
         ns_partial k g x t + ns_partial k h x t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_partial k (g:real^3->real->real) x t = d /\ ns_partial k h x t = e`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_PARTIAL_UNIQUE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PARTIAL_UNIQUE THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_SANITY_HAS_PARTIAL_ADD THEN ASM_REWRITE_TAC[]);;

let NS_SANITY_ITER_PARTIAL_ADD = prove
 (`!l (g1:real^3->real->real) g2.
     ns_smooth g1 /\ ns_smooth g2 /\ ALL (\k. k <= 3) l
     ==> !y s. &0 <= s
               ==> ns_iter_partial l (\x t. g1 x t + g2 x t) y s =
                   ns_iter_partial l g1 y s + ns_iter_partial l g2 y s`,
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[ns_iter_partial; ALL] THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `l:num list`] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`g1:real^3->real->real`; `g2:real^3->real->real`] THEN
  STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`y:real^3`; `s:real`] THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `ns_partial k (\x t. ns_iter_partial l (g1:real^3->real->real) x t +
                        ns_iter_partial l g2 x t) y s` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_SANITY_PARTIAL_CONG THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_SANITY_PARTIAL_ADD THEN ASM_REWRITE_TAC[] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ns_smooth]) THEN ASM_MESON_TAC[]);;

let NS_SANITY_SMOOTH_ADD = prove
 (`!(g:real^3->real->real) h.
     ns_smooth g /\ ns_smooth h ==> ns_smooth (\x t. g x t + h x t)`,
  REPEAT STRIP_TAC THEN GEN_REWRITE_TAC I [ns_smooth] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!y s. &0 <= s
          ==> ns_iter_partial l (\x t. (g:real^3->real->real) x t + h x t) y s =
              ns_iter_partial l g y s + ns_iter_partial l h y s`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_SANITY_ITER_PARTIAL_ADD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `ns_smooth (h:real^3->real->real)` THEN
  UNDISCH_TAC `ns_smooth (g:real^3->real->real)` THEN
  REWRITE_TAC[ns_smooth] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dg")) THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "dh")) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_EQ THEN
    EXISTS_TAC `\z. (lift o (\z. ns_iter_partial l (g:real^3->real->real)
                                   (fstcart z) (drop(sndcart z)))) z +
                    (lift o (\z. ns_iter_partial l (h:real^3->real->real)
                                   (fstcart z) (drop(sndcart z)))) z` THEN
    CONJ_TAC THENL
     [ASM_SIMP_TAC[IN_ELIM_THM; o_THM; LIFT_ADD];
      MATCH_MP_TAC CONTINUOUS_ON_ADD THEN ASM_REWRITE_TAC[ETA_AX]];
    MAP_EVERY X_GEN_TAC [`k:num`; `x:real^3`; `t:real`] THEN STRIP_TAC THEN
    REMOVE_THEN "dg" (MP_TAC o SPECL [`k:num`; `x:real^3`; `t:real`]) THEN
    REMOVE_THEN "dh" (MP_TAC o SPECL [`k:num`; `x:real^3`; `t:real`]) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_TAC `e:real`) THEN DISCH_THEN(X_CHOOSE_TAC `d:real`) THEN
    EXISTS_TAC `d + e:real` THEN
    SUBGOAL_THEN
     `ns_has_partial k (\x t. ns_iter_partial l (g:real^3->real->real) x t +
                              ns_iter_partial l h x t) x t (d + e)`
    MP_TAC THENL
     [MATCH_MP_TAC NS_SANITY_HAS_PARTIAL_ADD THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
    MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC NS_SANITY_HAS_PARTIAL_CONG THEN
    ASM_SIMP_TAC[]]);;

let NS_SANITY_PARTIAL_SHIFT_SPACE = prove
 (`!k (p:real^3->real->real) (c:real->real) x t.
     ~(k = 0) ==> ns_partial k (\x t. p x t + c t) x t = ns_partial k p x t`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ns_partial; ns_has_partial] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `d:real` THEN
  EQ_TAC THEN DISCH_TAC THENL
   [MP_TAC(ISPECL [`\s. (p:real^3->real->real) (x + s % basis k) t + (c:real->real) t`;
                   `d:real`; `\s:real. (c:real->real) t`; `&0`; `atreal (&0)`]
      HAS_REAL_DERIVATIVE_SUB) THEN
    ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST; REAL_SUB_RZERO; ETA_AX;
                    REAL_ARITH `!a b. (a + b) - b = a:real`];
    MP_TAC(ISPECL [`\s. (p:real^3->real->real) (x + s % basis k) t`;
                   `d:real`; `\s:real. (c:real->real) t`; `&0`; `atreal (&0)`]
      HAS_REAL_DERIVATIVE_ADD) THEN
    ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST; REAL_ADD_RID]]);;

(* P10.                                                                      *)
let NS_SANITY_PRESSURE_SHIFT = prove
 (`(!nu (f:real^3->real->real^3) u p (c:real->real).
      ns_equations nu f u p ==> ns_equations nu f u (\x t. p x t + c t)) /\
   (!(p:real^3->real->real) (c:real->real).
      ns_smooth p /\ ns_smooth (\x:real^3 t:real. c t)
      ==> ns_smooth (\x t. p x t + c t))`,
  CONJ_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[ns_equations] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `x:real^3` THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `t:real` THEN
    MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_AND THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_FORALL THEN X_GEN_TAC `i:num` THEN
    DISCH_THEN(fun th -> STRIP_TAC THEN MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `~(i = 0)` (fun th -> SIMP_TAC[th; NS_SANITY_PARTIAL_SHIFT_SPACE]) THEN
    ASM_ARITH_TAC;
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`p:real^3->real->real`; `\x:real^3 t:real. (c:real->real) t`]
      NS_SANITY_SMOOTH_ADD) THEN
    ASM_REWRITE_TAC[]]);;


(* ------------------------------------------------------------------------- *)
(* P3: a blowup candidate needs a non-zero force (the comparison lemma      *)
(* NS_R3_COMPARISON applied to the zero global solution of test 12).         *)
(* ------------------------------------------------------------------------- *)

let NS_SANITY_FORCE_MUST_ACT = prove
 (`!nu. &0 < nu
        ==> ~(?(u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1)
               (K:real^3->bool).
                ns_blowup_candidate nu u p (\z. vec 0) K)`,
  GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[NOT_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`u:real^(3,1)finite_sum->real^3`;
                       `p:real^(3,1)finite_sum->real^1`; `K:real^3->bool`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`nu:real`; `u:real^(3,1)finite_sum->real^3`;
                 `p:real^(3,1)finite_sum->real^1`;
                 `\z:real^(3,1)finite_sum. vec 0:real^3`; `K:real^3->bool`]
    (MATCH_MP NS_THM11F_NO_GLOBAL NS_R3_COMPARISON)) THEN
  ASM_REWRITE_TAC[NS_SANITY_FULL_NOT_VACUOUS]);;

(* ------------------------------------------------------------------------- *)
(* P6: the energy bound must be uniform in t, and the gauge integral may be *)
(* replaced by the Lebesgue integral.                                        *)
(* ------------------------------------------------------------------------- *)

let NS_SANITY_UNIT_SQ = prove
 (`!a. &0 <= a /\ a <= &1 ==> a * a <= &1`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `a * a <= &1 * &1 ==> a * a <= &1`) THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]);;

let NS_SANITY_GAUSS_SQ_LOWER = prove
 (`!x:real^3. x IN interval[vec 0,vec 1]
              ==> exp(--(&6)) <= exp(--(norm x pow 2)) pow 2`,
  GEN_TAC THEN REWRITE_TAC[IN_INTERVAL; DIMINDEX_3; FORALL_3; VEC_COMPONENT] THEN
  STRIP_TAC THEN REWRITE_TAC[GSYM REAL_EXP_N; REAL_EXP_MONO_LE] THEN
  REWRITE_TAC[NORM_POW_2; DOT_3] THEN
  MP_TAC(SPEC `(x:real^3)$1` NS_SANITY_UNIT_SQ) THEN
  MP_TAC(SPEC `(x:real^3)$2` NS_SANITY_UNIT_SQ) THEN
  MP_TAC(SPEC `(x:real^3)$3` NS_SANITY_UNIT_SQ) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NS_SANITY_INTEGRABLE_NONNEG_ABS = prove
 (`!g:real^3->real^1.
     (!x. &0 <= drop(g x))
     ==> (g integrable_on (:real^3) <=> g absolutely_integrable_on (:real^3))`,
  REPEAT STRIP_TAC THEN EQ_TAC THEN
  REWRITE_TAC[ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE] THEN DISCH_TAC THEN
  MATCH_MP_TAC NONNEGATIVE_ABSOLUTELY_INTEGRABLE THEN
  ASM_REWRITE_TAC[DIMINDEX_1; IN_UNIV] THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `i = 1` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM drop]);;

let NS_SANITY_ENERGY_MORE = prove
 (`~ns_bounded_energy (\x:real^3 t:real. (t * exp(--(norm x pow 2))) % basis 1:real^3) /\
   (!u:real^3->real->real^3.
      ns_bounded_energy u <=>
      ?C. !t. &0 <= t
              ==> (\x. lift(norm(u x t) pow 2)) absolutely_integrable_on (:real^3) /\
                  drop(integral (:real^3) (\x. lift(norm(u x t) pow 2))) < C)`,
  CONJ_TAC THENL
   [ALL_TAC;
    GEN_TAC THEN REWRITE_TAC[ns_bounded_energy] THEN
    SIMP_TAC[NS_SANITY_INTEGRABLE_NONNEG_ABS; LIFT_DROP; REAL_LE_POW_2]] THEN
  REWRITE_TAC[ns_bounded_energy; NOT_EXISTS_THM] THEN X_GEN_TAC `C:real` THEN
  SUBGOAL_THEN
   `!t (x:real^3). norm((t * exp(--(norm x pow 2))) % basis 1:real^3) pow 2 =
                   t pow 2 * exp(--(norm x pow 2)) pow 2`
    (fun th -> REWRITE_TAC[th]) THENL
   [SIMP_TAC[NORM_MUL; NORM_BASIS; DIMINDEX_3; ARITH; REAL_MUL_RID; REAL_POW_MUL;
             REAL_POW2_ABS];
    ALL_TAC] THEN
  DISCH_THEN(LABEL_TAC "E") THEN
  SUBGOAL_THEN `(\x:real^3. lift(exp(--(norm x pow 2)) pow 2)) integrable_on (:real^3)`
    ASSUME_TAC THENL
   [USE_THEN "E" (MP_TAC o SPEC `&1`) THEN
    REWRITE_TAC[REAL_POS; REAL_POW_ONE; REAL_MUL_LID] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `I0 = drop(integral (:real^3) (\x:real^3. lift(exp(--(norm x pow 2)) pow 2)))` THEN
  SUBGOAL_THEN `!t. &0 <= t ==> t pow 2 * I0 < C` (LABEL_TAC "B") THENL
   [X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    REMOVE_THEN "E" (MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT2) THEN
    MP_TAC(ISPECL [`\x:real^3. lift(exp(--(norm x pow 2)) pow 2)`; `t pow 2`;
                   `(:real^3)`] INTEGRAL_CMUL) THEN
    ASM_REWRITE_TAC[GSYM LIFT_CMUL] THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "I0" THEN REWRITE_TAC[DROP_CMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(--(&6)) <= I0` ASSUME_TAC THENL
   [EXPAND_TAC "I0" THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `drop(integral (interval[vec 0:real^3,vec 1])
                       (\x:real^3. lift(exp(--(norm x pow 2)) pow 2)))` THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`\x:real^3. lift(exp(--(&6)))`;
                     `\x:real^3. lift(exp(--(norm x pow 2)) pow 2)`;
                     `interval[vec 0:real^3,vec 1]`] INTEGRAL_DROP_LE) THEN
      REWRITE_TAC[INTEGRAL_CONST; CONTENT_UNIT; VECTOR_MUL_LID; LIFT_DROP;
                  INTEGRABLE_CONST; NS_SANITY_GAUSS_SQ_LOWER] THEN
      DISCH_THEN MATCH_MP_TAC THEN
      MATCH_MP_TAC INTEGRABLE_ON_SUBINTERVAL THEN
      EXISTS_TAC `(:real^3)` THEN ASM_REWRITE_TAC[SUBSET_UNIV];
      MATCH_MP_TAC INTEGRAL_SUBSET_DROP_LE THEN
      ASM_REWRITE_TAC[SUBSET_UNIV; LIFT_DROP; REAL_LE_POW_2] THEN
      MATCH_MP_TAC INTEGRABLE_ON_SUBINTERVAL THEN
      EXISTS_TAC `(:real^3)` THEN ASM_REWRITE_TAC[SUBSET_UNIV]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < I0` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `exp(--(&6))` THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LT];
    ALL_TAC] THEN
  ABBREV_TAC `a = abs C / I0 + &1` THEN
  SUBGOAL_THEN `&1 <= a` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &1 <= x + &1`) THEN
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_SIMP_TAC[REAL_ABS_POS; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `a * I0 = abs C + I0` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN UNDISCH_TAC `&0 < I0` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `a * I0 <= a pow 2 * I0` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_2; GSYM REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC(REAL_ARITH `&1 * y <= a * y ==> y <= a * y`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE; REAL_ARITH `&1 <= a ==> &0 <= a`];
    ALL_TAC] THEN
  REMOVE_THEN "B" (MP_TAC o SPEC `a:real`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* P7: smoothness is required to all orders: t^(3/2) is C^1 but not C^2 at  *)
(* t = 0; and a vector field with a sqrt t component is not smooth.         *)
(* ------------------------------------------------------------------------- *)

let NS_SANITY_TSQRT_DERIV_POS = prove
 (`!s. &0 < s ==> ((\s. s * sqrt s) has_real_derivative (&3 / &2 * sqrt s)) (atreal s)`,
  REPEAT STRIP_TAC THEN REAL_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `s:real` SQRT_POW_2) THEN MP_TAC(SPEC `s:real` SQRT_POS_LT) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN CONV_TAC REAL_FIELD);;

let NS_SANITY_TSQRT_DERIV_ZERO = prove
 (`((\s. s * sqrt s) has_real_derivative &0) (atreal (&0) within {s | &0 <= s})`,
  REWRITE_TAC[HAS_REAL_DERIVATIVE_WITHINREAL; REALLIM_WITHINREAL; IN_ELIM_THM] THEN
  X_GEN_TAC `e:real` THEN DISCH_TAC THEN EXISTS_TAC `e pow 2` THEN
  ASM_SIMP_TAC[REAL_POW_LT] THEN X_GEN_TAC `s:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < s` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(s * sqrt s - &0 * sqrt(&0)) / (s - &0) = sqrt s` SUBST1_TAC THENL
   [UNDISCH_TAC `&0 < s` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REWRITE_TAC[REAL_SUB_RZERO] THEN
  SUBGOAL_THEN `&0 < sqrt s /\ sqrt s < sqrt(e pow 2)` MP_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT] THEN MATCH_MP_TAC SQRT_MONO_LT THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[POW_2_SQRT; REAL_LT_IMP_LE] THEN REAL_ARITH_TAC]);;

let NS_SANITY_TSQRT_DT = prove
 (`!(x:real^3) s. &0 <= s
       ==> ns_partial 0 (\x:real^3 t:real. t * sqrt t) x s = &3 / &2 * sqrt s`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `s = &0` THENL
   [FIRST_X_ASSUM SUBST1_TAC THEN REWRITE_TAC[SQRT_0; REAL_MUL_RZERO] THEN
    MATCH_MP_TAC NS_PARTIAL_UNIQUE THEN
    REWRITE_TAC[REAL_LE_REFL; ns_has_partial; NS_SANITY_TSQRT_DERIV_ZERO];
    MATCH_MP_TAC NS_SANITY_PARTIAL_TIME THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_SANITY_TSQRT_DERIV_POS THEN ASM_REAL_ARITH_TAC]);;

let NS_SANITY_SMOOTH_MORE = prove
 (`~ns_smooth (\x:real^3 t:real. t * sqrt t) /\
   ~ns_smooth_field (\x:real^3 t:real. sqrt t % basis 1:real^3)`,
  CONJ_TAC THENL
   [REWRITE_TAC[ns_smooth] THEN
    DISCH_THEN(MP_TAC o SPEC `[0]`) THEN
    REWRITE_TAC[ALL; ARITH; ns_iter_partial] THEN
    DISCH_THEN(MP_TAC o SPECL [`0`; `vec 0:real^3`; `&0`] o CONJUNCT2) THEN
    REWRITE_TAC[ARITH; REAL_LE_REFL; ns_has_partial] THEN
    DISCH_THEN(X_CHOOSE_THEN `d:real` MP_TAC) THEN DISCH_TAC THEN
    MP_TAC(SPEC `&2 / &3 * d` NS_SANITY_SQRT_NOT_DIFFERENTIABLE) THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(\s:real. sqrt s) = (\s. &2 / &3 * (&3 / &2 * sqrt s))`
      SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_WITHIN THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_WITHIN THEN
    MAP_EVERY EXISTS_TAC
     [`\s. ns_partial 0 (\x:real^3 t:real. t * sqrt t) (vec 0) s`; `&1`] THEN
    ASM_SIMP_TAC[IN_ELIM_THM; REAL_LT_01; REAL_LE_REFL; NS_SANITY_TSQRT_DT];
    REWRITE_TAC[ns_smooth_field] THEN DISCH_THEN(MP_TAC o SPEC `1`) THEN
    REWRITE_TAC[ARITH] THEN
    SUBGOAL_THEN `(\x:real^3 t:real. (sqrt t % basis 1:real^3)$1) = (\x t. sqrt t)`
      SUBST1_TAC THENL
     [SIMP_TAC[FUN_EQ_THM; VECTOR_MUL_COMPONENT; BASIS_COMPONENT; DIMINDEX_3; ARITH;
               REAL_MUL_RID];
      REWRITE_TAC[NS_SANITY_SMOOTH_TEETH]]]);;

(* ------------------------------------------------------------------------- *)
(* P8, negative items: only polynomial decay; no decay in t (twice).        *)
(* ------------------------------------------------------------------------- *)

let NS_SANITY_POLY_DECAY_FAILS = prove
 (`!C r. &0 <= r /\ inv(&1 + r pow 2) <= C / (&1 + r) pow 3 ==> r < C`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (&1 + r) pow 3 /\ &0 < &1 + r pow 2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPEC `r:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&1 + r) pow 3 <= C * (&1 + r pow 2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM REAL_LE_LDIV_EQ] THEN
    UNDISCH_TAC `inv(&1 + r pow 2) <= C / (&1 + r) pow 3` THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN REWRITE_TAC[real_div] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&1 + r) * (&1 + r pow 2) <= (&1 + r) pow 3` ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `3 = SUC 2`; real_pow] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_2] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= r ==> &1 + r * r <= (&1 + r) * (&1 + r)`) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&1 + r) * (&1 + r pow 2) <= C * (&1 + r pow 2)` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RMUL_EQ] THEN REAL_ARITH_TAC);;

let NS_SANITY_DECAY_MORE_NEG = prove
 (`~ns_initial_decay (\x:real^3. inv(&1 + norm x pow 2) % basis 1:real^3) /\
   ~ns_force_decay (\x:real^3 t:real. exp(--(norm x pow 2)) % basis 1:real^3) /\
   ~ns_force_decay_periodic (\x:real^3 t:real. sin(&2 * pi * x$1) % basis 2:real^3)`,
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ns_initial_decay] THEN
    DISCH_THEN(MP_TAC o SPECL [`1`; `[]:num list`; `3`]) THEN
    REWRITE_TAC[ALL; ns_iter_partial; ARITH] THEN
    DISCH_THEN(X_CHOOSE_THEN `C:real` (MP_TAC o SPEC `(abs C + &1) % basis 1:real^3`)) THEN
    SIMP_TAC[VECTOR_MUL_COMPONENT; BASIS_COMPONENT; DIMINDEX_3; ARITH; REAL_MUL_RID;
             NORM_MUL; NORM_BASIS] THEN
    REWRITE_TAC[REAL_ARITH `abs(abs C + &1) = abs C + &1`] THEN
    SUBGOAL_THEN `abs(inv(&1 + (abs C + &1) pow 2)) = inv(&1 + (abs C + &1) pow 2)`
      SUBST1_TAC THENL
     [REWRITE_TAC[REAL_ABS_INV] THEN AP_TERM_TAC THEN
      MP_TAC(SPEC `abs C + &1` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    DISCH_TAC THEN
    MP_TAC(SPECL [`C:real`; `abs C + &1`] NS_SANITY_POLY_DECAY_FAILS) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    REWRITE_TAC[ns_force_decay] THEN
    DISCH_THEN(MP_TAC o SPECL [`1`; `[]:num list`; `1`]) THEN
    REWRITE_TAC[ALL; ns_iter_partial; ARITH] THEN
    DISCH_THEN(X_CHOOSE_THEN `C:real` (MP_TAC o SPECL [`vec 0:real^3`; `abs C`])) THEN
    SIMP_TAC[VECTOR_MUL_COMPONENT; BASIS_COMPONENT; DIMINDEX_3; ARITH; REAL_MUL_RID;
             NORM_0; REAL_ABS_POS; REAL_POW_1; REAL_ADD_LID] THEN
    REWRITE_TAC[REAL_POW_ZERO; ARITH_EQ; REAL_NEG_0; REAL_EXP_0; REAL_ABS_NUM] THEN
    SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `&0 < &1 + abs C`] THEN REAL_ARITH_TAC;
    REWRITE_TAC[ns_force_decay_periodic] THEN
    DISCH_THEN(MP_TAC o SPECL [`2`; `[]:num list`; `1`]) THEN
    REWRITE_TAC[ALL; ns_iter_partial; ARITH] THEN
    DISCH_THEN(X_CHOOSE_THEN `C:real`
      (MP_TAC o SPECL [`vector[&1 / &4; &0; &0]:real^3`; `abs C`])) THEN
    SIMP_TAC[VECTOR_MUL_COMPONENT; BASIS_COMPONENT; DIMINDEX_3; ARITH; REAL_MUL_RID;
             VECTOR_3; REAL_ABS_POS; REAL_ABS_ABS; REAL_POW_1] THEN
    REWRITE_TAC[REAL_ARITH `&2 * pi * &1 / &4 = pi / &2`; SIN_PI2; REAL_ABS_NUM] THEN
    SIMP_TAC[REAL_LE_RDIV_EQ; REAL_ARITH `&0 < &1 + abs C`] THEN REAL_ARITH_TAC]);;


(* ========================================================================= *)
(* Gaussian machinery (reusable).  Part 1: one-variable functions           *)
(* q(y) exp(b y^2) with q a polynomial_function (class ns_sanity_pe b),     *)
(* their derivative sequences, polynomial growth, exponential domination    *)
(* and decay of every derivative (b < 0).                                   *)
(* ========================================================================= *)

let NS_SANITY_POLY_DERIV = prove
 (`!q. polynomial_function q
       ==> ?q'. polynomial_function q' /\ !y. (q has_real_derivative q' y) (atreal y)`,
  SUBGOAL_THEN
   `!q. polynomial_function q
        ==> polynomial_function q /\
            ?q'. polynomial_function q' /\ !y. (q has_real_derivative q' y) (atreal y)`
   (fun th -> MESON_TAC[th]) THEN
  MATCH_MP_TAC POLYNOMIAL_FUNCTION_INDUCT THEN
  CONJ_TAC THENL
   [REWRITE_TAC[POLYNOMIAL_FUNCTION_ID] THEN EXISTS_TAC `\y:real. &1` THEN
    REWRITE_TAC[POLYNOMIAL_FUNCTION_CONST; HAS_REAL_DERIVATIVE_ID];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[POLYNOMIAL_FUNCTION_CONST] THEN
    EXISTS_TAC `\y:real. &0` THEN
    REWRITE_TAC[POLYNOMIAL_FUNCTION_CONST; HAS_REAL_DERIVATIVE_CONST];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`p:real->real`; `q:real->real`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `p':real->real` STRIP_ASSUME_TAC))
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `q':real->real` STRIP_ASSUME_TAC))) THEN
    ASM_SIMP_TAC[POLYNOMIAL_FUNCTION_ADD] THEN
    EXISTS_TAC `\y:real. (p':real->real) y + q' y` THEN
    ASM_SIMP_TAC[POLYNOMIAL_FUNCTION_ADD; ETA_AX] THEN
    GEN_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`p:real->real`; `q:real->real`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `p':real->real` STRIP_ASSUME_TAC))
      (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `q':real->real` STRIP_ASSUME_TAC))) THEN
    ASM_SIMP_TAC[POLYNOMIAL_FUNCTION_MUL] THEN
    EXISTS_TAC `\y:real. (p:real->real) y * q' y + p' y * q y` THEN
    ASM_SIMP_TAC[POLYNOMIAL_FUNCTION_ADD; POLYNOMIAL_FUNCTION_MUL; ETA_AX] THEN
    GEN_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_MUL_ATREAL THEN ASM_REWRITE_TAC[]]);;

let ns_sanity_pe = new_definition
 `ns_sanity_pe b (h:real->real) <=>
    ?q. polynomial_function q /\ !y. h y = q y * exp(b * y pow 2)`;;

let NS_SANITY_PE_DERIV = prove
 (`!b h. ns_sanity_pe b h
         ==> ?h'. ns_sanity_pe b h' /\ !y. (h has_real_derivative h' y) (atreal y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_sanity_pe] THEN
  DISCH_THEN(X_CHOOSE_THEN `q:real->real` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `q':real->real` STRIP_ASSUME_TAC o
              MATCH_MP NS_SANITY_POLY_DERIV) THEN
  EXISTS_TAC `\y. ((q':real->real) y + q y * (&2 * b * y)) * exp(b * y pow 2)` THEN
  CONJ_TAC THENL
   [EXISTS_TAC `\y. (q':real->real) y + q y * (&2 * b * y)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC POLYNOMIAL_FUNCTION_ADD THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC POLYNOMIAL_FUNCTION_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC POLYNOMIAL_FUNCTION_LMUL THEN
    MATCH_MP_TAC POLYNOMIAL_FUNCTION_LMUL THEN
    REWRITE_TAC[POLYNOMIAL_FUNCTION_ID];
    ALL_TAC] THEN
  SUBGOAL_THEN `h = \y:real. (q:real->real) y * exp(b * y pow 2)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
  X_GEN_TAC `y:real` THEN
  SUBGOAL_THEN
   `((\y. exp(b * y pow 2)) has_real_derivative (&2 * b * y) * exp(b * y pow 2)) (atreal y)`
  ASSUME_TAC THENL
   [REAL_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_POW_1] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`q:real->real`; `(q':real->real) y`; `\y:real. exp(b * y pow 2)`;
                 `(&2 * b * y) * exp(b * y pow 2)`; `y:real`]
    HAS_REAL_DERIVATIVE_MUL_ATREAL) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN CONV_TAC REAL_RING);;

let NS_SANITY_PE_SEQUENCE = prove
 (`!b h. ns_sanity_pe b h
         ==> ?D. D 0 = h /\
                 !n. ns_sanity_pe b (D n) /\
                     !y. (D n has_real_derivative D (SUC n) y) (atreal y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real->real`;
                 `\(g:real->real) (n:num).
                     @g'. ns_sanity_pe b g' /\ !y. (g has_real_derivative g' y) (atreal y)`]
    num_RECURSION) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
  X_GEN_TAC `D:num->real->real` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!g. ns_sanity_pe b g
        ==> ns_sanity_pe b (@g'. ns_sanity_pe b g' /\
                                 !y. (g has_real_derivative g' y) (atreal y)) /\
            !y. (g has_real_derivative
                 (@g'. ns_sanity_pe b g' /\
                       !y. (g has_real_derivative g' y) (atreal y)) y) (atreal y)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP NS_SANITY_PE_DERIV) THEN
    CONV_TAC(RAND_CONV SELECT_CONV) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n. ns_sanity_pe b ((D:num->real->real) n)` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let NS_SANITY_POLY_BOUND = prove
 (`!q. polynomial_function q
       ==> ?A N. &0 <= A /\ !y. abs(q y) <= A * (&1 + abs y) pow N`,
  MATCH_MP_TAC POLYNOMIAL_FUNCTION_INDUCT THEN REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`&1`; `1`] THEN REWRITE_TAC[REAL_POW_1] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [GEN_TAC THEN MAP_EVERY EXISTS_TAC [`abs c`; `0`] THEN
    REWRITE_TAC[real_pow] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`p:real->real`; `q:real->real`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `A1:real` (X_CHOOSE_THEN `N1:num` STRIP_ASSUME_TAC))
      (X_CHOOSE_THEN `A2:real` (X_CHOOSE_THEN `N2:num` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`A1 + A2:real`; `N1 + N2:num`] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN X_GEN_TAC `y:real` THEN
    SUBGOAL_THEN `(&1 + abs y) pow N1 <= (&1 + abs y) pow (N1 + N2) /\
                  (&1 + abs y) pow N2 <= (&1 + abs y) pow (N1 + N2)`
      STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_POW_MONO THEN
      CONJ_TAC THEN TRY ARITH_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `A1 * (&1 + abs y) pow N1 + A2 * (&1 + abs y) pow N2` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC(REAL_ARITH `abs a <= x /\ abs b <= y ==> abs(a + b) <= x + y`) THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_ADD_RDISTRIB] THEN MATCH_MP_TAC REAL_LE_ADD2 THEN
      CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`p:real->real`; `q:real->real`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `A1:real` (X_CHOOSE_THEN `N1:num` STRIP_ASSUME_TAC))
      (X_CHOOSE_THEN `A2:real` (X_CHOOSE_THEN `N2:num` STRIP_ASSUME_TAC))) THEN
    MAP_EVERY EXISTS_TAC [`A1 * A2:real`; `N1 + N2:num`] THEN
    ASM_SIMP_TAC[REAL_LE_MUL] THEN X_GEN_TAC `y:real` THEN
    REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(A1 * (&1 + abs y) pow N1) * (A2 * (&1 + abs y) pow N2)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      REWRITE_TAC[REAL_POW_ADD] THEN REAL_ARITH_TAC]]);;

let NS_SANITY_EXP_DOMINATES = prove
 (`!k N. &0 < k ==> ?B. &0 < B /\ !z. &0 <= z ==> (&1 + z) pow N <= B * exp(k * z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &(N + 1)` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &1 + inv k` ASSUME_TAC THENL
   [MP_TAC(SPEC `k:real` REAL_LT_INV) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `((&1 + inv k) * &(N + 1)) pow N` THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[REAL_POW_LT; REAL_LT_MUL]; ALL_TAC] THEN
  X_GEN_TAC `z:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= k * z` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 + z <= (&1 + inv k) * (&1 + k * z)` ASSUME_TAC THENL
   [SUBGOAL_THEN `(&1 + inv k) * (&1 + k * z) = &1 + z + inv k + k * z` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < k` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    MP_TAC(SPEC `k:real` REAL_LT_INV) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 + k * z <= &(N + 1) * exp(k * z / &(N + 1))` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&(N + 1) * (&1 + k * z / &(N + 1))` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `&(N + 1) * (&1 + k * z / &(N + 1)) = &(N + 1) + k * z`
        SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < &(N + 1)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN MP_TAC(SPEC `N:num` REAL_POS) THEN
      REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_EXP_LE_X]];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(((&1 + inv k) * &(N + 1)) * exp(k * z / &(N + 1))) pow N` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&1 + inv k) * (&1 + k * z)` THEN
    ASM_REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    REWRITE_TAC[REAL_POW_MUL; GSYM REAL_EXP_N] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [ASM_SIMP_TAC[REAL_POW_LE; REAL_LE_MUL; REAL_LT_IMP_LE]; ALL_TAC] THEN
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    SUBGOAL_THEN `&N * k * z / &(N + 1) = (&N * (k * z)) / &(N + 1)` SUBST1_TAC THENL
     [REWRITE_TAC[real_div; REAL_MUL_ASSOC]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN REWRITE_TAC[GSYM REAL_OF_NUM_ADD] THEN
    UNDISCH_TAC `&0 <= k * z` THEN REAL_ARITH_TAC]);;

let NS_SANITY_ONE_ABS_LE = prove
 (`!y. &1 + abs y <= &2 * (&1 + y pow 2)`,
  GEN_TAC THEN MP_TAC(SPEC `abs y - &1 / &4` REAL_LE_POW_2) THEN
  MP_TAC(SPEC `y:real` REAL_POW2_ABS) THEN REAL_ARITH_TAC);;

let NS_SANITY_PE_DECAY = prove
 (`!b h. b < &0 /\ ns_sanity_pe b h
         ==> !K. ?C. !y. abs(h y) <= C / (&1 + abs y) pow K`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_sanity_pe] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `q:real->real` STRIP_ASSUME_TAC)) THEN
  X_GEN_TAC `K:num` THEN
  FIRST_ASSUM(X_CHOOSE_THEN `A:real` (X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) o
              MATCH_MP NS_SANITY_POLY_BOUND) THEN
  MP_TAC(SPECL [`--b`; `N + K:num`] NS_SANITY_EXP_DOMINATES) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `A * &2 pow (N + K) * B` THEN X_GEN_TAC `y:real` THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < (&1 + abs y) pow K` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_EXP] THEN
  SUBGOAL_THEN `(&1 + abs y) pow (N + K) <= &2 pow (N + K) * (&1 + y pow 2) pow (N + K)`
    ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_MUL] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    REWRITE_TAC[NS_SANITY_ONE_ABS_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&1 + y pow 2) pow (N + K) <= B * exp(--b * y pow 2)` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(A * (&1 + abs y) pow N * exp(b * y pow 2)) * (&1 + abs y) pow K` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_REWRITE_TAC[REAL_EXP_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `(A * (&1 + abs y) pow N * exp(b * y pow 2)) * (&1 + abs y) pow K =
                A * (&1 + abs y) pow (N + K) * exp(b * y pow 2)` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_ADD] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `A * (&2 pow (N + K) * B * exp(--b * y pow 2)) * exp(b * y pow 2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&2 pow (N + K) * (&1 + y pow 2) pow (N + K)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_POW_LE; REAL_POS];
    MATCH_MP_TAC(REAL_ARITH `x = y ==> x <= y`) THEN
    REWRITE_TAC[REAL_MUL_LNEG; REAL_EXP_NEG] THEN
    MP_TAC(SPEC `b * y pow 2` REAL_EXP_POS_LT) THEN CONV_TAC REAL_FIELD]);;

(* Time factors c exp(-k t): explicit derivative sequence and decay.        *)
let NS_SANITY_EXPT_DERIV = prove
 (`!c k n t. ((\t. c * (--k) pow n * exp(--(k * t))) has_real_derivative
              c * (--k) pow (SUC n) * exp(--(k * t))) (atreal t)`,
  REPEAT GEN_TAC THEN REAL_DIFF_TAC THEN REWRITE_TAC[real_pow] THEN CONV_TAC REAL_RING);;

let NS_SANITY_EXPT_DECAY = prove
 (`!c k n K. &0 < k
             ==> ?C. !t. &0 <= t ==> abs(c * (--k) pow n * exp(--(k * t))) <= C / (&1 + t) pow K`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`k:real`; `K:num`] NS_SANITY_EXP_DOMINATES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `abs c * k pow n * B` THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < (&1 + t) pow K` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW; REAL_ABS_NEG; REAL_ABS_EXP] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < k ==> abs k = k`] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(abs c * k pow n) * exp(--(k * t)) * (B * exp(k * t))` THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_EXP_POS_LE];
    MATCH_MP_TAC(REAL_ARITH `x = y ==> x <= y`) THEN
    REWRITE_TAC[REAL_EXP_NEG] THEN
    MP_TAC(SPEC `k * t` REAL_EXP_POS_LT) THEN CONV_TAC REAL_FIELD]);;

(* ------------------------------------------------------------------------- *)
(* Part 2: separable space-time products a(t) b1(x1) b2(x2) b3(x3), their  *)
(* classical iterated partials (factor k is differentiated once for each    *)
(* occurrence of k in the list), smoothness, and the decay conditions.      *)
(* ------------------------------------------------------------------------- *)

let ns_sanity_count = define
 `(ns_sanity_count (k:num) [] = 0) /\
  (ns_sanity_count k (CONS (j:num) l) =
     if j = k then SUC(ns_sanity_count k l) else ns_sanity_count k l)`;;

let ns_sanity_sep = new_definition
 `ns_sanity_sep (a:real->real) (b1:real->real) (b2:real->real) (b3:real->real) =
    \(x:real^3) (t:real). a t * b1 (x$1) * b2 (x$2) * b3 (x$3)`;;

let NS_SANITY_SHIFT_DERIV = prove
 (`!(f:real->real) f' a.
     (f has_real_derivative f') (atreal a)
     ==> ((\s. f(a + s)) has_real_derivative f') (atreal (&0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\s:real. a + s`; `f:real->real`; `&1`; `f':real`; `&0`]
    REAL_DIFF_CHAIN_ATREAL) THEN
  REWRITE_TAC[o_DEF; REAL_ADD_RID; REAL_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[] THEN REAL_DIFF_TAC THEN REAL_ARITH_TAC);;

let NS_SANITY_SEP_ITER = prove
 (`!(A:num->real->real) B1 B2 B3.
     (!n y. (A n has_real_derivative A (SUC n) y) (atreal y)) /\
     (!n y. (B1 n has_real_derivative B1 (SUC n) y) (atreal y)) /\
     (!n y. (B2 n has_real_derivative B2 (SUC n) y) (atreal y)) /\
     (!n y. (B3 n has_real_derivative B3 (SUC n) y) (atreal y))
     ==> !l. ALL (\k. k <= 3) l
             ==> !x t. &0 <= t
                       ==> ns_iter_partial l (ns_sanity_sep (A 0) (B1 0) (B2 0) (B3 0)) x t =
                           ns_sanity_sep (A (ns_sanity_count 0 l)) (B1 (ns_sanity_count 1 l))
                                         (B2 (ns_sanity_count 2 l)) (B3 (ns_sanity_count 3 l))
                                         x t`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC list_INDUCT THEN REWRITE_TAC[ns_iter_partial; ns_sanity_count; ALL] THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `l:num list`] THEN
  DISCH_THEN(fun ih -> STRIP_TAC THEN MP_TAC ih) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MAP_EVERY X_GEN_TAC [`x:real^3`; `t:real`] THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `ns_partial k (ns_sanity_sep (A (ns_sanity_count 0 l)) (B1 (ns_sanity_count 1 l))
                   (B2 (ns_sanity_count 2 l)) (B3 (ns_sanity_count 3 l))) x t` THEN
  CONJ_TAC THENL [MATCH_MP_TAC NS_SANITY_PARTIAL_CONG THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `k = 0 \/ k = 1 \/ k = 2 \/ k = 3` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[ns_sanity_sep] THENL
   [MATCH_MP_TAC NS_SANITY_PARTIAL_TIME THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_RMUL_ATREAL THEN ASM_REWRITE_TAC[ETA_AX];
    MATCH_MP_TAC NS_SANITY_PARTIAL_SPACE THEN ASM_REWRITE_TAC[ARITH_EQ; NS_SANITY_LINE] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_RMUL_ATREAL THEN
    MATCH_MP_TAC NS_SANITY_SHIFT_DERIV THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_SANITY_PARTIAL_SPACE THEN ASM_REWRITE_TAC[ARITH_EQ; NS_SANITY_LINE] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_RMUL_ATREAL THEN
    MATCH_MP_TAC NS_SANITY_SHIFT_DERIV THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_SANITY_PARTIAL_SPACE THEN ASM_REWRITE_TAC[ARITH_EQ; NS_SANITY_LINE] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
    MATCH_MP_TAC NS_SANITY_SHIFT_DERIV THEN ASM_REWRITE_TAC[]]);;

let NS_SANITY_PROD4_LE = prove
 (`!a b c d. &0 <= a /\ &0 <= b /\ &0 <= c /\ &0 <= d
             ==> &1 + a + b + c + d <= (&1 + a) * (&1 + b) * (&1 + c) * (&1 + d)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 + c + d <= (&1 + c) * (&1 + d)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`c:real`; `d:real`] REAL_LE_MUL) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 + b + c + d <= (&1 + b) * (&1 + c) * (&1 + d)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&1 + b) * (&1 + c + d)` THEN
    CONJ_TAC THENL
     [MP_TAC(SPECL [`b:real`; `c + d:real`] REAL_LE_MUL) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&1 + a) * (&1 + b + c + d)` THEN
  CONJ_TAC THENL
   [MP_TAC(SPECL [`a:real`; `b + c + d:real`] REAL_LE_MUL) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

let NS_SANITY_PROD_DECAY = prove
 (`!a b1 b2 b3 Ca C1 C2 C3 K (x:real^3) t.
     &0 <= t /\
     abs a <= Ca / (&1 + t) pow K /\
     abs b1 <= C1 / (&1 + abs(x$1)) pow K /\
     abs b2 <= C2 / (&1 + abs(x$2)) pow K /\
     abs b3 <= C3 / (&1 + abs(x$3)) pow K
     ==> abs(a * b1 * b2 * b3) <= (Ca * C1 * C2 * C3) / (&1 + norm x + t) pow K`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `&0 < (&1 + t) pow K /\ &0 < (&1 + abs((x:real^3)$1)) pow K /\
    &0 < (&1 + abs((x:real^3)$2)) pow K /\ &0 < (&1 + abs((x:real^3)$3)) pow K /\
    &0 < (&1 + norm(x:real^3) + t) pow K`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LT THEN
    MP_TAC(ISPEC `x:real^3` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY UNDISCH_TAC
   [`abs a <= Ca / (&1 + t) pow K`;
    `abs b1 <= C1 / (&1 + abs((x:real^3)$1)) pow K`;
    `abs b2 <= C2 / (&1 + abs((x:real^3)$2)) pow K`;
    `abs b3 <= C3 / (&1 + abs((x:real^3)$3)) pow K`] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN
   `(&1 + norm(x:real^3) + t) pow K <=
    (&1 + t) pow K * (&1 + abs(x$1)) pow K * (&1 + abs(x$2)) pow K * (&1 + abs(x$3)) pow K`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_MUL] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    CONJ_TAC THENL [MP_TAC(ISPEC `x:real^3` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&1 + t + abs((x:real^3)$1) + abs(x$2) + abs(x$3)` THEN CONJ_TAC THENL
     [MP_TAC(ISPEC `x:real^3` NORM_LE_L1) THEN
      REWRITE_TAC[DIMINDEX_3; SUM_3] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC NS_SANITY_PROD4_LE THEN ASM_REWRITE_TAC[REAL_ABS_POS]];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `abs(a * b1 * b2 * b3) *
              ((&1 + t) pow K * (&1 + abs((x:real^3)$1)) pow K *
               (&1 + abs(x$2)) pow K * (&1 + abs(x$3)) pow K)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `abs(a * b1 * b2 * b3) *
    ((&1 + t) pow K * (&1 + abs((x:real^3)$1)) pow K *
     (&1 + abs(x$2)) pow K * (&1 + abs(x$3)) pow K) =
    (abs a * (&1 + t) pow K) * (abs b1 * (&1 + abs(x$1)) pow K) *
    (abs b2 * (&1 + abs(x$2)) pow K) * (abs b3 * (&1 + abs(x$3)) pow K)`
  SUBST1_TAC THENL [REWRITE_TAC[REAL_ABS_MUL] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_ABS_POS; REAL_LT_IMP_LE];
    ASM_REWRITE_TAC[];
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_ABS_POS; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_ABS_POS; REAL_LT_IMP_LE];
    ASM_REWRITE_TAC[];
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_ABS_POS; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_ABS_POS; REAL_LT_IMP_LE];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_ABS_POS; REAL_LT_IMP_LE];
    ASM_REWRITE_TAC[]]);;

let ns_sanity_fdecay = new_definition
 `ns_sanity_fdecay (g:real^3->real->real) <=>
    !l K. ALL (\k. k <= 3) l
          ==> ?C. !x t. &0 <= t
                        ==> abs(ns_iter_partial l g x t) <= C / (&1 + norm x + t) pow K`;;

let ns_sanity_idecay = new_definition
 `ns_sanity_idecay (g:real^3->real->real) <=>
    !l K. ALL (\k. 1 <= k /\ k <= 3) l
          ==> ?C. !x. abs(ns_iter_partial l g x (&0)) <= C / (&1 + norm x) pow K`;;

let NS_SANITY_FORCE_DECAY_COMPONENTS = prove
 (`!f:real^3->real->real^3.
     ns_force_decay f <=> !i. 1 <= i /\ i <= 3 ==> ns_sanity_fdecay (\x t. f x t$i)`,
  REWRITE_TAC[ns_force_decay; ns_sanity_fdecay] THEN MESON_TAC[]);;

let NS_SANITY_INITIAL_DECAY_COMPONENTS = prove
 (`!u0:real^3->real^3.
     ns_initial_decay u0 <=> !i. 1 <= i /\ i <= 3 ==> ns_sanity_idecay (\x t. u0 x$i)`,
  REWRITE_TAC[ns_initial_decay; ns_sanity_idecay] THEN MESON_TAC[]);;

let NS_SANITY_SEP_FDECAY = prove
 (`!(A:num->real->real) B1 B2 B3.
     (!n y. (A n has_real_derivative A (SUC n) y) (atreal y)) /\
     (!n y. (B1 n has_real_derivative B1 (SUC n) y) (atreal y)) /\
     (!n y. (B2 n has_real_derivative B2 (SUC n) y) (atreal y)) /\
     (!n y. (B3 n has_real_derivative B3 (SUC n) y) (atreal y)) /\
     (!n K. ?C. !t. &0 <= t ==> abs(A n t) <= C / (&1 + t) pow K) /\
     (!n K. ?C. !y. abs(B1 n y) <= C / (&1 + abs y) pow K) /\
     (!n K. ?C. !y. abs(B2 n y) <= C / (&1 + abs y) pow K) /\
     (!n K. ?C. !y. abs(B3 n y) <= C / (&1 + abs y) pow K)
     ==> ns_sanity_fdecay (ns_sanity_sep (A 0) (B1 0) (B2 0) (B3 0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_sanity_fdecay] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `K:num`] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`ns_sanity_count 0 l`; `K:num`]
    (ASSUME `!n K. ?C. !t. &0 <= t ==> abs((A:num->real->real) n t) <= C / (&1 + t) pow K`)) THEN
  DISCH_THEN(X_CHOOSE_TAC `Ca:real`) THEN
  MP_TAC(SPECL [`ns_sanity_count 1 l`; `K:num`]
    (ASSUME `!n K. ?C. !y. abs((B1:num->real->real) n y) <= C / (&1 + abs y) pow K`)) THEN
  DISCH_THEN(X_CHOOSE_TAC `C1:real`) THEN
  MP_TAC(SPECL [`ns_sanity_count 2 l`; `K:num`]
    (ASSUME `!n K. ?C. !y. abs((B2:num->real->real) n y) <= C / (&1 + abs y) pow K`)) THEN
  DISCH_THEN(X_CHOOSE_TAC `C2:real`) THEN
  MP_TAC(SPECL [`ns_sanity_count 3 l`; `K:num`]
    (ASSUME `!n K. ?C. !y. abs((B3:num->real->real) n y) <= C / (&1 + abs y) pow K`)) THEN
  DISCH_THEN(X_CHOOSE_TAC `C3:real`) THEN
  EXISTS_TAC `Ca * C1 * C2 * C3:real` THEN
  MAP_EVERY X_GEN_TAC [`x:real^3`; `t:real`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`A:num->real->real`; `B1:num->real->real`; `B2:num->real->real`;
                 `B3:num->real->real`] NS_SANITY_SEP_ITER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[ns_sanity_sep] THEN MATCH_MP_TAC NS_SANITY_PROD_DECAY THEN
  ASM_SIMP_TAC[]);;

let NS_SANITY_SEP_IDECAY = prove
 (`!(A:num->real->real) B1 B2 B3.
     (!n y. (A n has_real_derivative A (SUC n) y) (atreal y)) /\
     (!n y. (B1 n has_real_derivative B1 (SUC n) y) (atreal y)) /\
     (!n y. (B2 n has_real_derivative B2 (SUC n) y) (atreal y)) /\
     (!n y. (B3 n has_real_derivative B3 (SUC n) y) (atreal y)) /\
     (!n K. ?C. !y. abs(B1 n y) <= C / (&1 + abs y) pow K) /\
     (!n K. ?C. !y. abs(B2 n y) <= C / (&1 + abs y) pow K) /\
     (!n K. ?C. !y. abs(B3 n y) <= C / (&1 + abs y) pow K)
     ==> ns_sanity_idecay (ns_sanity_sep (A 0) (B1 0) (B2 0) (B3 0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_sanity_idecay] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `K:num`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `ALL (\k. k <= 3) l` ASSUME_TAC THENL
   [MATCH_MP_TAC ALL_IMP THEN EXISTS_TAC `\k. 1 <= k /\ k <= 3` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`ns_sanity_count 1 l`; `K:num`]
    (ASSUME `!n K. ?C. !y. abs((B1:num->real->real) n y) <= C / (&1 + abs y) pow K`)) THEN
  DISCH_THEN(X_CHOOSE_TAC `C1:real`) THEN
  MP_TAC(SPECL [`ns_sanity_count 2 l`; `K:num`]
    (ASSUME `!n K. ?C. !y. abs((B2:num->real->real) n y) <= C / (&1 + abs y) pow K`)) THEN
  DISCH_THEN(X_CHOOSE_TAC `C2:real`) THEN
  MP_TAC(SPECL [`ns_sanity_count 3 l`; `K:num`]
    (ASSUME `!n K. ?C. !y. abs((B3:num->real->real) n y) <= C / (&1 + abs y) pow K`)) THEN
  DISCH_THEN(X_CHOOSE_TAC `C3:real`) THEN
  EXISTS_TAC `abs((A:num->real->real) (ns_sanity_count 0 l) (&0)) * C1 * C2 * C3` THEN
  X_GEN_TAC `x:real^3` THEN
  MP_TAC(ISPECL [`A:num->real->real`; `B1:num->real->real`; `B2:num->real->real`;
                 `B3:num->real->real`] NS_SANITY_SEP_ITER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`x:real^3`; `&0`]) THEN
  REWRITE_TAC[REAL_LE_REFL] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[ns_sanity_sep] THEN
  MP_TAC(ISPECL [`(A:num->real->real) (ns_sanity_count 0 l) (&0)`;
                 `(B1:num->real->real) (ns_sanity_count 1 l) ((x:real^3)$1)`;
                 `(B2:num->real->real) (ns_sanity_count 2 l) ((x:real^3)$2)`;
                 `(B3:num->real->real) (ns_sanity_count 3 l) ((x:real^3)$3)`;
                 `abs((A:num->real->real) (ns_sanity_count 0 l) (&0))`;
                 `C1:real`; `C2:real`; `C3:real`; `K:num`; `x:real^3`; `&0`]
    NS_SANITY_PROD_DECAY) THEN
  ASM_SIMP_TAC[REAL_ADD_RID; REAL_LE_REFL; REAL_POW_ONE; REAL_DIV_1]);;

let NS_SANITY_SM_SEQ = prove
 (`!(D:num->real->real) (f:real^M->real) s.
     open s /\ (!n y. (D n has_real_derivative D (SUC n) y) (atreal y)) /\
     smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(D 0 (f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `(:real^1)`; `\x:real^M. lift((f:real^M->real) x)`;
                 `(D:num->real->real) 0`] SMOOTH_MAP_ON_LIFT_COMPOSE_1D) THEN
  ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV; LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(ISPECL [`(:real)`; `D:num->real->real`] SMOOTH_MAP_ON_REAL_SEQUENCE) THEN
  ASM_REWRITE_TAC[REAL_OPEN_UNIV; IN_UNIV; IMAGE_LIFT_UNIV] THEN SIMP_TAC[]);;

let NS_SANITY_SEP_SMOOTH = prove
 (`!(A:num->real->real) B1 B2 B3.
     (!n y. (A n has_real_derivative A (SUC n) y) (atreal y)) /\
     (!n y. (B1 n has_real_derivative B1 (SUC n) y) (atreal y)) /\
     (!n y. (B2 n has_real_derivative B2 (SUC n) y) (atreal y)) /\
     (!n y. (B3 n has_real_derivative B3 (SUC n) y) (atreal y))
     ==> ns_smooth (ns_sanity_sep (A 0) (B1 0) (B2 0) (B3 0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_sanity_sep (A 0) (B1 0) (B2 0) (B3 0) =
    ns_curry_scalar (\z:real^(3,1)finite_sum.
       lift((A:num->real->real) 0 (drop(sndcart z)) * (B1:num->real->real) 0 (fstcart z$1) *
            (B2:num->real->real) 0 (fstcart z$2) * (B3:num->real->real) 0 (fstcart z$3)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_sanity_sep; ns_curry_scalar; FSTCART_PASTECART;
                SNDCART_PASTECART; LIFT_DROP];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_BRIDGE_SMOOTH THEN EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
  REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN
  REPEAT(MATCH_MP_TAC NS_SANITY_SM_MUL THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC) THEN
  MATCH_MP_TAC NS_SANITY_SM_SEQ THEN
  ASM_SIMP_TAC[OPEN_UNIV; NS_SANITY_SM_TIME; NS_SANITY_SM_SPACE]);;

let NS_SANITY_FDECAY_ADD = prove
 (`!(g:real^3->real->real) h.
     ns_smooth g /\ ns_smooth h /\ ns_sanity_fdecay g /\ ns_sanity_fdecay h
     ==> ns_sanity_fdecay (\x t. g x t + h x t)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_sanity_fdecay] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "g") (LABEL_TAC "h")))) THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `K:num`] THEN DISCH_TAC THEN
  REMOVE_THEN "g" (MP_TAC o SPECL [`l:num list`; `K:num`]) THEN
  REMOVE_THEN "h" (MP_TAC o SPECL [`l:num list`; `K:num`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `C2:real`) THEN DISCH_THEN(X_CHOOSE_TAC `C1:real`) THEN
  EXISTS_TAC `C1 + C2:real` THEN MAP_EVERY X_GEN_TAC [`x:real^3`; `t:real`] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `g:real^3->real->real`; `h:real^3->real->real`]
    NS_SANITY_ITER_PARTIAL_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> ASM_SIMP_TAC[th]) THEN
  REWRITE_TAC[real_div; REAL_ADD_RDISTRIB] THEN REWRITE_TAC[GSYM real_div] THEN
  MATCH_MP_TAC(REAL_ARITH `abs a <= x /\ abs b <= y ==> abs(a + b) <= x + y`) THEN
  ASM_SIMP_TAC[]);;

let NS_SANITY_FDECAY_ZERO = prove
 (`ns_sanity_fdecay (\x:real^3 t:real. &0)`,
  REWRITE_TAC[ns_sanity_fdecay] THEN REPEAT STRIP_TAC THEN EXISTS_TAC `&0` THEN
  SIMP_TAC[NS_ITER_PARTIAL_ZERO; REAL_ABS_NUM; real_div; REAL_MUL_LZERO; REAL_LE_REFL]);;

let NS_SANITY_IDECAY_ZERO = prove
 (`ns_sanity_idecay (\x:real^3 t:real. &0)`,
  REWRITE_TAC[ns_sanity_idecay] THEN REPEAT STRIP_TAC THEN EXISTS_TAC `&0` THEN
  SIMP_TAC[NS_ITER_PARTIAL_ZERO; REAL_LE_REFL; REAL_ABS_NUM; real_div; REAL_MUL_LZERO]);;

(* Wrappers for one term c exp(-k t) h1(x1) h2(x2) h3(x3) with Gaussian     *)
(* factors h_i in ns_sanity_pe b_i, b_i < 0.                                 *)
let NS_SANITY_TERM_FDECAY = prove
 (`!c k b1 b2 b3 h1 h2 h3.
     &0 < k /\ b1 < &0 /\ b2 < &0 /\ b3 < &0 /\
     ns_sanity_pe b1 h1 /\ ns_sanity_pe b2 h2 /\ ns_sanity_pe b3 h3
     ==> ns_smooth (ns_sanity_sep (\t. c * exp(--(k * t))) h1 h2 h3) /\
         ns_sanity_fdecay (ns_sanity_sep (\t. c * exp(--(k * t))) h1 h2 h3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`b1:real`; `h1:real->real`] NS_SANITY_PE_SEQUENCE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `D1:num->real->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`b2:real`; `h2:real->real`] NS_SANITY_PE_SEQUENCE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `D2:num->real->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`b3:real`; `h3:real->real`] NS_SANITY_PE_SEQUENCE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `D3:num->real->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ns_sanity_sep (\t. c * exp(--(k * t))) h1 h2 h3 =
    ns_sanity_sep ((\n t. c * (--k) pow n * exp(--(k * t))) 0) (D1 0) (D2 0) (D3 0)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[real_pow; REAL_MUL_LID]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_SANITY_SEP_SMOOTH THEN ASM_REWRITE_TAC[NS_SANITY_EXPT_DERIV];
    MATCH_MP_TAC NS_SANITY_SEP_FDECAY THEN
    ASM_SIMP_TAC[NS_SANITY_EXPT_DERIV; NS_SANITY_EXPT_DECAY] THEN
    REPEAT CONJ_TAC THEN GEN_TAC THEN MATCH_MP_TAC NS_SANITY_PE_DECAY THENL
     [EXISTS_TAC `b1:real`; EXISTS_TAC `b2:real`; EXISTS_TAC `b3:real`] THEN
    ASM_REWRITE_TAC[ETA_AX]]);;

let NS_SANITY_CONST_SEQ_DERIV = prove
 (`!c n y. ((\t:real. c * &0 pow n) has_real_derivative c * &0 pow (SUC n)) (atreal y)`,
  REWRITE_TAC[real_pow; REAL_MUL_LZERO; REAL_MUL_RZERO; HAS_REAL_DERIVATIVE_CONST]);;

let NS_SANITY_TERM_IDECAY = prove
 (`!c b1 b2 b3 h1 h2 h3.
     b1 < &0 /\ b2 < &0 /\ b3 < &0 /\
     ns_sanity_pe b1 h1 /\ ns_sanity_pe b2 h2 /\ ns_sanity_pe b3 h3
     ==> ns_sanity_idecay (ns_sanity_sep (\t. c) h1 h2 h3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`b1:real`; `h1:real->real`] NS_SANITY_PE_SEQUENCE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `D1:num->real->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`b2:real`; `h2:real->real`] NS_SANITY_PE_SEQUENCE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `D2:num->real->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`b3:real`; `h3:real->real`] NS_SANITY_PE_SEQUENCE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `D3:num->real->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ns_sanity_sep (\t. c) h1 h2 h3 =
    ns_sanity_sep ((\n t:real. c * &0 pow n) 0) (D1 0) (D2 0) (D3 0)`
  SUBST1_TAC THENL
   [ASM_REWRITE_TAC[real_pow; REAL_MUL_RID]; ALL_TAC] THEN
  MATCH_MP_TAC NS_SANITY_SEP_IDECAY THEN
  ASM_REWRITE_TAC[NS_SANITY_CONST_SEQ_DERIV] THEN
  REPEAT CONJ_TAC THEN GEN_TAC THEN MATCH_MP_TAC NS_SANITY_PE_DECAY THENL
   [EXISTS_TAC `b1:real`; EXISTS_TAC `b2:real`; EXISTS_TAC `b3:real`] THEN
  ASM_REWRITE_TAC[ETA_AX]);;


(* ========================================================================= *)
(* P2: a forced solution on R^3 with non-zero data.  w is the curl of      *)
(* (0, 0, exp(-|x|^2)), u = exp(-t) w, p = 0, and the force is the         *)
(* residual of (u, 0), given explicitly by                                  *)
(*   f = -exp(-t) (1 + nu (4 |x|^2 - 10)) w - 4 exp(-2t) exp(-2|x|^2) (x1, x2, 0) *)
(* (from (w . grad) w = -4 exp(-2|x|^2) (x1, x2, 0) and                     *)
(* Laplacian w = (4 |x|^2 - 10) w).                                          *)
(* ========================================================================= *)

let ns_sanity_w = new_definition
 `ns_sanity_w (x:real^3) =
    exp(--(norm x pow 2)) % vector[--(&2 * x$2); &2 * x$1; &0]:real^3`;;

let ns_sanity_u = new_definition
 `ns_sanity_u (x:real^3) (t:real) = exp(--t) % ns_sanity_w x`;;

let ns_sanity_ff = new_definition
 `ns_sanity_ff nu (x:real^3) (t:real) =
    (--(exp(--t) * (&1 + nu * (&4 * norm x pow 2 - &10)))) % ns_sanity_w x -
    (&4 * exp(--(&2 * t)) * exp(--(&2 * norm x pow 2))) % vector[x$1; x$2; &0]:real^3`;;

let NS_SANITY_W_COMPONENTS = prove
 (`!x:real^3.
     ns_sanity_w x$1 = --(&2 * x$2) * exp(--(norm x pow 2)) /\
     ns_sanity_w x$2 = &2 * x$1 * exp(--(norm x pow 2)) /\
     ns_sanity_w x$3 = &0`,
  REWRITE_TAC[ns_sanity_w; VECTOR_MUL_COMPONENT; VECTOR_3] THEN REAL_ARITH_TAC);;

let NS_SANITY_U_COMPONENTS = prove
 (`!(x:real^3) t.
     ns_sanity_u x t$1 = exp(--t) * --(&2 * x$2) * exp(--(norm x pow 2)) /\
     ns_sanity_u x t$2 = exp(--t) * &2 * x$1 * exp(--(norm x pow 2)) /\
     ns_sanity_u x t$3 = &0`,
  REWRITE_TAC[ns_sanity_u; VECTOR_MUL_COMPONENT; NS_SANITY_W_COMPONENTS] THEN
  REAL_ARITH_TAC);;

let NS_SANITY_FF_COMPONENTS = prove
 (`!nu (x:real^3) t.
     ns_sanity_ff nu x t$1 =
       --(exp(--t) * (&1 + nu * (&4 * norm x pow 2 - &10))) *
       (--(&2 * x$2) * exp(--(norm x pow 2))) -
       &4 * exp(--(&2 * t)) * exp(--(&2 * norm x pow 2)) * x$1 /\
     ns_sanity_ff nu x t$2 =
       --(exp(--t) * (&1 + nu * (&4 * norm x pow 2 - &10))) *
       (&2 * x$1 * exp(--(norm x pow 2))) -
       &4 * exp(--(&2 * t)) * exp(--(&2 * norm x pow 2)) * x$2 /\
     ns_sanity_ff nu x t$3 = &0`,
  REWRITE_TAC[ns_sanity_ff; VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT;
              NS_SANITY_W_COMPONENTS; VECTOR_3] THEN
  REAL_ARITH_TAC);;

let NS_SANITY_U3_ZERO = prove
 (`(\(x:real^3) (t:real). ns_sanity_u x t$3) = (\x t. &0)`,
  REWRITE_TAC[FUN_EQ_THM; NS_SANITY_U_COMPONENTS]);;

let NS_SANITY_FF3_ZERO = prove
 (`!nu. (\(x:real^3) (t:real). ns_sanity_ff nu x t$3) = (\x t. &0)`,
  REWRITE_TAC[FUN_EQ_THM; NS_SANITY_FF_COMPONENTS]);;

let NS_SANITY_W3_ZERO = prove
 (`(\(x:real^3) (t:real). ns_sanity_w x$3) = (\x t. &0)`,
  REWRITE_TAC[FUN_EQ_THM; NS_SANITY_W_COMPONENTS]);;

(* Splitting the Gaussians into products of one-variable Gaussians.          *)
let NS_SANITY_GAUSS_SPLIT = prove
 (`!b (x:real^3). exp(b * norm x pow 2) =
                  exp(b * x$1 pow 2) * exp(b * x$2 pow 2) * exp(b * x$3 pow 2)`,
  REWRITE_TAC[NORM_POW_2; DOT_3; GSYM REAL_EXP_ADD] THEN REPEAT GEN_TAC THEN
  AP_TERM_TAC THEN REAL_ARITH_TAC);;

let NS_SANITY_GAUSS_SPLIT1 = prove
 (`!x:real^3. exp(--(norm x pow 2)) =
              exp(--(&1) * x$1 pow 2) * exp(--(&1) * x$2 pow 2) * exp(--(&1) * x$3 pow 2)`,
  GEN_TAC THEN REWRITE_TAC[GSYM NS_SANITY_GAUSS_SPLIT] THEN AP_TERM_TAC THEN
  REAL_ARITH_TAC);;

let NS_SANITY_GAUSS_SPLIT2 = prove
 (`!x:real^3. exp(--(&2 * norm x pow 2)) =
              exp(--(&2) * x$1 pow 2) * exp(--(&2) * x$2 pow 2) * exp(--(&2) * x$3 pow 2)`,
  GEN_TAC THEN REWRITE_TAC[GSYM NS_SANITY_GAUSS_SPLIT] THEN AP_TERM_TAC THEN
  REAL_ARITH_TAC);;

let NS_SANITY_PE_MONO = prove
 (`!b q. polynomial_function q ==> ns_sanity_pe b (\y. q y * exp(b * y pow 2))`,
  REWRITE_TAC[ns_sanity_pe] THEN MESON_TAC[]);;

let NS_SANITY_PE_FACTORS = prove
 (`!b. ns_sanity_pe b (\y. &1 * exp(b * y pow 2)) /\
       ns_sanity_pe b (\y. y * exp(b * y pow 2)) /\
       ns_sanity_pe b (\y. y pow 2 * exp(b * y pow 2)) /\
       ns_sanity_pe b (\y. y pow 3 * exp(b * y pow 2))`,
  GEN_TAC THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_SANITY_PE_MONO THEN
  SIMP_TAC[POLYNOMIAL_FUNCTION_CONST; POLYNOMIAL_FUNCTION_ID; POLYNOMIAL_FUNCTION_POW]);;

(* ------------------------------------------------------------------------- *)
(* The datum w: smooth, divergence-free, rapidly decaying.                  *)
(* ------------------------------------------------------------------------- *)

let NS_SANITY_W_SMOOTH = prove
 (`ns_smooth_field (\(x:real^3) (t:real). ns_sanity_w x)`,
  SUBGOAL_THEN `(\(x:real^3) (t:real). ns_sanity_w x) =
                ns_curry (\z:real^(3,1)finite_sum. ns_sanity_w (fstcart z))`
    SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_curry; FSTCART_PASTECART]; ALL_TAC] THEN
  MATCH_MP_TAC NS_BRIDGE_SMOOTH_FIELD THEN EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
  REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN
  MATCH_MP_TAC NS_SANITY_SM_COMPONENTS THEN
  REWRITE_TAC[FORALL_3; NS_SANITY_W_COMPONENTS; NORM_POW_2; DOT_3] THEN
  NS_SANITY_SMOOTH_TAC);;

let NS_SANITY_W_D1 = prove
 (`!(x:real^3) t. &0 <= t
     ==> ns_partial 1 (\x:real^3 t:real. ns_sanity_w x$1) x t =
         &4 * x$1 * x$2 * exp(--(norm x pow 2))`,
  NS_SANITY_DT_SPACE [NS_SANITY_W_COMPONENTS; NORM_POW_2; DOT_3]);;

let NS_SANITY_W_D2 = prove
 (`!(x:real^3) t. &0 <= t
     ==> ns_partial 2 (\x:real^3 t:real. ns_sanity_w x$2) x t =
         --(&4 * x$1 * x$2 * exp(--(norm x pow 2)))`,
  NS_SANITY_DT_SPACE [NS_SANITY_W_COMPONENTS; NORM_POW_2; DOT_3]);;

let NS_SANITY_W_INITIAL_FIELD = prove
 (`ns_initial_field ns_sanity_w`,
  REWRITE_TAC[ns_initial_field; NS_SANITY_W_SMOOTH] THEN
  GEN_TAC THEN REWRITE_TAC[SUM_3; NS_SANITY_W3_ZERO] THEN
  SIMP_TAC[NS_SANITY_W_D1; NS_SANITY_W_D2; NS_PARTIAL_ZERO; REAL_LE_REFL] THEN
  REAL_ARITH_TAC);;

let NS_SANITY_W_INITIAL_DECAY = prove
 (`ns_initial_decay ns_sanity_w`,
  REWRITE_TAC[NS_SANITY_INITIAL_DECAY_COMPONENTS; FORALL_3; NS_SANITY_W3_ZERO;
              NS_SANITY_IDECAY_ZERO] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\(x:real^3) (t:real). ns_sanity_w x$1) =
      ns_sanity_sep (\t. --(&2)) (\y. &1 * exp(--(&1) * y pow 2))
                    (\y. y * exp(--(&1) * y pow 2)) (\y. &1 * exp(--(&1) * y pow 2))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_sanity_sep; NS_SANITY_W_COMPONENTS;
                  NS_SANITY_GAUSS_SPLIT1] THEN REAL_ARITH_TAC;
      ALL_TAC];
    SUBGOAL_THEN
     `(\(x:real^3) (t:real). ns_sanity_w x$2) =
      ns_sanity_sep (\t. &2) (\y. y * exp(--(&1) * y pow 2))
                    (\y. &1 * exp(--(&1) * y pow 2)) (\y. &1 * exp(--(&1) * y pow 2))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_sanity_sep; NS_SANITY_W_COMPONENTS;
                  NS_SANITY_GAUSS_SPLIT1] THEN REAL_ARITH_TAC;
      ALL_TAC]] THEN
  MATCH_MP_TAC NS_SANITY_TERM_IDECAY THEN
  MAP_EVERY EXISTS_TAC [`--(&1)`; `--(&1)`; `--(&1)`] THEN
  REWRITE_TAC[NS_SANITY_PE_FACTORS] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The force: smooth, and every derivative decays like (1 + |x| + t)^-K.    *)
(* ------------------------------------------------------------------------- *)

let NS_SANITY_FF_SMOOTH = prove
 (`!nu. ns_smooth_field (ns_sanity_ff nu)`,
  GEN_TAC THEN
  SUBGOAL_THEN `ns_sanity_ff nu =
                ns_curry (\z:real^(3,1)finite_sum. ns_sanity_ff nu (fstcart z) (drop(sndcart z)))`
    SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_curry; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_BRIDGE_SMOOTH_FIELD THEN EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
  REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN
  MATCH_MP_TAC NS_SANITY_SM_COMPONENTS THEN
  REWRITE_TAC[FORALL_3; NS_SANITY_FF_COMPONENTS; NORM_POW_2; DOT_3] THEN
  NS_SANITY_SMOOTH_TAC);;

let NS_SANITY_SMOOTH_FDECAY_ADD = prove
 (`!(g:real^3->real->real) h.
     (ns_smooth g /\ ns_sanity_fdecay g) /\ (ns_smooth h /\ ns_sanity_fdecay h)
     ==> ns_smooth (\x t. g x t + h x t) /\ ns_sanity_fdecay (\x t. g x t + h x t)`,
  SIMP_TAC[NS_SANITY_SMOOTH_ADD; NS_SANITY_FDECAY_ADD]);;

let NS_SANITY_FDECAY_ADD_TOP = prove
 (`!(g:real^3->real->real) h.
     (ns_smooth g /\ ns_sanity_fdecay g) /\ (ns_smooth h /\ ns_sanity_fdecay h)
     ==> ns_sanity_fdecay (\x t. g x t + h x t)`,
  SIMP_TAC[NS_SANITY_FDECAY_ADD]);;

let NS_SANITY_TERM_FDECAY_POLY = prove
 (`!c k b1 b2 b3 q1 q2 q3.
     &0 < k /\ b1 < &0 /\ b2 < &0 /\ b3 < &0 /\
     polynomial_function q1 /\ polynomial_function q2 /\ polynomial_function q3
     ==> ns_smooth (ns_sanity_sep (\t. c * exp(--(k * t)))
                     (\y. q1 y * exp(b1 * y pow 2)) (\y. q2 y * exp(b2 * y pow 2))
                     (\y. q3 y * exp(b3 * y pow 2))) /\
         ns_sanity_fdecay (ns_sanity_sep (\t. c * exp(--(k * t)))
                     (\y. q1 y * exp(b1 * y pow 2)) (\y. q2 y * exp(b2 * y pow 2))
                     (\y. q3 y * exp(b3 * y pow 2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_SANITY_TERM_FDECAY THEN
  MAP_EVERY EXISTS_TAC [`b1:real`; `b2:real`; `b3:real`] THEN
  ASM_SIMP_TAC[NS_SANITY_PE_MONO]);;

let NS_SANITY_FF_DECAY = prove
 (`!nu. ns_force_decay (ns_sanity_ff nu)`,
  GEN_TAC THEN
  REWRITE_TAC[NS_SANITY_FORCE_DECAY_COMPONENTS; FORALL_3; NS_SANITY_FF3_ZERO;
              NS_SANITY_FDECAY_ZERO] THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\(x:real^3) (t:real). ns_sanity_ff nu x t$1) =
      (\x t. ns_sanity_sep (\t. (&2 - &20 * nu) * exp(--(&1 * t)))
               (\y. &1 * exp(--(&1) * y pow 2)) (\y. y * exp(--(&1) * y pow 2))
               (\y. &1 * exp(--(&1) * y pow 2)) x t +
             (ns_sanity_sep (\t. (&8 * nu) * exp(--(&1 * t)))
               (\y. y pow 2 * exp(--(&1) * y pow 2)) (\y. y * exp(--(&1) * y pow 2))
               (\y. &1 * exp(--(&1) * y pow 2)) x t +
             (ns_sanity_sep (\t. (&8 * nu) * exp(--(&1 * t)))
               (\y. &1 * exp(--(&1) * y pow 2)) (\y. y pow 3 * exp(--(&1) * y pow 2))
               (\y. &1 * exp(--(&1) * y pow 2)) x t +
             (ns_sanity_sep (\t. (&8 * nu) * exp(--(&1 * t)))
               (\y. &1 * exp(--(&1) * y pow 2)) (\y. y * exp(--(&1) * y pow 2))
               (\y. y pow 2 * exp(--(&1) * y pow 2)) x t +
              ns_sanity_sep (\t. --(&4) * exp(--(&2 * t)))
               (\y. y * exp(--(&2) * y pow 2)) (\y. &1 * exp(--(&2) * y pow 2))
               (\y. &1 * exp(--(&2) * y pow 2)) x t))))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_sanity_sep; NS_SANITY_FF_COMPONENTS;
                  NS_SANITY_GAUSS_SPLIT1; NS_SANITY_GAUSS_SPLIT2] THEN
      REWRITE_TAC[NORM_POW_2; DOT_3; REAL_MUL_LID] THEN CONV_TAC REAL_RING;
      ALL_TAC];
    SUBGOAL_THEN
     `(\(x:real^3) (t:real). ns_sanity_ff nu x t$2) =
      (\x t. ns_sanity_sep (\t. (&20 * nu - &2) * exp(--(&1 * t)))
               (\y. y * exp(--(&1) * y pow 2)) (\y. &1 * exp(--(&1) * y pow 2))
               (\y. &1 * exp(--(&1) * y pow 2)) x t +
             (ns_sanity_sep (\t. --(&8 * nu) * exp(--(&1 * t)))
               (\y. y pow 3 * exp(--(&1) * y pow 2)) (\y. &1 * exp(--(&1) * y pow 2))
               (\y. &1 * exp(--(&1) * y pow 2)) x t +
             (ns_sanity_sep (\t. --(&8 * nu) * exp(--(&1 * t)))
               (\y. y * exp(--(&1) * y pow 2)) (\y. y pow 2 * exp(--(&1) * y pow 2))
               (\y. &1 * exp(--(&1) * y pow 2)) x t +
             (ns_sanity_sep (\t. --(&8 * nu) * exp(--(&1 * t)))
               (\y. y * exp(--(&1) * y pow 2)) (\y. &1 * exp(--(&1) * y pow 2))
               (\y. y pow 2 * exp(--(&1) * y pow 2)) x t +
              ns_sanity_sep (\t. --(&4) * exp(--(&2 * t)))
               (\y. &1 * exp(--(&2) * y pow 2)) (\y. y * exp(--(&2) * y pow 2))
               (\y. &1 * exp(--(&2) * y pow 2)) x t))))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_sanity_sep; NS_SANITY_FF_COMPONENTS;
                  NS_SANITY_GAUSS_SPLIT1; NS_SANITY_GAUSS_SPLIT2] THEN
      REWRITE_TAC[NORM_POW_2; DOT_3; REAL_MUL_LID] THEN CONV_TAC REAL_RING;
      ALL_TAC]] THEN
  MATCH_MP_TAC NS_SANITY_FDECAY_ADD_TOP THEN CONJ_TAC THEN
  REPEAT(MATCH_MP_TAC NS_SANITY_SMOOTH_FDECAY_ADD THEN CONJ_TAC) THEN
  REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC NS_SANITY_TERM_FDECAY_POLY THEN
  SIMP_TAC[POLYNOMIAL_FUNCTION_CONST; POLYNOMIAL_FUNCTION_ID; POLYNOMIAL_FUNCTION_POW] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The solution (u, 0): smoothness, partial derivatives, the equations.     *)
(* E = exp(-t), G = exp(-|x|^2) in the comments.                            *)
(* ------------------------------------------------------------------------- *)

(* As NS_SANITY_DT_SPACE, with numeral exponents (2 - 1) reduced before   *)
(* REAL_RING.                                                                 *)
let NS_SANITY_DT_SPACE_POW ths =
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_SANITY_PARTIAL_SPACE THEN
  ASM_REWRITE_TAC[ARITH_EQ] THEN
  ASM_SIMP_TAC ths THEN
  REWRITE_TAC[NS_SANITY_LINE] THEN
  REAL_DIFF_TAC THEN
  REWRITE_TAC[REAL_ADD_RID; REAL_ADD_LID; REAL_MUL_LZERO; REAL_MUL_RZERO] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  CONV_TAC REAL_RING;;

let NS_SANITY_U_SMOOTH = prove
 (`ns_smooth_field ns_sanity_u`,
  SUBGOAL_THEN `ns_sanity_u =
                ns_curry (\z:real^(3,1)finite_sum. ns_sanity_u (fstcart z) (drop(sndcart z)))`
    SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_curry; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_BRIDGE_SMOOTH_FIELD THEN EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
  REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN
  MATCH_MP_TAC NS_SANITY_SM_COMPONENTS THEN
  REWRITE_TAC[FORALL_3; NS_SANITY_U_COMPONENTS; NORM_POW_2; DOT_3] THEN
  NS_SANITY_SMOOTH_TAC);;

let NS_SANITY_U_D0_1 = prove
 (`!(x:real^3) t. &0 <= t
     ==> ns_partial 0 (\x t. ns_sanity_u x t$1) x t =
         &2 * x$2 * exp(--t) * exp(--(norm x pow 2))`,
  NS_SANITY_DT_TIME [NS_SANITY_U_COMPONENTS]);;

let NS_SANITY_U_D1_1 = prove
 (`!(x:real^3) t. &0 <= t
     ==> ns_partial 1 (\x t. ns_sanity_u x t$1) x t =
         &4 * x$1 * x$2 * exp(--t) * exp(--(norm x pow 2))`,
  NS_SANITY_DT_SPACE [NS_SANITY_U_COMPONENTS; NORM_POW_2; DOT_3]);;

let NS_SANITY_U_D2_1 = prove
 (`!(x:real^3) t. &0 <= t
     ==> ns_partial 2 (\x t. ns_sanity_u x t$1) x t =
         (&4 * x$2 pow 2 - &2) * exp(--t) * exp(--(norm x pow 2))`,
  NS_SANITY_DT_SPACE [NS_SANITY_U_COMPONENTS; NORM_POW_2; DOT_3]);;

let NS_SANITY_U_D3_1 = prove
 (`!(x:real^3) t. &0 <= t
     ==> ns_partial 3 (\x t. ns_sanity_u x t$1) x t =
         &4 * x$2 * x$3 * exp(--t) * exp(--(norm x pow 2))`,
  NS_SANITY_DT_SPACE [NS_SANITY_U_COMPONENTS; NORM_POW_2; DOT_3]);;

let NS_SANITY_U_D0_2 = prove
 (`!(x:real^3) t. &0 <= t
     ==> ns_partial 0 (\x t. ns_sanity_u x t$2) x t =
         --(&2 * x$1) * exp(--t) * exp(--(norm x pow 2))`,
  NS_SANITY_DT_TIME [NS_SANITY_U_COMPONENTS]);;

let NS_SANITY_U_D1_2 = prove
 (`!(x:real^3) t. &0 <= t
     ==> ns_partial 1 (\x t. ns_sanity_u x t$2) x t =
         (&2 - &4 * x$1 pow 2) * exp(--t) * exp(--(norm x pow 2))`,
  NS_SANITY_DT_SPACE [NS_SANITY_U_COMPONENTS; NORM_POW_2; DOT_3]);;

let NS_SANITY_U_D2_2 = prove
 (`!(x:real^3) t. &0 <= t
     ==> ns_partial 2 (\x t. ns_sanity_u x t$2) x t =
         --(&4 * x$1 * x$2) * exp(--t) * exp(--(norm x pow 2))`,
  NS_SANITY_DT_SPACE [NS_SANITY_U_COMPONENTS; NORM_POW_2; DOT_3]);;

let NS_SANITY_U_D3_2 = prove
 (`!(x:real^3) t. &0 <= t
     ==> ns_partial 3 (\x t. ns_sanity_u x t$2) x t =
         --(&4 * x$1 * x$3) * exp(--t) * exp(--(norm x pow 2))`,
  NS_SANITY_DT_SPACE [NS_SANITY_U_COMPONENTS; NORM_POW_2; DOT_3]);;

let NS_SANITY_U_D11_1 = prove
 (`!(x:real^3) t. &0 <= t
     ==> ns_partial 1 (ns_partial 1 (\x t. ns_sanity_u x t$1)) x t =
         (&4 * x$2 - &8 * x$1 pow 2 * x$2) * exp(--t) * exp(--(norm x pow 2))`,
  NS_SANITY_DT_SPACE [NS_SANITY_U_D1_1; NORM_POW_2; DOT_3]);;

let NS_SANITY_U_D22_1 = prove
 (`!(x:real^3) t. &0 <= t
     ==> ns_partial 2 (ns_partial 2 (\x t. ns_sanity_u x t$1)) x t =
         (&12 * x$2 - &8 * x$2 pow 3) * exp(--t) * exp(--(norm x pow 2))`,
  NS_SANITY_DT_SPACE_POW [NS_SANITY_U_D2_1; NORM_POW_2; DOT_3]);;

let NS_SANITY_U_D33_1 = prove
 (`!(x:real^3) t. &0 <= t
     ==> ns_partial 3 (ns_partial 3 (\x t. ns_sanity_u x t$1)) x t =
         (&4 * x$2 - &8 * x$2 * x$3 pow 2) * exp(--t) * exp(--(norm x pow 2))`,
  NS_SANITY_DT_SPACE [NS_SANITY_U_D3_1; NORM_POW_2; DOT_3]);;

let NS_SANITY_U_D11_2 = prove
 (`!(x:real^3) t. &0 <= t
     ==> ns_partial 1 (ns_partial 1 (\x t. ns_sanity_u x t$2)) x t =
         (&8 * x$1 pow 3 - &12 * x$1) * exp(--t) * exp(--(norm x pow 2))`,
  NS_SANITY_DT_SPACE_POW [NS_SANITY_U_D1_2; NORM_POW_2; DOT_3]);;

let NS_SANITY_U_D22_2 = prove
 (`!(x:real^3) t. &0 <= t
     ==> ns_partial 2 (ns_partial 2 (\x t. ns_sanity_u x t$2)) x t =
         (&8 * x$1 * x$2 pow 2 - &4 * x$1) * exp(--t) * exp(--(norm x pow 2))`,
  NS_SANITY_DT_SPACE [NS_SANITY_U_D2_2; NORM_POW_2; DOT_3]);;

let NS_SANITY_U_D33_2 = prove
 (`!(x:real^3) t. &0 <= t
     ==> ns_partial 3 (ns_partial 3 (\x t. ns_sanity_u x t$2)) x t =
         (&8 * x$1 * x$3 pow 2 - &4 * x$1) * exp(--t) * exp(--(norm x pow 2))`,
  NS_SANITY_DT_SPACE [NS_SANITY_U_D3_2; NORM_POW_2; DOT_3]);;

let NS_SANITY_EXP_T2 = prove
 (`!t. exp(--(&2 * t)) = exp(--t) pow 2`,
  GEN_TAC THEN REWRITE_TAC[GSYM REAL_EXP_N] THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

let NS_SANITY_EXP_X2 = prove
 (`!x:real^3. exp(--(&2 * norm x pow 2)) = exp(--(norm x pow 2)) pow 2`,
  GEN_TAC THEN REWRITE_TAC[GSYM REAL_EXP_N] THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

let NS_SANITY_U_EQUATIONS = prove
 (`!nu. ns_equations nu (ns_sanity_ff nu) ns_sanity_u (\x:real^3 t:real. &0)`,
  GEN_TAC THEN REWRITE_TAC[ns_equations] THEN
  MAP_EVERY X_GEN_TAC [`x:real^3`; `t:real`] THEN DISCH_TAC THEN
  REWRITE_TAC[FORALL_3; SUM_3; NS_SANITY_U3_ZERO] THEN
  ASM_SIMP_TAC[NS_PARTIAL_ZERO; NS_PARTIAL2_ZERO;
               NS_SANITY_U_D0_1; NS_SANITY_U_D1_1; NS_SANITY_U_D2_1; NS_SANITY_U_D3_1;
               NS_SANITY_U_D0_2; NS_SANITY_U_D1_2; NS_SANITY_U_D2_2; NS_SANITY_U_D3_2;
               NS_SANITY_U_D11_1; NS_SANITY_U_D22_1; NS_SANITY_U_D33_1;
               NS_SANITY_U_D11_2; NS_SANITY_U_D22_2; NS_SANITY_U_D33_2] THEN
  REWRITE_TAC[NS_SANITY_U_COMPONENTS; NS_SANITY_FF_COMPONENTS] THEN
  REWRITE_TAC[NS_SANITY_EXP_T2; NS_SANITY_EXP_X2] THEN
  REWRITE_TAC[NORM_POW_2; DOT_3] THEN
  REPEAT CONJ_TAC THEN CONV_TAC REAL_RING);;

let NS_SANITY_U_INITIAL = prove
 (`!x:real^3. ns_sanity_u x (&0) = ns_sanity_w x`,
  REWRITE_TAC[ns_sanity_u; REAL_NEG_0; REAL_EXP_0; VECTOR_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* Bounded energy of u: |u|^2 = exp(-2t) |w|^2 and |w|^2 decays fast.       *)
(* ------------------------------------------------------------------------- *)

let NS_SANITY_EXP_SQ = prove
 (`!a. exp(--(&2) * a) = exp(--(&1) * a) pow 2`,
  GEN_TAC THEN REWRITE_TAC[GSYM REAL_EXP_N] THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

let NS_SANITY_W_NORM2_SEP = prove
 (`!x:real^3.
     norm(ns_sanity_w x) pow 2 =
     ns_sanity_sep (\t. &4) (\y. y pow 2 * exp(--(&2) * y pow 2))
                   (\y. &1 * exp(--(&2) * y pow 2)) (\y. &1 * exp(--(&2) * y pow 2)) x (&0) +
     ns_sanity_sep (\t. &4) (\y. &1 * exp(--(&2) * y pow 2))
                   (\y. y pow 2 * exp(--(&2) * y pow 2)) (\y. &1 * exp(--(&2) * y pow 2)) x (&0)`,
  GEN_TAC THEN GEN_REWRITE_TAC LAND_CONV [NORM_POW_2] THEN
  REWRITE_TAC[DOT_3; NS_SANITY_W_COMPONENTS; NS_SANITY_GAUSS_SPLIT1; ns_sanity_sep;
              NS_SANITY_EXP_SQ] THEN
  CONV_TAC REAL_RING);;

let NS_SANITY_W_ENERGY_DECAY = prove
 (`?C. !x:real^3. norm(lift(norm(ns_sanity_w x) pow 2)) * (&1 + norm x) rpow &4 <= C`,
  MP_TAC(SPECL [`&4`; `--(&2)`; `--(&2)`; `--(&2)`;
                `\y:real. y pow 2 * exp(--(&2) * y pow 2)`;
                `\y:real. &1 * exp(--(&2) * y pow 2)`;
                `\y:real. &1 * exp(--(&2) * y pow 2)`] NS_SANITY_TERM_IDECAY) THEN
  MP_TAC(SPECL [`&4`; `--(&2)`; `--(&2)`; `--(&2)`;
                `\y:real. &1 * exp(--(&2) * y pow 2)`;
                `\y:real. y pow 2 * exp(--(&2) * y pow 2)`;
                `\y:real. &1 * exp(--(&2) * y pow 2)`] NS_SANITY_TERM_IDECAY) THEN
  REWRITE_TAC[NS_SANITY_PE_FACTORS; REAL_ARITH `--(&2) < &0`; ns_sanity_idecay] THEN
  DISCH_THEN(MP_TAC o SPECL [`[]:num list`; `4`]) THEN REWRITE_TAC[ALL; ns_iter_partial] THEN
  DISCH_THEN(X_CHOOSE_TAC `C2:real`) THEN
  DISCH_THEN(MP_TAC o SPECL [`[]:num list`; `4`]) THEN REWRITE_TAC[ALL; ns_iter_partial] THEN
  DISCH_THEN(X_CHOOSE_TAC `C1:real`) THEN
  EXISTS_TAC `C1 + C2:real` THEN X_GEN_TAC `x:real^3` THEN
  REWRITE_TAC[NORM_LIFT; RPOW_POW; NS_SANITY_W_NORM2_SEP] THEN
  SUBGOAL_THEN `&0 < (&1 + norm(x:real^3)) pow 4` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN MP_TAC(ISPEC `x:real^3` NORM_POS_LE) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real^3`) THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:real^3`) THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
  MATCH_MP_TAC(REAL_ARITH
   `abs(a + b) * d <= abs a * d + abs b * d
    ==> abs b * d <= c2 ==> abs a * d <= c1 ==> abs(a + b) * d <= c1 + c2`) THEN
  REWRITE_TAC[GSYM REAL_ADD_RDISTRIB] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC[REAL_ABS_TRIANGLE; REAL_LT_IMP_LE]);;

let NS_SANITY_SMOOTH3_TAC =
  REWRITE_TAC[real_div] THEN
  REPEAT(FIRST [MATCH_ACCEPT_TAC NS_SANITY_SM_CONST;
                MATCH_ACCEPT_TAC OPEN_UNIV;
                CONJ_TAC;
                MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COORDINATE;
                MATCH_MP_TAC NS_SANITY_SM_MUL;
                MATCH_MP_TAC NS_SANITY_SM_ADD;
                MATCH_MP_TAC NS_SANITY_SM_SUB;
                MATCH_MP_TAC NS_SANITY_SM_NEG;
                MATCH_MP_TAC NS_SANITY_SM_EXP;
                MATCH_MP_TAC NS_SANITY_SM_SIN;
                MATCH_MP_TAC NS_SANITY_SM_COS]);;

let NS_SANITY_W_SMOOTH3 = prove
 (`smooth_map_on (:real^3) ns_sanity_w`,
  MP_TAC(ISPECL [`(:real^3)`; `ns_sanity_w`] SMOOTH_MAP_ON_COMPONENTWISE) THEN
  REWRITE_TAC[OPEN_UNIV; DIMINDEX_3] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[FORALL_3; NS_SANITY_W_COMPONENTS; NORM_POW_2; DOT_3] THEN
  NS_SANITY_SMOOTH3_TAC);;

let NS_SANITY_U_ENERGY = prove
 (`ns_bounded_energy ns_sanity_u`,
  REWRITE_TAC[ns_bounded_energy] THEN
  SUBGOAL_THEN `(\x:real^3. lift(norm(ns_sanity_w x) pow 2)) absolutely_integrable_on (:real^3)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC NSR_DECAY_INTEGRABLE THEN
    X_CHOOSE_TAC `C:real` NS_SANITY_W_ENERGY_DECAY THEN
    MAP_EVERY EXISTS_TAC [`C:real`; `&4`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_NORM_POW2_OPEN THEN
    REWRITE_TAC[OPEN_UNIV; NS_SANITY_W_SMOOTH3];
    ALL_TAC] THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP ABSOLUTELY_INTEGRABLE_IMP_INTEGRABLE) THEN
  EXISTS_TAC `drop(integral (:real^3) (\x:real^3. lift(norm(ns_sanity_w x) pow 2))) + &1` THEN
  X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\x:real^3. lift(norm(ns_sanity_u x t) pow 2)) =
                (\x. exp(--t) pow 2 % lift(norm(ns_sanity_w x) pow 2))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_sanity_u; NORM_MUL; REAL_ABS_EXP; REAL_POW_MUL; LIFT_CMUL];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRABLE_CMUL; INTEGRAL_CMUL; DROP_CMUL] THEN
  SUBGOAL_THEN `&0 <= drop(integral (:real^3) (\x:real^3. lift(norm(ns_sanity_w x) pow 2)))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_DROP_POS THEN ASM_REWRITE_TAC[LIFT_DROP; REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(--t) pow 2 <= &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_1_LE THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `e * i <= &1 * i ==> e * i < i + &1`) THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]);;

(* P2.                                                                       *)
let NS_SANITY_FORCED_R3 = prove
 (`!nu. ns_initial_field ns_sanity_w /\ ns_initial_decay ns_sanity_w /\
        ns_smooth_field (ns_sanity_ff nu) /\ ns_force_decay (ns_sanity_ff nu) /\
        ns_smooth_field ns_sanity_u /\ ns_smooth (\x:real^3 t:real. &0) /\
        ns_equations nu (ns_sanity_ff nu) ns_sanity_u (\x t. &0) /\
        (!x. ns_sanity_u x (&0) = ns_sanity_w x) /\ ns_bounded_energy ns_sanity_u`,
  REWRITE_TAC[NS_SANITY_W_INITIAL_FIELD; NS_SANITY_W_INITIAL_DECAY; NS_SANITY_FF_SMOOTH;
              NS_SANITY_FF_DECAY; NS_SANITY_U_SMOOTH; NS_SMOOTH_ZERO; NS_SANITY_U_EQUATIONS;
              NS_SANITY_U_INITIAL; NS_SANITY_U_ENERGY]);;

(* The same, packaged: for every viscosity the data class and the solution  *)
(* class of (C) meet for a non-zero datum and a non-zero force.              *)
let NS_SANITY_FORCED_R3_CLASS = prove
 (`!nu. ?(u0:real^3->real^3) (f:real^3->real->real^3).
          ~(u0 = (\x. vec 0)) /\ ~(f = (\x t. vec 0)) /\
          ns_initial_field u0 /\ ns_initial_decay u0 /\
          ns_smooth_field f /\ ns_force_decay f /\
          ?(u:real^3->real->real^3) (p:real^3->real->real).
             ns_smooth_field u /\ ns_smooth p /\
             ns_equations nu f u p /\ (!x. u x (&0) = u0 x) /\
             ns_bounded_energy u`,
  GEN_TAC THEN MAP_EVERY EXISTS_TAC [`ns_sanity_w`; `ns_sanity_ff nu`] THEN
  REWRITE_TAC[NS_SANITY_FORCED_R3] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; NOT_FORALL_THM] THEN EXISTS_TAC `basis 1:real^3` THEN
    DISCH_THEN(MP_TAC o AP_TERM `\v:real^3. v$2`) THEN
    SIMP_TAC[NS_SANITY_W_COMPONENTS; VEC_COMPONENT; BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN
    REWRITE_TAC[REAL_MUL_RID; REAL_ENTIRE; REAL_EXP_NZ] THEN REAL_ARITH_TAC;
    REWRITE_TAC[FUN_EQ_THM; NOT_FORALL_THM] THEN
    MAP_EVERY EXISTS_TAC [`basis 1:real^3`; `&0`] THEN
    DISCH_THEN(MP_TAC o AP_TERM `\v:real^3. v$1`) THEN
    SIMP_TAC[NS_SANITY_FF_COMPONENTS; VEC_COMPONENT; BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN
    REWRITE_TAC[REAL_MUL_RZERO; REAL_NEG_0; REAL_MUL_LZERO; REAL_SUB_LZERO; REAL_MUL_RID] THEN
    REWRITE_TAC[REAL_NEG_EQ_0; REAL_ENTIRE; REAL_EXP_NZ] THEN REAL_ARITH_TAC;
    MAP_EVERY EXISTS_TAC [`ns_sanity_u`; `\x:real^3 t:real. &0`] THEN
    REWRITE_TAC[NS_SANITY_FORCED_R3]]);;

(* ------------------------------------------------------------------------- *)
(* P8, positive item, and the full P8 statement.                            *)
(* ------------------------------------------------------------------------- *)

let NS_SANITY_DECAY_MORE_POS = prove
 (`ns_force_decay (\x:real^3 t:real. exp(--(norm x pow 2 + t)) % basis 1:real^3)`,
  REWRITE_TAC[NS_SANITY_FORCE_DECAY_COMPONENTS; FORALL_3] THEN
  SIMP_TAC[VECTOR_MUL_COMPONENT; BASIS_COMPONENT; DIMINDEX_3; ARITH; REAL_MUL_RZERO;
           REAL_MUL_RID; NS_SANITY_FDECAY_ZERO] THEN
  SUBGOAL_THEN
   `(\(x:real^3) (t:real). exp(--(norm x pow 2 + t))) =
    ns_sanity_sep (\t. &1 * exp(--(&1 * t))) (\y. &1 * exp(--(&1) * y pow 2))
                  (\y. &1 * exp(--(&1) * y pow 2)) (\y. &1 * exp(--(&1) * y pow 2))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_sanity_sep; REAL_NEG_ADD; REAL_EXP_ADD;
                NS_SANITY_GAUSS_SPLIT1; REAL_MUL_LID] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`&1`; `&1`; `--(&1)`; `--(&1)`; `--(&1)`;
                `\y:real. &1`; `\y:real. &1`; `\y:real. &1`] NS_SANITY_TERM_FDECAY_POLY) THEN
  REWRITE_TAC[POLYNOMIAL_FUNCTION_CONST; REAL_LT_01; REAL_ARITH `--(&1) < &0`] THEN
  SIMP_TAC[]);;

(* P8.                                                                       *)
let NS_SANITY_DECAY_MORE = prove
 (`~ns_initial_decay (\x:real^3. inv(&1 + norm x pow 2) % basis 1:real^3) /\
   ~ns_force_decay (\x:real^3 t:real. exp(--(norm x pow 2)) % basis 1:real^3) /\
   ~ns_force_decay_periodic (\x:real^3 t:real. sin(&2 * pi * x$1) % basis 2:real^3) /\
   ns_force_decay (\x:real^3 t:real. exp(--(norm x pow 2 + t)) % basis 1:real^3)`,
  REWRITE_TAC[NS_SANITY_DECAY_MORE_NEG; NS_SANITY_DECAY_MORE_POS]);;

