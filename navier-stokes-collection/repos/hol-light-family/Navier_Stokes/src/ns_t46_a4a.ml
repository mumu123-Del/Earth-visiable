(* ========================================================================= *)
(* Unit ns_t46_a4a: part (a) of the proof of Prop A.4:                      *)
(*   NS_T46L49R_SCHEDULE (the template profile: smoothness with its five    *)
(*   cumulative integrals, integrability, E > 0, stage identities, order of *)
(*   the positions), proved here;                                           *)
(*   NS_T46L49R_MF_ODE, proved in ns_t46_mfode.ml (loaded).                 *)
(*   f0: header; f1: the SL lemmas, the flat weight and sigma; f2: the      *)
(*   bump, the centred bump, the pulse ramp, R0, k, f_o, f; f3: the slope  *)
(*   l0, LA, A, the stage coordinates, theta, Tm and the bumps; f4: the     *)
(*   stage values of E and U, E > 0, the maps of x, the positions; f5: the *)
(*   power integrals and the generic cumulative integral; f6: smoothness   *)
(*   of the template profile; f7: the five cumulative integrals and         *)
(*   NS_T46L49R_SCHEDULE.                                                   *)
(* ========================================================================= *)

needs "src/ns_t46_mfode.ml";;

prioritize_real();;

type_invention_error := true;;

(* ========================================================================= *)
(* Fragment f1: smooth lifted real expressions (the SL lemmas, adapted from *)
(* NS_BP_SL_ of ns_t46_asm.ml) and the one-dimensional shapes:              *)
(* the flat weight, sigma, the bump, the pulse ramp, R0, the drop k, f_o.   *)
(* ========================================================================= *)

let NS_T46A4A_SL_ADD = prove
 (`!s (f:real^M->real) g. open s /\ smooth_map_on s (\x. lift(f x)) /\
                          smooth_map_on s (\x. lift(g x))
                          ==> smooth_map_on s (\x. lift(f x + g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
                SMOOTH_MAP_ON_LIFT_ADD) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46A4A_SL_SUB = prove
 (`!s (f:real^M->real) g. open s /\ smooth_map_on s (\x. lift(f x)) /\
                          smooth_map_on s (\x. lift(g x))
                          ==> smooth_map_on s (\x. lift(f x - g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
                SMOOTH_MAP_ON_LIFT_SUB) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46A4A_SL_MUL = prove
 (`!s (f:real^M->real) g. open s /\ smooth_map_on s (\x. lift(f x)) /\
                          smooth_map_on s (\x. lift(g x))
                          ==> smooth_map_on s (\x. lift(f x * g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
                SMOOTH_MAP_ON_LIFT_MUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46A4A_SL_NEG = prove
 (`!s (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x))
                        ==> smooth_map_on s (\x. lift(--(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_NEG) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46A4A_SL_POW = prove
 (`!s (f:real^M->real) n. open s /\ smooth_map_on s (\x. lift(f x))
                          ==> smooth_map_on s (\x. lift(f x pow n))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `n:num`]
                SMOOTH_MAP_ON_LIFT_POW) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46A4A_SL_DIV = prove
 (`!s (f:real^M->real) g. open s /\ smooth_map_on s (\x. lift(f x)) /\
                          smooth_map_on s (\x. lift(g x)) /\ (!x. x IN s ==> ~(g x = &0))
                          ==> smooth_map_on s (\x. lift(f x / g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
                SMOOTH_MAP_ON_LIFT_DIV) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NS_T46A4A_SL_INV = prove
 (`!s (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x)) /\
                        (!x. x IN s ==> ~(f x = &0))
                        ==> smooth_map_on s (\x. lift(inv(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_INV) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NS_T46A4A_SL_EXP = prove
 (`!s (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x))
                        ==> smooth_map_on s (\x. lift(exp(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_EXP) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46A4A_SL_LOG = prove
 (`!s (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x)) /\
                        (!x. x IN s ==> &0 < f x)
                        ==> smooth_map_on s (\x. lift(log(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_LOG) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NS_T46A4A_SL_SQRT = prove
 (`!s (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x)) /\
                        (!x. x IN s ==> &0 < f x)
                        ==> smooth_map_on s (\x. lift(sqrt(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_SQRT) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NS_T46A4A_SL_RPOW = prove
 (`!s (f:real^M->real) a. open s /\ smooth_map_on s (\x. lift(f x)) /\
                          (!x. x IN s ==> &0 < f x)
                          ==> smooth_map_on s (\x. lift(f x rpow a))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `a:real`]
                SMOOTH_MAP_ON_LIFT_RPOW) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NS_T46A4A_SL_CONST = prove
 (`!s c. smooth_map_on s (\x:real^M. lift c)`,
  REWRITE_TAC[SMOOTH_MAP_ON_CONST]);;

let NS_T46A4A_SL_COORD = prove
 (`!s k. open s ==> smooth_map_on s (\x:real^M. lift(x$k))`,
  REWRITE_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE]);;

let NS_T46A4A_SL_DROP = prove
 (`!s (f:real^M->real^1). smooth_map_on s f ==> smooth_map_on s (\x. lift(drop(f x)))`,
  REWRITE_TAC[LIFT_DROP; ETA_AX]);;

(* Composition with a real function smooth on an open set t.                 *)
let NS_T46A4A_SL_COMP = prove
 (`!s t (f:real^M->real) g.
     open s /\ open t /\ smooth_map_on t (lift o g o drop) /\
     smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> lift(f x) IN t)
     ==> smooth_map_on s (\x. lift(g(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `t:real^1->bool`; `\x:real^M. lift(f x)`;
                 `g:real->real`] SMOOTH_MAP_ON_LIFT_COMPOSE_1D) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

(* Composition with a real function smooth on all of R.                       *)
let NS_T46A4A_SL_COMPU = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on (:real^1) (lift o g o drop) /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(g(f x)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46A4A_SL_COMP THEN
  EXISTS_TAC `(:real^1)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV]);;

(* The identity of R as a lifted map.                                       *)
let NS_T46A4A_SL_ID1 = prove
 (`!s. smooth_map_on s (\x:real^1. lift(drop x))`,
  REWRITE_TAC[LIFT_DROP; SMOOTH_MAP_ON_ID]);;

(* A recursive tactic for smoothness of lifted real expressions; the leaves *)
(* are closed by the given theorems, by assumptions, and by the constants   *)
(* and coordinates; side conditions are left as goals.                      *)
let NS_T46A4A_SL_TAC ths =
  let base = FIRST (map MATCH_ACCEPT_TAC (ths @ [NS_T46A4A_SL_CONST; NS_T46A4A_SL_ID1])) in
  let rec tac g =
    (base ORELSE
     (MATCH_MP_TAC NS_T46A4A_SL_COORD THEN ASM_REWRITE_TAC[]) ORELSE
     (MATCH_MP_TAC NS_T46A4A_SL_ADD THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_T46A4A_SL_SUB THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_T46A4A_SL_MUL THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_T46A4A_SL_DIV THEN REPEAT CONJ_TAC THEN TRY tac) ORELSE
     (MATCH_MP_TAC NS_T46A4A_SL_NEG THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_T46A4A_SL_INV THEN REPEAT CONJ_TAC THEN TRY tac) ORELSE
     (MATCH_MP_TAC NS_T46A4A_SL_POW THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_T46A4A_SL_EXP THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_T46A4A_SL_RPOW THEN REPEAT CONJ_TAC THEN TRY tac) ORELSE
     (MATCH_MP_TAC NS_T46A4A_SL_SQRT THEN REPEAT CONJ_TAC THEN TRY tac) ORELSE
     (MATCH_MP_TAC NS_T46A4A_SL_LOG THEN REPEAT CONJ_TAC THEN TRY tac) ORELSE
     ALL_TAC) g in
  tac;;

(* ------------------------------------------------------------------------- *)
(* The flat weight exp(-c/t^2): copied from ns_t46_asm.ml (NS_BP_POLY_      *)
(* SEQUENCE2, NS_BP_HAS_DERIV_POLY_EXP2, NS_BP_POLY_EXP2_BOUND,             *)
(* NS_BP_FLAT2_SEQ_DERIV, NS_BP_FLATW_SMOOTH), renamed.                     *)
(* ------------------------------------------------------------------------- *)

let NS_T46A4A_POLY_SEQUENCE2 = prove
 (`!c. ?Q Q':num->real->real.
      Q 0 = (\y. &1) /\
      (!n. polynomial_function (Q n)) /\
      (!n y. (Q n has_real_derivative Q' n y) (atreal y)) /\
      (!n y. Q (SUC n) y = y pow 2 * (&2 * c * y * Q n y - Q' n y))`,
  GEN_TAC THEN
  X_CHOOSE_TAC `D:(real->real)->real->real`
   (REWRITE_RULE[RIGHT_IMP_EXISTS_THM; SKOLEM_THM] CUTOFF_POLY_DERIV) THEN
  MP_TAC(ISPECL [`\y:real. &1`;
                 `\(p:real->real) (n:num) (y:real). y pow 2 * (&2 * c * y * p y - D p y)`]
         num_RECURSION) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Q:num->real->real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `!n. polynomial_function ((Q:num->real->real) n)` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[POLYNOMIAL_FUNCTION_CONST] THEN
    MATCH_MP_TAC POLYNOMIAL_FUNCTION_MUL THEN
    ASM_SIMP_TAC[POLYNOMIAL_FUNCTION_POW; POLYNOMIAL_FUNCTION_ID] THEN
    MATCH_MP_TAC POLYNOMIAL_FUNCTION_SUB THEN CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC POLYNOMIAL_FUNCTION_MUL THEN CONJ_TAC) THEN
      ASM_REWRITE_TAC[POLYNOMIAL_FUNCTION_CONST; POLYNOMIAL_FUNCTION_ID; ETA_AX];
      ASM_SIMP_TAC[ETA_AX]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC
   [`Q:num->real->real`; `\n:num. (D:(real->real)->real->real) (Q n)`] THEN
  ASM_SIMP_TAC[]);;

let NS_T46A4A_HAS_DERIV_POLY_EXP2 = prove
 (`!(p:real->real) p' c x.
     ~(x = &0) /\ (!y. (p has_real_derivative p' y) (atreal y))
     ==> ((\x. p(inv x) * exp(--(c * inv x pow 2))) has_real_derivative
          (inv x pow 2 * (&2 * c * inv x * p(inv x) - p'(inv x)) *
           exp(--(c * inv x pow 2))))
         (atreal x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `((\x. (p:real->real)(inv x) * exp(--(c * inv x pow 2))) has_real_derivative
     (p(inv x) * (exp(--(c * inv x pow 2)) * (&2 * c * inv x pow 3)) +
      ((p':real->real)(inv x) * --inv(x pow 2)) * exp(--(c * inv x pow 2)))) (atreal x)`
  MP_TAC THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_MUL_ATREAL THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`inv:real->real`; `p:real->real`; `--inv(x pow 2)`;
                     `(p':real->real)(inv x)`; `x:real`]
                    REAL_DIFF_CHAIN_ATREAL) THEN
      ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_INV_BASIC; o_DEF];
      REAL_DIFF_TAC THEN UNDISCH_TAC `~(x = &0)` THEN CONV_TAC REAL_FIELD];
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[REAL_POW_INV] THEN UNDISCH_TAC `~(x = &0)` THEN
    CONV_TAC REAL_FIELD]);;

let NS_T46A4A_POLY_EXP2_BOUND = prove
 (`!p c. polynomial_function p /\ &0 < c
         ==> ?C. !t. &0 < t /\ t <= &1
                     ==> abs(p(inv t) * exp(--(c * inv t pow 2))) <= C * t pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP CUTOFF_POLY_BOUND) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`b:real`; `k:num`] THEN DISCH_TAC THEN
  EXISTS_TAC `b * &(k + 2) pow (k + 2) * inv c pow (k + 2)` THEN
  X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= inv t` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INV_1_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `abs((p:real->real)(inv t)) <= b * inv t pow k` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `inv(t / c) <= c * inv t pow 2` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_INV_DIV; real_div; REAL_POW_2] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(--(c * inv t pow 2)) <= exp(--inv(t / c))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_EXP_MONO_LE; REAL_LE_NEG2]; ALL_TAC] THEN
  SUBGOAL_THEN `exp(--inv(t / c)) <= &(k + 2) pow (k + 2) * (t / c) pow (k + 2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CUTOFF_EXP_NEG_INV_LE THEN ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_EXP] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(b * inv t pow k) * (&(k + 2) pow (k + 2) * (t / c) pow (k + 2))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_ABS_POS; REAL_EXP_POS_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> a <= b`) THEN
  SUBGOAL_THEN `inv t pow k * t pow k = &1` MP_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_MUL] THEN
    ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ; REAL_POW_ONE];
    ALL_TAC] THEN
  REWRITE_TAC[real_div; REAL_POW_MUL] THEN
  REWRITE_TAC[SPECL [`t:real`; `k:num`; `2`] REAL_POW_ADD] THEN
  CONV_TAC REAL_RING);;

let NS_T46A4A_FLAT2_SEQ_DERIV = prove
 (`!c Q Q':num->real->real.
      &0 < c /\
      (!n. polynomial_function (Q n)) /\
      (!n y. (Q n has_real_derivative Q' n y) (atreal y)) /\
      (!n y. Q (SUC n) y = y pow 2 * (&2 * c * y * Q n y - Q' n y))
      ==> !n x. ((\t. if t <= &0 then &0 else Q n (inv t) * exp(--(c * inv t pow 2)))
                 has_real_derivative
                 (if x <= &0 then &0 else Q (SUC n) (inv x) * exp(--(c * inv x pow 2))))
                (atreal x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_GEN_TAC `n:num` THEN X_GEN_TAC `x:real` THEN
  ASM_CASES_TAC `x = &0` THENL
   [ASM_REWRITE_TAC[REAL_LE_REFL] THEN MATCH_MP_TAC CUTOFF_DERIV_AT_0 THEN
    MP_TAC(SPECL [`(Q:num->real->real) n`; `c:real`] NS_T46A4A_POLY_EXP2_BOUND) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `C:real` THEN DISCH_TAC THEN CONJ_TAC THEN
    X_GEN_TAC `t:real` THEN STRIP_TAC THENL
     [ASM_REWRITE_TAC[];
      SUBGOAL_THEN `~(t <= &0)` (fun th -> REWRITE_TAC[th]) THENL
       [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  ASM_CASES_TAC `x < &0` THENL
   [SUBGOAL_THEN `x <= &0` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
    MAP_EVERY EXISTS_TAC [`\t:real. &0`; `--x:real`] THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      X_GEN_TAC `y:real` THEN DISCH_TAC THEN
      SUBGOAL_THEN `y <= &0` (fun th -> REWRITE_TAC[th]) THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(x <= &0)` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
  MAP_EVERY EXISTS_TAC
   [`\t. (Q:num->real->real) n (inv t) * exp(--(c * inv t pow 2))`; `x:real`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `~(y <= &0)` (fun th -> REWRITE_TAC[th]) THEN
    ASM_REAL_ARITH_TAC;
    MP_TAC(ISPECL [`(Q:num->real->real) n`; `(Q':num->real->real) n`; `c:real`;
                   `x:real`] NS_T46A4A_HAS_DERIV_POLY_EXP2) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REAL_ARITH_TAC]);;

let NS_T46A4A_FLATW_SMOOTH = prove
 (`!c. &0 < c ==> smooth_map_on (:real^1) (lift o ns_bp_flatw c o drop)`,
  GEN_TAC THEN DISCH_TAC THEN
  X_CHOOSE_THEN `Q:num->real->real`
   (X_CHOOSE_THEN `Q':num->real->real` STRIP_ASSUME_TAC)
   (SPEC `c:real` NS_T46A4A_POLY_SEQUENCE2) THEN
  MP_TAC(ISPECL
   [`(:real)`;
    `\n:num t:real. if t <= &0 then &0
                    else (Q:num->real->real) n (inv t) * exp(--(c * inv t pow 2))`]
   SMOOTH_MAP_ON_REAL_SEQUENCE) THEN
  REWRITE_TAC[REAL_OPEN_UNIV; IN_UNIV; IMAGE_LIFT_UNIV] THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`c:real`; `Q:num->real->real`; `Q':num->real->real`]
                 NS_T46A4A_FLAT2_SEQ_DERIV) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `0`) THEN
  ASM_REWRITE_TAC[REAL_MUL_LID] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; ns_bp_flatw; real_div; REAL_POW_INV]);;

(* ------------------------------------------------------------------------- *)
(* Values and bounds of the flat weight and of sigma.                        *)
(* ------------------------------------------------------------------------- *)

let NS_T46A4A_FLATW_BASIC = prove
 (`!c t. (t <= &0 ==> ns_bp_flatw c t = &0) /\
         (&0 < t ==> ns_bp_flatw c t = exp(--(c / t pow 2))) /\
         &0 <= ns_bp_flatw c t /\
         (&0 < t ==> &0 < ns_bp_flatw c t) /\
         (&0 <= c ==> ns_bp_flatw c t <= &1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_bp_flatw] THEN
  ASM_CASES_TAC `t <= &0` THEN ASM_REWRITE_TAC[REAL_LE_REFL; REAL_POS] THEN
  REWRITE_TAC[REAL_EXP_POS_LE; REAL_EXP_POS_LT] THEN
  REPEAT CONJ_TAC THEN TRY(DISCH_TAC THEN ASM_REAL_ARITH_TAC) THEN
  DISCH_TAC THEN REWRITE_TAC[GSYM REAL_EXP_0; REAL_EXP_MONO_LE] THEN
  REWRITE_TAC[REAL_NEG_LE0] THEN MATCH_MP_TAC REAL_LE_DIV THEN
  ASM_REWRITE_TAC[REAL_LE_POW_2]);;

let NS_T46A4A_SIG_DEN_POS = prove
 (`!t. &0 < ns_bp_flatw (&1) t + ns_bp_flatw (&1) (&1 - t)`,
  GEN_TAC THEN
  MP_TAC(SPECL [`&1`; `t:real`] NS_T46A4A_FLATW_BASIC) THEN
  MP_TAC(SPECL [`&1`; `&1 - t`] NS_T46A4A_FLATW_BASIC) THEN
  ASM_CASES_TAC `&0 < t` THEN ASM_REWRITE_TAC[] THENL
   [REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `&0 < &1 - t` (fun th -> REWRITE_TAC[th]) THENL
     [ASM_REAL_ARITH_TAC; REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC]]);;

let NS_T46A4A_SIG_SMOOTH = prove
 (`smooth_map_on (:real^1) (lift o ns_l49_sig o drop)`,
  SUBGOAL_THEN `smooth_map_on (:real^1) (\x. lift(ns_bp_flatw (&1) (drop x)))` ASSUME_TAC THENL
   [MP_TAC(SPEC `&1` NS_T46A4A_FLATW_SMOOTH) THEN REWRITE_TAC[REAL_LT_01; o_DEF]; ALL_TAC] THEN
  REWRITE_TAC[o_DEF; ns_l49_sig] THEN
  MATCH_MP_TAC NS_T46A4A_SL_DIV THEN ASM_REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46A4A_SL_ADD THEN ASM_REWRITE_TAC[OPEN_UNIV] THEN
    MATCH_MP_TAC NS_T46A4A_SL_COMPU THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4A_FLATW_SMOOTH THEN REWRITE_TAC[REAL_LT_01];
      MATCH_MP_TAC NS_T46A4A_SL_SUB THEN
      REWRITE_TAC[OPEN_UNIV; NS_T46A4A_SL_CONST; NS_T46A4A_SL_ID1]];
    REWRITE_TAC[IN_UNIV] THEN GEN_TAC THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
    REWRITE_TAC[NS_T46A4A_SIG_DEN_POS]]);;

let NS_T46A4A_SIG_BASIC = prove
 (`!t. (t <= &0 ==> ns_l49_sig t = &0) /\ (&1 <= t ==> ns_l49_sig t = &1) /\
       &0 <= ns_l49_sig t /\ ns_l49_sig t <= &1`,
  GEN_TAC THEN REWRITE_TAC[ns_l49_sig] THEN
  MP_TAC(SPEC `t:real` NS_T46A4A_SIG_DEN_POS) THEN
  MP_TAC(SPECL [`&1`; `t:real`] NS_T46A4A_FLATW_BASIC) THEN
  MP_TAC(SPECL [`&1`; `&1 - t`] NS_T46A4A_FLATW_BASIC) THEN
  REPEAT STRIP_TAC THENL
   [ASM_SIMP_TAC[real_div; REAL_MUL_LZERO];
    SUBGOAL_THEN `ns_bp_flatw (&1) (&1 - t) = &0` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_ADD_RID] THEN MATCH_MP_TAC REAL_DIV_REFL THEN
    ASM_SIMP_TAC[REAL_ARITH `&1 <= t ==> &0 < t`; REAL_LT_IMP_NZ];
    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f2: the remaining one-dimensional shapes: the bump, the centred *)
(* bump, the pulse ramp, R0, the axial drop k, the terminal factor f_o, f.  *)
(* ========================================================================= *)

(* Copied from ns_t46_asm.ml (NS_BP_SMOOTH_LOCAL, NS_BP_SMOOTH_UNION),       *)
(* renamed: smoothness is local.                                             *)
let NS_T46A4A_SMOOTH_LOCAL = prove
 (`!s (f:real^M->real^N).
     open s /\ (!x. x IN s ==> ?t. open t /\ x IN t /\ t SUBSET s /\ smooth_map_on t f)
     ==> smooth_map_on s f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
  ASM_SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_LOCAL_OPEN] THEN
  X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN SIMP_TAC[smooth_map_on]);;

let NS_T46A4A_SMOOTH_UNION = prove
 (`!s t (f:real^M->real^N).
     open s /\ open t /\ smooth_map_on s f /\ smooth_map_on t f
     ==> smooth_map_on (s UNION t) f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46A4A_SMOOTH_LOCAL THEN
  ASM_SIMP_TAC[OPEN_UNION; IN_UNION] THEN X_GEN_TAC `x:real^M` THEN STRIP_TAC THENL
   [EXISTS_TAC `s:real^M->bool`; EXISTS_TAC `t:real^M->bool`] THEN
  ASM_REWRITE_TAC[SUBSET_UNION]);;

(* Half-lines of R as open sets of real^1.                                   *)
let NS_T46A4A_OPEN_HALF = prove
 (`!a. open {x:real^1 | a < drop x} /\ open {x:real^1 | drop x < a}`,
  GEN_TAC THEN REWRITE_TAC[drop] THEN
  REWRITE_TAC[REWRITE_RULE[real_gt] OPEN_HALFSPACE_COMPONENT_GT;
              OPEN_HALFSPACE_COMPONENT_LT]);;

(* ------------------------------------------------------------------------- *)
(* The bump flat(t) flat(1 - t), support [0,1], and the centred bump.       *)
(* ------------------------------------------------------------------------- *)

let NS_T46A4A_BUMP = prove
 (`smooth_map_on (:real^1) (lift o ns_l49r_bump o drop) /\
   !t. ((t <= &0 \/ &1 <= t) ==> ns_l49r_bump t = &0) /\
       &0 <= ns_l49r_bump t /\ ns_l49r_bump t <= &1`,
  CONJ_TAC THENL
   [REWRITE_TAC[o_DEF; ns_l49r_bump] THEN
    MATCH_MP_TAC NS_T46A4A_SL_MUL THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THEN
    MATCH_MP_TAC NS_T46A4A_SL_COMPU THEN
    SIMP_TAC[OPEN_UNIV; NS_T46A4A_FLATW_SMOOTH; REAL_LT_01; NS_T46A4A_SL_ID1] THEN
    MATCH_MP_TAC NS_T46A4A_SL_SUB THEN
    REWRITE_TAC[OPEN_UNIV; NS_T46A4A_SL_CONST; NS_T46A4A_SL_ID1];
    GEN_TAC THEN REWRITE_TAC[ns_l49r_bump] THEN
    MP_TAC(SPECL [`&1`; `t:real`] NS_T46A4A_FLATW_BASIC) THEN
    MP_TAC(SPECL [`&1`; `&1 - t`] NS_T46A4A_FLATW_BASIC) THEN
    REWRITE_TAC[REAL_POS] THEN REPEAT STRIP_TAC THENL
     [ASM_SIMP_TAC[REAL_MUL_LZERO];
      SUBGOAL_THEN `ns_bp_flatw (&1) (&1 - t) = &0` SUBST1_TAC THENL
       [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]]]);;

let NS_T46A4A_BUMPC = prove
 (`!c w. &0 < w
         ==> smooth_map_on (:real^1) (lift o ns_l49r_bumpc c w o drop) /\
             !t. ((t <= c - w / &2 \/ c + w / &2 <= t) ==> ns_l49r_bumpc c w t = &0) /\
                 &0 <= ns_l49r_bumpc c w t /\ ns_l49r_bumpc c w t <= &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[o_DEF; ns_l49r_bumpc] THEN MATCH_MP_TAC NS_T46A4A_SL_COMPU THEN
    REWRITE_TAC[OPEN_UNIV; NS_T46A4A_BUMP] THEN
    REWRITE_TAC[real_div] THEN
    MATCH_MP_TAC NS_T46A4A_SL_ADD THEN REWRITE_TAC[OPEN_UNIV; NS_T46A4A_SL_CONST] THEN
    MATCH_MP_TAC NS_T46A4A_SL_MUL THEN
    REWRITE_TAC[OPEN_UNIV; NS_T46A4A_SL_CONST] THEN
    MATCH_MP_TAC NS_T46A4A_SL_SUB THEN
    REWRITE_TAC[OPEN_UNIV; NS_T46A4A_SL_CONST; NS_T46A4A_SL_ID1];
    GEN_TAC THEN REWRITE_TAC[ns_l49r_bumpc] THEN
    MP_TAC(SPEC `(t - c) / w + &1 / &2` (CONJUNCT2 NS_T46A4A_BUMP)) THEN
    SUBGOAL_THEN `(t <= c - w / &2 ==> (t - c) / w + &1 / &2 <= &0) /\
                  (c + w / &2 <= t ==> &1 <= (t - c) / w + &1 / &2)` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_ARITH `x + &1 / &2 <= &0 <=> x <= --(&1 / &2)`;
                   REAL_ARITH `&1 <= x + &1 / &2 <=> &1 / &2 <= x`;
                   REAL_LE_LDIV_EQ; REAL_LE_RDIV_EQ] THEN REAL_ARITH_TAC;
      MESON_TAC[]]]);;

(* ------------------------------------------------------------------------- *)
(* The pulse ramp phi_b(z) = int_0^z sigma(50 v) dv: zero for z <= 0, and   *)
(* its derivative is sigma(50 z) everywhere, hence it is smooth.             *)
(* ------------------------------------------------------------------------- *)

let NS_T46A4A_SIG50_SMOOTH = prove
 (`smooth_map_on (:real^1) (\x. lift(ns_l49_sig(&50 * drop x)))`,
  MATCH_MP_TAC NS_T46A4A_SL_COMPU THEN
  REWRITE_TAC[OPEN_UNIV; NS_T46A4A_SIG_SMOOTH] THEN
  MATCH_MP_TAC NS_T46A4A_SL_MUL THEN
  REWRITE_TAC[OPEN_UNIV; NS_T46A4A_SL_CONST; NS_T46A4A_SL_ID1]);;

let NS_T46A4A_SIG50_ZERO = prove
 (`!v. v <= &0 ==> ns_l49_sig(&50 * v) = &0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(CONJUNCT1(SPEC_ALL NS_T46A4A_SIG_BASIC)) THEN
  ASM_REAL_ARITH_TAC);;

(* Continuity of a smooth real function, on any set and at any point.       *)
let NS_T46A4A_SMOOTH1_CONT = prove
 (`!g s x. smooth_map_on (:real^1) (lift o g o drop)
           ==> g real_continuous_on s /\ g real_continuous (atreal x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!s. g real_continuous_on s` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[REAL_CONTINUOUS_ON] THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON; SUBSET_UNIV];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`g:real->real`; `(:real)`] REAL_CONTINUOUS_ON_EQ_REAL_CONTINUOUS_AT) THEN
  ASM_REWRITE_TAC[REAL_OPEN_UNIV; IN_UNIV] THEN MESON_TAC[]);;

let NS_T46A4A_RAMP_DERIV = prove
 (`!z. (ns_l49r_ramp has_real_derivative ns_l49_sig(&50 * z)) (atreal z)`,
  GEN_TAC THEN
  SUBGOAL_THEN `smooth_map_on (:real^1) (lift o (\v. ns_l49_sig(&50 * v)) o drop)`
  ASSUME_TAC THENL [REWRITE_TAC[o_DEF; NS_T46A4A_SIG50_SMOOTH]; ALL_TAC] THEN
  SUBGOAL_THEN `(!s. (\v. ns_l49_sig(&50 * v)) real_continuous_on s) /\
                (!x. (\v. ns_l49_sig(&50 * v)) real_continuous (atreal x))`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_T46A4A_SMOOTH1_CONT]; ALL_TAC] THEN
  ABBREV_TAC `a = min z (&0) - &1` THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
  EXISTS_TAC `\t. real_integral (real_interval[a,t]) (\v. ns_l49_sig(&50 * v))` THEN
  EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
   [X_GEN_TAC `t:real` THEN DISCH_TAC THEN REWRITE_TAC[ns_l49r_ramp] THEN
    SUBGOAL_THEN `real_integral (real_interval[a,&0]) (\v. ns_l49_sig(&50 * v)) = &0`
    ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_EQ_0 THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46A4A_SIG50_ZERO THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_CASES_TAC `&0 <= t` THENL
     [MP_TAC(ISPECL [`\v. ns_l49_sig(&50 * v)`; `a:real`; `t:real`; `&0`]
                    REAL_INTEGRAL_COMBINE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN ASM_REWRITE_TAC[];
        ASM_REWRITE_TAC[REAL_ADD_LID] THEN MESON_TAC[]];
      SUBGOAL_THEN `real_interval[&0,t] = {}` SUBST1_TAC THENL
       [REWRITE_TAC[REAL_INTERVAL_EQ_EMPTY] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[REAL_INTEGRAL_EMPTY] THEN
      MATCH_MP_TAC REAL_INTEGRAL_EQ_0 THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46A4A_SIG50_ZERO THEN ASM_REAL_ARITH_TAC];
    MP_TAC(ISPECL [`\v. ns_l49_sig(&50 * v)`; `a:real`; `z + &1`; `z:real`]
                  REAL_INTEGRAL_HAS_REAL_DERIVATIVE_POINTWISE) THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN ASM_REWRITE_TAC[];
        ASM_REAL_ARITH_TAC; REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_WITHINREAL THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_REAL_DERIVATIVE_WITHIN_SUBSET)) THEN
    DISCH_THEN(MP_TAC o SPEC `real_interval(a,z + &1)`) THEN
    REWRITE_TAC[REAL_INTERVAL_OPEN_SUBSET_CLOSED] THEN
    MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_WITHIN_REAL_OPEN THEN
    REWRITE_TAC[REAL_OPEN_REAL_INTERVAL; IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC]);;

let NS_T46A4A_RAMP = prove
 (`smooth_map_on (:real^1) (lift o ns_l49r_ramp o drop) /\
   !z. z <= &0 ==> ns_l49r_ramp z = &0`,
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_REAL_DERIVATIVE_1D THEN
    EXISTS_TAC `\v. ns_l49_sig(&50 * v)` THEN
    REWRITE_TAC[OPEN_UNIV; NS_T46A4A_RAMP_DERIV] THEN
    REWRITE_TAC[o_DEF; NS_T46A4A_SIG50_SMOOTH];
    REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49r_ramp] THEN
    MATCH_MP_TAC REAL_INTEGRAL_EQ_0 THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46A4A_SIG50_ZERO THEN ASM_REAL_ARITH_TAC]);;

(* R0 = ramp(z) (1 - sigma(z - 10)): smooth, 0 for z <= 0 and for z >= 11. *)
let NS_T46A4A_R0 = prove
 (`smooth_map_on (:real^1) (lift o ns_l49r_R0 o drop) /\
   (!z. z <= &0 ==> ns_l49r_R0 z = &0) /\ (!z. &11 <= z ==> ns_l49r_R0 z = &0)`,
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[o_DEF; ns_l49r_R0] THEN MATCH_MP_TAC NS_T46A4A_SL_MUL THEN
    REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THENL
     [MP_TAC(CONJUNCT1 NS_T46A4A_RAMP) THEN REWRITE_TAC[o_DEF];
      MATCH_MP_TAC NS_T46A4A_SL_SUB THEN REWRITE_TAC[OPEN_UNIV; NS_T46A4A_SL_CONST] THEN
      MATCH_MP_TAC NS_T46A4A_SL_COMPU THEN
      REWRITE_TAC[OPEN_UNIV; NS_T46A4A_SIG_SMOOTH] THEN
      MATCH_MP_TAC NS_T46A4A_SL_SUB THEN
      REWRITE_TAC[OPEN_UNIV; NS_T46A4A_SL_CONST; NS_T46A4A_SL_ID1]];
    SIMP_TAC[ns_l49r_R0; NS_T46A4A_RAMP; REAL_MUL_LZERO];
    REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49r_R0] THEN
    SUBGOAL_THEN `ns_l49_sig(z - &10) = &1` SUBST1_TAC THENL
     [MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(SPEC_ALL NS_T46A4A_SIG_BASIC))) THEN
      ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC]]);;

(* The slow axial drop k (Lean dropCoefficient).                             *)
let NS_T46A4A_K = prove
 (`!Md. &0 < Md
        ==> smooth_map_on (:real^1) (lift o ns_l49r_k Md o drop) /\
            (!y. y <= &1 ==> ns_l49r_k Md y = &4) /\
            (!y. exp Md <= y ==> ns_l49r_k Md y = &0) /\
            (!y. &0 <= ns_l49r_k Md y /\ ns_l49r_k Md y <= &4)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!y. &0 < y ==> ns_l49r_k Md y = &4 * (&1 - ns_l49_sig(log y / Md))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49r_k] THEN COND_CASES_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `ns_l49_sig(log y / Md) = &0` SUBST1_TAC THENL
     [MATCH_MP_TAC(CONJUNCT1(SPEC_ALL NS_T46A4A_SIG_BASIC)) THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LZERO] THEN
      MP_TAC(SPECL [`y:real`; `&1`] LOG_MONO_LE_IMP) THEN
      ASM_REWRITE_TAC[LOG_1];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `(:real^1) = {x | &0 < drop x} UNION {x | drop x < &1}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_UNIV; IN_UNION; IN_ELIM_THM] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC NS_T46A4A_SMOOTH_UNION THEN REWRITE_TAC[NS_T46A4A_OPEN_HALF] THEN
    CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THENL
     [EXISTS_TAC `\x:real^1. lift(&4 * (&1 - ns_l49_sig(log(drop x) * inv Md)))` THEN
      REWRITE_TAC[NS_T46A4A_OPEN_HALF; IN_ELIM_THM; o_THM] THEN CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN AP_TERM_TAC THEN ASM_SIMP_TAC[real_div]; ALL_TAC] THEN
      MATCH_MP_TAC NS_T46A4A_SL_MUL THEN
      REWRITE_TAC[NS_T46A4A_OPEN_HALF; NS_T46A4A_SL_CONST] THEN
      MATCH_MP_TAC NS_T46A4A_SL_SUB THEN
      REWRITE_TAC[NS_T46A4A_OPEN_HALF; NS_T46A4A_SL_CONST] THEN
      MATCH_MP_TAC NS_T46A4A_SL_COMPU THEN
      REWRITE_TAC[NS_T46A4A_OPEN_HALF; NS_T46A4A_SIG_SMOOTH] THEN
      MATCH_MP_TAC NS_T46A4A_SL_MUL THEN
      REWRITE_TAC[NS_T46A4A_OPEN_HALF; NS_T46A4A_SL_CONST] THEN
      MATCH_MP_TAC NS_T46A4A_SL_LOG THEN
      REWRITE_TAC[NS_T46A4A_OPEN_HALF; NS_T46A4A_SL_ID1; IN_ELIM_THM];
      EXISTS_TAC `\x:real^1. lift(&4)` THEN
      REWRITE_TAC[NS_T46A4A_OPEN_HALF; IN_ELIM_THM; o_THM; NS_T46A4A_SL_CONST] THEN
      REPEAT STRIP_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[ns_l49r_k] THEN
      COND_CASES_TAC THEN ASM_REAL_ARITH_TAC];
    SIMP_TAC[ns_l49r_k];
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `&1 < exp Md` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_0; REAL_EXP_MONO_LT] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < y` (fun th -> ASM_SIMP_TAC[th]) THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `ns_l49_sig(log y / Md) = &1` SUBST1_TAC THENL
     [MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(SPEC_ALL NS_T46A4A_SIG_BASIC))) THEN
      ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_MUL_LID] THEN
      MP_TAC(SPECL [`exp Md`; `y:real`] LOG_MONO_LE_IMP) THEN
      ASM_REWRITE_TAC[LOG_EXP; REAL_EXP_POS_LT];
      REAL_ARITH_TAC];
    GEN_TAC THEN REWRITE_TAC[ns_l49r_k] THEN COND_CASES_TAC THEN
    REWRITE_TAC[REAL_ARITH `&0 <= &4 /\ &4 <= &4`] THEN
    MP_TAC(SPEC `log y / Md` NS_T46A4A_SIG_BASIC) THEN REAL_ARITH_TAC]);;

(* The terminal factor f_o.                                                  *)
let NS_T46A4A_FO = prove
 (`!rho. smooth_map_on (:real^1) (lift o ns_l49_fo rho o drop) /\
         (!y. y <= &1 ==> ns_l49_fo rho y = &1 - rho) /\
         (!y. &3 <= y ==> ns_l49_fo rho y = &1) /\
         (&0 <= rho ==> !y. &1 - rho <= ns_l49_fo rho y /\ ns_l49_fo rho y <= &1)`,
  GEN_TAC THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[o_DEF; ns_l49_fo] THEN
    MATCH_MP_TAC NS_T46A4A_SL_SUB THEN REWRITE_TAC[OPEN_UNIV; NS_T46A4A_SL_CONST] THEN
    MATCH_MP_TAC NS_T46A4A_SL_MUL THEN REWRITE_TAC[OPEN_UNIV; NS_T46A4A_SL_CONST] THEN
    MATCH_MP_TAC NS_T46A4A_SL_SUB THEN REWRITE_TAC[OPEN_UNIV; NS_T46A4A_SL_CONST] THEN
    MATCH_MP_TAC NS_T46A4A_SL_COMPU THEN
    REWRITE_TAC[OPEN_UNIV; NS_T46A4A_SIG_SMOOTH] THEN
    REWRITE_TAC[real_div] THEN MATCH_MP_TAC NS_T46A4A_SL_MUL THEN
    REWRITE_TAC[OPEN_UNIV; NS_T46A4A_SL_CONST] THEN
    MATCH_MP_TAC NS_T46A4A_SL_SUB THEN
    REWRITE_TAC[OPEN_UNIV; NS_T46A4A_SL_CONST; NS_T46A4A_SL_ID1];
    REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49_fo] THEN
    SUBGOAL_THEN `ns_l49_sig((y - &1) / &2) = &0` SUBST1_TAC THENL
     [MATCH_MP_TAC(CONJUNCT1(SPEC_ALL NS_T46A4A_SIG_BASIC)) THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49_fo] THEN
    SUBGOAL_THEN `ns_l49_sig((y - &1) / &2) = &1` SUBST1_TAC THENL
     [MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(SPEC_ALL NS_T46A4A_SIG_BASIC))) THEN
      ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    DISCH_TAC THEN GEN_TAC THEN REWRITE_TAC[ns_l49_fo] THEN
    MP_TAC(SPEC `(y - &1) / &2` NS_T46A4A_SIG_BASIC) THEN STRIP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= r * (&1 - s) /\ r * (&1 - s) <= r
                             ==> &1 - r <= &1 - r * (&1 - s) /\ &1 - r * (&1 - s) <= &1`) THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]]);;

(* f(eta) = 1 / (1 + eta^2).                                                  *)
let NS_T46A4A_F = prove
 (`smooth_map_on (:real^1) (lift o ns_l49r_f o drop) /\
   (!eta. &0 < ns_l49r_f eta /\ ns_l49r_f eta <= &1)`,
  SUBGOAL_THEN `!eta. &0 < &1 + eta pow 2` ASSUME_TAC THENL
   [GEN_TAC THEN MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[o_DEF; ns_l49r_f] THEN MATCH_MP_TAC NS_T46A4A_SL_INV THEN
    REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4A_SL_ADD THEN REWRITE_TAC[OPEN_UNIV; NS_T46A4A_SL_CONST] THEN
      MATCH_MP_TAC NS_T46A4A_SL_POW THEN REWRITE_TAC[OPEN_UNIV; NS_T46A4A_SL_ID1];
      ASM_MESON_TAC[REAL_LT_IMP_NZ]];
    GEN_TAC THEN REWRITE_TAC[ns_l49r_f] THEN ASM_SIMP_TAC[REAL_LT_INV_EQ] THEN
    MATCH_MP_TAC REAL_INV_LE_1 THEN MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN
    REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f3: the base slope l0 and the amplitude A = Pstar exp(LA):      *)
(* smoothness, the derivative LA' = l0 - 1/2, the stage values of l0 and   *)
(* the affine form of LA on stages with constant slope; the stage           *)
(* coordinates and their order.                                              *)
(* ========================================================================= *)

let NS_T46A4A_SIG_SHIFT_SMOOTH = prove
 (`!a b. smooth_map_on (:real^1) (\x. lift(ns_l49_sig(a * drop x + b)))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC NS_T46A4A_SL_COMPU THEN
  REWRITE_TAC[OPEN_UNIV; NS_T46A4A_SIG_SMOOTH] THEN
  MATCH_MP_TAC NS_T46A4A_SL_ADD THEN REWRITE_TAC[OPEN_UNIV; NS_T46A4A_SL_CONST] THEN
  MATCH_MP_TAC NS_T46A4A_SL_MUL THEN
  REWRITE_TAC[OPEN_UNIV; NS_T46A4A_SL_CONST; NS_T46A4A_SL_ID1]);;

let NS_T46A4A_L0_SMOOTH = prove
 (`!Md lam h. smooth_map_on (:real^1) (lift o ns_l49r_l0 Md lam h o drop)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[o_DEF; ns_l49r_l0] THEN
  SUBGOAL_THEN
   `!c. smooth_map_on (:real^1) (\x. lift(ns_l49_sig(drop x - c)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(SPECL [`&1`; `--c:real`] NS_T46A4A_SIG_SHIFT_SMOOTH) THEN
    REWRITE_TAC[REAL_MUL_LID; GSYM real_sub];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (:real^1) (\x. lift(ns_l49_sig(drop x)))` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&1`; `&0`] NS_T46A4A_SIG_SHIFT_SMOOTH) THEN
    REWRITE_TAC[REAL_MUL_LID; REAL_ADD_RID];
    ALL_TAC] THEN
  REPEAT((MATCH_MP_TAC NS_T46A4A_SL_ADD ORELSE MATCH_MP_TAC NS_T46A4A_SL_SUB ORELSE
          MATCH_MP_TAC NS_T46A4A_SL_MUL) THEN REWRITE_TAC[OPEN_UNIV] THEN
         REPEAT CONJ_TAC) THEN
  ASM_REWRITE_TAC[NS_T46A4A_SL_CONST]);;

let NS_T46A4A_L0_CONT = prove
 (`!Md lam h s x. ns_l49r_l0 Md lam h real_continuous_on s /\
                  ns_l49r_l0 Md lam h real_continuous (atreal x)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC NS_T46A4A_SMOOTH1_CONT THEN
  REWRITE_TAC[NS_T46A4A_L0_SMOOTH]);;

let NS_T46A4A_STAGES = prove
 (`!Md lam h. &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam
              ==> &1 <= log(inv lam) /\ &60 <= ns_l49r_Tw lam /\ &0 < ns_l49r_Tl h /\
                  &1 < exp Md /\ exp Md + &10 = ns_l49r_Td Md /\ &11 < ns_l49r_Td Md /\
                  ns_l49r_Td Md + &2 + ns_l49r_Tw lam = ns_l49r_yps Md lam /\
                  &13000 < &13 / lam /\
                  ns_l49r_yps Md lam + &13 / lam = ns_l49r_yend Md lam /\
                  ns_l49r_yend Md lam + &200 + &30 * log(inv lam) = ns_l49r_yrel Md lam /\
                  ns_l49r_yrel Md lam + &2 + ns_l49r_Tl h = ns_l49r_yre Md lam h`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ns_l49r_Tw; ns_l49r_Tl; ns_l49r_Td; ns_l49r_yps; ns_l49r_yend;
              ns_l49r_yrel; ns_l49r_yre] THEN
  SUBGOAL_THEN `&1 <= log(inv lam)` ASSUME_TAC THENL
   [MP_TAC E_APPROX_32 THEN DISCH_TAC THEN
    MP_TAC(SPECL [`exp(&1)`; `inv lam`] LOG_MONO_LE_IMP) THEN
    REWRITE_TAC[LOG_EXP; REAL_EXP_POS_LT] THEN DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&3` THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RINV THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < log(inv h)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN MATCH_MP_TAC REAL_INV_1_LT THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 < exp Md` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_EXP_0; REAL_EXP_MONO_LT] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&13000 < &13 / lam` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NS_T46A4A_SIG0 = prove
 (`!t. t <= &0 ==> ns_l49_sig t = &0`,
  MESON_TAC[NS_T46A4A_SIG_BASIC]);;

let NS_T46A4A_SIG1 = prove
 (`!t. &1 <= t ==> ns_l49_sig t = &1`,
  MESON_TAC[NS_T46A4A_SIG_BASIC]);;

let NS_T46A4A_SIG01_TAC =
  REPEAT CONJ_TAC THEN
  (MATCH_MP_TAC NS_T46A4A_SIG0 ORELSE MATCH_MP_TAC NS_T46A4A_SIG1) THEN
  ASM_REAL_ARITH_TAC;;

let NS_T46A4A_L0_VALUES = prove
 (`!Md lam h. &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam
              ==> (!y. y <= &0 ==> ns_l49r_l0 Md lam h y = &3 / &5) /\
                  (!y. &1 <= y /\ y <= ns_l49r_Td Md + &1 ==> ns_l49r_l0 Md lam h y = &0) /\
                  (!y. ns_l49r_Td Md + &2 <= y /\ y <= ns_l49r_yrel Md lam
                       ==> ns_l49r_l0 Md lam h y = --lam) /\
                  (!y. ns_l49r_yre Md lam h <= y ==> ns_l49r_l0 Md lam h y = --h)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4A_STAGES) THEN
  SUBGOAL_THEN `&0 < &13 / lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_l49r_l0] THEN REPEAT CONJ_TAC THEN X_GEN_TAC `y:real` THEN STRIP_TAC THENL
   [SUBGOAL_THEN `ns_l49_sig y = &0 /\ ns_l49_sig(y - (ns_l49r_Td Md + &1)) = &0 /\
                  ns_l49_sig(y - ns_l49r_yrel Md lam) = &0 /\
                  ns_l49_sig(y - (ns_l49r_yrel Md lam + &1 + ns_l49r_Tl h)) = &0`
    (fun th -> REWRITE_TAC[th]) THENL [NS_T46A4A_SIG01_TAC; REAL_ARITH_TAC];
    SUBGOAL_THEN `ns_l49_sig y = &1 /\ ns_l49_sig(y - (ns_l49r_Td Md + &1)) = &0 /\
                  ns_l49_sig(y - ns_l49r_yrel Md lam) = &0 /\
                  ns_l49_sig(y - (ns_l49r_yrel Md lam + &1 + ns_l49r_Tl h)) = &0`
    (fun th -> REWRITE_TAC[th]) THENL [NS_T46A4A_SIG01_TAC; REAL_ARITH_TAC];
    SUBGOAL_THEN `ns_l49_sig y = &1 /\ ns_l49_sig(y - (ns_l49r_Td Md + &1)) = &1 /\
                  ns_l49_sig(y - ns_l49r_yrel Md lam) = &0 /\
                  ns_l49_sig(y - (ns_l49r_yrel Md lam + &1 + ns_l49r_Tl h)) = &0`
    (fun th -> REWRITE_TAC[th]) THENL [NS_T46A4A_SIG01_TAC; REAL_ARITH_TAC];
    SUBGOAL_THEN `ns_l49_sig y = &1 /\ ns_l49_sig(y - (ns_l49r_Td Md + &1)) = &1 /\
                  ns_l49_sig(y - ns_l49r_yrel Md lam) = &1 /\
                  ns_l49_sig(y - (ns_l49r_yrel Md lam + &1 + ns_l49r_Tl h)) = &1`
    (fun th -> REWRITE_TAC[th]) THENL [NS_T46A4A_SIG01_TAC; REAL_ARITH_TAC]]);;

let NS_T46A4A_L0H_INTEGRABLE = prove
 (`!Md lam h a b. (\s. ns_l49r_l0 Md lam h s - &1 / &2) real_integrable_on real_interval[a,b]`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB THEN
  REWRITE_TAC[ETA_AX; NS_T46A4A_L0_CONT; REAL_CONTINUOUS_ON_CONST]);;

let NS_T46A4A_LA_DERIV = prove
 (`!Md lam h y. &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam
                ==> (ns_l49r_LA Md lam h has_real_derivative
                     (ns_l49r_l0 Md lam h y - &1 / &2)) (atreal y)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4A_L0_VALUES) THEN
  ABBREV_TAC `a = min y (&0) - &1` THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
  EXISTS_TAC `\t. real_integral (real_interval[a,t]) (\s. ns_l49r_l0 Md lam h s - &1 / &2) -
                  real_integral (real_interval[a,&0]) (\s. ns_l49r_l0 Md lam h s - &1 / &2)` THEN
  EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THENL
   [X_GEN_TAC `t:real` THEN DISCH_TAC THEN REWRITE_TAC[ns_l49r_LA] THEN
    COND_CASES_TAC THENL
     [MP_TAC(ISPECL [`\s. ns_l49r_l0 Md lam h s - &1 / &2`; `a:real`; `t:real`; `&0`]
                    REAL_INTEGRAL_COMBINE) THEN
      REWRITE_TAC[NS_T46A4A_L0H_INTEGRABLE] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      MP_TAC(ISPECL [`\s. ns_l49r_l0 Md lam h s - &1 / &2`; `a:real`; `&0`; `t:real`]
                    REAL_INTEGRAL_COMBINE) THEN
      REWRITE_TAC[NS_T46A4A_L0H_INTEGRABLE] THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `real_integral (real_interval[t,&0]) (\s. ns_l49r_l0 Md lam h s - &1 / &2) =
                    real_integral (real_interval[t,&0]) (\s. &1 / &10)`
      SUBST1_TAC THENL
       [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
        REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `t <= &0` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_INTEGRAL_CONST] THEN REAL_ARITH_TAC];
    SUBGOAL_THEN `ns_l49r_l0 Md lam h y - &1 / &2 = (ns_l49r_l0 Md lam h y - &1 / &2) - &0`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN
    MP_TAC(ISPECL [`\s. ns_l49r_l0 Md lam h s - &1 / &2`; `a:real`; `y + &1`; `y:real`]
                  REAL_INTEGRAL_HAS_REAL_DERIVATIVE_POINTWISE) THEN
    REWRITE_TAC[IN_REAL_INTERVAL; NS_T46A4A_L0H_INTEGRABLE] THEN ANTS_TAC THENL
     [REPEAT CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_WITHINREAL THEN
        MATCH_MP_TAC REAL_CONTINUOUS_SUB THEN
        REWRITE_TAC[ETA_AX; NS_T46A4A_L0_CONT; REAL_CONTINUOUS_CONST]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] HAS_REAL_DERIVATIVE_WITHIN_SUBSET)) THEN
    DISCH_THEN(MP_TAC o SPEC `real_interval(a,y + &1)`) THEN
    REWRITE_TAC[REAL_INTERVAL_OPEN_SUBSET_CLOSED] THEN
    MATCH_MP_TAC EQ_IMP THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_WITHIN_REAL_OPEN THEN
    REWRITE_TAC[REAL_OPEN_REAL_INTERVAL; IN_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC]);;

(* LA and A are smooth.                                                       *)
let NS_T46A4A_LA_SMOOTH = prove
 (`!Md Pstar lam h. &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam
                    ==> smooth_map_on (:real^1) (lift o ns_l49r_LA Md lam h o drop) /\
                        smooth_map_on (:real^1) (lift o ns_l49r_A Md Pstar lam h o drop)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `smooth_map_on (:real^1) (lift o ns_l49r_LA Md lam h o drop)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_REAL_DERIVATIVE_1D THEN
    EXISTS_TAC `\y. ns_l49r_l0 Md lam h y - &1 / &2` THEN
    ASM_SIMP_TAC[OPEN_UNIV; NS_T46A4A_LA_DERIV] THEN
    REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC NS_T46A4A_SL_SUB THEN
    REWRITE_TAC[OPEN_UNIV; NS_T46A4A_SL_CONST] THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4A_L0_SMOOTH) THEN
    REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[o_DEF; ns_l49r_A] THEN
  MATCH_MP_TAC NS_T46A4A_SL_MUL THEN REWRITE_TAC[OPEN_UNIV; NS_T46A4A_SL_CONST] THEN
  MATCH_MP_TAC NS_T46A4A_SL_EXP THEN REWRITE_TAC[OPEN_UNIV] THEN
  UNDISCH_TAC `smooth_map_on (:real^1) (lift o ns_l49r_LA Md lam h o drop)` THEN
  REWRITE_TAC[o_DEF]);;

(* LA = y/10 for y <= 0, and LA is affine with slope c - 1/2 on stages     *)
(* where l0 = c.                                                              *)
let NS_T46A4A_LA_IDEAL = prove
 (`!Md lam h y. y <= &0 ==> ns_l49r_LA Md lam h y = y / &10`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49r_LA] THEN COND_CASES_TAC THEN
  REWRITE_TAC[] THEN SUBGOAL_THEN `y = &0` SUBST1_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_INTEGRAL_REFL] THEN REAL_ARITH_TAC);;

let NS_T46A4A_LA_AFFINE = prove
 (`!Md lam h y1 y2 c.
     &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\
     y1 <= y2 /\ (!y. y1 <= y /\ y <= y2 ==> ns_l49r_l0 Md lam h y = c)
     ==> ns_l49r_LA Md lam h y2 = ns_l49r_LA Md lam h y1 + (c - &1 / &2) * (y2 - y1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_l49r_LA Md lam h`; `\y. ns_l49r_l0 Md lam h y - &1 / &2`;
                 `y1:real`; `y2:real`] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    MATCH_MP_TAC NS_T46A4A_LA_DERIV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  SUBGOAL_THEN `real_integral (real_interval[y1,y2]) (\y. ns_l49r_l0 Md lam h y - &1 / &2) =
                real_integral (real_interval[y1,y2]) (\y. c - &1 / &2)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_INTEGRAL_CONST] THEN REAL_ARITH_TAC);;
(* The eta-shape theta, the terminal factor, the angular and pulse bumps.   *)
let NS_T46A4A_TH_VALUES = prove
 (`!Md lam y. (y <= ns_l49r_yend Md lam ==> ns_l49r_th Md lam y = &1) /\
              (ns_l49r_yend Md lam + &200 <= y ==> ns_l49r_th Md lam y = &0) /\
              &0 <= ns_l49r_th Md lam y /\ ns_l49r_th Md lam y <= &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_l49r_th] THEN
  MP_TAC(SPEC `(y - ns_l49r_yend Md lam) / &200` NS_T46A4A_SIG_BASIC) THEN
  REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN `ns_l49_sig((y - ns_l49r_yend Md lam) / &200) = &0` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    SUBGOAL_THEN `ns_l49_sig((y - ns_l49r_yend Md lam) / &200) = &1` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]);;

let NS_T46A4A_TM_VALUES = prove
 (`!Md lam h y. &0 < h /\ h < &1
                ==> (y <= ns_l49r_ytail Md lam h + &1 ==> ns_l49r_Tm Md lam h y = &1) /\
                    &0 < ns_l49r_Tm Md lam h y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_l49r_Tm] THEN
  SUBGOAL_THEN `&0 < ns_l49r_rho h /\ ns_l49r_rho h < &1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_l49r_rho] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `ns_l49r_rho h` NS_T46A4A_FO) THEN STRIP_TAC THEN CONJ_TAC THENL
   [DISCH_TAC THEN
    SUBGOAL_THEN `ns_l49_fo (ns_l49r_rho h) (y - ns_l49r_ytail Md lam h) = &1 - ns_l49r_rho h`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_DIV_REFL THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y - ns_l49r_ytail Md lam h` o
      C MP (MATCH_MP REAL_LT_IMP_LE (ASSUME `&0 < ns_l49r_rho h`))) THEN
    ASM_REAL_ARITH_TAC]);;
(* The angular bumps B1, B2 and the pulse corrections b1, b2 vanish off     *)
(* their supports; B1 and B2 are never both nonzero.                        *)
let NS_T46A4A_BUMPS = prove
 (`!Md lam. &0 < lam /\ lam < &1 / &1000
            ==> (!y. (y <= ns_l49r_yrel Md lam - &4 \/ ns_l49r_yrel Md lam - &1 / &2 <= y)
                     ==> ns_l49r_B1 Md lam y = &0 /\ ns_l49r_B2 Md lam y = &0) /\
                (!y. ~(ns_l49r_B1 Md lam y = &0) ==> ns_l49r_B2 Md lam y = &0) /\
                (!y. &0 <= ns_l49r_B1 Md lam y /\ ns_l49r_B1 Md lam y <= &1 /\
                     &0 <= ns_l49r_B2 Md lam y /\ ns_l49r_B2 Md lam y <= &1) /\
                (!t. (t <= &0 \/ &13 / lam <= t)
                     ==> ns_l49r_b1 lam t = &0 /\ ns_l49r_b2 lam t = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&13000 < &13 / lam` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!c t. (t <= c - &3 / &20 \/ c + &3 / &20 <= t)
                      ==> ns_l49r_bumpc c (&3 / &10) t = &0` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c:real`; `&3 / &10`] NS_T46A4A_BUMPC) THEN
    REWRITE_TAC[REAL_ARITH `&0 < &3 / &10`] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o SPEC `t:real` o CONJUNCT2) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!c t. &0 <= ns_l49r_bumpc c (&3 / &10) t /\ ns_l49r_bumpc c (&3 / &10) t <= &1`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MP_TAC(SPECL [`c:real`; `&3 / &10`] NS_T46A4A_BUMPC) THEN
    REWRITE_TAC[REAL_ARITH `&0 < &3 / &10`] THEN MESON_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_l49r_B1; ns_l49r_B2; ns_l49r_b1; ns_l49r_b2] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `y:real` THEN DISCH_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_CASES_TAC `y <= ns_l49r_yrel Md lam - &1 - &3 / &20` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(ns_l49r_bumpc (ns_l49r_yrel Md lam - &3) (&3 / &10) y = &0)` THEN
    MATCH_MP_TAC(TAUT `p ==> ~p ==> q`) THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC;
    GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment f4: the profile on the stages (log coordinate and x forms),    *)
(* positivity of E, the positions.                                         *)
(* ========================================================================= *)

(* The pulse ratio vanishes before and after the pulse.                      *)
let NS_T46A4A_RB_ZERO = prove
 (`!lam (Amp:real->real) (c1:real->real) (c2:real->real) t eta.
     &0 < lam /\ lam < &1 / &1000 /\ (t <= &0 \/ &13 / lam <= t)
     ==> ns_l49r_Rb lam Amp c1 c2 t eta = &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  MP_TAC(SPECL [`&0`; `lam:real`] NS_T46A4A_BUMPS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `t:real` o last o CONJUNCTS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ns_l49r_Rb; REAL_MUL_RZERO; REAL_ADD_RID] THEN
  SUBGOAL_THEN `lam * t <= &0 \/ &11 <= lam * t` MP_TAC THENL
   [UNDISCH_TAC `t <= &0 \/ &13 / lam <= t` THEN STRIP_TAC THENL
     [DISJ1_TAC THEN REWRITE_TAC[REAL_ARITH `x <= &0 <=> &0 <= --x`] THEN
      REWRITE_TAC[GSYM REAL_MUL_RNEG] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_REAL_ARITH_TAC;
      DISJ2_TAC THEN UNDISCH_TAC `&13 / lam <= t` THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN REAL_ARITH_TAC];
    MP_TAC NS_T46A4A_R0 THEN STRIP_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[REAL_MUL_RZERO]]);;

(* The template E on the reference, intermediate and exterior stages.       *)
let NS_T46A4A_ET_VALUES = prove
 (`!Md Pstar lam h (a1:real->real) (a2:real->real).
     &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\
     &4 <= ns_l49r_T7 lam h
     ==> (!y eta. y <= &0
                  ==> ns_l49r_Et Md Pstar lam h a1 a2 y eta =
                      Pstar * exp(y / &10) * ns_l49r_f eta) /\
         (!y eta. ns_l49r_Td Md + &2 <= y /\ y <= ns_l49r_yps Md lam
                  ==> ns_l49r_Et Md Pstar lam h a1 a2 y eta =
                      ns_l49r_cpatch Md Pstar lam h * exp(--(&1 / &2 + lam) * y) *
                      ns_l49r_f eta) /\
         (!y eta. ns_l49r_ytail Md lam h - &4 <= y
                  ==> ns_l49r_Et Md Pstar lam h a1 a2 y eta =
                      ns_l49r_cex Md Pstar lam h * exp(--(&1 / &2 + h) * y) *
                      ns_l49_fo (ns_l49r_rho h) (y - ns_l49r_ytail Md lam h))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4A_STAGES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4A_L0_VALUES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`] NS_T46A4A_BUMPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `h < &1` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49r_yre Md lam h + ns_l49r_T7 lam h = ns_l49r_ytail Md lam h`
  ASSUME_TAC THENL [REWRITE_TAC[ns_l49r_ytail]; ALL_TAC] THEN
  REWRITE_TAC[ns_l49r_Et; ns_l49r_E0; ns_l49r_A; ns_l49r_Sh] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [SUBGOAL_THEN `ns_l49r_B1 Md lam y = &0 /\ ns_l49r_B2 Md lam y = &0`
    (fun th -> REWRITE_TAC[th]) THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `y:real`] NS_T46A4A_TH_VALUES) THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `y:real`] NS_T46A4A_TM_VALUES) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ns_l49r_th Md lam y = &1 /\ ns_l49r_Tm Md lam h y = &1`
    (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[NS_T46A4A_LA_IDEAL] THEN REAL_ARITH_TAC;
    SUBGOAL_THEN `ns_l49r_B1 Md lam y = &0 /\ ns_l49r_B2 Md lam y = &0`
    (fun th -> REWRITE_TAC[th]) THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `y:real`] NS_T46A4A_TH_VALUES) THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `y:real`] NS_T46A4A_TM_VALUES) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ns_l49r_th Md lam y = &1 /\ ns_l49r_Tm Md lam h y = &1`
    (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `ns_l49r_Td Md + &2`; `y:real`; `--lam`]
                 NS_T46A4A_LA_AFFINE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REAL_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[ns_l49r_cpatch; ns_l49r_A] THEN
    SUBGOAL_THEN `exp(ns_l49r_LA Md lam h (ns_l49r_Td Md + &2) +
                      (--lam - &1 / &2) * (y - (ns_l49r_Td Md + &2))) =
                  exp(ns_l49r_LA Md lam h (ns_l49r_Td Md + &2)) *
                  exp((&1 / &2 + lam) * (ns_l49r_Td Md + &2)) *
                  exp(--(&1 / &2 + lam) * y)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    SUBGOAL_THEN `ns_l49r_yre Md lam h <= y` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `ns_l49r_B1 Md lam y = &0 /\ ns_l49r_B2 Md lam y = &0`
    (fun th -> REWRITE_TAC[th]) THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `y:real`] NS_T46A4A_TH_VALUES) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `ns_l49r_th Md lam y = &0` (fun th -> REWRITE_TAC[th]) THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `ns_l49r_yre Md lam h`; `y:real`; `--h`]
                 NS_T46A4A_LA_AFFINE) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      ASM_REAL_ARITH_TAC;
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[ns_l49r_cex; ns_l49r_A; ns_l49r_Tm] THEN
    SUBGOAL_THEN `exp(ns_l49r_LA Md lam h (ns_l49r_yre Md lam h) +
                      (--h - &1 / &2) * (y - ns_l49r_yre Md lam h)) =
                  exp(ns_l49r_LA Md lam h (ns_l49r_yre Md lam h)) *
                  exp((&1 / &2 + h) * ns_l49r_yre Md lam h) *
                  exp(--(&1 / &2 + h) * y)`
    SUBST1_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `~(&1 - ns_l49r_rho h = &0)` MP_TAC THENL
     [REWRITE_TAC[ns_l49r_rho] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC REAL_FIELD]);;
(* The template U on the stages.                                             *)
let NS_T46A4A_UT_VALUES = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real).
     &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam
     ==> (!y eta. y <= &0 ==> ns_l49r_Ut Md Pstar lam h Amp c1 c2 a1 a2 y eta = &4 * eta) /\
         (!y eta. ns_l49r_Td Md + &2 <= y /\ y <= ns_l49r_yps Md lam
                  ==> ns_l49r_Ut Md Pstar lam h Amp c1 c2 a1 a2 y eta = &0) /\
         (!y eta. ns_l49r_yend Md lam <= y
                  ==> ns_l49r_Ut Md Pstar lam h Amp c1 c2 a1 a2 y eta = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4A_STAGES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `Md:real` NS_T46A4A_K) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_l49r_Ut] THEN REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  (SUBGOAL_THEN `ns_l49r_Rb lam Amp c1 c2 (y - ns_l49r_yps Md lam) eta = &0`
   (fun th -> REWRITE_TAC[th; REAL_MUL_RZERO; REAL_ADD_RID]) THENL
    [MATCH_MP_TAC NS_T46A4A_RB_ZERO THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
     ALL_TAC]) THENL
   [SUBGOAL_THEN `ns_l49r_k Md y = &4` (fun th -> REWRITE_TAC[th]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `ns_l49r_k Md y = &0` (fun th -> REWRITE_TAC[th; REAL_MUL_LZERO]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `ns_l49r_k Md y = &0` (fun th -> REWRITE_TAC[th; REAL_MUL_LZERO]) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC]);;
let NS_T46A4A_F_HALF = prove
 (`!eta. abs eta <= &1 ==> &1 / &2 <= ns_l49r_f eta`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_l49r_f] THEN
  SUBGOAL_THEN `eta pow 2 <= &1` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ABS_SQUARE_LE_1]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 / &2 = inv(&2)` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN MP_TAC(SPEC `eta:real` REAL_LE_POW_2) THEN
  ASM_REAL_ARITH_TAC);;

(* E > 0 for abs eta <= 1 when the angular coefficients are at most 1/2.     *)
let NS_T46A4A_ET_POS = prove
 (`!Md Pstar lam h (a1:real->real) (a2:real->real) y eta.
     &0 < Pstar /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\
     abs eta <= &1 /\ abs(a1 eta) <= &1 / &2 /\ abs(a2 eta) <= &1 / &2
     ==> &0 < ns_l49r_Et Md Pstar lam h a1 a2 y eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ns_l49r_Et; ns_l49r_E0; ns_l49r_A; ns_l49r_Sh] THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`] NS_T46A4A_BUMPS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `y:real`] NS_T46A4A_TH_VALUES) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `y:real`] NS_T46A4A_TM_VALUES) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPEC `eta:real` NS_T46A4A_F_HALF) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < ns_l49r_th Md lam y * ns_l49r_f eta + (&1 - ns_l49r_th Md lam y) / &2`
  ASSUME_TAC THENL
   [MP_TAC(SPECL [`ns_l49r_th Md lam y`; `ns_l49r_f eta - &1 / &2`] REAL_LE_MUL) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!a b. abs a <= &1 / &2 /\ &0 <= b /\ b <= &1 ==> abs(a * b) <= &1 / &2`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL] THEN
    SUBGOAL_THEN `abs b = b` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &1 + (a1:real->real) eta * ns_l49r_B1 Md lam y + (a2:real->real) eta * ns_l49r_B2 Md lam y`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPEC `y:real` o
      check (fun th -> can (term_match [] `!y. &0 <= ns_l49r_B1 Md lam y /\ q y`) (concl th))) THEN
    ASM_CASES_TAC `ns_l49r_B1 Md lam y = &0` THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`(a2:real->real) eta`; `ns_l49r_B2 Md lam y`]) THEN
      ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_LID] THEN REAL_ARITH_TAC;
      SUBGOAL_THEN `ns_l49r_B2 Md lam y = &0` SUBST1_TAC THENL
       [ASM_MESON_TAC[]; ALL_TAC] THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`(a1:real->real) eta`; `ns_l49r_B1 Md lam y`]) THEN
      ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN
  ASM_REWRITE_TAC[REAL_EXP_POS_LT]);;
(* The maps of x: values, E and H.                                           *)
let NS_T46A4A_FMAP = prove
 (`!(E:real->real->real) x eta.
     &0 < x
     ==> ns_pv (ns_l49r_Fmap E) x eta = E (log x) eta / sqrt(&2 * x) /\
         ns_profE (ns_l49r_Fmap E) x eta = E (log x) eta /\
         ns_profH (ns_l49r_Fmap E) x eta = sqrt(&2 * x) * E (log x) eta`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < sqrt(&2 * x)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(&2 * x) pow 2 = &2 * x` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_pv; ns_profE; ns_profH; ns_l49r_Fmap; VECTOR_2; LIFT_DROP] THEN
  UNDISCH_TAC `sqrt(&2 * x) pow 2 = &2 * x` THEN
  UNDISCH_TAC `&0 < sqrt(&2 * x)` THEN CONV_TAC REAL_FIELD);;

let NS_T46A4A_UMAP = prove
 (`!(U:real->real->real) x eta. ns_pv (ns_l49r_Umap U) x eta = U (log x) eta`,
  REWRITE_TAC[ns_pv; ns_l49r_Umap; VECTOR_2; LIFT_DROP]);;

(* The positions and the constants of ns_l49_ref.                            *)
let NS_T46A4A_POSITIONS = prove
 (`!Md Pstar lam h.
     &0 < Md /\ &0 < Pstar /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\
     &4 <= ns_l49r_T7 lam h
     ==> &1 < ns_l49r_xgood Md /\ ns_l49r_xgood Md < ns_l49r_al Md lam 1 /\
         (!j. 1 <= j /\ j <= 4 ==> ns_l49r_al Md lam j < ns_l49r_be Md lam j) /\
         (!j. 1 <= j /\ j <= 3 ==> ns_l49r_be Md lam j < ns_l49r_al Md lam (j + 1)) /\
         ns_l49r_be Md lam 4 < ns_l49r_xv Md lam /\ ns_l49r_xv Md lam <= ns_l49r_xc Md lam h /\
         ns_l49r_xc Md lam h <= exp(--(&4)) * ns_l49r_xtail Md lam h /\
         &0 < ns_l49r_cpatch Md Pstar lam h /\ &0 < ns_l49r_cex Md Pstar lam h /\
         &0 < ns_l49r_rho h /\ ns_l49r_rho h <= h / &100`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4A_STAGES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_l49r_yre Md lam h + ns_l49r_T7 lam h = ns_l49r_ytail Md lam h`
  ASSUME_TAC THENL [REWRITE_TAC[ns_l49r_ytail]; ALL_TAC] THEN
  REWRITE_TAC[ns_l49r_xgood; ns_l49r_al; ns_l49r_be; ns_l49r_xv; ns_l49r_xc;
              ns_l49r_xtail; ns_l49r_cpatch; ns_l49r_cex; ns_l49r_rho; ns_l49r_A] THEN
  REPEAT CONJ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM REAL_EXP_0] THEN REWRITE_TAC[REAL_EXP_MONO_LT] THEN
    ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_EXP_MONO_LT] THEN ASM_REAL_ARITH_TAC;
    GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[REAL_EXP_MONO_LT] THEN REAL_ARITH_TAC;
    GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[REAL_EXP_MONO_LT; GSYM REAL_OF_NUM_ADD] THEN
    REAL_ARITH_TAC;
    REWRITE_TAC[REAL_EXP_MONO_LT] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
    MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT];
      MATCH_MP_TAC REAL_LT_DIV THEN REWRITE_TAC[REAL_EXP_POS_LT] THEN ASM_REAL_ARITH_TAC];
    ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;
(* The stage identities of SCHEDULE in the coordinate x.                      *)
let NS_T46A4A_SCHED_VALUES = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) e.
     &0 < Md /\ &0 < Pstar /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\
     &4 <= ns_l49r_T7 lam h /\ ns_l49r_ampreg e Amp c1 c2 a1 a2
     ==> (!x eta. &0 < x /\ abs eta <= &1
                  ==> &0 < ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) x eta) /\
         (!x eta. &0 < x /\ x <= &1 /\ abs eta <= &1
                  ==> ns_pv (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) x eta = &4 * eta /\
                      ns_profE (ns_l49r_FT Md Pstar lam h a1 a2) x eta =
                      Pstar * inv(&1 + eta pow 2) * x rpow (&1 / &10)) /\
         (!j x eta. 1 <= j /\ j <= 4 /\ ns_l49r_al Md lam j < x /\ x < ns_l49r_be Md lam j /\
                    abs eta <= &1
                    ==> ns_pv (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) x eta = &0 /\
                        ns_profE (ns_l49r_FT Md Pstar lam h a1 a2) x eta =
                        ns_l49r_cpatch Md Pstar lam h * inv(&1 + eta pow 2) *
                        x rpow (--(&1 / &2 + lam))) /\
         (!x eta. ns_l49r_xv Md lam <= x
                  ==> ns_pv (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) x eta = &0) /\
         (!x eta. ns_l49r_xc Md lam h <= x
                  ==> ns_profE (ns_l49r_FT Md Pstar lam h a1 a2) x eta =
                      ns_l49r_cex Md Pstar lam h * x rpow (--(&1 / &2 + h)) *
                      ns_l49_fo (ns_l49r_rho h) (log(x / ns_l49r_xtail Md lam h)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4A_STAGES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `a1:real->real`;
                `a2:real->real`] NS_T46A4A_ET_VALUES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`]
         NS_T46A4A_UT_VALUES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!eta. abs eta <= &1 ==> abs((a1:real->real) eta) <= &1 / &2 /\
                                        abs((a2:real->real) eta) <= &1 / &2`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ns_l49r_ampreg e (Amp:real->real) c1 c2 a1 a2` THEN
    REWRITE_TAC[ns_l49r_ampreg] THEN STRIP_TAC THEN GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `eta:real`) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_l49r_FT; ns_l49r_UT; NS_T46A4A_UMAP] THEN
  REPEAT CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THENL
   [ASM_SIMP_TAC[NS_T46A4A_FMAP] THEN MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4A_ET_POS THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC];
    SUBGOAL_THEN `log x <= &0` ASSUME_TAC THENL
     [MP_TAC(SPECL [`x:real`; `&1`] LOG_MONO_LE_IMP) THEN ASM_REWRITE_TAC[LOG_1];
      ALL_TAC] THEN
    ASM_SIMP_TAC[NS_T46A4A_FMAP; rpow; ns_l49r_f] THEN
    REWRITE_TAC[REAL_ARITH `log x / &10 = &1 / &10 * log x`] THEN REAL_ARITH_TAC;
    SUBGOAL_THEN `ns_l49r_Td Md + &2 <= log x /\ log x <= ns_l49r_yps Md lam`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(SPECL [`ns_l49r_al Md lam j`; `x:real`] LOG_MONO_LT_IMP) THEN
      MP_TAC(SPECL [`x:real`; `ns_l49r_be Md lam j`] LOG_MONO_LT_IMP) THEN
      REWRITE_TAC[ns_l49r_al; ns_l49r_be; LOG_EXP; REAL_EXP_POS_LT] THEN
      UNDISCH_TAC `ns_l49r_al Md lam j < x` THEN UNDISCH_TAC `x < ns_l49r_be Md lam j` THEN
      REWRITE_TAC[ns_l49r_al; ns_l49r_be] THEN REPEAT DISCH_TAC THEN
      SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
       [MP_TAC(SPEC `ns_l49r_yps Md lam + &6 * &j - &29` REAL_EXP_POS_LT) THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `&1 <= &j /\ &j <= &4` MP_TAC THENL
       [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
     [MP_TAC(SPEC `ns_l49r_yps Md lam + &6 * &j - &29` REAL_EXP_POS_LT) THEN
      UNDISCH_TAC `ns_l49r_al Md lam j < x` THEN REWRITE_TAC[ns_l49r_al] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_SIMP_TAC[NS_T46A4A_FMAP; rpow; ns_l49r_f] THEN REAL_ARITH_TAC;
    FIRST_X_ASSUM MATCH_MP_TAC THEN
    SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
     [MP_TAC(SPEC `ns_l49r_yend Md lam` REAL_EXP_POS_LT) THEN
      UNDISCH_TAC `ns_l49r_xv Md lam <= x` THEN REWRITE_TAC[ns_l49r_xv] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`exp(ns_l49r_yend Md lam)`; `x:real`] LOG_MONO_LE_IMP) THEN
    UNDISCH_TAC `ns_l49r_xv Md lam <= x` THEN
    ASM_REWRITE_TAC[ns_l49r_xv; LOG_EXP; REAL_EXP_POS_LT] THEN MESON_TAC[];
    SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
     [MP_TAC(SPEC `ns_l49r_ytail Md lam h - &4` REAL_EXP_POS_LT) THEN
      UNDISCH_TAC `ns_l49r_xc Md lam h <= x` THEN REWRITE_TAC[ns_l49r_xc] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `ns_l49r_ytail Md lam h - &4 <= log x` ASSUME_TAC THENL
     [MP_TAC(SPECL [`exp(ns_l49r_ytail Md lam h - &4)`; `x:real`] LOG_MONO_LE_IMP) THEN
      UNDISCH_TAC `ns_l49r_xc Md lam h <= x` THEN
      ASM_REWRITE_TAC[ns_l49r_xc; LOG_EXP; REAL_EXP_POS_LT] THEN MESON_TAC[];
      ALL_TAC] THEN
    ASM_SIMP_TAC[NS_T46A4A_FMAP; rpow] THEN
    SUBGOAL_THEN `log(x / ns_l49r_xtail Md lam h) = log x - ns_l49r_ytail Md lam h`
    SUBST1_TAC THENL
     [REWRITE_TAC[ns_l49r_xtail] THEN ASM_SIMP_TAC[LOG_DIV; REAL_EXP_POS_LT; LOG_EXP];
      REAL_ARITH_TAC]]);;

(* ========================================================================= *)
(* Fragment f5: power integrals at the axis, the open strips, the generic   *)
(* integrability and smoothness of a cumulative integral whose integrand is *)
(* smooth on (0, oo) x (|eta| < 1 + e) and a sum of two powers near the     *)
(* axis.                                                                      *)
(* ========================================================================= *)

(* Copied from ns_force_limits.ml (NS_FL_INTEGRAL_RPOW), renamed.            *)
let NS_T46A4A_INTEGRAL_RPOW = prove
 (`!a z. &0 < a /\ &0 <= z
         ==> ((\w. w rpow (a - &1)) has_real_integral (z rpow a / a)) (real_interval[&0,z])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\w. w rpow a / a`; `\w. w rpow (a - &1)`; `&0`; `z:real`]
                REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS_INTERIOR) THEN
  REWRITE_TAC[RPOW_ZERO] THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ; real_div; REAL_MUL_LZERO; REAL_SUB_RZERO] THEN
  DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_RMUL THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_RPOW THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `w:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`w:real`; `a:real`] HAS_REAL_DERIVATIVE_RPOW) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `inv a:real` o MATCH_MP HAS_REAL_DERIVATIVE_RMUL_ATREAL) THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC(REAL_FIELD `~(a = &0) ==> (a * x) * inv a = x`) THEN
    ASM_REAL_ARITH_TAC]);;

let NS_T46A4A_POWER_INTEGRAL = prove
 (`!c a x. -- &1 < a /\ &0 <= x
           ==> ((\t. c * t rpow a) has_real_integral (c * x rpow (a + &1) / (a + &1)))
               (real_interval[&0,x])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`a + &1`; `x:real`] NS_T46A4A_INTEGRAL_RPOW) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `(a + &1) - &1 = a`] THEN
  DISCH_THEN(MP_TAC o SPEC `c:real` o MATCH_MP HAS_REAL_INTEGRAL_LMUL) THEN
  REWRITE_TAC[real_div; REAL_MUL_ASSOC]);;

(* Open sets of profile coordinates used below.                               *)
let NS_T46A4A_OPEN_STRIPS = prove
 (`!e. open {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e} /\
       open {w:real^2 | abs(w$2) < &1 + e} /\
       open {w:real^2 | w$1 < &1 /\ abs(w$2) < &1 + e} /\
       open {x:real^1 | abs(drop x) < &1 + e}`,
  GEN_TAC THEN
  SUBGOAL_THEN `!c. open {w:real^2 | abs(w$2) < c}` ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `{w:real^2 | abs(w$2) < c} = {w | w$2 < c} INTER {w | --c < w$2}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC OPEN_INTER THEN
      REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT;
                  REWRITE_RULE[real_gt] OPEN_HALFSPACE_COMPONENT_GT]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e} =
                  {w | &0 < w$1} INTER {w | abs(w$2) < &1 + e}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER]; ALL_TAC] THEN
    MATCH_MP_TAC OPEN_INTER THEN
    ASM_REWRITE_TAC[REWRITE_RULE[real_gt] OPEN_HALFSPACE_COMPONENT_GT];
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `{w:real^2 | w$1 < &1 /\ abs(w$2) < &1 + e} =
                  {w | w$1 < &1} INTER {w | abs(w$2) < &1 + e}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER]; ALL_TAC] THEN
    MATCH_MP_TAC OPEN_INTER THEN ASM_REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT];
    SUBGOAL_THEN `{x:real^1 | abs(drop x) < &1 + e} =
                  {x | drop x < &1 + e} INTER {x | --(&1 + e) < drop x}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC OPEN_INTER THEN REWRITE_TAC[NS_T46A4A_OPEN_HALF]]]);;

(* A function of eta smooth on abs eta < 1 + e, composed with w$2.          *)
let NS_T46A4A_SL_ETA = prove
 (`!e (c:real->real) s.
     open s /\ ns_l49r_sm1 e c /\ (!w:real^2. w IN s ==> abs(w$2) < &1 + e)
     ==> smooth_map_on s (\w:real^2. lift(c(w$2)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46A4A_SL_COMP THEN
  EXISTS_TAC `{x:real^1 | abs(drop x) < &1 + e}` THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ns_l49r_sm1]) THEN
  ASM_SIMP_TAC[NS_T46A4A_OPEN_STRIPS; IN_ELIM_THM; LIFT_DROP; NS_T46A4A_SL_COORD]);;

(* The five cumulative integrals: an integrand smooth on (0, oo) x (|eta| < *)
(* 1 + e) that is a sum of two powers c1 t^a1 + c2 t^a2 (a_i > -1) for       *)
(* t <= 1 is integrable on every [0, x], and its cumulative integral is      *)
(* smooth on (0, oo) x (|eta| < 1 + e).                                       *)
let NS_T46A4A_MOM_GENERIC = prove
 (`!e (q:real->real->real) (c1:real->real) (c2:real->real) a1 a2.
     &0 < e /\ -- &1 < a1 /\ -- &1 < a2 /\
     smooth_map_on {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e} (\w. lift(q (w$1) (w$2))) /\
     ns_l49r_sm1 e c1 /\ ns_l49r_sm1 e c2 /\
     (!t eta. &0 < t /\ t <= &1 /\ abs eta < &1 + e
              ==> q t eta = c1 eta * t rpow a1 + c2 eta * t rpow a2)
     ==> (!x eta. &0 <= x /\ abs eta < &1 + e
                  ==> (\t. q t eta) real_integrable_on real_interval[&0,x]) /\
         smooth_map_on {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}
           (\w. lift(real_integral (real_interval[&0,w$1]) (\t. q t (w$2))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `e:real` NS_T46A4A_OPEN_STRIPS) THEN STRIP_TAC THEN
  ABBREV_TAC `gh = \t eta. if &1 < t then (q:real->real->real) t eta -
                                         ((c1:real->real) eta * t rpow a1 +
                                          (c2:real->real) eta * t rpow a2)
                           else &0` THEN
  SUBGOAL_THEN `!t eta. &0 < t /\ abs eta < &1 + e
                        ==> (q:real->real->real) t eta =
                            ((c1:real->real) eta * t rpow a1 + (c2:real->real) eta * t rpow a2) +
                            gh t eta`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "gh" THEN REWRITE_TAC[] THEN COND_CASES_TAC THENL
     [REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ADD_RID] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* gh is smooth on the whole strip abs eta < 1 + e *)
  SUBGOAL_THEN `smooth_map_on {w:real^2 | abs(w$2) < &1 + e} (\w. lift(gh (w$1) (w$2)))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `{w:real^2 | abs(w$2) < &1 + e} =
                  {w | &0 < w$1 /\ abs(w$2) < &1 + e} UNION {w | w$1 < &1 /\ abs(w$2) < &1 + e}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_UNION] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46A4A_SMOOTH_UNION THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THENL
     [EXISTS_TAC `\w:real^2. lift((q:real->real->real) (w$1) (w$2) -
                                  ((c1:real->real) (w$2) * w$1 rpow a1 +
                                   (c2:real->real) (w$2) * w$1 rpow a2))` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
       [REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPECL [`(x:real^2)$1`; `(x:real^2)$2`]) THEN
        ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC NS_T46A4A_SL_SUB THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_T46A4A_SL_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
      MATCH_MP_TAC NS_T46A4A_SL_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46A4A_SL_ETA THEN EXISTS_TAC `e:real` THEN
        ASM_SIMP_TAC[IN_ELIM_THM];
        MATCH_MP_TAC NS_T46A4A_SL_RPOW THEN
        ASM_SIMP_TAC[IN_ELIM_THM; NS_T46A4A_SL_COORD];
        MATCH_MP_TAC NS_T46A4A_SL_ETA THEN EXISTS_TAC `e:real` THEN
        ASM_SIMP_TAC[IN_ELIM_THM];
        MATCH_MP_TAC NS_T46A4A_SL_RPOW THEN
        ASM_SIMP_TAC[IN_ELIM_THM; NS_T46A4A_SL_COORD]];
      EXISTS_TAC `\w:real^2. lift(&0)` THEN
      ASM_REWRITE_TAC[IN_ELIM_THM; NS_T46A4A_SL_CONST] THEN
      REPEAT STRIP_TAC THEN AP_TERM_TAC THEN EXPAND_TAC "gh" THEN REWRITE_TAC[] THEN
      COND_CASES_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* slices of gh are continuous, hence integrable *)
  SUBGOAL_THEN `!x eta. abs eta < &1 + e
                        ==> (\t. (gh:real->real->real) t eta) real_integrable_on
                            real_interval[&0,x]`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
    REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN
    X_GEN_TAC `t:real` THEN DISCH_TAC THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_WITHINREAL THEN
    MP_TAC(ISPECL [`{w:real^2 | abs(w$2) < &1 + e}`;
                   `\w:real^2. lift((gh:real->real->real) (w$1) (w$2))`;
                   `t:real`; `eta:real`] NS_T46MF_PV_CONT_AT) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; VECTOR_2; ns_pv; LIFT_DROP] THEN SIMP_TAC[];
    ALL_TAC] THEN
  (* the integral of q on [0, x] *)
  SUBGOAL_THEN
   `!x eta. &0 <= x /\ abs eta < &1 + e
            ==> ((\t. (q:real->real->real) t eta) has_real_integral
                 ((c1:real->real) eta * x rpow (a1 + &1) / (a1 + &1) +
                  (c2:real->real) eta * x rpow (a2 + &1) / (a2 + &1)) +
                 real_integral (real_interval[&0,x]) (\t. (gh:real->real->real) t eta))
                (real_interval[&0,x])`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_INTEGRAL_SPIKE_FINITE THEN
    EXISTS_TAC `\t. ((c1:real->real) eta * t rpow a1 + (c2:real->real) eta * t rpow a2) +
                    (gh:real->real->real) t eta` THEN
    EXISTS_TAC `{&0}` THEN REWRITE_TAC[FINITE_SING] THEN CONJ_TAC THENL
     [REWRITE_TAC[IN_DIFF; IN_SING; IN_REAL_INTERVAL] THEN X_GEN_TAC `t:real` THEN
      STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`t:real`; `eta:real`] o
        check (fun th -> can (term_match [] `!t eta. &0 < t /\ abs eta < &1 + e ==> P t eta`)
                             (concl th))) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_INTEGRAL_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_REAL_INTEGRAL_ADD THEN CONJ_TAC THEN
      MATCH_MP_TAC NS_T46A4A_POWER_INTEGRAL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[real_integrable_on] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  (* smoothness of the cumulative integral *)
  MP_TAC(ISPECL [`{w:real^2 | abs(w$2) < &1 + e}`;
                 `\w:real^2. lift((gh:real->real->real) (w$1) (w$2))`] NS_MOM_SMOOTH_POS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[ns_pv; VECTOR_2; LIFT_DROP] THEN
  SUBGOAL_THEN `{w:real^2 | abs(w$2) < &1 + e} INTER {w | &0 < w$1} =
                {w | &0 < w$1 /\ abs(w$2) < &1 + e}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN CONV_TAC TAUT; ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC `\w:real^2. lift(((c1:real->real) (w$2) * w$1 rpow (a1 + &1) / (a1 + &1) +
                               (c2:real->real) (w$2) * w$1 rpow (a2 + &1) / (a2 + &1)) +
                              real_integral (real_interval[&0,w$1])
                                (\t. (gh:real->real->real) t (w$2)))` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46A4A_SL_ADD THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_T46A4A_SL_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  MATCH_MP_TAC NS_T46A4A_SL_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46A4A_SL_ETA THEN EXISTS_TAC `e:real` THEN ASM_SIMP_TAC[IN_ELIM_THM];
    MATCH_MP_TAC NS_T46A4A_SL_DIV THEN ASM_REWRITE_TAC[NS_T46A4A_SL_CONST] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC NS_T46A4A_SL_RPOW THEN ASM_SIMP_TAC[IN_ELIM_THM; NS_T46A4A_SL_COORD];
    MATCH_MP_TAC NS_T46A4A_SL_ETA THEN EXISTS_TAC `e:real` THEN ASM_SIMP_TAC[IN_ELIM_THM];
    MATCH_MP_TAC NS_T46A4A_SL_DIV THEN ASM_REWRITE_TAC[NS_T46A4A_SL_CONST] THEN
    CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC NS_T46A4A_SL_RPOW THEN ASM_SIMP_TAC[IN_ELIM_THM; NS_T46A4A_SL_COORD]]);;

(* ========================================================================= *)
(* Fragment f6: smoothness of the template profile: the composition rule    *)
(* for the fixed real shapes, E and U on the strip in (y, eta), and the     *)
(* maps of x on (0, oo) x (|eta| < 1 + e) via y = log x.                     *)
(* ========================================================================= *)

(* Copied from ns_t46_asm.ml (NS_BP_SMOOTH_VECTOR2), renamed.               *)
let NS_T46A4A_SMOOTH_VECTOR2 = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. vector[f x; g x]:real^2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. vector[f x; g x]:real^2`]
                SMOOTH_MAP_ON_COMPONENTWISE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIMINDEX_2; ARITH_RULE `1 <= k /\ k <= 2 <=> k = 1 \/ k = 2`] THEN
  GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_2]);;

(* Composition with a fixed real function smooth on R, as a matching rule.  *)
let NS_T46A4A_SL_COMPU' = prove
 (`!g. smooth_map_on (:real^1) (lift o g o drop)
       ==> !s (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x))
                                ==> smooth_map_on s (\x. lift(g(f x)))`,
  MESON_TAC[NS_T46A4A_SL_COMPU]);;

(* The recursive tactic extended by compositions with the given real        *)
(* functions smooth on R (and with those among the assumptions); leaves are  *)
(* closed by the given theorems and by the assumptions.                     *)
let NS_T46A4A_SL2_TAC ths1d ths =
  let mk th = let vs = fst(strip_forall(concl th)) in
              GENL vs (MATCH_MP NS_T46A4A_SL_COMPU' (SPEC_ALL th)) in
  let comps = map mk ths1d in
  let base = FIRST (map MATCH_ACCEPT_TAC (ths @ [NS_T46A4A_SL_CONST; NS_T46A4A_SL_ID1])) ORELSE
             FIRST_ASSUM MATCH_ACCEPT_TAC in
  let comp = FIRST (map MATCH_MP_TAC comps) ORELSE
             FIRST_ASSUM(fun th -> MATCH_MP_TAC (MATCH_MP NS_T46A4A_SL_COMPU' th)) in
  let rec tac g =
    (base ORELSE
     (MATCH_MP_TAC NS_T46A4A_SL_COORD THEN ASM_REWRITE_TAC[]) ORELSE
     (MATCH_MP_TAC NS_T46A4A_SL_ADD THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_T46A4A_SL_SUB THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_T46A4A_SL_MUL THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_T46A4A_SL_DIV THEN REPEAT CONJ_TAC THEN TRY tac) ORELSE
     (MATCH_MP_TAC NS_T46A4A_SL_NEG THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_T46A4A_SL_INV THEN REPEAT CONJ_TAC THEN TRY tac) ORELSE
     (MATCH_MP_TAC NS_T46A4A_SL_POW THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_T46A4A_SL_EXP THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_T46A4A_SL_RPOW THEN REPEAT CONJ_TAC THEN TRY tac) ORELSE
     (MATCH_MP_TAC NS_T46A4A_SL_SQRT THEN REPEAT CONJ_TAC THEN TRY tac) ORELSE
     (MATCH_MP_TAC NS_T46A4A_SL_LOG THEN REPEAT CONJ_TAC THEN TRY tac) ORELSE
     (comp THEN REPEAT CONJ_TAC THEN tac) ORELSE
     ALL_TAC) g in
  tac;;

(* The real shapes used by the profile, smooth on R.                         *)
let NS_T46A4A_SHAPES_1D =
  [NS_T46A4A_SIG_SMOOTH; CONJUNCT1 NS_T46A4A_F; CONJUNCT1 NS_T46A4A_R0;
   GEN `rho:real` (CONJUNCT1(SPEC `rho:real` NS_T46A4A_FO));
   GEN `c:real` (CONJUNCT1(MP (SPECL [`c:real`; `&3 / &10`] NS_T46A4A_BUMPC)
                               (REAL_ARITH `&0 < &3 / &10`)))];;

(* The template E and U are smooth on the strip abs eta < 1 + e in (y, eta). *)
let NS_T46A4A_ET_SMOOTH = prove
 (`!Md Pstar lam h (a1:real->real) (a2:real->real) e.
     &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\
     ns_l49r_sm1 e a1 /\ ns_l49r_sm1 e a2
     ==> smooth_map_on {w:real^2 | abs(w$2) < &1 + e}
           (\w. lift(ns_l49r_Et Md Pstar lam h a1 a2 (w$1) (w$2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `e:real` NS_T46A4A_OPEN_STRIPS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on {w:real^2 | abs(w$2) < &1 + e} (\w. lift((a1:real->real)(w$2))) /\
                smooth_map_on {w:real^2 | abs(w$2) < &1 + e} (\w. lift((a2:real->real)(w$2)))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_T46A4A_SL_ETA THEN EXISTS_TAC `e:real` THEN
    ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4A_LA_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  REWRITE_TAC[ns_l49r_Et; ns_l49r_E0; ns_l49r_Sh; ns_l49r_th; ns_l49r_Tm;
              ns_l49r_B1; ns_l49r_B2] THEN
  NS_T46A4A_SL2_TAC NS_T46A4A_SHAPES_1D [] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_l49r_rho] THEN ASM_REAL_ARITH_TAC);;

let NS_T46A4A_UT_SMOOTH = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) e.
     &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\
     ns_l49r_ampreg e Amp c1 c2 a1 a2
     ==> smooth_map_on {w:real^2 | abs(w$2) < &1 + e}
           (\w. lift(ns_l49r_Ut Md Pstar lam h Amp c1 c2 a1 a2 (w$1) (w$2)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_l49r_ampreg] THEN STRIP_TAC THEN
  MP_TAC(SPEC `e:real` NS_T46A4A_OPEN_STRIPS) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `smooth_map_on {w:real^2 | abs(w$2) < &1 + e} (\w. lift((Amp:real->real)(w$2))) /\
    smooth_map_on {w:real^2 | abs(w$2) < &1 + e} (\w. lift((c1:real->real)(w$2))) /\
    smooth_map_on {w:real^2 | abs(w$2) < &1 + e} (\w. lift((c2:real->real)(w$2)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_T46A4A_SL_ETA THEN EXISTS_TAC `e:real` THEN
    ASM_SIMP_TAC[IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `a1:real->real`;
                `a2:real->real`; `e:real`] NS_T46A4A_ET_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPEC `Md:real` NS_T46A4A_K) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[ns_l49r_Ut; ns_l49r_Rb; ns_l49r_b1; ns_l49r_b2] THEN
  NS_T46A4A_SL2_TAC NS_T46A4A_SHAPES_1D []);;

(* A map of (y, eta) smooth on the strip gives a map of (x, eta) smooth on  *)
(* (0, oo) x (|eta| < 1 + e) by y = log x.                                    *)
let NS_T46A4A_LOGMAP = prove
 (`!e (G:real->real->real).
     smooth_map_on {w:real^2 | abs(w$2) < &1 + e} (\w. lift(G (w$1) (w$2)))
     ==> smooth_map_on {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}
           (\w. lift(G (log(w$1)) (w$2)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `e:real` NS_T46A4A_OPEN_STRIPS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\w:real^2. lift((G:real->real->real) (log(w$1)) (w$2))) =
                (\w:real^2. lift(G (w$1) (w$2))) o (\w:real^2. vector[log(w$1); w$2]:real^2)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; VECTOR_2]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
  EXISTS_TAC `{w:real^2 | abs(w$2) < &1 + e}` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; VECTOR_2] THEN SIMP_TAC[];
    MATCH_MP_TAC NS_T46A4A_SMOOTH_VECTOR2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4A_SL_LOG THEN ASM_SIMP_TAC[NS_T46A4A_SL_COORD; IN_ELIM_THM];
      ASM_SIMP_TAC[NS_T46A4A_SL_COORD]]]);;

(* The template maps of x are smooth on (0, oo) x (|eta| < 1 + e).            *)
let NS_T46A4A_FTUT_SMOOTH = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) e.
     &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\
     ns_l49r_ampreg e Amp c1 c2 a1 a2
     ==> smooth_map_on {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}
           (ns_l49r_FT Md Pstar lam h a1 a2) /\
         smooth_map_on {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}
           (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `e:real` NS_T46A4A_OPEN_STRIPS) THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ns_l49r_FT; ns_l49r_Fmap] THEN MATCH_MP_TAC NS_T46A4A_SL_DIV THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4A_LOGMAP THEN MATCH_MP_TAC NS_T46A4A_ET_SMOOTH THEN
      UNDISCH_TAC `ns_l49r_ampreg e Amp c1 c2 a1 a2` THEN
      ASM_SIMP_TAC[ns_l49r_ampreg];
      MATCH_MP_TAC NS_T46A4A_SL_SQRT THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
      CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
      MATCH_MP_TAC NS_T46A4A_SL_MUL THEN
      ASM_SIMP_TAC[NS_T46A4A_SL_CONST; NS_T46A4A_SL_COORD];
      REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
      MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC];
    REWRITE_TAC[ns_l49r_UT; ns_l49r_Umap] THEN MATCH_MP_TAC NS_T46A4A_LOGMAP THEN
    MATCH_MP_TAC NS_T46A4A_UT_SMOOTH THEN ASM_REWRITE_TAC[]]);;


(* ========================================================================= *)
(* Fragment f7: the five integrands near the axis as sums of two powers,    *)
(* smoothness of the five cumulative integrals and integrability (from     *)
(* NS_T46A4A_MOM_GENERIC), and the statement NS_T46L49R_SCHEDULE.          *)
(* ========================================================================= *)

(* x^(k/10) as powers of u = x^(1/10).                                        *)
let NS_T46A4A_RPOW_TENTHS = prove
 (`!t. &0 < t
       ==> &0 < t rpow (&1 / &10) /\
           t = t rpow (&1 / &10) pow 10 /\
           sqrt(&2 * t) = sqrt(&2) * t rpow (&1 / &10) pow 5 /\
           t rpow (&3 / &5) = t rpow (&1 / &10) pow 6 /\
           t rpow (&1 / &5) = t rpow (&1 / &10) pow 2 /\
           t rpow (--(&4 / &5)) = inv(t rpow (&1 / &10) pow 8) /\
           t rpow &0 = &1`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `!n. t rpow (&1 / &10) pow n = t rpow (&n / &10)` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[GSYM RPOW_POW] THEN
    ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[RPOW_0; RPOW_NEG] THEN ASM_SIMP_TAC[RPOW_POS_LT] THEN
  REWRITE_TAC[REAL_ARITH `&10 / &10 = &1 /\ &5 / &10 = &1 / &2 /\ &6 / &10 = &3 / &5 /\
                          &2 / &10 = &1 / &5 /\ &8 / &10 = &4 / &5`] THEN
  REWRITE_TAC[RPOW_POW; REAL_POW_1] THEN
  ASM_SIMP_TAC[RPOW_SQRT; REAL_LT_IMP_LE; SQRT_MUL; REAL_POS]);;

(* Copied from ns_t46_asm.ml (NS_BP_VECTOR2_ETA), renamed.                  *)
let NS_T46A4A_VECTOR2_ETA = prove
 (`!w:real^2. vector[w$1; w$2] = w`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2]);;

let NS_T46A4A_PV_MAP = prove
 (`!G:real^2->real^1. (\w. lift(ns_pv G (w$1) (w$2))) = G`,
  REWRITE_TAC[FUN_EQ_THM; ns_pv; NS_T46A4A_VECTOR2_ETA; LIFT_DROP]);;

(* The values near the axis of a pair with the reference form for x <= 1,   *)
(* as sums of two powers of x (the five integrands of (4.15)).               *)
let NS_T46A4A_REF_POWERS = prove
 (`!Pstar (Fp:real^2->real^1) (U:real^2->real^1) t eta.
     &0 < t /\ ns_pv U t eta = &4 * eta /\
     ns_profE Fp t eta = Pstar * ns_l49r_f eta * t rpow (&1 / &10)
     ==> ns_pv U t eta = (&4 * eta) * t rpow &0 + &0 * t rpow &0 /\
         ns_profH Fp t eta =
           (sqrt(&2) * Pstar * ns_l49r_f eta) * t rpow (&3 / &5) + &0 * t rpow (&3 / &5) /\
         ns_pv U t eta * ns_profH Fp t eta =
           (&4 * eta * sqrt(&2) * Pstar * ns_l49r_f eta) * t rpow (&3 / &5) +
           &0 * t rpow (&3 / &5) /\
         ns_pv U t eta pow 2 - ns_profE Fp t eta pow 2 / &2 =
           (&16 * eta pow 2) * t rpow &0 +
           (--((Pstar * ns_l49r_f eta) pow 2 / &2)) * t rpow (&1 / &5) /\
         ns_pv Fp t eta pow 2 =
           ((Pstar * ns_l49r_f eta) pow 2 / &2) * t rpow (--(&4 / &5)) +
           &0 * t rpow (--(&4 / &5))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `t:real` NS_T46A4A_RPOW_TENTHS) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `u = t rpow (&1 / &10)` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sqrt(&2) /\ sqrt(&2) pow 2 = &2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC SQRT_POS_LT; MATCH_MP_TAC SQRT_POW_2] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_pv (Fp:real^2->real^1) t eta =
                (Pstar * ns_l49r_f eta * u) / (sqrt(&2) * u pow 5)` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_profE (Fp:real^2->real^1) t eta = Pstar * ns_l49r_f eta * u` THEN
    ASM_REWRITE_TAC[ns_profE] THEN
    UNDISCH_TAC `&0 < u` THEN UNDISCH_TAC `&0 < sqrt(&2)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_profH; ns_profE] THEN
  UNDISCH_TAC `t = u pow 10` THEN DISCH_THEN SUBST1_TAC THEN
  UNDISCH_TAC `sqrt(&2) pow 2 = &2` THEN
  UNDISCH_TAC `&0 < u` THEN UNDISCH_TAC `&0 < sqrt(&2)` THEN CONV_TAC REAL_FIELD);;

(* A pair smooth on (0, oo) x (|eta| < 1 + e) with the reference form for  *)
(* x <= 1 is smooth with its five cumulative integrals, and its integrands  *)
(* are integrable on every [0, x].                                           *)
(* One application of NS_T46A4A_MOM_GENERIC inside NS_T46A4A_MSMOOTH_REF. *)
let NS_T46A4A_MG_TAC q c1 c2 a1 a2 =
  MP_TAC(ISPECL [`e:real`; q; c1; c2; a1; a2] NS_T46A4A_MOM_GENERIC) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REWRITE_TAC[];
      CONV_TAC REAL_RAT_REDUCE_CONV;
      CONV_TAC REAL_RAT_REDUCE_CONV;
      REWRITE_TAC[ns_profH; ns_profE] THEN NS_T46A4A_SL2_TAC NS_T46A4A_SHAPES_1D [] THEN
      TRY(GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN REAL_ARITH_TAC);
      REWRITE_TAC[ns_l49r_sm1; o_DEF] THEN NS_T46A4A_SL2_TAC NS_T46A4A_SHAPES_1D [] THEN
      TRY(GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN REAL_ARITH_TAC);
      REWRITE_TAC[ns_l49r_sm1; o_DEF] THEN NS_T46A4A_SL2_TAC NS_T46A4A_SHAPES_1D [] THEN
      TRY(GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN REAL_ARITH_TAC);
      REPEAT STRIP_TAC THEN USE_THEN "pw" (MP_TAC o SPECL [`t:real`; `eta:real`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; MESON_TAC[]]];
    STRIP_TAC];;

let NS_T46A4A_MSMOOTH_REF = prove
 (`!e Pstar (Fp:real^2->real^1) (U:real^2->real^1).
     &0 < e /\
     smooth_map_on {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e} Fp /\
     smooth_map_on {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e} U /\
     (!t eta. &0 < t /\ t <= &1
              ==> ns_pv U t eta = &4 * eta /\
                  ns_profE Fp t eta = Pstar * ns_l49r_f eta * t rpow (&1 / &10))
     ==> ns_bp_msmooth {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e} Fp U /\
         (!x eta. &0 <= x /\ abs eta < &1 + e ==> ns_l49r_integ Fp U x eta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `e:real` NS_T46A4A_OPEN_STRIPS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}
                  (\w. lift(ns_pv (Fp:real^2->real^1) (w$1) (w$2))) /\
                smooth_map_on {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}
                  (\w. lift(ns_pv (U:real^2->real^1) (w$1) (w$2)))`
  STRIP_ASSUME_TAC THENL [ASM_REWRITE_TAC[NS_T46A4A_PV_MAP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!t eta. &0 < t /\ t <= &1 /\ abs eta < &1 + e
     ==> ns_pv (U:real^2->real^1) t eta = (&4 * eta) * t rpow &0 + &0 * t rpow &0 /\
         ns_profH (Fp:real^2->real^1) t eta =
           (sqrt(&2) * Pstar * ns_l49r_f eta) * t rpow (&3 / &5) + &0 * t rpow (&3 / &5) /\
         ns_pv U t eta * ns_profH Fp t eta =
           (&4 * eta * sqrt(&2) * Pstar * ns_l49r_f eta) * t rpow (&3 / &5) +
           &0 * t rpow (&3 / &5) /\
         ns_pv U t eta pow 2 - ns_profE Fp t eta pow 2 / &2 =
           (&16 * eta pow 2) * t rpow &0 +
           (--((Pstar * ns_l49r_f eta) pow 2 / &2)) * t rpow (&1 / &5) /\
         ns_pv Fp t eta pow 2 =
           ((Pstar * ns_l49r_f eta) pow 2 / &2) * t rpow (--(&4 / &5)) +
           &0 * t rpow (--(&4 / &5))`
  (LABEL_TAC "pw") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_T46A4A_REF_POWERS THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the generic lemma for each of the five integrands *)
  NS_T46A4A_MG_TAC `\t eta. ns_pv (U:real^2->real^1) t eta`
    `\eta:real. &4 * eta` `\eta:real. &0` `&0` `&0` THEN
  NS_T46A4A_MG_TAC `\t eta. ns_profH (Fp:real^2->real^1) t eta`
    `\eta:real. sqrt(&2) * Pstar * ns_l49r_f eta` `\eta:real. &0` `&3 / &5` `&3 / &5` THEN
  NS_T46A4A_MG_TAC `\t eta. ns_pv (U:real^2->real^1) t eta * ns_profH (Fp:real^2->real^1) t eta`
    `\eta:real. &4 * eta * sqrt(&2) * Pstar * ns_l49r_f eta` `\eta:real. &0`
    `&3 / &5` `&3 / &5` THEN
  NS_T46A4A_MG_TAC `\t eta. ns_pv (U:real^2->real^1) t eta pow 2 -
                            ns_profE (Fp:real^2->real^1) t eta pow 2 / &2`
    `\eta:real. &16 * eta pow 2` `\eta:real. --((Pstar * ns_l49r_f eta) pow 2 / &2)`
    `&0` `&1 / &5` THEN
  NS_T46A4A_MG_TAC `\t eta. ns_pv (Fp:real^2->real^1) t eta pow 2`
    `\eta:real. (Pstar * ns_l49r_f eta) pow 2 / &2` `\eta:real. &0`
    `--(&4 / &5)` `--(&4 / &5)` THEN
  REWRITE_TAC[ns_bp_msmooth; ns_l49r_integ; ns_bp_mmap; ns_momM; ns_momI; ns_momJ;
              ns_momS; ns_momCp] THEN
  ASM_SIMP_TAC[]);;

(* The reference form of the template maps for x <= 1, for every eta.       *)
let NS_T46A4A_REF_FORM = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) t eta.
     &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\
     &4 <= ns_l49r_T7 lam h /\ &0 < t /\ t <= &1
     ==> ns_pv (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) t eta = &4 * eta /\
         ns_profE (ns_l49r_FT Md Pstar lam h a1 a2) t eta =
         Pstar * ns_l49r_f eta * t rpow (&1 / &10)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `log t <= &0` ASSUME_TAC THENL
   [MP_TAC(SPECL [`t:real`; `&1`] LOG_MONO_LE_IMP) THEN ASM_REWRITE_TAC[LOG_1];
    ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `a1:real->real`;
                `a2:real->real`] NS_T46A4A_ET_VALUES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`]
               NS_T46A4A_UT_VALUES) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_TAC THEN
  ASM_SIMP_TAC[ns_l49r_UT; ns_l49r_FT; NS_T46A4A_FMAP; NS_T46A4A_UMAP] THEN
  ASM_REWRITE_TAC[rpow] THEN
  REWRITE_TAC[REAL_ARITH `log t / &10 = &1 / &10 * log t`] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* NS_T46L49R_SCHEDULE.                                                      *)
(* ------------------------------------------------------------------------- *)

let NS_T46L49R_SCHEDULE = prove
 (`!Md Pstar lam h (Amp:real->real) (c1:real->real) (c2:real->real)
    (a1:real->real) (a2:real->real) e.
     &0 < Md /\ &0 < Pstar /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\
     &4 <= ns_l49r_T7 lam h /\ ns_l49r_ampreg e Amp c1 c2 a1 a2
     ==> ns_bp_msmooth {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}
           (ns_l49r_FT Md Pstar lam h a1 a2) (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) /\
         (!x eta. &0 <= x /\ abs eta < &1 + e
                  ==> ns_l49r_integ (ns_l49r_FT Md Pstar lam h a1 a2)
                                    (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) x eta) /\
         (!x eta. &0 < x /\ abs eta <= &1
                  ==> &0 < ns_pv (ns_l49r_FT Md Pstar lam h a1 a2) x eta) /\
         (!x eta. &0 < x /\ x <= &1 /\ abs eta <= &1
                  ==> ns_pv (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) x eta = &4 * eta /\
                      ns_profE (ns_l49r_FT Md Pstar lam h a1 a2) x eta =
                      Pstar * inv(&1 + eta pow 2) * x rpow (&1 / &10)) /\
         (!j x eta. 1 <= j /\ j <= 4 /\ ns_l49r_al Md lam j < x /\ x < ns_l49r_be Md lam j /\
                    abs eta <= &1
                    ==> ns_pv (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) x eta = &0 /\
                        ns_profE (ns_l49r_FT Md Pstar lam h a1 a2) x eta =
                        ns_l49r_cpatch Md Pstar lam h * inv(&1 + eta pow 2) *
                        x rpow (--(&1 / &2 + lam))) /\
         (!x eta. ns_l49r_xv Md lam <= x
                  ==> ns_pv (ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2) x eta = &0) /\
         (!x eta. ns_l49r_xc Md lam h <= x
                  ==> ns_profE (ns_l49r_FT Md Pstar lam h a1 a2) x eta =
                      ns_l49r_cex Md Pstar lam h * x rpow (--(&1 / &2 + h)) *
                      ns_l49_fo (ns_l49r_rho h) (log(x / ns_l49r_xtail Md lam h))) /\
         &1 < ns_l49r_xgood Md /\ ns_l49r_xgood Md < ns_l49r_al Md lam 1 /\
         (!j. 1 <= j /\ j <= 4 ==> ns_l49r_al Md lam j < ns_l49r_be Md lam j) /\
         (!j. 1 <= j /\ j <= 3 ==> ns_l49r_be Md lam j < ns_l49r_al Md lam (j + 1)) /\
         ns_l49r_be Md lam 4 < ns_l49r_xv Md lam /\ ns_l49r_xv Md lam <= ns_l49r_xc Md lam h /\
         ns_l49r_xc Md lam h <= exp(--(&4)) * ns_l49r_xtail Md lam h /\
         &0 < ns_l49r_cpatch Md Pstar lam h /\ &0 < ns_l49r_cex Md Pstar lam h /\
         &0 < ns_l49r_rho h /\ ns_l49r_rho h <= h / &100`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < e` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_l49r_ampreg e Amp c1 c2 a1 a2` THEN SIMP_TAC[ns_l49r_ampreg];
    ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                `e:real`] NS_T46A4A_FTUT_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`e:real`; `Pstar:real`; `ns_l49r_FT Md Pstar lam h a1 a2`;
                 `ns_l49r_UT Md Pstar lam h Amp c1 c2 a1 a2`] NS_T46A4A_MSMOOTH_REF) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    MATCH_MP_TAC NS_T46A4A_REF_FORM THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `Amp:real->real`;
                `c1:real->real`; `c2:real->real`; `a1:real->real`; `a2:real->real`;
                `e:real`] NS_T46A4A_SCHED_VALUES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4A_POSITIONS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC);;

