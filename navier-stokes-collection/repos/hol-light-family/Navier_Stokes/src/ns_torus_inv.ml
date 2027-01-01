(* ========================================================================= *)
(* Unit ns_torus_inv: Fourier analysis on the 2-torus T^2 = R^2 / Z^2, the   *)
(* Diophantine bound (6.7) for the torus directions v_t, v_r, and the torus  *)
(* inverse N^(-1) of N = v_t . d_y of Lemma 8.6 (8.19), fibrewise over the   *)
(* slow point of a lifted field                                              *)
(* G : real^(3,2)finite_sum -> real^N (torus slot = sndcart, indices 4, 5).  *)
(*                                                                           *)
(* Fragment f0: definitions.  The interface constants ns_bg, ns_vr, ns_vt,   *)
(* ns_zvec, ns_tshift, ns_zper, ns_ymean, ns_tdir and ns_tinv of the         *)
(* Sections 6-9 layer are defined here (ns_sec69_base loads this unit).  The *)
(* generic Fourier layer uses the prefix ns_ti_.                             *)
(* ========================================================================= *)

needs "src/ns_time_ext.ml";;
needs "src/ns_smooth_elem.ml";;
needs "src/ns_param_avg.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Interface definitions of the Sections 6-9 layer.                          *)
(* ------------------------------------------------------------------------- *)

let ns_bg = new_definition `ns_bg = sqrt(&2) - &1`;;
let ns_vr = new_definition `ns_vr = vector[&1; --ns_bg]:real^2`;;
let ns_vt = new_definition `ns_vt = vector[ns_bg; &1]:real^2`;;

let ns_zvec = new_definition
 `ns_zvec (a:real^2) <=> integer(a$1) /\ integer(a$2)`;;

let ns_tshift = new_definition
 `ns_tshift (a:real^2) (p:real^(3,2)finite_sum) = pastecart (fstcart p) (sndcart p + a)`;;

(* Z^2-periodicity in the torus slot (a function on the torus). *)
let ns_zper = new_definition
 `ns_zper (f:real^(3,2)finite_sum->real^N) <=>
    !p a. ns_zvec a ==> f(ns_tshift a p) = f p`;;

(* Haar mean over the torus (unit square of the covering plane).            *)
let ns_ymean = new_definition
 `ns_ymean (f:real^(3,2)finite_sum->real^N) (x:real^3) =
    integral (interval[vec 0:real^2,vec 1]) (\y:real^2. f(pastecart x y))`;;

let ns_tdir = new_definition
 `ns_tdir (v:real^2) (G:real^(3,2)finite_sum->real^N) p =
    v$1 % partial_derivative 4 G p + v$2 % partial_derivative 5 G p`;;

(* Torus inverse (8.19) of N = v_t . d_H, fibrewise over the slow point:    *)
(* the unique smooth periodic zero-mean solution on each torus fibre.        *)
let ns_tinv = new_definition
 `ns_tinv (F0:real^(3,2)finite_sum->real^N) =
    \p. (@u:real^2->real^N.
           smooth_map_on (:real^2) u /\ (!y a. ns_zvec a ==> u(y + a) = u y) /\
           integral (interval[vec 0:real^2,vec 1]) u = vec 0 /\
           (!y. ns_vt$1 % partial_derivative 1 u y + ns_vt$2 % partial_derivative 2 u y =
                F0(pastecart (fstcart p) y)))
        (sndcart p)`;;

(* ------------------------------------------------------------------------- *)
(* Generic Fourier layer on the torus (prefix ns_ti_).                       *)
(* ------------------------------------------------------------------------- *)

(* Z^2-periodic maps on the covering plane.                                  *)
let ns_ti_per = new_definition
 `ns_ti_per (f:real^2->real^N) <=> !y a. ns_zvec a ==> f(y + a) = f y`;;

(* Cosine and sine Fourier coefficients over the unit square:               *)
(*   f = sum over k in Z^2 of cos(2 pi k.y) cf f k + sin(2 pi k.y) sf f k.  *)
let ns_ti_cf = new_definition
 `ns_ti_cf (f:real^2->real^N) (k:real^2) =
    integral (interval[vec 0,vec 1]) (\y. cos(&2 * pi * (k dot y)) % f y)`;;

let ns_ti_sf = new_definition
 `ns_ti_sf (f:real^2->real^N) (k:real^2) =
    integral (interval[vec 0,vec 1]) (\y. sin(&2 * pi * (k dot y)) % f y)`;;

(* The k-th term of the Fourier series.                                      *)
let ns_ti_mode = new_definition
 `ns_ti_mode (f:real^2->real^N) (k:real^2) (y:real^2) =
    cos(&2 * pi * (k dot y)) % ns_ti_cf f k + sin(&2 * pi * (k dot y)) % ns_ti_sf f k`;;

(* Square shells |k|_infinity = m of the lattice, and the shell sums of the  *)
(* Fourier series (the series is summed over shells, indexed by num).       *)
let ns_ti_shell = new_definition
 `ns_ti_shell m = {k:real^2 | ns_zvec k /\ max (abs(k$1)) (abs(k$2)) = &m}`;;

let ns_ti_fsh = new_definition
 `ns_ti_fsh (f:real^2->real^N) m (y:real^2) = vsum (ns_ti_shell m) (\k. ns_ti_mode f k y)`;;

print_string "NS_TORUS_INV_F0_LOADED\n";;

(* ========================================================================= *)
(* Fragment f1: the Diophantine bound (6.7) for the two torus directions     *)
(* v_t = (sqrt 2 - 1, 1) and v_r = (1, 1 - sqrt 2): for a nonzero lattice    *)
(* point k, |v.k| >= (1/6) / (1 + |k|).  Proof by the algebraic conjugate:  *)
(* (a + b sqrt 2)(a - b sqrt 2) = a^2 - 2 b^2 is a nonzero integer.          *)
(* ========================================================================= *)

let NS_TI_SQRT2_BOUNDS = prove
 (`&1 < sqrt(&2) /\ sqrt(&2) < &3 / &2`,
  CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM SQRT_1] THEN MATCH_MP_TAC SQRT_MONO_LT THEN
    REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LT_LSQRT THEN REAL_ARITH_TAC]);;

let NS_TI_NONSQUARE = prove
 (`!a b. integer a /\ integer b /\ a pow 2 = &2 * b pow 2 ==> a = &0 /\ b = &0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[integer] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `m:num`)
    (CONJUNCTS_THEN2 (X_CHOOSE_TAC `n:num`) MP_TAC)) THEN
  ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_MUL; REAL_OF_NUM_EQ] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `n = 0` ASSUME_TAC THENL
   [MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    MP_TAC(SPECL [`n:num`; `2`; `m:num`; `2`] EXP_MULT_EXISTS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `m EXP 2 = 2 * n EXP 2` THEN ARITH_TAC;
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `q:num` MP_TAC) THEN REWRITE_TAC[EXP_2] THEN
    DISJ_CASES_TAC(ARITH_RULE `q = 0 \/ q = 1 \/ 2 <= q`) THENL
     [ASM_REWRITE_TAC[] THEN ARITH_TAC;
      FIRST_X_ASSUM DISJ_CASES_TAC THENL
       [ASM_REWRITE_TAC[] THEN ARITH_TAC;
        FIRST_X_ASSUM(fun th -> MP_TAC(MATCH_MP LE_MULT2 (CONJ th th))) THEN
        ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `m = 0` ASSUME_TAC THENL
   [UNDISCH_TAC `m EXP 2 = 2 * n EXP 2` THEN ASM_REWRITE_TAC[] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[EXP_EQ_0] THEN ARITH_TAC;
    ALL_TAC] THEN
  ASM_MESON_TAC[REAL_ABS_ZERO]);;

let NS_TI_PELL_LOWER = prove
 (`!a b. integer a /\ integer b /\ ~(a = &0 /\ b = &0)
         ==> &1 <= abs((a + b * sqrt(&2)) * (a - b * sqrt(&2)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(a + b * sqrt(&2)) * (a - b * sqrt(&2)) = a pow 2 - &2 * b pow 2`
  SUBST1_TAC THENL
   [MP_TAC(SPEC `&2` SQRT_POW_2) THEN REWRITE_TAC[REAL_POS] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_ABS_INTEGER_LEMMA THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[INTEGER_CLOSED];
    REWRITE_TAC[REAL_SUB_0] THEN ASM_MESON_TAC[NS_TI_NONSQUARE]]);;

let NS_TI_CONJ_LEMMA = prove
 (`!x y n. &1 <= abs(x * y) /\ abs y <= &6 * (&1 + n) /\ &0 <= n
           ==> &1 / &6 / (&1 + n) <= abs x`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&0 <= n ==> &0 < &1 + n`;
               REAL_ARITH `&0 < &6`] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs(x * y)` THEN
  ASM_REWRITE_TAC[REAL_ABS_MUL] THEN
  SUBGOAL_THEN `(abs x * (&1 + n)) * &6 = abs x * (&6 * (&1 + n))` SUBST1_TAC THENL
   [REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]]);;

let NS_TI_SYMBOL_LOWER = prove
 (`!a b n. integer a /\ integer b /\ ~(a = &0 /\ b = &0) /\
           abs a <= &2 * n /\ abs b <= n
           ==> &1 / &6 / (&1 + n) <= abs(a + b * sqrt(&2))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_TI_CONJ_LEMMA THEN
  EXISTS_TAC `a - b * sqrt(&2)` THEN ASM_SIMP_TAC[NS_TI_PELL_LOWER] THEN
  MP_TAC NS_TI_SQRT2_BOUNDS THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs(b * sqrt(&2)) <= n * &3 / &2` MP_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN
    SUBGOAL_THEN `abs(sqrt(&2)) = sqrt(&2)` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_ABS_REFL] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

let NS_TI_DIOPHANTINE = prove
 (`!k:real^2. ns_zvec k /\ ~(k = vec 0)
            ==> &1 / &6 / (&1 + norm k) <= abs(ns_vt dot k) /\
                &1 / &6 / (&1 + norm k) <= abs(ns_vr dot k)`,
  GEN_TAC THEN REWRITE_TAC[ns_zvec] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((k:real^2)$1 = &0 /\ k$2 = &0)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(k:real^2 = vec 0)` THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VEC_COMPONENT];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:real^2`; `1`] COMPONENT_LE_NORM) THEN
  MP_TAC(ISPECL [`k:real^2`; `2`] COMPONENT_LE_NORM) THEN
  REPEAT DISCH_TAC THEN
  REWRITE_TAC[ns_vt; ns_vr; ns_bg; DOT_2; VECTOR_2] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(sqrt(&2) - &1) * (k:real^2)$1 + &1 * k$2 = (k$2 - k$1) + k$1 * sqrt(&2)`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_TI_SYMBOL_LOWER THEN
    ASM_SIMP_TAC[INTEGER_CLOSED] THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN
     `&1 * (k:real^2)$1 + --(sqrt(&2) - &1) * k$2 = (k$1 + k$2) + --(k$2) * sqrt(&2)`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_TI_SYMBOL_LOWER THEN
    ASM_SIMP_TAC[INTEGER_CLOSED] THEN ASM_REAL_ARITH_TAC]);;

(* In particular the symbols do not vanish on nonzero lattice points.        *)
let NS_TI_VT_DOT_NZ = prove
 (`!k:real^2. ns_zvec k /\ ~(k = vec 0) ==> ~(ns_vt dot k = &0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `k:real^2` NS_TI_DIOPHANTINE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[REAL_ABS_0; REAL_NOT_LE] THEN
  MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THENL
   [REAL_ARITH_TAC; MP_TAC(ISPEC `k:real^2` NORM_POS_LE) THEN REAL_ARITH_TAC]);;

print_string "NS_TORUS_INV_F1_LOADED\n";;

(* ========================================================================= *)
(* Fragment f2: basic calculus on the torus.  Lattice facts, periodicity of  *)
(* the modes cos(2 pi k.y), sin(2 pi k.y), their derivatives, Fubini on the  *)
(* unit square of real^2, and the vanishing of the integral of a partial     *)
(* derivative of a C^1 periodic map (integration by parts on the torus).     *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Lattice points.                                                           *)
(* ------------------------------------------------------------------------- *)

let NS_TI_ZVEC_DOT = prove
 (`!k a:real^2. ns_zvec k /\ ns_zvec a ==> integer(k dot a)`,
  SIMP_TAC[ns_zvec; DOT_2; INTEGER_CLOSED]);;

let NS_TI_ZVEC_CLAUSES = prove
 (`ns_zvec(vec 0) /\ ns_zvec(basis 1) /\ ns_zvec(basis 2) /\
   (!a b. ns_zvec a /\ ns_zvec b ==> ns_zvec(a + b)) /\
   (!a b. ns_zvec a /\ ns_zvec b ==> ns_zvec(a - b)) /\
   (!a. ns_zvec a ==> ns_zvec(--a))`,
  SIMP_TAC[ns_zvec; VEC_COMPONENT; VECTOR_ADD_COMPONENT; VECTOR_SUB_COMPONENT;
           VECTOR_NEG_COMPONENT; BASIS_COMPONENT; DIMINDEX_2; ARITH;
           INTEGER_CLOSED]);;

(* ------------------------------------------------------------------------- *)
(* Periodicity of the modes.                                                 *)
(* ------------------------------------------------------------------------- *)

let NS_TI_COS_SIN_PER = prove
 (`!k a y:real^2.
     ns_zvec k /\ ns_zvec a
     ==> cos(&2 * pi * (k dot (y + a))) = cos(&2 * pi * (k dot y)) /\
         sin(&2 * pi * (k dot (y + a))) = sin(&2 * pi * (k dot y))`,
  REPEAT GEN_TAC THEN DISCH_THEN(ASSUME_TAC o MATCH_MP NS_TI_ZVEC_DOT) THEN
  REWRITE_TAC[DOT_RADD; REAL_ARITH
   `&2 * pi * (x + z) = &2 * pi * x + (&2 * pi) * z`] THEN
  ASM_SIMP_TAC[COS_ADD; SIN_ADD; COS_INTEGER_2PI; SIN_INTEGER_2PI] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Derivatives and smoothness of the modes (on any real^M).                  *)
(* ------------------------------------------------------------------------- *)

let NS_TI_LINEAR_PHASE = prove
 (`!k:real^M. linear (\y. lift(&2 * pi * (k dot y)))`,
  GEN_TAC THEN REWRITE_TAC[linear] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[DOT_RADD; DOT_RMUL; GSYM LIFT_ADD; GSYM LIFT_CMUL; LIFT_EQ] THEN
  REAL_ARITH_TAC);;

let NS_TI_HAS_DERIVATIVE_LIFT_COS = prove
 (`!(k:real^M) y.
     ((\y. lift(cos(&2 * pi * (k dot y)))) has_derivative
      (\h. lift(--(sin(&2 * pi * (k dot y))) * (&2 * pi * (k dot h))))) (at y)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `(\y:real^M. lift(cos(&2 * pi * (k dot y)))) =
                (lift o cos o drop) o (\y. lift(&2 * pi * (k dot y)))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\h:real^M. lift(--(sin(&2 * pi * (k dot y))) * (&2 * pi * (k dot h)))) =
    (\x. --(sin(&2 * pi * (k dot y))) % x) o (\h. lift(&2 * pi * (k dot h)))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_CMUL]; ALL_TAC] THEN
  MATCH_MP_TAC DIFF_CHAIN_AT THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN REWRITE_TAC[NS_TI_LINEAR_PHASE];
    REWRITE_TAC[GSYM HAS_REAL_FRECHET_DERIVATIVE_AT; HAS_REAL_DERIVATIVE_COS]]);;

let NS_TI_HAS_DERIVATIVE_LIFT_SIN = prove
 (`!(k:real^M) y.
     ((\y. lift(sin(&2 * pi * (k dot y)))) has_derivative
      (\h. lift(cos(&2 * pi * (k dot y)) * (&2 * pi * (k dot h))))) (at y)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `(\y:real^M. lift(sin(&2 * pi * (k dot y)))) =
                (lift o sin o drop) o (\y. lift(&2 * pi * (k dot y)))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\h:real^M. lift(cos(&2 * pi * (k dot y)) * (&2 * pi * (k dot h)))) =
    (\x. cos(&2 * pi * (k dot y)) % x) o (\h. lift(&2 * pi * (k dot h)))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_CMUL]; ALL_TAC] THEN
  MATCH_MP_TAC DIFF_CHAIN_AT THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN REWRITE_TAC[NS_TI_LINEAR_PHASE];
    REWRITE_TAC[GSYM HAS_REAL_FRECHET_DERIVATIVE_AT; HAS_REAL_DERIVATIVE_SIN]]);;

let NS_TI_SMOOTH_PHASE = prove
 (`!k:real^M. smooth_map_on (:real^M) (\y. lift(&2 * pi * (k dot y)))`,
  GEN_TAC THEN REWRITE_TAC[smooth_map_on] THEN GEN_TAC THEN
  MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN THEN
  REWRITE_TAC[OPEN_UNIV; NS_TI_LINEAR_PHASE]);;

let NS_TI_SMOOTH_LIFT_COS_SIN = prove
 (`!k:real^M. smooth_map_on (:real^M) (\y. lift(cos(&2 * pi * (k dot y)))) /\
              smooth_map_on (:real^M) (\y. lift(sin(&2 * pi * (k dot y))))`,
  GEN_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`(:real^M)`; `\y:real^M. lift(&2 * pi * (k dot y))`]
      SMOOTH_MAP_ON_LIFT_COS);
    MP_TAC(ISPECL [`(:real^M)`; `\y:real^M. lift(&2 * pi * (k dot y))`]
      SMOOTH_MAP_ON_LIFT_SIN)] THEN
  REWRITE_TAC[OPEN_UNIV; LIFT_DROP; NS_TI_SMOOTH_PHASE]);;

let NS_TI_PD_LIFT_COS_SIN = prove
 (`!(k:real^M) j y.
     1 <= j /\ j <= dimindex(:M)
     ==> partial_derivative j (\y. lift(cos(&2 * pi * (k dot y)))) y =
         lift(--(&2 * pi * k$j) * sin(&2 * pi * (k dot y))) /\
         partial_derivative j (\y. lift(sin(&2 * pi * (k dot y)))) y =
         lift((&2 * pi * k$j) * cos(&2 * pi * (k dot y)))`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`k:real^M`; `y:real^M`] NS_TI_HAS_DERIVATIVE_LIFT_COS);
    MP_TAC(ISPECL [`k:real^M`; `y:real^M`] NS_TI_HAS_DERIVATIVE_LIFT_SIN)] THEN
  DISCH_THEN(SUBST1_TAC o SPEC `j:num` o
    MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE) THEN
  ASM_SIMP_TAC[DOT_BASIS; LIFT_EQ] THEN REAL_ARITH_TAC);;

let NS_TI_PD_LIFT_COS_SIN_FUN = prove
 (`!(k:real^M) j.
     1 <= j /\ j <= dimindex(:M)
     ==> partial_derivative j (\y. lift(cos(&2 * pi * (k dot y)))) =
         (\y. lift(--(&2 * pi * k$j) * sin(&2 * pi * (k dot y)))) /\
         partial_derivative j (\y. lift(sin(&2 * pi * (k dot y)))) =
         (\y. lift((&2 * pi * k$j) * cos(&2 * pi * (k dot y))))`,
  SIMP_TAC[FUN_EQ_THM; NS_TI_PD_LIFT_COS_SIN]);;

(* ------------------------------------------------------------------------- *)
(* C^1 facts used below.                                                     *)
(* ------------------------------------------------------------------------- *)

let NS_TI_CD_DIFFERENTIABLE = prove
 (`!n (h:real^M->real^N) x.
     continuously_differentiable (SUC n) (:real^M) h ==> h differentiable (at x)`,
  REWRITE_TAC[CONTINUOUSLY_DIFFERENTIABLE_UNIV] THEN
  REWRITE_TAC[differentiable] THEN MESON_TAC[]);;

let NS_TI_CD_PARTIAL = prove
 (`!n (h:real^M->real^N) j.
     continuously_differentiable (SUC n) (:real^M) h
     ==> continuously_differentiable n (:real^M) (partial_derivative j h)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[PARTIAL_DERIVATIVE_ALT] THEN
  FIRST_ASSUM(MATCH_ACCEPT_TAC o MATCH_MP CONTINUOUSLY_DIFFERENTIABLE_FRECHET_UNIV));;

let NS_TI_CD_PARTIAL_CONTINUOUS = prove
 (`!(h:real^M->real^N) j.
     continuously_differentiable 1 (:real^M) h
     ==> partial_derivative j h continuous_on (:real^M)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM CONTINUOUSLY_DIFFERENTIABLE_0] THEN
  MATCH_MP_TAC NS_TI_CD_PARTIAL THEN ASM_REWRITE_TAC[GSYM ONE]);;

(* ------------------------------------------------------------------------- *)
(* Fubini on the unit square of real^2.                                      *)
(* ------------------------------------------------------------------------- *)

let NS_TI_PAIR_VEC = prove
 (`!s t:real^1.
     ((lambda i. (pastecart s t:real^(1,1)finite_sum)$I i):real^2) =
     vector[drop s; drop t]`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; FORALL_2; VECTOR_2; I_THM; ARITH] THEN
  SIMP_TAC[pastecart; LAMBDA_BETA; DIMINDEX_FINITE_SUM; DIMINDEX_1; ARITH; drop]);;

let NS_TI_PAIR_LINEAR = prove
 (`linear (\z:real^(1,1)finite_sum. vector[drop(fstcart z); drop(sndcart z)]:real^2)`,
  REWRITE_TAC[linear; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
              VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
              FSTCART_ADD; SNDCART_ADD; FSTCART_CMUL; SNDCART_CMUL;
              DROP_ADD; DROP_CMUL]);;

let NS_TI_PAIR_IN_UNIT = prove
 (`!z:real^(1,1)finite_sum.
     z IN interval[vec 0,vec 1]
     ==> vector[drop(fstcart z); drop(sndcart z)]:real^2 IN interval[vec 0,vec 1]`,
  GEN_TAC THEN
  ONCE_REWRITE_TAC[GSYM PASTECART_FST_SND] THEN
  REWRITE_TAC[GSYM PASTECART_VEC; GSYM PCROSS_INTERVAL; PASTECART_IN_PCROSS;
              FSTCART_PASTECART; SNDCART_PASTECART] THEN
  REWRITE_TAC[IN_INTERVAL_1; IN_INTERVAL; DIMINDEX_2; FORALL_2; VECTOR_2;
              DIMINDEX_1; FORALL_1; VEC_COMPONENT; DROP_VEC] THEN
  REWRITE_TAC[drop] THEN REAL_ARITH_TAC);;

let NS_TI_PAIR_CONT = prove
 (`!f:real^2->real^N.
     f continuous_on interval[vec 0,vec 1]
     ==> (\z:real^(1,1)finite_sum. f(vector[drop(fstcart z); drop(sndcart z)]))
         continuous_on interval[vec 0,vec 1]`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z:real^(1,1)finite_sum. (f:real^2->real^N)(vector[drop(fstcart z); drop(sndcart z)])) =
    f o (\z. vector[drop(fstcart z); drop(sndcart z)])`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
  SIMP_TAC[LINEAR_CONTINUOUS_ON; NS_TI_PAIR_LINEAR] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ]
    CONTINUOUS_ON_SUBSET)) THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; NS_TI_PAIR_IN_UNIT]);;

let NS_TI_FUBINI = prove
 (`!f:real^2->real^N.
     f continuous_on interval[vec 0,vec 1]
     ==> integral (interval[vec 0,vec 1]) f =
         integral (interval[vec 0,vec 1])
          (\s:real^1. integral (interval[vec 0,vec 1])
                       (\t:real^1. f(vector[drop s; drop t])))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!c. ((lambda i. (vec c:real^(1,1)finite_sum)$I i):real^2) = vec c`
  ASSUME_TAC THENL [SIMP_TAC[CART_EQ; LAMBDA_BETA; VEC_COMPONENT; I_THM]; ALL_TAC] THEN
  MP_TAC(SPECL [`f:real^2->real^N`; `I:num->num`;
                `vec 0:real^(1,1)finite_sum`; `vec 1:real^(1,1)finite_sum`]
     (INST [`integral (interval[vec 0:real^2,vec 1]) (f:real^2->real^N)`,`y:real^N`]
        (INST_TYPE [`:2`,`:N`; `:N`,`:P`; `:(1,1)finite_sum`,`:M`]
           HAS_INTEGRAL_TWIZZLE_INTERVAL))) THEN
  ASM_REWRITE_TAC[PERMUTES_I; DIMINDEX_FINITE_SUM; DIMINDEX_1; DIMINDEX_2; ARITH] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[GSYM HAS_INTEGRAL_INTEGRAL; INTEGRABLE_CONTINUOUS]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP INTEGRAL_UNIQUE) THEN
  SUBGOAL_THEN
   `(\x:real^(1,1)finite_sum. (f:real^2->real^N)(lambda i. x$I i)) =
    (\z. f(vector[drop(fstcart z); drop(sndcart z)]))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:real^(1,1)finite_sum` THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o ONCE_DEPTH_CONV) [GSYM PASTECART_FST_SND] THEN
    REWRITE_TAC[NS_TI_PAIR_VEC];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM PASTECART_VEC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) INTEGRAL_PASTECART_CONTINUOUS o lhand o snd) THEN
  REWRITE_TAC[PASTECART_VEC] THEN
  ASM_SIMP_TAC[NS_TI_PAIR_CONT; FSTCART_PASTECART; SNDCART_PASTECART]);;

let NS_TI_FUBINI_ALT = prove
 (`!f:real^2->real^N.
     f continuous_on interval[vec 0,vec 1]
     ==> integral (interval[vec 0,vec 1]) f =
         integral (interval[vec 0,vec 1])
          (\t:real^1. integral (interval[vec 0,vec 1])
                       (\s:real^1. f(vector[drop s; drop t])))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_TI_FUBINI] THEN
  MP_TAC(ISPECL [`\s t:real^1. (f:real^2->real^N)(vector[drop s; drop t])`;
                 `vec 0:real^1`; `vec 1:real^1`; `vec 0:real^1`; `vec 1:real^1`]
         INTEGRAL_SWAP_CONTINUOUS) THEN
  REWRITE_TAC[PASTECART_VEC] THEN ASM_SIMP_TAC[NS_TI_PAIR_CONT]);;

(* ------------------------------------------------------------------------- *)
(* Fundamental theorem of calculus along a coordinate segment, and the      *)
(* vanishing of the mean of a partial derivative of a periodic C^1 map.     *)
(* ------------------------------------------------------------------------- *)

let NS_TI_LINE_FTC = prove
 (`!(h:real^2->real^N) j (c:real^2).
     (!x. h differentiable (at x))
     ==> ((\t:real^1. partial_derivative j h (c + drop t % basis j)) has_integral
          (h(c + basis j) - h c)) (interval[vec 0,vec 1])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\t:real^1. (h:real^2->real^N)(c + drop t % basis j)`;
                 `\t:real^1. partial_derivative j (h:real^2->real^N) (c + drop t % basis j)`;
                 `vec 0:real^1`; `vec 1:real^1`] FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  REWRITE_TAC[DROP_VEC; REAL_POS; VECTOR_MUL_LID; VECTOR_MUL_LZERO;
              VECTOR_ADD_RID] THEN
  DISCH_THEN MATCH_MP_TAC THEN X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
  MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
  REWRITE_TAC[has_vector_derivative] THEN
  SUBGOAL_THEN
   `(\t:real^1. (h:real^2->real^N)(c + drop t % basis j)) =
    h o (\t. c + drop t % basis j)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:real^1. drop x % partial_derivative j (h:real^2->real^N) (c + drop t % basis j)) =
    frechet_derivative h (at (c + drop t % basis j)) o (\x. drop x % basis j)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; partial_derivative] THEN GEN_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC LINEAR_CMUL THEN
    MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC DIFF_CHAIN_AT THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`\t:real^1. c:real^2`; `\h:real^1. vec 0:real^2`;
                   `\t:real^1. drop t % basis j:real^2`;
                   `\t:real^1. drop t % basis j:real^2`; `at (t:real^1)`]
       HAS_DERIVATIVE_ADD) THEN
    REWRITE_TAC[HAS_DERIVATIVE_CONST; VECTOR_ADD_LID; ETA_AX] THEN
    DISCH_THEN MATCH_MP_TAC THEN
    MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
    REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC;
    ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS]]);;

let NS_TI_INTEGRAL_PARTIAL_PER = prove
 (`!(h:real^2->real^N) j.
     continuously_differentiable 1 (:real^2) h /\ ns_ti_per h /\ (j = 1 \/ j = 2)
     ==> integral (interval[vec 0,vec 1]) (partial_derivative j h) = vec 0`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `!x. (h:real^2->real^N) differentiable (at x)` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_TI_CD_DIFFERENTIABLE THEN
    EXISTS_TAC `0` THEN ASM_REWRITE_TAC[GSYM ONE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `partial_derivative j (h:real^2->real^N) continuous_on interval[vec 0,vec 1]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^2)` THEN
    ASM_SIMP_TAC[NS_TI_CD_PARTIAL_CONTINUOUS; SUBSET_UNIV];
    ALL_TAC] THEN
  FIRST_X_ASSUM DISJ_CASES_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THENL
   [ASM_SIMP_TAC[NS_TI_FUBINI_ALT] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `integral (interval[vec 0,vec 1]) (\t:real^1. vec 0:real^N)` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[INTEGRAL_0]] THEN
    MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:real^2->real^N`; `1`; `vector[&0; drop t]:real^2`]
      NS_TI_LINE_FTC) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(h:real^2->real^N)(vector[&0; drop t] + basis 1) = h(vector[&0; drop t])`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[ns_ti_per]) THEN
      REWRITE_TAC[NS_TI_ZVEC_CLAUSES];
      ALL_TAC] THEN
    REWRITE_TAC[VECTOR_SUB_REFL] THEN
    DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP INTEGRAL_UNIQUE) THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `s:real^1` THEN AP_TERM_TAC THEN
    SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
             VECTOR_MUL_COMPONENT; BASIS_COMPONENT; ARITH] THEN
    REAL_ARITH_TAC;
    ASM_SIMP_TAC[NS_TI_FUBINI] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `integral (interval[vec 0,vec 1]) (\s:real^1. vec 0:real^N)` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[INTEGRAL_0]] THEN
    MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`h:real^2->real^N`; `2`; `vector[drop s; &0]:real^2`]
      NS_TI_LINE_FTC) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(h:real^2->real^N)(vector[drop s; &0] + basis 2) = h(vector[drop s; &0])`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[ns_ti_per]) THEN
      REWRITE_TAC[NS_TI_ZVEC_CLAUSES];
      ALL_TAC] THEN
    REWRITE_TAC[VECTOR_SUB_REFL] THEN
    DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP INTEGRAL_UNIQUE) THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
    X_GEN_TAC `t:real^1` THEN AP_TERM_TAC THEN
    SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
             VECTOR_MUL_COMPONENT; BASIS_COMPONENT; ARITH] THEN
    REAL_ARITH_TAC]);;

print_string "NS_TORUS_INV_F2_LOADED\n";;

(* ========================================================================= *)
(* Fragment f3: Fourier coefficients of derivatives (integration by parts),  *)
(* integrals and orthogonality of the modes, coefficients of the shell sums  *)
(* of a Fourier series, and the lattice shells |k|_infinity = m.            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Continuity and integrability helpers on the unit square.                  *)
(* ------------------------------------------------------------------------- *)

let NS_TI_CONT_INTEGRABLE = prove
 (`!f:real^2->real^N.
     f continuous_on (:real^2) ==> f integrable_on interval[vec 0,vec 1]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
  ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]);;

let NS_TI_CONT_LIFT_COS_SIN = prove
 (`!k:real^M. (\y. lift(cos(&2 * pi * (k dot y)))) continuous_on (:real^M) /\
              (\y. lift(sin(&2 * pi * (k dot y)))) continuous_on (:real^M)`,
  MESON_TAC[NS_TI_SMOOTH_LIFT_COS_SIN; SMOOTH_MAP_ON_CONTINUOUS_ON]);;

let NS_TI_CONT_MODE_MUL = prove
 (`!(k:real^M) (g:real^M->real^N).
     g continuous_on (:real^M)
     ==> (\y. cos(&2 * pi * (k dot y)) % g y) continuous_on (:real^M) /\
         (\y. sin(&2 * pi * (k dot y)) % g y) continuous_on (:real^M)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_MUL THEN
  ASM_REWRITE_TAC[o_DEF; NS_TI_CONT_LIFT_COS_SIN]);;

let NS_TI_INTEGRAL_REAL_MUL = prove
 (`!(phi:real^2->real) (A:real^N) s.
     (\y. lift(phi y)) integrable_on s
     ==> integral s (\y. phi y % A) = drop(integral s (\y. lift(phi y))) % A`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\y:real^2. lift(phi y)`; `s:real^2->bool`;
                 `\x:real^1. drop x % (A:real^N)`] INTEGRAL_LINEAR) THEN
  ASM_REWRITE_TAC[o_DEF; LIFT_DROP] THEN
  ANTS_TAC THENL
   [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

let NS_TI_INTEGRAL_SCALE = prove
 (`!c (phi:real^2->real) (f:real^2->real^N) s.
     (\y. phi y % f y) integrable_on s
     ==> integral s (\y. (c * phi y) % f y) = c % integral s (\y. phi y % f y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\y:real^2. (c * phi y) % (f:real^2->real^N) y) =
                (\y. c % (phi y % f y))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; VECTOR_MUL_ASSOC]; ASM_SIMP_TAC[INTEGRAL_CMUL]]);;

(* ------------------------------------------------------------------------- *)
(* Integration by parts on the torus.                                        *)
(* ------------------------------------------------------------------------- *)

let NS_TI_IBP_PRODUCT = prove
 (`!(a:real^2->real^1) (f:real^2->real^N) j.
     smooth_map_on (:real^2) a /\ (!y z. ns_zvec z ==> a(y + z) = a y) /\
     continuously_differentiable 1 (:real^2) f /\ ns_ti_per f /\ (j = 1 \/ j = 2)
     ==> integral (interval[vec 0,vec 1]) (\y. drop(a y) % partial_derivative j f y) =
         --(integral (interval[vec 0,vec 1])
              (\y. drop(partial_derivative j a y) % f y))`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `continuously_differentiable 1 (:real^2) (a:real^2->real^1)`
  ASSUME_TAC THENL [ASM_MESON_TAC[smooth_map_on]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. (f:real^2->real^N) differentiable (at x) /\
                    (a:real^2->real^1) differentiable (at x)`
  ASSUME_TAC THENL
   [GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC NS_TI_CD_DIFFERENTIABLE THEN
    EXISTS_TAC `0` THEN ASM_REWRITE_TAC[GSYM ONE];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\y:real^2. drop((a:real^2->real^1) y) % (f:real^2->real^N) y`; `j:num`]
    NS_TI_INTEGRAL_PARTIAL_PER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_MUL_DROP_OPEN THEN
      ASM_REWRITE_TAC[OPEN_UNIV];
      REWRITE_TAC[ns_ti_per] THEN REPEAT STRIP_TAC THEN
      FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP th (ASSUME `ns_zvec a'`)]) THEN
      AP_TERM_TAC THEN ASM_MESON_TAC[ns_ti_per]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `partial_derivative j (\y:real^2. drop((a:real^2->real^1) y) % (f:real^2->real^N) y) =
    (\y. drop(a y) % partial_derivative j f y + drop(partial_derivative j a y) % f y)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:real^2` THEN
    MATCH_MP_TAC PARTIAL_DERIVATIVE_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\y:real^2. drop((a:real^2->real^1) y) % partial_derivative j (f:real^2->real^N) y)
    integrable_on interval[vec 0,vec 1] /\
    (\y:real^2. drop(partial_derivative j (a:real^2->real^1) y) % (f:real^2->real^N) y)
    integrable_on interval[vec 0,vec 1]`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_TI_CONT_INTEGRABLE THEN
    MATCH_MP_TAC CONTINUOUS_ON_MUL THEN REWRITE_TAC[o_DEF; LIFT_DROP; ETA_AX] THEN
    ASM_SIMP_TAC[NS_TI_CD_PARTIAL_CONTINUOUS] THEN
    ASM_MESON_TAC[CONTINUOUSLY_DIFFERENTIABLE_IMP_CONTINUOUS_ON];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_ADD] THEN VECTOR_ARITH_TAC);;

let NS_TI_PER_LIFT_COS_SIN = prove
 (`!k:real^2. ns_zvec k
     ==> (!y z. ns_zvec z ==> lift(cos(&2 * pi * (k dot (y + z)))) =
                              lift(cos(&2 * pi * (k dot y)))) /\
         (!y z. ns_zvec z ==> lift(sin(&2 * pi * (k dot (y + z)))) =
                              lift(sin(&2 * pi * (k dot y))))`,
  SIMP_TAC[NS_TI_COS_SIN_PER]);;

(* Coefficients of a partial derivative of a C^1 periodic map.               *)
let NS_TI_CF_PARTIAL = prove
 (`!(f:real^2->real^N) k j.
     continuously_differentiable 1 (:real^2) f /\ ns_ti_per f /\ ns_zvec k /\
     (j = 1 \/ j = 2)
     ==> ns_ti_cf (partial_derivative j f) k = (&2 * pi * k$j) % ns_ti_sf f k /\
         ns_ti_sf (partial_derivative j f) k = --(&2 * pi * k$j) % ns_ti_cf f k`,
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `1 <= j /\ j <= dimindex(:2)` ASSUME_TAC THENL
   [REWRITE_TAC[DIMINDEX_2] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(f:real^2->real^N) continuous_on (:real^2)` ASSUME_TAC THENL
   [ASM_MESON_TAC[CONTINUOUSLY_DIFFERENTIABLE_IMP_CONTINUOUS_ON]; ALL_TAC] THEN
  REWRITE_TAC[ns_ti_cf; ns_ti_sf] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`\y:real^2. lift(cos(&2 * pi * (k dot y)))`;
                   `f:real^2->real^N`; `j:num`] NS_TI_IBP_PRODUCT) THEN
    ASM_SIMP_TAC[NS_TI_SMOOTH_LIFT_COS_SIN; NS_TI_PER_LIFT_COS_SIN;
                 NS_TI_PD_LIFT_COS_SIN; LIFT_DROP] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[NS_TI_INTEGRAL_SCALE; NS_TI_CONT_INTEGRABLE; NS_TI_CONT_MODE_MUL] THEN
    VECTOR_ARITH_TAC;
    MP_TAC(ISPECL [`\y:real^2. lift(sin(&2 * pi * (k dot y)))`;
                   `f:real^2->real^N`; `j:num`] NS_TI_IBP_PRODUCT) THEN
    ASM_SIMP_TAC[NS_TI_SMOOTH_LIFT_COS_SIN; NS_TI_PER_LIFT_COS_SIN;
                 NS_TI_PD_LIFT_COS_SIN; LIFT_DROP] THEN
    DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[NS_TI_INTEGRAL_SCALE; NS_TI_CONT_INTEGRABLE; NS_TI_CONT_MODE_MUL] THEN
    VECTOR_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Integrals of the modes and orthogonality.                                 *)
(* ------------------------------------------------------------------------- *)

let NS_TI_INT_MODE = prove
 (`!k:real^2.
     ns_zvec k
     ==> integral (interval[vec 0,vec 1]) (\y. lift(cos(&2 * pi * (k dot y)))) =
         (if k = vec 0 then vec 1 else vec 0) /\
         integral (interval[vec 0,vec 1]) (\y. lift(sin(&2 * pi * (k dot y)))) = vec 0`,
  GEN_TAC THEN DISCH_TAC THEN ASM_CASES_TAC `k:real^2 = vec 0` THENL
   [ASM_REWRITE_TAC[DOT_LZERO; REAL_MUL_RZERO; COS_0; SIN_0; LIFT_NUM; INTEGRAL_0;
                    INTEGRAL_CONST; CONTENT_UNIT; VECTOR_MUL_LID];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `?j. (j = 1 \/ j = 2) /\ ~((k:real^2)$j = &0)`
    (X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN ASSUME_TAC)) THENL
   [UNDISCH_TAC `~(k:real^2 = vec 0)` THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VEC_COMPONENT] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= j /\ j <= dimindex(:2)` ASSUME_TAC THENL
   [REWRITE_TAC[DIMINDEX_2] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(&2 * pi * (k:real^2)$j = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_ENTIRE; PI_NZ] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`\y:real^2. lift(sin(&2 * pi * (k dot y)))`; `j:num`]
      NS_TI_INTEGRAL_PARTIAL_PER);
    MP_TAC(ISPECL [`\y:real^2. lift(cos(&2 * pi * (k dot y)))`; `j:num`]
      NS_TI_INTEGRAL_PARTIAL_PER)] THEN
  ASM_SIMP_TAC[ns_ti_per; NS_TI_COS_SIN_PER] THEN
  (ANTS_TAC THENL
    [MESON_TAC[NS_TI_SMOOTH_LIFT_COS_SIN; smooth_map_on]; ALL_TAC]) THEN
  ASM_SIMP_TAC[NS_TI_PD_LIFT_COS_SIN_FUN] THEN
  REWRITE_TAC[LIFT_CMUL] THEN
  ASM_SIMP_TAC[INTEGRAL_CMUL; NS_TI_CONT_INTEGRABLE; NS_TI_CONT_LIFT_COS_SIN;
               VECTOR_MUL_EQ_0; REAL_NEG_EQ_0]);;

let NS_TI_PHASE_SUB_ADD = prove
 (`!k k' y:real^2.
     &2 * pi * (k dot y) - &2 * pi * (k' dot y) = &2 * pi * ((k - k') dot y) /\
     &2 * pi * (k dot y) + &2 * pi * (k' dot y) = &2 * pi * ((k + k') dot y)`,
  REWRITE_TAC[DOT_LSUB; DOT_LADD] THEN REAL_ARITH_TAC);;

let NS_TI_INT_PROD = prove
 (`!k k':real^2.
     ns_zvec k /\ ns_zvec k'
     ==> integral (interval[vec 0,vec 1])
           (\y. lift(cos(&2 * pi * (k dot y)) * cos(&2 * pi * (k' dot y)))) =
         lift(((if k = k' then &1 else &0) + (if k = --k' then &1 else &0)) / &2) /\
         integral (interval[vec 0,vec 1])
           (\y. lift(cos(&2 * pi * (k dot y)) * sin(&2 * pi * (k' dot y)))) = vec 0 /\
         integral (interval[vec 0,vec 1])
           (\y. lift(sin(&2 * pi * (k dot y)) * cos(&2 * pi * (k' dot y)))) = vec 0 /\
         integral (interval[vec 0,vec 1])
           (\y. lift(sin(&2 * pi * (k dot y)) * sin(&2 * pi * (k' dot y)))) =
         lift(((if k = k' then &1 else &0) - (if k = --k' then &1 else &0)) / &2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_zvec(k - k':real^2) /\ ns_zvec(k + k')` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_TI_ZVEC_CLAUSES]; ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_COS_COS; REAL_MUL_COS_SIN; REAL_MUL_SIN_COS; REAL_MUL_SIN_SIN;
              NS_TI_PHASE_SUB_ADD] THEN
  REWRITE_TAC[REAL_ARITH `x / &2 = inv(&2) * x`; LIFT_CMUL; LIFT_ADD; LIFT_SUB] THEN
  SIMP_TAC[INTEGRAL_CMUL; INTEGRAL_ADD; INTEGRAL_SUB; INTEGRABLE_ADD; INTEGRABLE_SUB;
           NS_TI_CONT_INTEGRABLE; NS_TI_CONT_LIFT_COS_SIN] THEN
  ASM_SIMP_TAC[NS_TI_INT_MODE; VECTOR_SUB_EQ;
               VECTOR_ARITH `k + k':real^2 = vec 0 <=> k = --k'`] THEN
  REWRITE_TAC[VECTOR_SUB_REFL; VECTOR_MUL_RZERO] THEN
  SPEC_TAC(`k:real^2 = k'`,`b1:bool`) THEN SPEC_TAC(`k:real^2 = --k'`,`b2:bool`) THEN
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `b1:bool` THEN BOOL_CASES_TAC `b2:bool` THEN
  REWRITE_TAC[GSYM LIFT_NUM; GSYM LIFT_ADD; GSYM LIFT_SUB; GSYM LIFT_CMUL; LIFT_EQ] THEN
  REAL_ARITH_TAC);;

(* Coefficients of a single (vector) mode.                                   *)
let NS_TI_CF_SF_MODE = prove
 (`!k k':real^2 (A:real^N) B.
     ns_zvec k /\ ns_zvec k'
     ==> ns_ti_cf (\y. cos(&2 * pi * (k' dot y)) % A + sin(&2 * pi * (k' dot y)) % B) k =
         (((if k = k' then &1 else &0) + (if k = --k' then &1 else &0)) / &2) % A /\
         ns_ti_sf (\y. cos(&2 * pi * (k' dot y)) % A + sin(&2 * pi * (k' dot y)) % B) k =
         (((if k = k' then &1 else &0) - (if k = --k' then &1 else &0)) / &2) % B`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ns_ti_cf; ns_ti_sf; VECTOR_ADD_LDISTRIB; VECTOR_MUL_ASSOC] THEN
  SUBGOAL_THEN
   `!c d:real^2->real. (\y. lift(c y)) continuous_on (:real^2) /\
                       (\y. lift(d y)) continuous_on (:real^2)
         ==> (\y. lift(c y * d y)) integrable_on interval[vec 0,vec 1]`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_TI_CONT_INTEGRABLE THEN
    REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC CONTINUOUS_ON_MUL THEN
    ASM_REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c d:real^2->real (A:real^N).
       (\y. lift(c y)) continuous_on (:real^2) /\ (\y. lift(d y)) continuous_on (:real^2)
       ==> (\y. (c y * d y) % A) integrable_on interval[vec 0,vec 1]`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_TI_CONT_INTEGRABLE THEN
    MATCH_MP_TAC CONTINUOUS_ON_MUL THEN REWRITE_TAC[CONTINUOUS_ON_CONST; o_DEF] THEN
    REWRITE_TAC[LIFT_CMUL] THEN MATCH_MP_TAC CONTINUOUS_ON_MUL THEN
    ASM_REWRITE_TAC[o_DEF];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_ADD; NS_TI_CONT_LIFT_COS_SIN] THEN
  ASM_SIMP_TAC[NS_TI_INTEGRAL_REAL_MUL; NS_TI_CONT_LIFT_COS_SIN] THEN
  ASM_SIMP_TAC[NS_TI_INT_PROD; LIFT_DROP; DROP_VEC; VECTOR_MUL_LZERO;
               VECTOR_ADD_RID; VECTOR_ADD_LID]);;

print_string "NS_TORUS_INV_F3_LOADED\n";;

(* ========================================================================= *)
(* Fragment f4: the lattice shells |k|_infinity = m (finite, symmetric,      *)
(* cardinality at most 12 m, partition of Z^2), linearity of the Fourier     *)
(* coefficients, the coefficients of the shell sums of a Fourier series,    *)
(* periodicity of derivatives and decay of the coefficients of C^n maps.    *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Shells.                                                                   *)
(* ------------------------------------------------------------------------- *)

let NS_TI_INTEGER_SHIFT = prove
 (`!x m. integer x /\ abs x <= &m ==> ?i. i <= 2 * m /\ x = &i - &m`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `x + &m` INTEGER_POS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGER_CLOSED] THEN DISCH_THEN(X_CHOOSE_TAC `i:num`) THEN
  EXISTS_TAC `i:num` THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE; GSYM REAL_OF_NUM_MUL] THEN
  ASM_REAL_ARITH_TAC);;

let NS_TI_SHELL_BOX = prove
 (`!m k. k IN ns_ti_shell m
         ==> ?i j. i <= 2 * m /\ j <= 2 * m /\ k = vector[&i - &m; &j - &m]:real^2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_ti_shell; IN_ELIM_THM; ns_zvec] THEN
  STRIP_TAC THEN
  MP_TAC(SPECL [`(k:real^2)$1`; `m:num`] NS_TI_INTEGER_SHIFT) THEN
  MP_TAC(SPECL [`(k:real^2)$2`; `m:num`] NS_TI_INTEGER_SHIFT) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC]) THEN
  MAP_EVERY EXISTS_TAC [`i':num`; `i:num`] THEN
  ASM_REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2]);;

let NS_TI_SHELL_FINITE = prove
 (`!m. FINITE(ns_ti_shell m)`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `IMAGE (\p. vector[&(FST p) - &m; &(SND p) - &m]:real^2)
                    ((0..2 * m) CROSS (0..2 * m))` THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_CROSS; FINITE_NUMSEG] THEN
  REWRITE_TAC[SUBSET; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; IN_NUMSEG; LE_0] THEN
  MESON_TAC[NS_TI_SHELL_BOX]);;

let NS_TI_SHELL_ZVEC = prove
 (`!m k. k IN ns_ti_shell m ==> ns_zvec k`,
  SIMP_TAC[ns_ti_shell; IN_ELIM_THM]);;

let NS_TI_SHELL_NEG = prove
 (`!m k:real^2. --k IN ns_ti_shell m <=> k IN ns_ti_shell m`,
  REWRITE_TAC[ns_ti_shell; IN_ELIM_THM; ns_zvec; VECTOR_NEG_COMPONENT;
              REAL_ABS_NEG] THEN
  MESON_TAC[INTEGER_CLOSED; REAL_NEG_NEG]);;

let NS_TI_SHELL_EXISTS = prove
 (`!k. ns_zvec k ==> ?m. k IN ns_ti_shell m`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPEC `max (abs((k:real^2)$1)) (abs(k$2))` INTEGER_POS) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `integer(max (abs((k:real^2)$1)) (abs(k$2)))` (fun th -> REWRITE_TAC[th]) THENL
   [ASM_MESON_TAC[ns_zvec; INTEGER_CLOSED]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_ti_shell; IN_ELIM_THM]);;

let NS_TI_SHELL_UNIQUE = prove
 (`!m n k. k IN ns_ti_shell m /\ k IN ns_ti_shell n ==> m = n`,
  REWRITE_TAC[ns_ti_shell; IN_ELIM_THM] THEN
  MESON_TAC[REAL_OF_NUM_EQ]);;

let NS_TI_SHELL_0 = prove
 (`!k:real^2. k IN ns_ti_shell 0 <=> k = vec 0`,
  GEN_TAC THEN REWRITE_TAC[ns_ti_shell; IN_ELIM_THM; ns_zvec] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VEC_COMPONENT] THEN
  EQ_TAC THENL
   [REAL_ARITH_TAC;
    STRIP_TAC THEN ASM_REWRITE_TAC[INTEGER_CLOSED] THEN REAL_ARITH_TAC]);;

let NS_TI_SHELL_NORM = prove
 (`!m k:real^2. k IN ns_ti_shell m ==> norm k <= &2 * &m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_ti_shell; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPEC `k:real^2` NORM_LE_L1) THEN
  REWRITE_TAC[DIMINDEX_2; SUM_2] THEN ASM_REAL_ARITH_TAC);;

let NS_TI_SHELL_COORD = prove
 (`!m k:real^2. k IN ns_ti_shell m ==> ?j. (j = 1 \/ j = 2) /\ abs(k$j) = &m`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_ti_shell; IN_ELIM_THM] THEN STRIP_TAC THEN
  ASM_CASES_TAC `abs((k:real^2)$1) = &m` THENL
   [EXISTS_TAC `1` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `2` THEN REWRITE_TAC[ARITH] THEN ASM_REAL_ARITH_TAC]);;

let NS_TI_SHELL_CARD = prove
 (`!m. 1 <= m ==> &(CARD(ns_ti_shell m)) <= &12 * &m`,
  GEN_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `t = 0..2 * m` THEN
  SUBGOAL_THEN `FINITE(t:num->bool) /\ CARD(t:num->bool) = 2 * m + 1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[FINITE_NUMSEG; CARD_NUMSEG] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_ti_shell m SUBSET
      (IMAGE (\j. vector[&m; &j - &m]:real^2) t UNION
       IMAGE (\j. vector[--(&m); &j - &m]:real^2) t) UNION
      (IMAGE (\i. vector[&i - &m; &m]:real^2) t UNION
       IMAGE (\i. vector[&i - &m; --(&m)]:real^2) t)`
  MP_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `k:real^2` THEN DISCH_TAC THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP NS_TI_SHELL_BOX) THEN
    REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    UNDISCH_TAC `(k:real^2) IN ns_ti_shell m` THEN
    ASM_REWRITE_TAC[ns_ti_shell; IN_ELIM_THM; VECTOR_2] THEN STRIP_TAC THEN
    REWRITE_TAC[IN_UNION; IN_IMAGE] THEN EXPAND_TAC "t" THEN
    REWRITE_TAC[IN_NUMSEG; LE_0] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
    ASM_CASES_TAC `abs(&i - &m) = &m` THENL
     [DISJ1_TAC THEN
      FIRST_X_ASSUM(DISJ_CASES_TAC o MATCH_MP (REAL_ARITH
        `abs(x) = y ==> x = y \/ x = --y`)) THENL
       [DISJ1_TAC; DISJ2_TAC] THEN EXISTS_TAC `j:num` THEN ASM_REWRITE_TAC[];
      DISJ2_TAC THEN
      SUBGOAL_THEN `abs(&j - &m) = &m` MP_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(DISJ_CASES_TAC o MATCH_MP (REAL_ARITH
        `abs(x) = y ==> x = y \/ x = --y`)) THENL
       [DISJ1_TAC; DISJ2_TAC] THEN EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] CARD_SUBSET)) THEN
  ASM_SIMP_TAC[FINITE_UNION; FINITE_IMAGE] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `CARD((IMAGE (\j. vector[&m; &j - &m]:real^2) t UNION
          IMAGE (\j. vector[--(&m); &j - &m]:real^2) t) UNION
         (IMAGE (\i. vector[&i - &m; &m]:real^2) t UNION
          IMAGE (\i. vector[&i - &m; --(&m)]:real^2) t)) <= 4 * (2 * m + 1)`
  MP_TAC THENL
   [MATCH_MP_TAC LE_TRANS THEN
    EXISTS_TAC
     `(CARD(IMAGE (\j. vector[&m; &j - &m]:real^2) t) +
       CARD(IMAGE (\j. vector[--(&m); &j - &m]:real^2) t)) +
      (CARD(IMAGE (\i. vector[&i - &m; &m]:real^2) t) +
       CARD(IMAGE (\i. vector[&i - &m; --(&m)]:real^2) t))` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LE_TRANS THEN
      EXISTS_TAC
       `CARD(IMAGE (\j. vector[&m; &j - &m]:real^2) t UNION
             IMAGE (\j. vector[--(&m); &j - &m]:real^2) t) +
        CARD(IMAGE (\i. vector[&i - &m; &m]:real^2) t UNION
             IMAGE (\i. vector[&i - &m; --(&m)]:real^2) t)` THEN
      ASM_SIMP_TAC[CARD_UNION_LE; FINITE_UNION; FINITE_IMAGE] THEN
      MATCH_MP_TAC LE_ADD2 THEN ASM_SIMP_TAC[CARD_UNION_LE; FINITE_IMAGE];
      MATCH_MP_TAC(ARITH_RULE
       `a <= n /\ b <= n /\ c <= n /\ d <= n ==> (a + b) + (c + d) <= 4 * n`) THEN
      ASM_MESON_TAC[CARD_IMAGE_LE]];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_OF_NUM_MUL; REAL_OF_NUM_LE] THEN ASM_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Linearity and symmetry of the coefficients.                               *)
(* ------------------------------------------------------------------------- *)

let NS_TI_CF_VSUM = prove
 (`!(g:A->real^2->real^N) s k.
     FINITE s /\ (!a. a IN s ==> g a continuous_on (:real^2))
     ==> ns_ti_cf (\y. vsum s (\a. g a y)) k = vsum s (\a. ns_ti_cf (g a) k) /\
         ns_ti_sf (\y. vsum s (\a. g a y)) k = vsum s (\a. ns_ti_sf (g a) k)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ns_ti_cf; ns_ti_sf; GSYM VSUM_LMUL] THEN CONJ_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL
      [`\(a:A) (y:real^2). cos(&2 * pi * (k dot y)) % (g:A->real^2->real^N) a y`;
       `interval[vec 0:real^2,vec 1]`; `s:A->bool`] INTEGRAL_VSUM));
    MP_TAC(BETA_RULE(ISPECL
      [`\(a:A) (y:real^2). sin(&2 * pi * (k dot y)) % (g:A->real^2->real^N) a y`;
       `interval[vec 0:real^2,vec 1]`; `s:A->bool`] INTEGRAL_VSUM))] THEN
  ASM_SIMP_TAC[NS_TI_CONT_INTEGRABLE; NS_TI_CONT_MODE_MUL; ETA_AX]);;

let NS_TI_CF_NEG = prove
 (`!(f:real^2->real^N) k.
     f continuous_on (:real^2)
     ==> ns_ti_cf f (--k) = ns_ti_cf f k /\ ns_ti_sf f (--k) = --(ns_ti_sf f k)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_ti_cf; ns_ti_sf; DOT_LNEG; REAL_MUL_RNEG; COS_NEG; SIN_NEG;
              VECTOR_MUL_LNEG] THEN
  ASM_SIMP_TAC[INTEGRAL_NEG; NS_TI_CONT_INTEGRABLE; NS_TI_CONT_MODE_MUL]);;

let NS_TI_CONT_MODE = prove
 (`!(f:real^2->real^N) k. ns_ti_mode f k continuous_on (:real^2)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `ns_ti_mode (f:real^2->real^N) k =
                (\y. cos(&2 * pi * (k dot y)) % ns_ti_cf f k +
                     sin(&2 * pi * (k dot y)) % ns_ti_sf f k)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_ti_mode]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_ADD THEN CONJ_TAC THEN
  MATCH_MP_TAC CONTINUOUS_ON_MUL THEN
  REWRITE_TAC[o_DEF; CONTINUOUS_ON_CONST; NS_TI_CONT_LIFT_COS_SIN]);;

let NS_TI_CONT_FSH = prove
 (`!(f:real^2->real^N) m. ns_ti_fsh f m continuous_on (:real^2)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `ns_ti_fsh (f:real^2->real^N) m =
                (\y. vsum (ns_ti_shell m) (\k. ns_ti_mode f k y))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_ti_fsh]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_VSUM THEN
  REWRITE_TAC[NS_TI_SHELL_FINITE; NS_TI_CONT_MODE; ETA_AX]);;

let NS_TI_VSUM_DELTA_FUN = prove
 (`!s (a:A) (g:A->real^N).
     vsum s (\x. if x = a then g x else vec 0) = if a IN s then g a else vec 0`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `vsum s (\x:A. if x = a then (g:A->real^N) a else vec 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN
    GEN_TAC THEN DISCH_TAC THEN BETA_TAC THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[VSUM_DELTA]]);;

let NS_TI_DELTA_HALF = prove
 (`!b1 b2 (A:real^N).
     (((if b1 then &1 else &0) + (if b2 then &1 else &0)) / &2) % A =
     inv(&2) % ((if b1 then A else vec 0) + (if b2 then A else vec 0)) /\
     (((if b1 then &1 else &0) - (if b2 then &1 else &0)) / &2) % A =
     inv(&2) % ((if b1 then A else vec 0) - (if b2 then A else vec 0))`,
  REPEAT GEN_TAC THEN BOOL_CASES_TAC `b1:bool` THEN BOOL_CASES_TAC `b2:bool` THEN
  REWRITE_TAC[] THEN VECTOR_ARITH_TAC);;

(* Coefficients of the m-th shell sum of the Fourier series of f.            *)
let NS_TI_CF_FSH = prove
 (`!(f:real^2->real^N) k m.
     f continuous_on (:real^2) /\ ns_zvec k
     ==> ns_ti_cf (ns_ti_fsh f m) k =
           (if k IN ns_ti_shell m then ns_ti_cf f k else vec 0) /\
         ns_ti_sf (ns_ti_fsh f m) k =
           (if k IN ns_ti_shell m then ns_ti_sf f k else vec 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_ti_fsh (f:real^2->real^N) m =
                (\y. vsum (ns_ti_shell m) (\k. ns_ti_mode f k y))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_ti_fsh]; ALL_TAC] THEN
  SIMP_TAC[NS_TI_CF_VSUM; NS_TI_SHELL_FINITE; NS_TI_CONT_MODE; ETA_AX] THEN
  SUBGOAL_THEN
   `!k'. k' IN ns_ti_shell m
         ==> ns_ti_cf (ns_ti_mode (f:real^2->real^N) k') k =
             inv(&2) % ((if k' = k then ns_ti_cf f k' else vec 0) +
                        (if k' = --k then ns_ti_cf f k' else vec 0)) /\
             ns_ti_sf (ns_ti_mode f k') k =
             inv(&2) % ((if k' = k then ns_ti_sf f k' else vec 0) -
                        (if k' = --k then ns_ti_sf f k' else vec 0))`
  ASSUME_TAC THENL
   [X_GEN_TAC `k':real^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ns_zvec(k':real^2)` ASSUME_TAC THENL
     [ASM_MESON_TAC[NS_TI_SHELL_ZVEC]; ALL_TAC] THEN
    SUBGOAL_THEN `ns_ti_mode (f:real^2->real^N) k' =
                  (\y. cos(&2 * pi * (k' dot y)) % ns_ti_cf f k' +
                       sin(&2 * pi * (k' dot y)) % ns_ti_sf f k')` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_ti_mode]; ALL_TAC] THEN
    ASM_SIMP_TAC[NS_TI_CF_SF_MODE] THEN
    SUBGOAL_THEN `(k:real^2 = --k' <=> k' = --k) /\ (k = k' <=> k' = k)`
      (fun th -> REWRITE_TAC[th]) THENL [VECTOR_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[NS_TI_DELTA_HALF];
    ALL_TAC] THEN
  ASM_SIMP_TAC[VSUM_EQ] THEN
  SIMP_TAC[VSUM_LMUL; VSUM_ADD; VSUM_SUB; NS_TI_SHELL_FINITE; NS_TI_VSUM_DELTA_FUN] THEN
  REWRITE_TAC[NS_TI_SHELL_NEG] THEN
  ASM_SIMP_TAC[NS_TI_CF_NEG] THEN
  COND_CASES_TAC THEN REWRITE_TAC[VECTOR_ADD_RID; VECTOR_SUB_REFL; VECTOR_MUL_RZERO] THEN
  VECTOR_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Derivatives of periodic maps are periodic; decay of the coefficients.     *)
(* ------------------------------------------------------------------------- *)

let NS_TI_PER_PARTIAL = prove
 (`!(f:real^2->real^N) j.
     ns_ti_per f /\ (!x. f differentiable (at x))
     ==> ns_ti_per (partial_derivative j f)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_ti_per] THEN
  MAP_EVERY X_GEN_TAC [`y:real^2`; `a:real^2`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\z. (f:real^2->real^N)(z + a)) = f` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_MESON_TAC[ns_ti_per]; ALL_TAC] THEN
  MP_TAC(ISPECL [`f:real^2->real^N`;
                 `frechet_derivative (f:real^2->real^N) (at (y + a))`;
                 `a:real^2`; `y:real^2`] HAS_DERIVATIVE_TRANSLATION) THEN
  ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS] THEN
  DISCH_THEN(MP_TAC o SPEC `j:num` o
    MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE) THEN
  REWRITE_TAC[partial_derivative] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

let NS_TI_REPLICATE_APPEND = prove
 (`!n (j:num). APPEND (REPLICATE n j) [j] = REPLICATE (SUC n) j`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[REPLICATE; APPEND]);;

let NS_TI_COEFF_DECAY = prove
 (`!n (f:real^2->real^N) k j B.
     continuously_differentiable n (:real^2) f /\ ns_ti_per f /\ ns_zvec k /\
     (j = 1 \/ j = 2) /\
     (!y. y IN interval[vec 0,vec 1]
          ==> norm(iterated_partial (REPLICATE n j) f y) <= B)
     ==> norm(ns_ti_cf f k) * (&2 * pi * abs(k$j)) pow n <= B /\
         norm(ns_ti_sf f k) * (&2 * pi * abs(k$j)) pow n <= B`,
  INDUCT_TAC THENL
   [REPEAT GEN_TAC THEN
    REWRITE_TAC[REPLICATE; iterated_partial; real_pow; REAL_MUL_RID;
                CONTINUOUSLY_DIFFERENTIABLE_0] THEN
    DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
    REWRITE_TAC[ns_ti_cf; ns_ti_sf] THEN
    SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `norm((f:real^2->real^N) (vec 0))` THEN
      REWRITE_TAC[NORM_POS_LE] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[IN_INTERVAL; VEC_COMPONENT] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL
       [`\y:real^2. cos(&2 * pi * (k dot y)) % (f:real^2->real^N) y`;
        `vec 0:real^2`; `vec 1:real^2`;
        `integral (interval[vec 0:real^2,vec 1])
           (\y:real^2. cos(&2 * pi * (k dot y)) % (f:real^2->real^N) y)`;
        `B:real`] HAS_INTEGRAL_BOUND);
      MP_TAC(ISPECL
       [`\y:real^2. sin(&2 * pi * (k dot y)) % (f:real^2->real^N) y`;
        `vec 0:real^2`; `vec 1:real^2`;
        `integral (interval[vec 0:real^2,vec 1])
           (\y:real^2. sin(&2 * pi * (k dot y)) % (f:real^2->real^N) y)`;
        `B:real`] HAS_INTEGRAL_BOUND)] THEN
    REWRITE_TAC[CONTENT_UNIT; REAL_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[GSYM HAS_INTEGRAL_INTEGRAL; NS_TI_CONT_INTEGRABLE;
                 NS_TI_CONT_MODE_MUL] THEN
    X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN REWRITE_TAC[NORM_MUL] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[REAL_ABS_POS; NORM_POS_LE; COS_BOUND; SIN_BOUND];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_THEN(REPEAT_TCL CONJUNCTS_THEN ASSUME_TAC) THEN
  SUBGOAL_THEN `continuously_differentiable 1 (:real^2) (f:real^2->real^N)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUSLY_DIFFERENTIABLE_MONO THEN
    EXISTS_TAC `SUC n` THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL
   [`partial_derivative j (f:real^2->real^N)`; `k:real^2`; `j:num`; `B:real`]) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_TI_CD_PARTIAL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_TI_PER_PARTIAL THEN ASM_REWRITE_TAC[] THEN
      GEN_TAC THEN MATCH_MP_TAC NS_TI_CD_DIFFERENTIABLE THEN
      EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN
       `iterated_partial (REPLICATE n j) (partial_derivative j (f:real^2->real^N)) =
        iterated_partial (REPLICATE (SUC n) j) f`
      SUBST1_TAC THENL
       [REWRITE_TAC[GSYM NS_TI_REPLICATE_APPEND; ITERATED_PARTIAL_APPEND;
                    iterated_partial];
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_TI_CF_PARTIAL] THEN
  REWRITE_TAC[NORM_MUL; REAL_ABS_NEG; real_pow] THEN
  SUBGOAL_THEN `abs(&2 * pi * (k:real^2)$j) = &2 * pi * abs(k$j)` SUBST1_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM; REAL_ABS_PI]; ALL_TAC] THEN
  REAL_ARITH_TAC);;

print_string "NS_TORUS_INV_F4_LOADED\n";;

(* ========================================================================= *)
(* Fragment f5: completeness of the trigonometric system on the torus: a     *)
(* continuous Z^2-periodic map all of whose Fourier coefficients vanish is   *)
(* zero.  Route: trigonometric polynomials (real span of the modes) form an  *)
(* algebra; polynomials in the coordinates of the embedding                  *)
(* y |-> (cos 2 pi y1, sin 2 pi y1, cos 2 pi y2, sin 2 pi y2) of the torus   *)
(* into real^4 are trigonometric polynomials; Stone-Weierstrass on the      *)
(* compact image (the map descends continuously by the closed-graph lemma)   *)
(* gives a uniform approximation; then the integral of f^2 vanishes.         *)
(* ========================================================================= *)

let ns_ti_trigpoly_RULES, ns_ti_trigpoly_INDUCT, ns_ti_trigpoly_CASES =
  new_inductive_definition
 `(!k. ns_zvec k ==> ns_ti_trigpoly (\y:real^2. cos(&2 * pi * (k dot y)))) /\
  (!k. ns_zvec k ==> ns_ti_trigpoly (\y:real^2. sin(&2 * pi * (k dot y)))) /\
  (!p q. ns_ti_trigpoly p /\ ns_ti_trigpoly q ==> ns_ti_trigpoly (\y:real^2. p y + q y)) /\
  (!c p. ns_ti_trigpoly p ==> ns_ti_trigpoly (\y:real^2. c * p y))`;;

let ns_ti_emb = new_definition
 `ns_ti_emb (y:real^2) =
    vector[cos(&2 * pi * y$1); sin(&2 * pi * y$1);
           cos(&2 * pi * y$2); sin(&2 * pi * y$2)]:real^4`;;

(* ------------------------------------------------------------------------- *)
(* The algebra of trigonometric polynomials.                                 *)
(* ------------------------------------------------------------------------- *)

let NS_TI_TRIGPOLY_EQ = prove
 (`!p q. ns_ti_trigpoly p /\ (!y. p y = q y) ==> ns_ti_trigpoly q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `q:real^2->real = p` (fun th -> ASM_REWRITE_TAC[th]) THEN
  ASM_REWRITE_TAC[FUN_EQ_THM]);;

let NS_TI_TRIGPOLY_COMB = prove
 (`!k1 k2:real^2 a b.
     ns_zvec k1 /\ ns_zvec k2
     ==> ns_ti_trigpoly (\y. a * cos(&2 * pi * (k1 dot y)) +
                             b * cos(&2 * pi * (k2 dot y))) /\
         ns_ti_trigpoly (\y. a * sin(&2 * pi * (k1 dot y)) +
                             b * sin(&2 * pi * (k2 dot y)))`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 ns_ti_trigpoly_RULES))) THEN
  CONJ_TAC THEN MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2 ns_ti_trigpoly_RULES))) THEN
  ASM_SIMP_TAC[ns_ti_trigpoly_RULES]);;

let NS_TI_TRIGPOLY_CONST = prove
 (`!c. ns_ti_trigpoly (\y:real^2. c)`,
  GEN_TAC THEN MATCH_MP_TAC NS_TI_TRIGPOLY_EQ THEN
  EXISTS_TAC `\y:real^2. c * cos(&2 * pi * (vec 0 dot y))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2 ns_ti_trigpoly_RULES))) THEN
    MATCH_MP_TAC(CONJUNCT1 ns_ti_trigpoly_RULES) THEN
    REWRITE_TAC[NS_TI_ZVEC_CLAUSES];
    REWRITE_TAC[DOT_LZERO; REAL_MUL_RZERO; COS_0; REAL_MUL_RID]]);;

let NS_TI_TRIGPOLY_COORD = prove
 (`ns_ti_trigpoly (\y:real^2. cos(&2 * pi * y$1)) /\
   ns_ti_trigpoly (\y:real^2. sin(&2 * pi * y$1)) /\
   ns_ti_trigpoly (\y:real^2. cos(&2 * pi * y$2)) /\
   ns_ti_trigpoly (\y:real^2. sin(&2 * pi * y$2))`,
  MP_TAC(SPEC `basis 1:real^2` (CONJUNCT1 ns_ti_trigpoly_RULES)) THEN
  MP_TAC(SPEC `basis 1:real^2` (CONJUNCT1(CONJUNCT2 ns_ti_trigpoly_RULES))) THEN
  MP_TAC(SPEC `basis 2:real^2` (CONJUNCT1 ns_ti_trigpoly_RULES)) THEN
  MP_TAC(SPEC `basis 2:real^2` (CONJUNCT1(CONJUNCT2 ns_ti_trigpoly_RULES))) THEN
  SIMP_TAC[NS_TI_ZVEC_CLAUSES; DOT_BASIS; DIMINDEX_2; ARITH]);;

let NS_TI_TRIGPOLY_MODE_MUL = prove
 (`!k:real^2. ns_zvec k
     ==> !q. ns_ti_trigpoly q
             ==> ns_ti_trigpoly (\y. cos(&2 * pi * (k dot y)) * q y) /\
                 ns_ti_trigpoly (\y. sin(&2 * pi * (k dot y)) * q y)`,
  GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC ns_ti_trigpoly_INDUCT THEN
  REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `k':real^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ns_zvec(k - k':real^2) /\ ns_zvec(k + k')` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[NS_TI_ZVEC_CLAUSES]; ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC NS_TI_TRIGPOLY_EQ THENL
     [EXISTS_TAC `\y:real^2. inv(&2) * cos(&2 * pi * ((k - k') dot y)) +
                             inv(&2) * cos(&2 * pi * ((k + k') dot y))`;
      EXISTS_TAC `\y:real^2. inv(&2) * sin(&2 * pi * ((k + k') dot y)) +
                             inv(&2) * sin(&2 * pi * ((k - k') dot y))`] THEN
    ASM_SIMP_TAC[NS_TI_TRIGPOLY_COMB] THEN
    REWRITE_TAC[REAL_MUL_COS_COS; REAL_MUL_SIN_COS; GSYM NS_TI_PHASE_SUB_ADD] THEN
    REAL_ARITH_TAC;
    X_GEN_TAC `k':real^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `ns_zvec(k - k':real^2) /\ ns_zvec(k + k')` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[NS_TI_ZVEC_CLAUSES]; ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC NS_TI_TRIGPOLY_EQ THENL
     [EXISTS_TAC `\y:real^2. inv(&2) * sin(&2 * pi * ((k + k') dot y)) +
                             --inv(&2) * sin(&2 * pi * ((k - k') dot y))`;
      EXISTS_TAC `\y:real^2. inv(&2) * cos(&2 * pi * ((k - k') dot y)) +
                             --inv(&2) * cos(&2 * pi * ((k + k') dot y))`] THEN
    ASM_SIMP_TAC[NS_TI_TRIGPOLY_COMB] THEN
    REWRITE_TAC[REAL_MUL_COS_SIN; REAL_MUL_SIN_SIN; GSYM NS_TI_PHASE_SUB_ADD] THEN
    REAL_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`p:real^2->real`; `q:real^2->real`] THEN STRIP_TAC THEN
    CONJ_TAC THEN MATCH_MP_TAC NS_TI_TRIGPOLY_EQ THENL
     [EXISTS_TAC `\y:real^2. cos(&2 * pi * ((k:real^2) dot y)) * (p:real^2->real) y +
                             cos(&2 * pi * (k dot y)) * (q:real^2->real) y`;
      EXISTS_TAC `\y:real^2. sin(&2 * pi * ((k:real^2) dot y)) * (p:real^2->real) y +
                             sin(&2 * pi * (k dot y)) * (q:real^2->real) y`] THEN
    (CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC]) THEN
    MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 ns_ti_trigpoly_RULES))) THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`c:real`; `p:real^2->real`] THEN STRIP_TAC THEN
    CONJ_TAC THEN MATCH_MP_TAC NS_TI_TRIGPOLY_EQ THENL
     [EXISTS_TAC `\y:real^2. c * (cos(&2 * pi * ((k:real^2) dot y)) * (p:real^2->real) y)`;
      EXISTS_TAC `\y:real^2. c * (sin(&2 * pi * ((k:real^2) dot y)) * (p:real^2->real) y)`] THEN
    (CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC]) THEN
    MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2 ns_ti_trigpoly_RULES))) THEN
    ASM_REWRITE_TAC[]]);;

let NS_TI_TRIGPOLY_MUL = prove
 (`!p q. ns_ti_trigpoly p /\ ns_ti_trigpoly q ==> ns_ti_trigpoly (\y. p y * q y)`,
  REWRITE_TAC[IMP_CONJ; RIGHT_FORALL_IMP_THM] THEN
  MATCH_MP_TAC ns_ti_trigpoly_INDUCT THEN REWRITE_TAC[] THEN
  SIMP_TAC[NS_TI_TRIGPOLY_MODE_MUL] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`p1:real^2->real`; `p2:real^2->real`] THEN
    DISCH_TAC THEN X_GEN_TAC `q:real^2->real` THEN DISCH_TAC THEN
    MATCH_MP_TAC NS_TI_TRIGPOLY_EQ THEN
    EXISTS_TAC `\y:real^2. (p1:real^2->real) y * (q:real^2->real) y + p2 y * q y` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[] THEN REAL_ARITH_TAC] THEN
    MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 ns_ti_trigpoly_RULES))) THEN
    ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`c:real`; `p1:real^2->real`] THEN
    DISCH_TAC THEN X_GEN_TAC `q:real^2->real` THEN DISCH_TAC THEN
    MATCH_MP_TAC NS_TI_TRIGPOLY_EQ THEN
    EXISTS_TAC `\y:real^2. c * ((p1:real^2->real) y * (q:real^2->real) y)` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[] THEN REAL_ARITH_TAC] THEN
    MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2 ns_ti_trigpoly_RULES))) THEN
    ASM_SIMP_TAC[]]);;

let NS_TI_TRIGPOLY_CONT = prove
 (`!p. ns_ti_trigpoly p ==> (\y. lift(p y)) continuous_on (:real^2)`,
  MATCH_MP_TAC ns_ti_trigpoly_INDUCT THEN
  SIMP_TAC[NS_TI_CONT_LIFT_COS_SIN; LIFT_ADD; LIFT_CMUL; CONTINUOUS_ON_ADD;
           CONTINUOUS_ON_CMUL]);;

(* Polynomials in the embedding coordinates are trigonometric polynomials.  *)
let NS_TI_POLY_EMB = prove
 (`!g. real_polynomial_function g ==> ns_ti_trigpoly (\y. g(ns_ti_emb y))`,
  MATCH_MP_TAC real_polynomial_function_INDUCT THEN
  REWRITE_TAC[NS_TI_TRIGPOLY_CONST] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[DIMINDEX_4] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3 \/ i = 4` MP_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[ns_ti_emb; VECTOR_4; NS_TI_TRIGPOLY_COORD];
    REPEAT STRIP_TAC THEN
    MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2 ns_ti_trigpoly_RULES))) THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_TI_TRIGPOLY_MUL THEN ASM_REWRITE_TAC[]]);;

(* A map with vanishing coefficients is orthogonal to every trig polynomial. *)
let NS_TI_TRIGPOLY_ORTH = prove
 (`!f:real^2->real^N.
     f continuous_on (:real^2) /\
     (!k. ns_zvec k ==> ns_ti_cf f k = vec 0 /\ ns_ti_sf f k = vec 0)
     ==> !p. ns_ti_trigpoly p
             ==> integral (interval[vec 0,vec 1]) (\y. p y % f y) = vec 0`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p. ns_ti_trigpoly p
        ==> (\y. lift(p y)) continuous_on (:real^2) /\
            integral (interval[vec 0,vec 1]) (\y. p y % (f:real^2->real^N) y) = vec 0`
   (fun th -> SIMP_TAC[th]) THEN
  MATCH_MP_TAC ns_ti_trigpoly_INDUCT THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GSYM ns_ti_cf; GSYM ns_ti_sf; NS_TI_CONT_LIFT_COS_SIN] THEN
  CONJ_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[LIFT_ADD; LIFT_CMUL; CONTINUOUS_ON_ADD; CONTINUOUS_ON_CMUL] THEN
  REWRITE_TAC[VECTOR_ADD_RDISTRIB; GSYM VECTOR_MUL_ASSOC] THENL
   [W(MP_TAC o PART_MATCH (lhand o rand) INTEGRAL_ADD o lhand o snd) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC NS_TI_CONT_INTEGRABLE THEN
      MATCH_MP_TAC CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[o_DEF];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[VECTOR_ADD_RID]];
    W(MP_TAC o PART_MATCH (lhand o rand) INTEGRAL_CMUL o lhand o snd) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC NS_TI_CONT_INTEGRABLE THEN
      MATCH_MP_TAC CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[o_DEF];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[VECTOR_MUL_RZERO]]]);;

(* ------------------------------------------------------------------------- *)
(* The embedding of the torus.                                               *)
(* ------------------------------------------------------------------------- *)

let NS_TI_EMB_CONT = prove
 (`ns_ti_emb continuous_on (:real^2)`,
  ONCE_REWRITE_TAC[CONTINUOUS_ON_COMPONENTWISE_LIFT] THEN
  REWRITE_TAC[DIMINDEX_4] THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3 \/ i = 4` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ns_ti_emb; VECTOR_4] THEN
  MP_TAC(ISPEC `basis 1:real^2` NS_TI_CONT_LIFT_COS_SIN) THEN
  MP_TAC(ISPEC `basis 2:real^2` NS_TI_CONT_LIFT_COS_SIN) THEN
  SIMP_TAC[DOT_BASIS; DIMINDEX_2; ARITH]);;

let NS_TI_EMB_EQ = prove
 (`!y y':real^2. ns_ti_emb y = ns_ti_emb y' ==> ns_zvec(y - y')`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_ti_emb; CART_EQ; DIMINDEX_4; FORALL_4; VECTOR_4] THEN
  STRIP_TAC THEN REWRITE_TAC[ns_zvec; VECTOR_SUB_COMPONENT] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`&2 * pi * (y':real^2)$1`; `&2 * pi * (y:real^2)$1`] SIN_COS_EQ);
    MP_TAC(SPECL [`&2 * pi * (y':real^2)$2`; `&2 * pi * (y:real^2)$2`] SIN_COS_EQ)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `n:real` STRIP_ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (REAL_FIELD
   `&2 * pi * a = &2 * pi * b + &2 * n * pi ==> ~(pi = &0) ==> a - b = n`)) THEN
  ASM_SIMP_TAC[PI_NZ]);;

let NS_TI_REDUCE = prove
 (`!y:real^2. ?y' a. y' IN interval[vec 0,vec 1] /\ ns_zvec a /\ y = y' + a`,
  GEN_TAC THEN
  EXISTS_TAC `vector[frac((y:real^2)$1); frac(y$2)]:real^2` THEN
  EXISTS_TAC `vector[floor((y:real^2)$1); floor(y$2)]:real^2` THEN
  REWRITE_TAC[IN_INTERVAL; ns_zvec; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
              VEC_COMPONENT; VECTOR_ADD_COMPONENT] THEN
  MESON_TAC[FLOOR_FRAC; REAL_LT_IMP_LE; REAL_ADD_SYM]);;

let NS_TI_PER_REDUCE = prove
 (`!f:real^2->real^N.
     ns_ti_per f ==> !y. ?y'. y' IN interval[vec 0,vec 1] /\ f y = f y'`,
  REWRITE_TAC[ns_ti_per] THEN MESON_TAC[NS_TI_REDUCE]);;

(* ------------------------------------------------------------------------- *)
(* Completeness.                                                             *)
(* ------------------------------------------------------------------------- *)

let NS_TI_SQ_INTEGRAL_ZERO = prove
 (`!f:real^2->real^1.
     f continuous_on (:real^2) /\
     integral (interval[vec 0,vec 1]) (\y. drop(f y) % f y) = vec 0
     ==> !y. y IN interval[vec 0,vec 1] ==> f y = vec 0`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\y:real^2. drop((f:real^2->real^1) y) % f y`;
                 `interval[vec 0:real^2,vec 1]`] HAS_INTEGRAL_NEGLIGIBLE_EQ) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[DIMINDEX_1; VECTOR_MUL_COMPONENT] THEN
    REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `i = 1` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[GSYM drop; REAL_LE_SQUARE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\y:real^2. drop((f:real^2->real^1) y) % f y) has_integral vec 0)
    (interval[vec 0,vec 1])` (fun th -> REWRITE_TAC[th]) THENL
   [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL] THEN
    MATCH_MP_TAC NS_TI_CONT_INTEGRABLE THEN MATCH_MP_TAC CONTINUOUS_ON_MUL THEN
    ASM_REWRITE_TAC[o_DEF; LIFT_DROP; ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[VECTOR_MUL_EQ_0; DROP_EQ_0] THEN DISCH_TAC THEN
  X_GEN_TAC `y0:real^2` THEN DISCH_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  ABBREV_TAC `u = {y:real^2 | (f:real^2->real^1) y IN ((:real^1) DIFF {vec 0})}` THEN
  SUBGOAL_THEN `open(u:real^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
    SIMP_TAC[OPEN_DIFF; OPEN_UNIV; CLOSED_SING] THEN
    MP_TAC(ISPECL [`f:real^2->real^1`; `(:real^2)`] CONTINUOUS_ON_EQ_CONTINUOUS_AT) THEN
    ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `~((u:real^2->bool) INTER interval(vec 0,vec 1) = {})` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`u:real^2->bool`; `interval(vec 0:real^2,vec 1)`]
      OPEN_INTER_CLOSURE_EQ_EMPTY) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    SUBGOAL_THEN `closure(interval(vec 0:real^2,vec 1)) = interval[vec 0,vec 1]`
    SUBST1_TAC THENL
     [MATCH_MP_TAC CLOSURE_OPEN_INTERVAL THEN
      REWRITE_TAC[INTERVAL_NE_EMPTY; VEC_COMPONENT] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTER] THEN EXISTS_TAC `y0:real^2` THEN
    EXPAND_TAC "u" THEN ASM_REWRITE_TAC[IN_ELIM_THM; IN_DIFF; IN_UNIV; IN_SING];
    ALL_TAC] THEN
  MP_TAC(ISPEC `(u:real^2->bool) INTER interval(vec 0,vec 1)` OPEN_NOT_NEGLIGIBLE) THEN
  ASM_SIMP_TAC[OPEN_INTER; OPEN_INTERVAL] THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] NEGLIGIBLE_SUBSET)) THEN
  EXPAND_TAC "u" THEN
  REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM; IN_DIFF; IN_UNIV; IN_SING] THEN
  MP_TAC(ISPECL [`vec 0:real^2`; `vec 1:real^2`] INTERVAL_OPEN_SUBSET_CLOSED) THEN
  REWRITE_TAC[SUBSET] THEN MESON_TAC[]);;

let NS_TI_SMALL_LEMMA = prove
 (`!x m. &0 <= x /\ (!e. &0 < e ==> x <= e * m) /\ &0 < m ==> x = &0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ ~(&0 < x) ==> x = &0`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x / (&2 * m)`) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_MUL; REAL_OF_NUM_LT; ARITH] THEN
  ASM_SIMP_TAC[REAL_FIELD `&0 < m ==> x / (&2 * m) * m = x / &2`] THEN
  ASM_REAL_ARITH_TAC);;

let NS_TI_COMPLETE_1 = prove
 (`!f:real^2->real^1.
     f continuous_on (:real^2) /\ ns_ti_per f /\
     (!k. ns_zvec k ==> ns_ti_cf f k = vec 0 /\ ns_ti_sf f k = vec 0)
     ==> !y. f y = vec 0`,
  GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `kk = interval[vec 0:real^2,vec 1]` THEN
  ABBREV_TAC `ss = IMAGE ns_ti_emb kk` THEN
  SUBGOAL_THEN `compact(kk:real^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "kk" THEN REWRITE_TAC[COMPACT_INTERVAL]; ALL_TAC] THEN
  SUBGOAL_THEN `compact(ss:real^4->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "ss" THEN MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
    ASM_MESON_TAC[NS_TI_EMB_CONT; CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
    ALL_TAC] THEN
  ABBREV_TAC `ft = \z:real^4. drop((f:real^2->real^1)
                     (@y. y IN kk /\ ns_ti_emb y = z))` THEN
  SUBGOAL_THEN `!y:real^2. y IN kk ==> ft(ns_ti_emb y) = drop((f:real^2->real^1) y)`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN EXPAND_TAC "ft" THEN
    REWRITE_TAC[DROP_EQ] THEN
    SUBGOAL_THEN `?y':real^2. y' IN kk /\ ns_ti_emb y' = ns_ti_emb y` MP_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SELECT_RULE) THEN
    ABBREV_TAC `y1 = @y'. y' IN kk /\ ns_ti_emb y' = ns_ti_emb y` THEN
    STRIP_TAC THEN FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_TI_EMB_EQ) THEN
    SUBGOAL_THEN `y1:real^2 = y + (y1 - y)` SUBST1_TAC THENL
     [VECTOR_ARITH_TAC; ASM_MESON_TAC[ns_ti_per]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(lift o ft) continuous_on (ss:real^4->bool)` ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_FROM_CLOSED_GRAPH THEN
    EXISTS_TAC `IMAGE (f:real^2->real^1) kk` THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
      ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
      EXPAND_TAC "ss" THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; o_THM] THEN
      ASM_SIMP_TAC[LIFT_DROP] THEN ASM SET_TAC[];
      SUBGOAL_THEN
       `{pastecart x ((lift o ft) x) | x IN ss} =
        IMAGE (\y. pastecart (ns_ti_emb y) ((f:real^2->real^1) y)) kk`
      SUBST1_TAC THENL
       [EXPAND_TAC "ss" THEN
        REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE; o_THM] THEN
        ASM_MESON_TAC[LIFT_DROP];
        ALL_TAC] THEN
      MATCH_MP_TAC COMPACT_IMP_CLOSED THEN MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
      ASM_MESON_TAC[NS_TI_EMB_CONT; CONTINUOUS_ON_SUBSET; SUBSET_UNIV]];
    ALL_TAC] THEN
  (* uniform approximation by trigonometric polynomials *)
  SUBGOAL_THEN
   `!e. &0 < e
        ==> ?p. ns_ti_trigpoly p /\
                !y. y IN kk ==> abs(drop((f:real^2->real^1) y) - p y) < e`
  ASSUME_TAC THENL
   [X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ft:real^4->real`; `ss:real^4->bool`; `e:real`]
      STONE_WEIERSTRASS_REAL_POLYNOMIAL_FUNCTION) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[REAL_CONTINUOUS_CONTINUOUS1] THEN
      ASM_MESON_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `g:real^4->real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `\y:real^2. g(ns_ti_emb y):real` THEN
    ASM_SIMP_TAC[NS_TI_POLY_EMB] THEN
    X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ns_ti_emb y`) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM SET_TAC[];
    ALL_TAC] THEN
  (* a bound for f on the square *)
  SUBGOAL_THEN `?mm. &0 < mm /\ !y. y IN kk ==> norm((f:real^2->real^1) y) <= mm`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPEC `IMAGE (f:real^2->real^1) kk` COMPACT_IMP_BOUNDED) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
      ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
      REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE]];
    ALL_TAC] THEN
  (* the integral of f^2 vanishes *)
  SUBGOAL_THEN
   `integral kk (\y. drop((f:real^2->real^1) y) % f y) = vec 0` ASSUME_TAC THENL
   [MATCH_MP_TAC(MESON[NORM_EQ_0] `norm(x:real^1) = &0 ==> x = vec 0`) THEN
    MATCH_MP_TAC NS_TI_SMALL_LEMMA THEN
    EXISTS_TAC `mm:real` THEN ASM_REWRITE_TAC[NORM_POS_LE] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `p:real^2->real` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPEC `f:real^2->real^1` NS_TI_TRIGPOLY_ORTH) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `p:real^2->real`) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `integral kk (\y. drop((f:real^2->real^1) y) % f y) =
      integral kk (\y. (drop(f y) - p y) % f y)` SUBST1_TAC THENL
     [REWRITE_TAC[VECTOR_SUB_RDISTRIB] THEN EXPAND_TAC "kk" THEN
      W(MP_TAC o PART_MATCH (lhand o rand) INTEGRAL_SUB o rand o snd) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC NS_TI_CONT_INTEGRABLE THEN
        MATCH_MP_TAC CONTINUOUS_ON_MUL THEN
        ASM_SIMP_TAC[o_DEF; LIFT_DROP; ETA_AX; NS_TI_TRIGPOLY_CONT];
        DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[VECTOR_SUB_RZERO]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\y:real^2. (drop((f:real^2->real^1) y) - p y) % f y`;
                   `vec 0:real^2`; `vec 1:real^2`;
                   `integral kk (\y:real^2. (drop((f:real^2->real^1) y) - p y) % f y)`;
                   `e * mm:real`] HAS_INTEGRAL_BOUND) THEN
    ASM_REWRITE_TAC[CONTENT_UNIT; REAL_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL] THEN EXPAND_TAC "kk" THEN
      MATCH_MP_TAC NS_TI_CONT_INTEGRABLE THEN
      MATCH_MP_TAC CONTINUOUS_ON_MUL THEN
      ASM_REWRITE_TAC[o_DEF; LIFT_SUB; LIFT_DROP; ETA_AX] THEN
      MATCH_MP_TAC CONTINUOUS_ON_SUB THEN
      ASM_SIMP_TAC[NS_TI_TRIGPOLY_CONT];
      X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN REWRITE_TAC[NORM_MUL] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_SIMP_TAC[REAL_ABS_POS; NORM_POS_LE; REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:real^2. y IN kk ==> (f:real^2->real^1) y = vec 0` ASSUME_TAC THENL
   [EXPAND_TAC "kk" THEN MATCH_MP_TAC NS_TI_SQ_INTEGRAL_ZERO THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_MESON_TAC[NS_TI_PER_REDUCE]);;

let NS_TI_CF_COMPONENT = prove
 (`!(f:real^2->real^N) k i.
     f continuous_on (:real^2)
     ==> ns_ti_cf (\y. lift(f y$i)) k = lift(ns_ti_cf f k$i) /\
         ns_ti_sf (\y. lift(f y$i)) k = lift(ns_ti_sf f k$i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_ti_cf; ns_ti_sf] THEN
  ASM_SIMP_TAC[INTEGRAL_COMPONENT; NS_TI_CONT_INTEGRABLE; NS_TI_CONT_MODE_MUL] THEN
  REWRITE_TAC[LIFT_DROP; VECTOR_MUL_COMPONENT; LIFT_CMUL]);;

let NS_TI_COMPLETE = prove
 (`!f:real^2->real^N.
     f continuous_on (:real^2) /\ ns_ti_per f /\
     (!k. ns_zvec k ==> ns_ti_cf f k = vec 0 /\ ns_ti_sf f k = vec 0)
     ==> !y. f y = vec 0`,
  GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN REWRITE_TAC[CART_EQ; VEC_COMPONENT] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MP_TAC(ISPEC `\y:real^2. lift((f:real^2->real^N) y$i)` NS_TI_COMPLETE_1) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_TI_CF_COMPONENT; VEC_COMPONENT; LIFT_NUM] THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`f:real^2->real^N`; `(:real^2)`] CONTINUOUS_ON_COMPONENTWISE_LIFT) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[ns_ti_per] THEN ASM_MESON_TAC[ns_ti_per]];
    DISCH_THEN(MP_TAC o SPEC `y:real^2`) THEN
    REWRITE_TAC[GSYM LIFT_NUM; LIFT_EQ]]);;

print_string "NS_TORUS_INV_F5_LOADED\n";;

(* ========================================================================= *)
(* Fragment f6: the Weierstrass M-test (continuity of the sum, termwise      *)
(* integration) and the absolute and uniform convergence of the Fourier      *)
(* series of a C^3 periodic map, summed over the lattice shells, to the map. *)
(* ========================================================================= *)

let NS_TI_MTEST = prove
 (`!(g:num->real^M->real^N) b.
     (!m. g m continuous_on (:real^M)) /\ summable (from 0) (lift o b) /\
     (!m y. norm(g m y) <= b m)
     ==> (!y. ((\m. g m y) sums infsum (from 0) (\m. g m y)) (from 0)) /\
         (!e. &0 < e
              ==> ?N. !n y. N <= n
                            ==> norm(vsum(0..n) (\m. g m y) -
                                     infsum (from 0) (\m. g m y)) < e) /\
         (\y. infsum (from 0) (\m. g m y)) continuous_on (:real^M) /\
         (!a c. ((\m. integral (interval[a,c]) (g m)) sums
                 integral (interval[a,c]) (\y. infsum (from 0) (\m. g m y))) (from 0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. ((\m. (g:num->real^M->real^N) m y) sums infsum (from 0) (\m. g m y)) (from 0)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[SUMS_INFSUM] THEN MATCH_MP_TAC SUMMABLE_COMPARISON THEN
    EXISTS_TAC `b:num->real` THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `0` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e. &0 < e
        ==> ?N. !n y. N <= n
                      ==> norm(vsum(0..n) (\m. (g:num->real^M->real^N) m y) -
                               infsum (from 0) (\m. g m y)) < e`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\(y:real^M) (m:num). (g:num->real^M->real^N) m y`; `b:num->real`;
                   `\y:real^M. T`; `from 0`] SERIES_COMPARISON_UNIFORM) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[GSYM summable] THEN EXISTS_TAC `0` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[FROM_INTER_NUMSEG] THEN
    DISCH_THEN(X_CHOOSE_TAC `l:real^M->real^N`) THEN
    SUBGOAL_THEN `!y. (l:real^M->real^N) y = infsum (from 0) (\m. g m y)` ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC(ISPEC `sequentially` LIM_UNIQUE) THEN
      EXISTS_TAC `\n. vsum(0..n) (\m. (g:num->real^M->real^N) m y)` THEN
      REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY] THEN CONJ_TAC THENL
       [REWRITE_TAC[LIM_SEQUENTIALLY] THEN ASM_MESON_TAC[];
        FIRST_X_ASSUM(MP_TAC o SPEC `y:real^M`) THEN
        REWRITE_TAC[sums; FROM_INTER_NUMSEG]];
      ALL_TAC] THEN
    X_GEN_TAC `e:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `e:real`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN
    ASM_REWRITE_TAC[dist] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!n. (\y. vsum(0..n) (\m. (g:num->real^M->real^N) m y)) continuous_on (:real^M)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_VSUM THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\y. infsum (from 0) (\m. (g:num->real^M->real^N) m y)) continuous_on (:real^M)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC(ISPEC `sequentially` CONTINUOUS_UNIFORM_LIMIT) THEN
    EXISTS_TAC `\n y. vsum(0..n) (\m. (g:num->real^M->real^N) m y)` THEN
    ASM_REWRITE_TAC[TRIVIAL_LIMIT_SEQUENTIALLY; EVENTUALLY_SEQUENTIALLY; IN_UNIV] THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`a:real^M`; `c:real^M`] THEN
  REWRITE_TAC[sums; FROM_INTER_NUMSEG] THEN
  SUBGOAL_THEN
   `!n. vsum(0..n) (\m. integral (interval[a,c]) ((g:num->real^M->real^N) m)) =
        integral (interval[a,c]) (\y. vsum(0..n) (\m. g m y))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN CONV_TAC SYM_CONV THEN
    MP_TAC(ISPECL [`g:num->real^M->real^N`; `interval[a:real^M,c]`; `0..n`]
      INTEGRAL_VSUM) THEN
    REWRITE_TAC[FINITE_NUMSEG] THEN DISCH_THEN MATCH_MP_TAC THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[LIM_SEQUENTIALLY] THEN X_GEN_TAC `e:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `e / (content(interval[a:real^M,c]) + &1)`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`a:real^M`; `c:real^M`] CONTENT_POS_LE) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN REWRITE_TAC[dist] THEN
  SUBGOAL_THEN
   `(\y. vsum(0..n) (\m. (g:num->real^M->real^N) m y)) integrable_on interval[a,c] /\
    (\y. infsum (from 0) (\m. (g:num->real^M->real^N) m y)) integrable_on interval[a,c]`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^M)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[GSYM INTEGRAL_SUB] THEN
  MATCH_MP_TAC REAL_LET_TRANS THEN
  EXISTS_TAC `e / (content(interval[a:real^M,c]) + &1) * content(interval[a,c])` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HAS_INTEGRAL_BOUND THEN
    EXISTS_TAC `\y. vsum(0..n) (\m. (g:num->real^M->real^N) m y) -
                    infsum (from 0) (\m. g m y)` THEN
    ASM_SIMP_TAC[GSYM HAS_INTEGRAL_INTEGRAL; INTEGRABLE_SUB] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN
      MP_TAC(ISPECL [`a:real^M`; `c:real^M`] CONTENT_POS_LE) THEN ASM_REAL_ARITH_TAC;
      ASM_MESON_TAC[REAL_LT_IMP_LE]];
    MP_TAC(ISPECL [`a:real^M`; `c:real^M`] CONTENT_POS_LE) THEN
    ABBREV_TAC `ct = content(interval[a:real^M,c])` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[REAL_FIELD `&0 <= ct ==> e / (ct + &1) * ct = e * ct / (ct + &1)`] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < e /\ e * x < e * &1 ==> e * x < e`) THEN
    ASM_SIMP_TAC[REAL_LT_LMUL_EQ; REAL_LT_LDIV_EQ;
                 REAL_ARITH `&0 <= ct ==> &0 < ct + &1`] THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Bounds for the shell sums of the Fourier series of a C^3 periodic map.    *)
(* ------------------------------------------------------------------------- *)

let NS_TI_CD_ITERATED_CONT = prove
 (`!l n (f:real^M->real^N).
     LENGTH l <= n /\ continuously_differentiable n (:real^M) f
     ==> iterated_partial l f continuous_on (:real^M) /\
         continuously_differentiable (n - LENGTH l) (:real^M) (iterated_partial l f)`,
  LIST_INDUCT_TAC THEN
  REWRITE_TAC[iterated_partial; LENGTH; SUB_0] THENL
   [MESON_TAC[CONTINUOUSLY_DIFFERENTIABLE_IMP_CONTINUOUS_ON]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `f:real^M->real^N`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `n - LENGTH(t:num list) = SUC(n - SUC(LENGTH t))` ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `continuously_differentiable (n - SUC(LENGTH(t:num list))) (:real^M)
      (partial_derivative h (iterated_partial t (f:real^M->real^N)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_TI_CD_PARTIAL THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_MESON_TAC[CONTINUOUSLY_DIFFERENTIABLE_IMP_CONTINUOUS_ON]);;

let NS_TI_SUP_BOUND = prove
 (`!h:real^2->real^N.
     h continuous_on (:real^2)
     ==> ?B. &0 <= B /\ !y. y IN interval[vec 0,vec 1] ==> norm(h y) <= B`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `IMAGE (h:real^2->real^N) (interval[vec 0,vec 1])` COMPACT_IMP_BOUNDED) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN REWRITE_TAC[COMPACT_INTERVAL] THEN
    ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
    REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN MESON_TAC[REAL_LT_IMP_LE]]);;

let NS_TI_MODE_NORM = prove
 (`!(f:real^2->real^N) k y.
     norm(ns_ti_mode f k y) <= norm(ns_ti_cf f k) + norm(ns_ti_sf f k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_ti_mode] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(a:real^N) <= x /\ norm(b:real^N) <= y ==> norm(a + b) <= x + y`) THEN
  REWRITE_TAC[NORM_MUL] THEN CONJ_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE; COS_BOUND; SIN_BOUND]);;

let NS_TI_FSH_BOUND = prove
 (`!(f:real^2->real^N) n B.
     continuously_differentiable n (:real^2) f /\ ns_ti_per f /\
     (!j y. (j = 1 \/ j = 2) /\ y IN interval[vec 0,vec 1]
            ==> norm(iterated_partial (REPLICATE n j) f y) <= B)
     ==> !m y. 1 <= m
               ==> norm(ns_ti_fsh f m y) <=
                   &(CARD(ns_ti_shell m)) * ((&2 * B) / (&2 * pi * &m) pow n)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ns_ti_fsh] THEN MATCH_MP_TAC VSUM_NORM_BOUND THEN
  REWRITE_TAC[NS_TI_SHELL_FINITE] THEN X_GEN_TAC `k:real^2` THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN ASSUME_TAC) o
    MATCH_MP NS_TI_SHELL_COORD) THEN
  MP_TAC(ISPECL [`n:num`; `f:real^2->real^N`; `k:real^2`; `j:num`; `B:real`]
    NS_TI_COEFF_DECAY) THEN
  ASM_SIMP_TAC[] THEN ANTS_TAC THENL [ASM_MESON_TAC[NS_TI_SHELL_ZVEC]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (&2 * pi * &m) pow n` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN
    MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_OF_NUM_LT; ARITH] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[PI_POS; REAL_OF_NUM_LT] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm(ns_ti_cf (f:real^2->real^N) k) + norm(ns_ti_sf f k)` THEN
  REWRITE_TAC[NS_TI_MODE_NORM] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC);;

let NS_TI_FSH_SUMMABLE_BOUND = prove
 (`!(f:real^2->real^N).
     continuously_differentiable 3 (:real^2) f /\ ns_ti_per f
     ==> ?b. summable (from 0) (lift o b) /\ !m y. norm(ns_ti_fsh f m y) <= b m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `?B. &0 <= B /\
        !j y. (j = 1 \/ j = 2) /\ y IN interval[vec 0,vec 1]
              ==> norm(iterated_partial (REPLICATE 3 j) (f:real^2->real^N) y) <= B`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `!j:num. iterated_partial (REPLICATE 3 j) (f:real^2->real^N) continuous_on (:real^2)`
    ASSUME_TAC THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`REPLICATE 3 (j:num)`; `3`; `f:real^2->real^N`] NS_TI_CD_ITERATED_CONT) THEN
      ASM_SIMP_TAC[LENGTH_REPLICATE; LE_REFL];
      ALL_TAC] THEN
    MP_TAC(ISPEC `iterated_partial (REPLICATE 3 1) (f:real^2->real^N)` NS_TI_SUP_BOUND) THEN
    MP_TAC(ISPEC `iterated_partial (REPLICATE 3 2) (f:real^2->real^N)` NS_TI_SUP_BOUND) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `B2:real` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `B1:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `max B1 B2` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 DISJ_CASES_TAC ASSUME_TAC) THEN
    FIRST_X_ASSUM SUBST1_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `x <= a \/ x <= b ==> x <= max a b`) THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `\m. if m = 0 then norm(ns_ti_cf (f:real^2->real^N) (vec 0)) +
                                norm(ns_ti_sf f (vec 0))
                  else B * inv(&m pow 2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUMMABLE_FROM_ELSEWHERE THEN EXISTS_TAC `1` THEN
    MATCH_MP_TAC SUMMABLE_EQ THEN
    EXISTS_TAC `\m. B % lift(inv(&m pow 2))` THEN
    SIMP_TAC[IN_FROM; o_THM; ARITH_RULE `1 <= m ==> ~(m = 0)`; LIFT_CMUL] THEN
    MATCH_MP_TAC SUMMABLE_CMUL THEN
    MP_TAC(SPECL [`1`; `2`] REAL_SUMMABLE_ZETA_INTEGER) THEN
    REWRITE_TAC[REAL_SUMMABLE; o_DEF; LE_REFL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`m:num`; `y:real^2`] THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[ns_ti_fsh] THEN
    SUBGOAL_THEN `ns_ti_shell 0 = {vec 0:real^2}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_SING; NS_TI_SHELL_0]; ALL_TAC] THEN
    REWRITE_TAC[VSUM_SING; NS_TI_MODE_NORM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:real^2->real^N`; `3`; `B:real`] NS_TI_FSH_BOUND) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`m:num`; `y:real^2`]) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  MP_TAC(SPEC `m:num` NS_TI_SHELL_CARD) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= &m` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&12 * &m) * ((&2 * B) / (&2 * pi * &m) pow 3)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_LE THEN MP_TAC PI_POS THEN
    MP_TAC(SPEC `m:num` REAL_POS) THEN
    SIMP_TAC[REAL_LE_MUL; REAL_POS; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `&6 <= &2 * pi` ASSUME_TAC THENL
   [MP_TAC PI_APPROX_32 THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&2 * pi * &m) pow 3 = (&2 * pi) pow 3 * &m pow 3` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&216 <= (&2 * pi) pow 3` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&6) pow 3` THEN CONJ_TAC THENL
     [CONV_TAC REAL_RAT_REDUCE_CONV;
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `q = (&2 * pi) pow 3` THEN
  SUBGOAL_THEN `&0 < &m` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&12 * &m) * ((&2 * B) / (q * &m pow 3)) = (&24 / q) * (B * inv(&m pow 2))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `~(q = &0) /\ ~(&m = &0)` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&216 <= q ==> &0 < q`] THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_INV_EQ] THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Convergence of the Fourier series of a C^3 periodic map.                  *)
(* ------------------------------------------------------------------------- *)

let NS_TI_PER_FSH = prove
 (`!(f:real^2->real^N) m. ns_ti_per (ns_ti_fsh f m)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_ti_per; ns_ti_fsh] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `k:real^2` THEN DISCH_TAC THEN REWRITE_TAC[ns_ti_mode] THEN
  SUBGOAL_THEN `ns_zvec(k:real^2)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_TI_SHELL_ZVEC]; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_TI_COS_SIN_PER]);;

let NS_TI_DELTA_SERIES = prove
 (`!(c:real^N) m0. ((\m. if m = m0 then c else vec 0) sums c) (from 0)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`\m:num. if m = m0 then (c:real^N) else vec 0`; `{m0:num}`; `from 0`]
    SERIES_FINITE_SUPPORT) THEN
  SUBGOAL_THEN `{m0:num} INTER from 0 = {m0}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_SING; IN_FROM; LE_0]; ALL_TAC] THEN
  REWRITE_TAC[FINITE_SING; IN_SING; VSUM_SING] THEN
  DISCH_THEN MATCH_MP_TAC THEN SIMP_TAC[]);;

(* Coefficients of the sum of a dominated shell series of f are those of f. *)
let NS_TI_FSH_SUM_COEFF = prove
 (`!(f:real^2->real^N) b k.
     f continuous_on (:real^2) /\ summable (from 0) (lift o b) /\
     (!m y. norm(ns_ti_fsh f m y) <= b m) /\ ns_zvec k
     ==> ns_ti_cf (\y. infsum (from 0) (\m. ns_ti_fsh f m y)) k = ns_ti_cf f k /\
         ns_ti_sf (\y. infsum (from 0) (\m. ns_ti_fsh f m y)) k = ns_ti_sf f k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_TAC `m0:num` o MATCH_MP NS_TI_SHELL_EXISTS) THEN
  SUBGOAL_THEN
   `!m. ns_ti_cf (ns_ti_fsh (f:real^2->real^N) m) k =
        (if m = m0 then ns_ti_cf f k else vec 0) /\
        ns_ti_sf (ns_ti_fsh f m) k = (if m = m0 then ns_ti_sf f k else vec 0)`
  ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[NS_TI_CF_FSH] THEN
    ASM_MESON_TAC[NS_TI_SHELL_UNIQUE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. summable (from 0) (\m. ns_ti_fsh (f:real^2->real^N) m y)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SUMMABLE_COMPARISON THEN
    EXISTS_TAC `b:num->real` THEN ASM_REWRITE_TAC[] THEN EXISTS_TAC `0` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!c:real^2->real.
       (\y. lift(c y)) continuous_on (:real^2) /\ (!y. abs(c y) <= &1)
       ==> ((\m. integral (interval[vec 0,vec 1])
                   (\y. c y % ns_ti_fsh (f:real^2->real^N) m y)) sums
            integral (interval[vec 0,vec 1])
              (\y. c y % infsum (from 0) (\m. ns_ti_fsh f m y))) (from 0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `c:real^2->real` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`\m y. (c:real^2->real) y % ns_ti_fsh (f:real^2->real^N) m y`;
                   `b:num->real`] NS_TI_MTEST) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_MUL THEN
        ASM_REWRITE_TAC[o_DEF; ETA_AX; NS_TI_CONT_FSH];
        REPEAT GEN_TAC THEN REWRITE_TAC[NORM_MUL] THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE]];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPECL [`vec 0:real^2`; `vec 1:real^2`] o
      CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
    ASM_SIMP_TAC[INFSUM_CMUL; ETA_AX];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC SERIES_UNIQUE THENL
   [MAP_EVERY EXISTS_TAC [`\m. ns_ti_cf (ns_ti_fsh (f:real^2->real^N) m) k`; `from 0`];
    MAP_EVERY EXISTS_TAC [`\m. ns_ti_sf (ns_ti_fsh (f:real^2->real^N) m) k`; `from 0`]] THEN
  (CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[NS_TI_DELTA_SERIES]]) THEN
  REWRITE_TAC[ns_ti_cf; ns_ti_sf] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[NS_TI_CONT_LIFT_COS_SIN; COS_BOUND; SIN_BOUND]);;

let NS_TI_FOURIER_SERIES = prove
 (`!f:real^2->real^N.
     continuously_differentiable 3 (:real^2) f /\ ns_ti_per f
     ==> (?b. summable (from 0) (lift o b) /\ !m y. norm(ns_ti_fsh f m y) <= b m) /\
         !y. ((\m. ns_ti_fsh f m y) sums f y) (from 0)`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `f:real^2->real^N` NS_TI_FSH_SUMMABLE_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `b:num->real` STRIP_ASSUME_TAC) THEN
  CONJ_TAC THENL [EXISTS_TAC `b:num->real` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(f:real^2->real^N) continuous_on (:real^2)` ASSUME_TAC THENL
   [ASM_MESON_TAC[CONTINUOUSLY_DIFFERENTIABLE_IMP_CONTINUOUS_ON]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_ti_fsh (f:real^2->real^N)`; `b:num->real`] NS_TI_MTEST) THEN
  ASM_REWRITE_TAC[NS_TI_CONT_FSH] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. infsum (from 0) (\m. ns_ti_fsh (f:real^2->real^N) m y) - f y = vec 0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_TI_COMPLETE THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_SUB THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ns_ti_per] THEN REPEAT STRIP_TAC THEN
      SUBGOAL_THEN
       `!m. ns_ti_fsh (f:real^2->real^N) m (y + a) = ns_ti_fsh f m y`
       (fun th -> REWRITE_TAC[th]) THENL
       [GEN_TAC THEN
        MP_TAC(ISPECL [`f:real^2->real^N`; `m:num`] NS_TI_PER_FSH) THEN
        REWRITE_TAC[ns_ti_per] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        ASM_MESON_TAC[ns_ti_per]];
      X_GEN_TAC `k:real^2` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`f:real^2->real^N`; `b:num->real`; `k:real^2`]
        NS_TI_FSH_SUM_COEFF) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REWRITE_TAC[ns_ti_cf; ns_ti_sf; VECTOR_SUB_LDISTRIB] THEN
      SUBGOAL_THEN
       `(\y. infsum (from 0) (\m. ns_ti_fsh (f:real^2->real^N) m y)) integrable_on
          interval[vec 0,vec 1]` ASSUME_TAC THENL
       [MATCH_MP_TAC NS_TI_CONT_INTEGRABLE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[INTEGRAL_SUB; NS_TI_CONT_INTEGRABLE; NS_TI_CONT_MODE_MUL] THEN
      RULE_ASSUM_TAC(REWRITE_RULE[ns_ti_cf; ns_ti_sf]) THEN
      ASM_REWRITE_TAC[VECTOR_SUB_REFL]];
    ALL_TAC] THEN
  X_GEN_TAC `y:real^2` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:real^2`) THEN REWRITE_TAC[VECTOR_SUB_EQ] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[]);;

print_string "NS_TORUS_INV_F6_LOADED\n";;

(* ========================================================================= *)
(* Fragment f7: calculus on the two slots of real^(3,2)finite_sum (slow x =  *)
(* fstcart, indices 1..3; torus y = sndcart, indices 4, 5): fibre maps,      *)
(* their partial derivatives and periodicity, local bounds of periodic maps, *)
(* and the Fourier terms of the torus inverse with their derivatives.        *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Basis vectors of the two slots.                                           *)
(* ------------------------------------------------------------------------- *)

let NS_TI_BASIS_SLOTS = prove
 (`(!i. 1 <= i /\ i <= 3
        ==> basis i:real^(3,2)finite_sum = pastecart (basis i) (vec 0)) /\
   (!j. 1 <= j /\ j <= 2
        ==> basis (j + 3):real^(3,2)finite_sum = pastecart (vec 0) (basis j))`,
  REWRITE_TAC[FORALL_3; FORALL_2; ARITH] THEN
  REWRITE_TAC[PASTECART_EQ; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  SIMP_TAC[CART_EQ; DIMINDEX_2; DIMINDEX_3; FORALL_2; FORALL_3; fstcart; sndcart;
           LAMBDA_BETA; DIMINDEX_FINITE_SUM; BASIS_COMPONENT; VEC_COMPONENT; ARITH]);;

let NS_TI_HAS_DERIVATIVE_SLOTS = prove
 (`!(x:real^3) (y:real^2).
     ((\y. pastecart x y) has_derivative (\h. pastecart (vec 0) h)) (at y) /\
     ((\x. pastecart x y) has_derivative (\h. pastecart h (vec 0))) (at x)`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC HAS_DERIVATIVE_PASTECART THEN
  REWRITE_TAC[HAS_DERIVATIVE_CONST; HAS_DERIVATIVE_ID]);;

let NS_TI_PD_SLOT = prove
 (`!(G:real^(3,2)finite_sum->real^N) x y.
     G differentiable (at (pastecart x y))
     ==> (!j. 1 <= j /\ j <= 2
              ==> partial_derivative j (\y. G(pastecart x y)) y =
                  partial_derivative (j + 3) G (pastecart x y)) /\
         (!i. 1 <= i /\ i <= 3
              ==> partial_derivative i (\x. G(pastecart x y)) x =
                  partial_derivative i G (pastecart x y))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN GEN_TAC THEN DISCH_TAC THENL
   [SUBGOAL_THEN `(\y. (G:real^(3,2)finite_sum->real^N)(pastecart x y)) =
                  G o (\y. pastecart x y)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) PARTIAL_DERIVATIVE_CHAIN o lhand o snd) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[differentiable] THEN ASM_MESON_TAC[NS_TI_HAS_DERIVATIVE_SLOTS];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[partial_derivative] THEN AP_TERM_TAC THEN
    MP_TAC(CONJUNCT1(SPECL [`x:real^3`; `y:real^2`] NS_TI_HAS_DERIVATIVE_SLOTS)) THEN
    DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT) THEN
    ASM_SIMP_TAC[NS_TI_BASIS_SLOTS];
    SUBGOAL_THEN `(\x. (G:real^(3,2)finite_sum->real^N)(pastecart x y)) =
                  G o (\x. pastecart x y)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    W(MP_TAC o PART_MATCH (lhand o rand) PARTIAL_DERIVATIVE_CHAIN o lhand o snd) THEN
    ASM_REWRITE_TAC[] THEN
    ANTS_TAC THENL
     [REWRITE_TAC[differentiable] THEN ASM_MESON_TAC[NS_TI_HAS_DERIVATIVE_SLOTS];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[partial_derivative] THEN AP_TERM_TAC THEN
    MP_TAC(CONJUNCT2(SPECL [`x:real^3`; `y:real^2`] NS_TI_HAS_DERIVATIVE_SLOTS)) THEN
    DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT) THEN
    ASM_SIMP_TAC[NS_TI_BASIS_SLOTS]]);;

let NS_TI_SMOOTH_SLOTS = prove
 (`!G:real^(3,2)finite_sum->real^N.
     smooth_map_on (:real^(3,2)finite_sum) G
     ==> (!x. smooth_map_on (:real^2) (\y. G(pastecart x y))) /\
         (!y. smooth_map_on (:real^3) (\x. G(pastecart x y)))`,
  REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN `(\y. (G:real^(3,2)finite_sum->real^N)(pastecart x y)) =
                  G o (\y. pastecart x y)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC];
    SUBGOAL_THEN `(\x. (G:real^(3,2)finite_sum->real^N)(pastecart x y)) =
                  G o (\x. pastecart x y)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC]] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
  EXISTS_TAC `(:real^(3,2)finite_sum)` THEN
  ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN
  REWRITE_TAC[OPEN_UNIV; SMOOTH_MAP_ON_CONST; SMOOTH_MAP_ON_ID]);;

let NS_TI_SMOOTH_DIFF = prove
 (`!G:real^(3,2)finite_sum->real^N p.
     smooth_map_on (:real^(3,2)finite_sum) G ==> G differentiable (at p)`,
  MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE; OPEN_UNIV; IN_UNIV]);;

let NS_TI_SMOOTH_PD = prove
 (`!G:real^(3,2)finite_sum->real^N i.
     smooth_map_on (:real^(3,2)finite_sum) G
     ==> smooth_map_on (:real^(3,2)finite_sum) (partial_derivative i G)`,
  SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; OPEN_UNIV]);;

let NS_TI_SMOOTH_ITERATED = prove
 (`!l G:real^(3,2)finite_sum->real^N.
     smooth_map_on (:real^(3,2)finite_sum) G
     ==> smooth_map_on (:real^(3,2)finite_sum) (iterated_partial l G)`,
  SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL; OPEN_UNIV]);;

(* Torus partials of the fibre map are the slot partials 4, 5.               *)
let NS_TI_PD_FIBRE = prove
 (`!(G:real^(3,2)finite_sum->real^N) x j.
     smooth_map_on (:real^(3,2)finite_sum) G /\ 1 <= j /\ j <= 2
     ==> partial_derivative j (\y. G(pastecart x y)) =
         (\y. partial_derivative (j + 3) G (pastecart x y))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:real^2` THEN
  MP_TAC(ISPECL [`G:real^(3,2)finite_sum->real^N`; `x:real^3`; `y:real^2`]
    NS_TI_PD_SLOT) THEN
  ASM_SIMP_TAC[NS_TI_SMOOTH_DIFF]);;

let NS_TI_ITERATED_FIBRE = prove
 (`!n j (G:real^(3,2)finite_sum->real^N) x.
     smooth_map_on (:real^(3,2)finite_sum) G /\ 1 <= j /\ j <= 2
     ==> iterated_partial (REPLICATE n j) (\y. G(pastecart x y)) =
         (\y. iterated_partial (REPLICATE n (j + 3)) G (pastecart x y))`,
  INDUCT_TAC THEN REWRITE_TAC[REPLICATE; iterated_partial; ETA_AX] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`j:num`; `G:real^(3,2)finite_sum->real^N`; `x:real^3`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC NS_TI_PD_FIBRE THEN ASM_SIMP_TAC[NS_TI_SMOOTH_ITERATED]);;

(* ------------------------------------------------------------------------- *)
(* Periodicity in the torus slot.                                            *)
(* ------------------------------------------------------------------------- *)

let NS_TI_TSHIFT_ADD = prove
 (`!a p. ns_tshift a p = p + pastecart (vec 0) a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_tshift] THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [GSYM PASTECART_FST_SND] THEN
  REWRITE_TAC[PASTECART_ADD; VECTOR_ADD_RID]);;

let NS_TI_ZPER_FIBRE = prove
 (`!(G:real^(3,2)finite_sum->real^N) x.
     ns_zper G ==> ns_ti_per (\y. G(pastecart x y))`,
  REWRITE_TAC[ns_zper; ns_ti_per] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`pastecart (x:real^3) (y:real^2)`; `a:real^2`]) THEN
  ASM_REWRITE_TAC[ns_tshift; FSTCART_PASTECART; SNDCART_PASTECART]);;

let NS_TI_ZPER_PD = prove
 (`!(G:real^(3,2)finite_sum->real^N) i.
     ns_zper G /\ (!p. G differentiable (at p))
     ==> ns_zper (partial_derivative i G)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_zper] THEN
  MAP_EVERY X_GEN_TAC [`p:real^(3,2)finite_sum`; `a:real^2`] THEN DISCH_TAC THEN
  REWRITE_TAC[NS_TI_TSHIFT_ADD] THEN
  SUBGOAL_THEN `(\z. (G:real^(3,2)finite_sum->real^N)(z + pastecart (vec 0) a)) = G`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; GSYM NS_TI_TSHIFT_ADD] THEN ASM_MESON_TAC[ns_zper];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`G:real^(3,2)finite_sum->real^N`;
                 `frechet_derivative (G:real^(3,2)finite_sum->real^N)
                    (at (p + pastecart (vec 0) a))`;
                 `pastecart (vec 0:real^3) (a:real^2)`; `p:real^(3,2)finite_sum`]
    HAS_DERIVATIVE_TRANSLATION) THEN
  ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS] THEN
  DISCH_THEN(MP_TAC o SPEC `i:num` o
    MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE) THEN
  REWRITE_TAC[partial_derivative] THEN DISCH_THEN(ACCEPT_TAC o SYM));;

let NS_TI_ZPER_ITERATED = prove
 (`!l (G:real^(3,2)finite_sum->real^N).
     smooth_map_on (:real^(3,2)finite_sum) G /\ ns_zper G
     ==> ns_zper (iterated_partial l G)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_TI_ZPER_PD THEN
  ASM_SIMP_TAC[NS_TI_SMOOTH_DIFF; NS_TI_SMOOTH_ITERATED]);;

let NS_TI_IN_PCROSS = prove
 (`!(x:real^(M,N)finite_sum) s t. x IN s PCROSS t <=> fstcart x IN s /\ sndcart x IN t`,
  MESON_TAC[PASTECART_FST_SND; PASTECART_IN_PCROSS]);;

(* A continuous periodic map is bounded over any compact set of slow points. *)
let NS_TI_ZPER_BOUND = prove
 (`!(H:real^(3,2)finite_sum->real^N) x0 r.
     H continuous_on (:real^(3,2)finite_sum) /\ ns_zper H
     ==> ?M. !q. fstcart q IN cball(x0,r) ==> norm(H q) <= M`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPEC `IMAGE (H:real^(3,2)finite_sum->real^N)
                  (cball(x0:real^3,r) PCROSS interval[vec 0:real^2,vec 1])`
    COMPACT_IMP_BOUNDED) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
    SIMP_TAC[COMPACT_PCROSS; COMPACT_CBALL; COMPACT_INTERVAL] THEN
    ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `M:real` THEN X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
  MP_TAC(ISPEC `sndcart(q:real^(3,2)finite_sum)` NS_TI_REDUCE) THEN
  REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC [`y:real^2`; `a:real^2`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `q = ns_tshift a (pastecart (fstcart q) (y:real^2))` SUBST1_TAC THENL
   [REWRITE_TAC[ns_tshift; FSTCART_PASTECART; SNDCART_PASTECART] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[PASTECART_FST_SND];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(H:real^(3,2)finite_sum->real^N)
      (ns_tshift a (pastecart (fstcart (q:real^(3,2)finite_sum)) (y:real^2))) =
    H(pastecart (fstcart q) y)` SUBST1_TAC THENL
   [ASM_MESON_TAC[ns_zper]; ALL_TAC] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[PASTECART_IN_PCROSS]);;

(* ------------------------------------------------------------------------- *)
(* Coefficients of the fibres as smooth functions of the slow point.         *)
(* ------------------------------------------------------------------------- *)

let NS_TI_PHASE_SLOT = prove
 (`!(k:real^2) (q:real^(3,2)finite_sum).
     k dot sndcart q = pastecart (vec 0:real^3) k dot q`,
  REPEAT GEN_TAC THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM PASTECART_FST_SND] THEN
  REWRITE_TAC[DOT_PASTECART; DOT_LZERO; REAL_ADD_LID]);;

let NS_TI_FIBRE_INTEGRAL_SMOOTH = prove
 (`!H:real^(3,2)finite_sum->real^N.
     smooth_map_on (:real^(3,2)finite_sum) H
     ==> smooth_map_on (:real^3)
           (\x. integral (interval[vec 0,vec 1]) (\y. H(pastecart x y))) /\
         (!i x. 1 <= i /\ i <= 3
                ==> partial_derivative i
                      (\x. integral (interval[vec 0,vec 1]) (\y. H(pastecart x y))) x =
                    integral (interval[vec 0,vec 1])
                      (\y. partial_derivative i H (pastecart x y)))`,
  GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`(:real^3)`; `(:real^(3,2)finite_sum)`; `vec 0:real^2`; `vec 1:real^2`;
                 `H:real^(3,2)finite_sum->real^N`] NS_PARAM_INTEGRAL_SMOOTH) THEN
  ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN
  X_GEN_TAC `y:real^2` THEN
  MP_TAC(ISPECL [`H:real^(3,2)finite_sum->real^N`; `x:real^3`; `y:real^2`]
    NS_TI_PD_SLOT) THEN
  ASM_SIMP_TAC[NS_TI_SMOOTH_DIFF]);;

let NS_TI_PHASE_SLOT_COMPONENT = prove
 (`!(k:real^2) i.
     1 <= i /\ i <= 3 ==> (pastecart (vec 0:real^3) k:real^(3,2)finite_sum)$i = &0`,
  SIMP_TAC[PASTECART_COMPONENT; DIMINDEX_3; VEC_COMPONENT]);;

let NS_TI_MODE_TIMES_SMOOTH = prove
 (`!(G:real^(3,2)finite_sum->real^N) (k:real^2).
     smooth_map_on (:real^(3,2)finite_sum) G
     ==> smooth_map_on (:real^(3,2)finite_sum)
           (\q. cos(&2 * pi * (k dot sndcart q)) % G q) /\
         smooth_map_on (:real^(3,2)finite_sum)
           (\q. sin(&2 * pi * (k dot sndcart q)) % G q)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_TI_PHASE_SLOT] THEN
  MP_TAC(ISPEC `pastecart (vec 0:real^3) (k:real^2)` NS_TI_SMOOTH_LIFT_COS_SIN) THEN
  STRIP_TAC THENL
   [MP_TAC(ISPECL [`(:real^(3,2)finite_sum)`;
                   `\q. lift(cos(&2 * pi * (pastecart (vec 0:real^3) (k:real^2) dot q)))`;
                   `G:real^(3,2)finite_sum->real^N`] SMOOTH_MAP_ON_MUL_DROP_OPEN);
    MP_TAC(ISPECL [`(:real^(3,2)finite_sum)`;
                   `\q. lift(sin(&2 * pi * (pastecart (vec 0:real^3) (k:real^2) dot q)))`;
                   `G:real^(3,2)finite_sum->real^N`] SMOOTH_MAP_ON_MUL_DROP_OPEN)] THEN
  ASM_REWRITE_TAC[OPEN_UNIV; LIFT_DROP]);;

let NS_TI_PD_MODE_TIMES = prove
 (`!(G:real^(3,2)finite_sum->real^N) (k:real^2) i q.
     smooth_map_on (:real^(3,2)finite_sum) G /\ 1 <= i /\ i <= 3
     ==> partial_derivative i (\q. cos(&2 * pi * (k dot sndcart q)) % G q) q =
         cos(&2 * pi * (k dot sndcart q)) % partial_derivative i G q /\
         partial_derivative i (\q. sin(&2 * pi * (k dot sndcart q)) % G q) q =
         sin(&2 * pi * (k dot sndcart q)) % partial_derivative i G q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[NS_TI_PHASE_SLOT] THEN
  SUBGOAL_THEN `1 <= i /\ i <= dimindex(:(3,2)finite_sum)` ASSUME_TAC THENL
   [REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_2; DIMINDEX_3] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`i:num`;
                   `\q. lift(cos(&2 * pi * (pastecart (vec 0:real^3) (k:real^2) dot q)))`;
                   `G:real^(3,2)finite_sum->real^N`; `q:real^(3,2)finite_sum`]
      PARTIAL_DERIVATIVE_MUL);
    MP_TAC(ISPECL [`i:num`;
                   `\q. lift(sin(&2 * pi * (pastecart (vec 0:real^3) (k:real^2) dot q)))`;
                   `G:real^(3,2)finite_sum->real^N`; `q:real^(3,2)finite_sum`]
      PARTIAL_DERIVATIVE_MUL)] THEN
  REWRITE_TAC[LIFT_DROP] THEN
  (ANTS_TAC THENL
    [CONJ_TAC THENL
      [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
       EXISTS_TAC `(:real^(3,2)finite_sum)` THEN
       REWRITE_TAC[OPEN_UNIV; IN_UNIV; NS_TI_SMOOTH_LIFT_COS_SIN];
       ASM_SIMP_TAC[NS_TI_SMOOTH_DIFF]];
     DISCH_THEN SUBST1_TAC]) THEN
  ASM_SIMP_TAC[NS_TI_PD_LIFT_COS_SIN] THEN
  ASM_SIMP_TAC[NS_TI_PHASE_SLOT_COMPONENT] THEN
  REWRITE_TAC[LIFT_DROP; REAL_MUL_RZERO; REAL_MUL_LZERO; REAL_NEG_0; VECTOR_MUL_LZERO;
              VECTOR_ADD_RID]);;

let NS_TI_COEF_SMOOTH = prove
 (`!(G:real^(3,2)finite_sum->real^N) k.
     smooth_map_on (:real^(3,2)finite_sum) G
     ==> smooth_map_on (:real^3) (\x. ns_ti_cf (\y. G(pastecart x y)) k) /\
         smooth_map_on (:real^3) (\x. ns_ti_sf (\y. G(pastecart x y)) k) /\
         (!i x. 1 <= i /\ i <= 3
                ==> partial_derivative i (\x. ns_ti_cf (\y. G(pastecart x y)) k) x =
                    ns_ti_cf (\y. partial_derivative i G (pastecart x y)) k /\
                    partial_derivative i (\x. ns_ti_sf (\y. G(pastecart x y)) k) x =
                    ns_ti_sf (\y. partial_derivative i G (pastecart x y)) k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `k:real^2` o MATCH_MP NS_TI_MODE_TIMES_SMOOTH) THEN
  MP_TAC(ISPEC `\q. cos(&2 * pi * ((k:real^2) dot sndcart q)) %
                    (G:real^(3,2)finite_sum->real^N) q` NS_TI_FIBRE_INTEGRAL_SMOOTH) THEN
  MP_TAC(ISPEC `\q. sin(&2 * pi * ((k:real^2) dot sndcart q)) %
                    (G:real^(3,2)finite_sum->real^N) q` NS_TI_FIBRE_INTEGRAL_SMOOTH) THEN
  ASM_REWRITE_TAC[SNDCART_PASTECART; GSYM ns_ti_cf; GSYM ns_ti_sf] THEN
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  ASM_SIMP_TAC[NS_TI_PD_MODE_TIMES; SNDCART_PASTECART] THEN
  REWRITE_TAC[ns_ti_cf; ns_ti_sf]);;

print_string "NS_TORUS_INV_F7_LOADED\n";;

(* ========================================================================= *)
(* Fragment f8: the Fourier terms of the torus inverse on                    *)
(* real^(3,2)finite_sum.  For a lifted field G with fibre coefficients       *)
(* a_k(x), b_k(x), the k-th term is                                          *)
(*   (a_k(x) sin(2 pi k.y) - b_k(x) cos(2 pi k.y)) / (2 pi v_t.k),           *)
(* (zero for k = 0, since inv 0 = 0).  Every partial derivative of a term is *)
(* the term of the partial derivative of G.                                  *)
(* ========================================================================= *)

let ns_ti_ac = new_definition
 `ns_ti_ac (G:real^(3,2)finite_sum->real^N) (k:real^2) (x:real^3) =
    ns_ti_cf (\y. G(pastecart x y)) k`;;

let ns_ti_as = new_definition
 `ns_ti_as (G:real^(3,2)finite_sum->real^N) (k:real^2) (x:real^3) =
    ns_ti_sf (\y. G(pastecart x y)) k`;;

let ns_ti_term = new_definition
 `ns_ti_term (G:real^(3,2)finite_sum->real^N) (k:real^2) (p:real^(3,2)finite_sum) =
    inv(&2 * pi * (ns_vt dot k)) %
    (sin(&2 * pi * (k dot sndcart p)) % ns_ti_ac G k (fstcart p) -
     cos(&2 * pi * (k dot sndcart p)) % ns_ti_as G k (fstcart p))`;;

(* Shell sums of the terms, and the series (the torus inverse).              *)
let ns_ti_tsh = new_definition
 `ns_ti_tsh (G:real^(3,2)finite_sum->real^N) m (p:real^(3,2)finite_sum) =
    vsum (ns_ti_shell m) (\k. ns_ti_term G k p)`;;

let ns_ti_ser = new_definition
 `ns_ti_ser (G:real^(3,2)finite_sum->real^N) (p:real^(3,2)finite_sum) =
    infsum (from 0) (\m. ns_ti_tsh G m p)`;;

(* ------------------------------------------------------------------------- *)
(* The fibre coefficients as functions of the slow point.                    *)
(* ------------------------------------------------------------------------- *)

let NS_TI_AC_SMOOTH = prove
 (`!(G:real^(3,2)finite_sum->real^N) k.
     smooth_map_on (:real^(3,2)finite_sum) G
     ==> smooth_map_on (:real^3) (ns_ti_ac G k) /\
         smooth_map_on (:real^3) (ns_ti_as G k) /\
         (!i x. 1 <= i /\ i <= 3
                ==> partial_derivative i (ns_ti_ac G k) x =
                    ns_ti_ac (partial_derivative i G) k x /\
                    partial_derivative i (ns_ti_as G k) x =
                    ns_ti_as (partial_derivative i G) k x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_ti_ac (G:real^(3,2)finite_sum->real^N) k =
                (\x. ns_ti_cf (\y. G(pastecart x y)) k) /\
                ns_ti_as G k = (\x. ns_ti_sf (\y. G(pastecart x y)) k)`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_ti_ac; ns_ti_as]; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_TI_COEF_SMOOTH; ns_ti_ac; ns_ti_as]);;

(* Torus derivatives of G multiply the coefficients (integration by parts).   *)
let NS_TI_AC_TORUS_PD = prove
 (`!(G:real^(3,2)finite_sum->real^N) k j x.
     smooth_map_on (:real^(3,2)finite_sum) G /\ ns_zper G /\ ns_zvec k /\
     1 <= j /\ j <= 2
     ==> ns_ti_ac (partial_derivative (j + 3) G) k x =
         (&2 * pi * k$j) % ns_ti_as G k x /\
         ns_ti_as (partial_derivative (j + 3) G) k x =
         --(&2 * pi * k$j) % ns_ti_ac G k x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ns_ti_ac; ns_ti_as] THEN
  SUBGOAL_THEN
   `(\y. partial_derivative (j + 3) (G:real^(3,2)finite_sum->real^N) (pastecart x y)) =
    partial_derivative j (\y. G(pastecart x y))`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_TI_PD_FIBRE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_TI_CF_PARTIAL THEN ASM_SIMP_TAC[NS_TI_ZPER_FIBRE] THEN
  CONJ_TAC THENL [ALL_TAC; ASM_ARITH_TAC] THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP NS_TI_SMOOTH_SLOTS) THEN
  SIMP_TAC[smooth_map_on]);;

(* ------------------------------------------------------------------------- *)
(* Derivatives of the terms.                                                 *)
(* ------------------------------------------------------------------------- *)

let NS_TI_HAS_DERIVATIVE_FST = prove
 (`!(A:real^3->real^N) p.
     A differentiable (at (fstcart p))
     ==> ((\p:real^(3,2)finite_sum. A(fstcart p)) has_derivative
          (\h. frechet_derivative A (at (fstcart p)) (fstcart h))) (at p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\p:real^(3,2)finite_sum. (A:real^3->real^N)(fstcart p)) = A o fstcart /\
                (\h:real^(3,2)finite_sum. frechet_derivative (A:real^3->real^N)
                   (at (fstcart (p:real^(3,2)finite_sum))) (fstcart h)) =
                frechet_derivative A (at (fstcart p)) o fstcart`
  (fun th -> REWRITE_TAC[th]) THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC DIFF_CHAIN_AT THEN
  ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS] THEN
  MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN REWRITE_TAC[LINEAR_FSTCART]);;

let NS_TI_TERM_HAS_DERIVATIVE = prove
 (`!(G:real^(3,2)finite_sum->real^N) k p.
     smooth_map_on (:real^(3,2)finite_sum) G
     ==> (ns_ti_term G k has_derivative
          (\h. inv(&2 * pi * (ns_vt dot k)) %
               ((sin(&2 * pi * (k dot sndcart p)) %
                   frechet_derivative (ns_ti_ac G k) (at (fstcart p)) (fstcart h) +
                 (cos(&2 * pi * (k dot sndcart p)) * (&2 * pi * (k dot sndcart h))) %
                   ns_ti_ac G k (fstcart p)) -
                (cos(&2 * pi * (k dot sndcart p)) %
                   frechet_derivative (ns_ti_as G k) (at (fstcart p)) (fstcart h) +
                 (--sin(&2 * pi * (k dot sndcart p)) * (&2 * pi * (k dot sndcart h))) %
                   ns_ti_as G k (fstcart p))))) (at p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `k:real^2` o MATCH_MP NS_TI_AC_SMOOTH) THEN
  SUBGOAL_THEN `ns_ti_ac (G:real^(3,2)finite_sum->real^N) k differentiable at (fstcart (p:real^(3,2)finite_sum)) /\
                ns_ti_as G k differentiable at (fstcart p)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `(:real^3)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_ti_term (G:real^(3,2)finite_sum->real^N) k =
     (\p. inv(&2 * pi * (ns_vt dot k)) %
          ((\p. sin(&2 * pi * (pastecart (vec 0:real^3) k dot p)) %
                ns_ti_ac G k (fstcart p)) p -
           (\p. cos(&2 * pi * (pastecart (vec 0:real^3) k dot p)) %
                ns_ti_as G k (fstcart p)) p))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_ti_term; NS_TI_PHASE_SLOT]; ALL_TAC] THEN
  REWRITE_TAC[NS_TI_PHASE_SLOT] THEN
  MATCH_MP_TAC HAS_DERIVATIVE_CMUL THEN MATCH_MP_TAC HAS_DERIVATIVE_SUB THEN
  CONJ_TAC THEN MATCH_MP_TAC HAS_DERIVATIVE_MUL_AT THEN
  ASM_SIMP_TAC[NS_TI_HAS_DERIVATIVE_FST] THEN REWRITE_TAC[o_DEF] THEN
  REWRITE_TAC[LIFT_CMUL; GSYM REAL_MUL_ASSOC] THEN
  REWRITE_TAC[REAL_ARITH `--a * b = --(a * b)`] THEN
  REWRITE_TAC[GSYM LIFT_CMUL; ETA_AX] THEN
  REWRITE_TAC[NS_TI_HAS_DERIVATIVE_LIFT_SIN; NS_TI_HAS_DERIVATIVE_LIFT_COS]);;

let NS_TI_TERM_PD = prove
 (`!(G:real^(3,2)finite_sum->real^N) k i p.
     smooth_map_on (:real^(3,2)finite_sum) G /\ ns_zper G /\ ns_zvec k /\
     1 <= i /\ i <= 5
     ==> partial_derivative i (ns_ti_term G k) p =
         ns_ti_term (partial_derivative i G) k p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `k:real^2` o MATCH_MP NS_TI_AC_SMOOTH) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`k:real^2`; `p:real^(3,2)finite_sum`] o
    MATCH_MP NS_TI_TERM_HAS_DERIVATIVE) THEN
  DISCH_THEN(SUBST1_TAC o SPEC `i:num` o
    MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE) THEN
  REWRITE_TAC[ns_ti_term] THEN AP_TERM_TAC THEN
  ASM_CASES_TAC `i <= 3` THENL
   [MP_TAC(SPEC `i:num` (CONJUNCT1 NS_TI_BASIS_SLOTS)) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; DOT_RZERO; REAL_MUL_RZERO] THEN
    REWRITE_TAC[GSYM partial_derivative] THEN
    ASM_SIMP_TAC[] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?j. 1 <= j /\ j <= 2 /\ i = j + 3` STRIP_ASSUME_TAC THENL
   [EXISTS_TAC `i - 3` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  MP_TAC(SPEC `j:num` (CONJUNCT2 NS_TI_BASIS_SLOTS)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
  ASM_SIMP_TAC[DOT_BASIS; DIMINDEX_2] THEN
  SUBGOAL_THEN
   `frechet_derivative (ns_ti_ac (G:real^(3,2)finite_sum->real^N) k)
       (at (fstcart (p:real^(3,2)finite_sum))) (vec 0) = vec 0 /\
    frechet_derivative (ns_ti_as G k) (at (fstcart p)) (vec 0) = vec 0`
  (fun th -> REWRITE_TAC[th]) THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC(ISPEC `frechet_derivative (ns_ti_ac (G:real^(3,2)finite_sum->real^N) k)
                           (at (fstcart (p:real^(3,2)finite_sum)))` LINEAR_0);
      MATCH_MP_TAC(ISPEC `frechet_derivative (ns_ti_as (G:real^(3,2)finite_sum->real^N) k)
                           (at (fstcart (p:real^(3,2)finite_sum)))` LINEAR_0)] THEN
    MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^3)` THEN
    ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_TI_AC_TORUS_PD] THEN VECTOR_ARITH_TAC);;

let NS_TI_TERM_SMOOTH = prove
 (`!(G:real^(3,2)finite_sum->real^N) k.
     smooth_map_on (:real^(3,2)finite_sum) G
     ==> smooth_map_on (:real^(3,2)finite_sum) (ns_ti_term G k)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o SPEC `k:real^2` o MATCH_MP NS_TI_AC_SMOOTH) THEN
  SUBGOAL_THEN `ns_ti_term (G:real^(3,2)finite_sum->real^N) k =
     (\p. inv(&2 * pi * (ns_vt dot k)) %
          (drop(lift(sin(&2 * pi * (pastecart (vec 0:real^3) k dot p)))) %
             (ns_ti_ac G k o fstcart) p -
           drop(lift(cos(&2 * pi * (pastecart (vec 0:real^3) k dot p)))) %
             (ns_ti_as G k o fstcart) p))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_ti_term; NS_TI_PHASE_SLOT; LIFT_DROP; o_THM];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN REWRITE_TAC[OPEN_UNIV] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN REWRITE_TAC[OPEN_UNIV] THEN
  CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
  REWRITE_TAC[OPEN_UNIV; NS_TI_SMOOTH_LIFT_COS_SIN; ETA_AX] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^3)` THEN
  ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN
  MP_TAC(ISPECL [`(:real^(3,2)finite_sum)`; `\x:real^(3,2)finite_sum. x`]
    SMOOTH_MAP_ON_FSTCART_OPEN) THEN
  REWRITE_TAC[OPEN_UNIV; SMOOTH_MAP_ON_ID; o_DEF; ETA_AX]);;

let NS_TI_TERM_ITERATED = prove
 (`!l (G:real^(3,2)finite_sum->real^N) k.
     ALL (\i. 1 <= i /\ i <= 5) l /\
     smooth_map_on (:real^(3,2)finite_sum) G /\ ns_zper G /\ ns_zvec k
     ==> iterated_partial l (ns_ti_term G k) = ns_ti_term (iterated_partial l G) k`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial; ALL] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`G:real^(3,2)finite_sum->real^N`; `k:real^2`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN MATCH_MP_TAC NS_TI_TERM_PD THEN
  ASM_SIMP_TAC[NS_TI_SMOOTH_ITERATED; NS_TI_ZPER_ITERATED]);;

let NS_TI_TERM_0 = prove
 (`!(G:real^(3,2)finite_sum->real^N) p. ns_ti_term G (vec 0) p = vec 0`,
  REWRITE_TAC[ns_ti_term; DOT_RZERO; REAL_MUL_RZERO; REAL_INV_0; VECTOR_MUL_LZERO]);;

let NS_TI_TERM_NORM = prove
 (`!(G:real^(3,2)finite_sum->real^N) k p.
     norm(ns_ti_term G k p) <=
     abs(inv(&2 * pi * (ns_vt dot k))) *
     (norm(ns_ti_ac G k (fstcart p)) + norm(ns_ti_as G k (fstcart p)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_ti_term; NORM_MUL] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(a:real^N) <= x /\ norm(b:real^N) <= y ==> norm(a - b) <= x + y`) THEN
  REWRITE_TAC[NORM_MUL] THEN CONJ_TAC THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE; COS_BOUND; SIN_BOUND]);;

print_string "NS_TORUS_INV_F8_LOADED\n";;

(* ========================================================================= *)
(* Fragment f9: bounds for the shell sums of the terms (four torus           *)
(* derivatives and the Diophantine bound give a summable 1/m^2 bound) and    *)
(* smoothness of the series ns_ti_ser with termwise derivatives.             *)
(* ========================================================================= *)

(* The divisor bound on a shell.                                             *)
let NS_TI_INV_SYMBOL_SHELL = prove
 (`!m k:real^2. 1 <= m /\ k IN ns_ti_shell m
                ==> abs(inv(&2 * pi * (ns_vt dot k))) <= &3 * &m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_zvec(k:real^2) /\ ~(k = vec 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_TI_SHELL_ZVEC; NS_TI_SHELL_0; NS_TI_SHELL_UNIQUE;
                  ARITH_RULE `1 <= m ==> ~(m = 0)`];
    ALL_TAC] THEN
  MP_TAC(SPEC `k:real^2` NS_TI_DIOPHANTINE) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT1) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`m:num`; `k:real^2`] NS_TI_SHELL_NORM) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= &m` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&6 <= &2 * pi` ASSUME_TAC THENL
   [MP_TAC PI_APPROX_32 THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPEC `k:real^2` NORM_POS_LE) THEN DISCH_TAC THEN
  ABBREV_TAC `d = abs(ns_vt dot k)` THEN
  SUBGOAL_THEN `&1 / &6 / (&1 + &2 * &m) <= d` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 / &6 / (&1 + norm(k:real^2))` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[real_div] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `inv(&3 * &m) <= &2 * pi * d` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `inv(&1 + &2 * &m)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&6 * d` THEN CONJ_TAC THENL
     [MP_TAC(REAL_ARITH `&0 < &1 + &2 * &m <=> &0 < &1 + &2 * &m`) THEN
      UNDISCH_TAC `&1 / &6 / (&1 + &2 * &m) <= d` THEN
      SUBGOAL_THEN `&1 / &6 / (&1 + &2 * &m) = inv(&1 + &2 * &m) / &6` SUBST1_TAC THENL
       [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
      SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&0 < &6`] THEN REAL_ARITH_TAC;
      REWRITE_TAC[REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN EXPAND_TAC "d" THEN
      ASM_REWRITE_TAC[REAL_ABS_POS]];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_INV; REAL_ABS_MUL; REAL_ABS_NUM; REAL_ABS_PI] THEN
  ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[REAL_LT_INV_EQ] THEN
  ASM_REAL_ARITH_TAC);;

(* A term on the shell m >= 1 is controlled by four torus derivatives.       *)
let NS_TI_TERM_SHELL_BOUND = prove
 (`!(G:real^(3,2)finite_sum->real^N) m k p B.
     smooth_map_on (:real^(3,2)finite_sum) G /\ ns_zper G /\
     1 <= m /\ k IN ns_ti_shell m /\
     (!j q. (j = 1 \/ j = 2) /\ fstcart q = fstcart p
            ==> norm(iterated_partial (REPLICATE 4 (j + 3)) G q) <= B)
     ==> norm(ns_ti_term G k p) <= (&3 * &m) * ((&2 * B) / (&2 * pi * &m) pow 4)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `j:num` (CONJUNCTS_THEN ASSUME_TAC) o
    MATCH_MP NS_TI_SHELL_COORD) THEN
  SUBGOAL_THEN `ns_zvec(k:real^2)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_TI_SHELL_ZVEC]; ALL_TAC] THEN
  SUBGOAL_THEN `1 <= j /\ j <= 2` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`4`; `\y. (G:real^(3,2)finite_sum->real^N)(pastecart (fstcart (p:real^(3,2)finite_sum)) y)`;
                 `k:real^2`; `j:num`; `B:real`] NS_TI_COEFF_DECAY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP NS_TI_SMOOTH_SLOTS) THEN
      SIMP_TAC[smooth_map_on];
      ASM_SIMP_TAC[NS_TI_ZPER_FIBRE];
      ASM_SIMP_TAC[NS_TI_ITERATED_FIBRE] THEN REPEAT STRIP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[FSTCART_PASTECART]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM ns_ti_ac; GSYM ns_ti_as] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (&2 * pi * &m) pow 4` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN MATCH_MP_TAC REAL_LT_MUL THEN
    REWRITE_TAC[REAL_OF_NUM_LT; ARITH] THEN MATCH_MP_TAC REAL_LT_MUL THEN
    REWRITE_TAC[PI_POS; REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `abs(inv(&2 * pi * (ns_vt dot k))) *
              (norm(ns_ti_ac (G:real^(3,2)finite_sum->real^N) k (fstcart (p:real^(3,2)finite_sum))) +
               norm(ns_ti_as G k (fstcart p)))` THEN
  REWRITE_TAC[NS_TI_TERM_NORM] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_SIMP_TAC[NS_TI_INV_SYMBOL_SHELL; REAL_ABS_POS] THEN
  SIMP_TAC[NORM_POS_LE; REAL_LE_ADD] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC);;

let NS_TI_TSH_0 = prove
 (`!(G:real^(3,2)finite_sum->real^N) p. ns_ti_tsh G 0 p = vec 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_ti_tsh] THEN
  SUBGOAL_THEN `ns_ti_shell 0 = {vec 0:real^2}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_SING; NS_TI_SHELL_0]; ALL_TAC] THEN
  REWRITE_TAC[VSUM_SING; NS_TI_TERM_0]);;

(* The shell sums decay like 1/m^2, uniformly in m (also at m = 0).          *)
let NS_TI_TSH_BOUND = prove
 (`!(G:real^(3,2)finite_sum->real^N) m p B.
     smooth_map_on (:real^(3,2)finite_sum) G /\ ns_zper G /\
     (!j q. (j = 1 \/ j = 2) /\ fstcart q = fstcart p
            ==> norm(iterated_partial (REPLICATE 4 (j + 3)) G q) <= B)
     ==> norm(ns_ti_tsh G m p) <= B * inv(&m pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_CASES_TAC `m = 0` THENL
   [ASM_REWRITE_TAC[NS_TI_TSH_0; NORM_0] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_POW_2; REAL_MUL_LZERO; REAL_INV_0;
                                              REAL_MUL_RZERO; REAL_LE_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `1 <= m` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= B` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `norm(iterated_partial (REPLICATE 4 (1 + 3))
                       (G:real^(3,2)finite_sum->real^N) p)` THEN
    REWRITE_TAC[NORM_POS_LE] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_ti_tsh] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&(CARD(ns_ti_shell m)) * ((&3 * &m) * ((&2 * B) / (&2 * pi * &m) pow 4))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_NORM_BOUND THEN REWRITE_TAC[NS_TI_SHELL_FINITE] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_TI_TERM_SHELL_BOUND THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPEC `m:num` NS_TI_SHELL_CARD) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= &m` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&6 <= &2 * pi` ASSUME_TAC THENL
   [MP_TAC PI_APPROX_32 THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1296 <= (&2 * pi) pow 4` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&6) pow 4` THEN CONJ_TAC THENL
     [CONV_TAC REAL_RAT_REDUCE_CONV;
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&2 * pi * &m) pow 4 = (&2 * pi) pow 4 * &m pow 4` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `q = (&2 * pi) pow 4` THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&12 * &m) * ((&3 * &m) * ((&2 * B) / (q * &m pow 4)))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&12 * &m) * ((&3 * &m) * ((&2 * B) / (q * &m pow 4))) =
                (&72 / q) * (B * inv(&m pow 2))` SUBST1_TAC THENL
   [SUBGOAL_THEN `~(q = &0) /\ ~(&m = &0)` MP_TAC THENL
     [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1296 <= q ==> &0 < q`] THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_LE_INV_EQ] THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Smoothness and termwise derivatives of the series.                        *)
(* ------------------------------------------------------------------------- *)

let NS_TI_TSH_SMOOTH = prove
 (`!(G:real^(3,2)finite_sum->real^N) m.
     smooth_map_on (:real^(3,2)finite_sum) G
     ==> smooth_map_on (:real^(3,2)finite_sum) (ns_ti_tsh G m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_ti_tsh (G:real^(3,2)finite_sum->real^N) m =
                (\p. vsum (ns_ti_shell m) (\k. ns_ti_term G k p))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_ti_tsh]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN
  ASM_SIMP_TAC[OPEN_UNIV; NS_TI_SHELL_FINITE; NS_TI_TERM_SMOOTH; ETA_AX]);;

let NS_TI_ITERATED_VSUM = prove
 (`!l (f:A->real^(3,2)finite_sum->real^N) s.
     FINITE s /\ (!a. a IN s ==> smooth_map_on (:real^(3,2)finite_sum) (f a))
     ==> iterated_partial l (\p. vsum s (\a. f a p)) =
         (\p. vsum s (\a. iterated_partial l (f a) p))`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial; ETA_AX] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`f:A->real^(3,2)finite_sum->real^N`; `s:A->bool`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN
  MP_TAC(ISPECL [`h:num`; `\a:A. iterated_partial t ((f:A->real^(3,2)finite_sum->real^N) a)`;
                 `s:A->bool`; `p:real^(3,2)finite_sum`] PARTIAL_DERIVATIVE_VSUM) THEN
  ASM_SIMP_TAC[NS_TI_SMOOTH_DIFF; NS_TI_SMOOTH_ITERATED; ETA_AX]);;

let NS_TI_TSH_ITERATED = prove
 (`!l (G:real^(3,2)finite_sum->real^N) m.
     ALL (\i. 1 <= i /\ i <= 5) l /\
     smooth_map_on (:real^(3,2)finite_sum) G /\ ns_zper G
     ==> iterated_partial l (ns_ti_tsh G m) = ns_ti_tsh (iterated_partial l G) m`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_ti_tsh (G:real^(3,2)finite_sum->real^N) m =
                (\p. vsum (ns_ti_shell m) (\k. ns_ti_term G k p))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_ti_tsh]; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_TI_ITERATED_VSUM; NS_TI_SHELL_FINITE; NS_TI_TERM_SMOOTH; ETA_AX] THEN
  REWRITE_TAC[FUN_EQ_THM; ns_ti_tsh] THEN GEN_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:real^2` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`l:num list`; `G:real^(3,2)finite_sum->real^N`; `k:real^2`]
    NS_TI_TERM_ITERATED) THEN
  ASM_MESON_TAC[NS_TI_SHELL_ZVEC]);;

let NS_TI_SER_SMOOTH = prove
 (`!G:real^(3,2)finite_sum->real^N.
     smooth_map_on (:real^(3,2)finite_sum) G /\ ns_zper G
     ==> smooth_map_on (:real^(3,2)finite_sum) (ns_ti_ser G) /\
         !l p. ALL (\i. 1 <= i /\ i <= 5) l
               ==> ((\m. ns_ti_tsh (iterated_partial l G) m p) sums
                    iterated_partial l (ns_ti_ser G) p) (from 0)`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!p0:real^(3,2)finite_sum.
      smooth_map_on (ball(fstcart p0,&1) PCROSS (:real^2)) (ns_ti_ser G) /\
      !l. ALL (\i. 1 <= i /\ i <= 5) l
          ==> ((\m. ns_ti_tsh (iterated_partial l (G:real^(3,2)finite_sum->real^N)) m p0)
               sums iterated_partial l (ns_ti_ser G) p0) (from 0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `p0:real^(3,2)finite_sum` THEN
    MP_TAC(ISPECL [`ball(fstcart(p0:real^(3,2)finite_sum),&1) PCROSS (:real^2)`;
                   `ns_ti_tsh (G:real^(3,2)finite_sum->real^N)`] SMOOTH_MAP_ON_SERIES) THEN
    REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_2; DIMINDEX_3; ARITH] THEN
    SIMP_TAC[OPEN_PCROSS; OPEN_BALL; OPEN_UNIV] THEN
    SUBGOAL_THEN `(\x. infsum (from 0) (\n. ns_ti_tsh (G:real^(3,2)finite_sum->real^N) n x)) =
                  ns_ti_ser G` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_ti_ser]; ALL_TAC] THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
        EXISTS_TAC `(:real^(3,2)finite_sum)` THEN
        ASM_SIMP_TAC[SUBSET_UNIV; NS_TI_TSH_SMOOTH];
        ALL_TAC] THEN
      X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
      SUBGOAL_THEN
       `?M. !j q. (j = 1 \/ j = 2) /\ fstcart q IN cball(fstcart(p0:real^(3,2)finite_sum),&1)
                  ==> norm(iterated_partial (REPLICATE 4 (j + 3))
                             (iterated_partial l (G:real^(3,2)finite_sum->real^N)) q) <= M`
      STRIP_ASSUME_TAC THENL
       [MP_TAC(ISPECL [`iterated_partial (REPLICATE 4 (1 + 3))
                          (iterated_partial l (G:real^(3,2)finite_sum->real^N))`;
                       `fstcart(p0:real^(3,2)finite_sum)`; `&1`] NS_TI_ZPER_BOUND) THEN
        MP_TAC(ISPECL [`iterated_partial (REPLICATE 4 (2 + 3))
                          (iterated_partial l (G:real^(3,2)finite_sum->real^N))`;
                       `fstcart(p0:real^(3,2)finite_sum)`; `&1`] NS_TI_ZPER_BOUND) THEN
        ASM_SIMP_TAC[NS_TI_ZPER_ITERATED; NS_TI_SMOOTH_ITERATED;
                     SMOOTH_MAP_ON_CONTINUOUS_ON] THEN
        DISCH_THEN(X_CHOOSE_TAC `M2:real`) THEN DISCH_THEN(X_CHOOSE_TAC `M1:real`) THEN
        EXISTS_TAC `max M1 M2` THEN REPEAT GEN_TAC THEN
        DISCH_THEN(CONJUNCTS_THEN2 DISJ_CASES_TAC ASSUME_TAC) THEN
        FIRST_X_ASSUM SUBST1_TAC THEN
        MATCH_MP_TAC(REAL_ARITH `x <= a \/ x <= b ==> x <= max a b`) THEN
        ASM_MESON_TAC[];
        ALL_TAC] THEN
      MAP_EVERY EXISTS_TAC [`\n. M * inv(&n pow 2)`; `0`] THEN CONJ_TAC THENL
       [MP_TAC(SPECL [`0`; `2`] REAL_SUMMABLE_ZETA_INTEGER) THEN
        REWRITE_TAC[REAL_SUMMABLE; o_DEF; LE_REFL] THEN
        DISCH_THEN(MP_TAC o SPEC `M:real` o MATCH_MP SUMMABLE_CMUL) THEN
        REWRITE_TAC[LIFT_CMUL];
        ALL_TAC] THEN
      MAP_EVERY X_GEN_TAC [`n:num`; `x:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
      ASM_SIMP_TAC[NS_TI_TSH_ITERATED] THEN MATCH_MP_TAC NS_TI_TSH_BOUND THEN
      ASM_SIMP_TAC[NS_TI_ZPER_ITERATED; NS_TI_SMOOTH_ITERATED] THEN
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(x:real^(3,2)finite_sum) IN ball(fstcart(p0:real^(3,2)finite_sum),&1) PCROSS (:real^2)` THEN
      REWRITE_TAC[NS_TI_IN_PCROSS; IN_UNIV] THEN
      MESON_TAC[SUBSET; BALL_SUBSET_CBALL];
      ALL_TAC] THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN
     `(\m. ns_ti_tsh (iterated_partial l (G:real^(3,2)finite_sum->real^N)) m p0) =
      (\m. iterated_partial l (ns_ti_tsh G m) p0)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN ASM_SIMP_TAC[NS_TI_TSH_ITERATED];
      ALL_TAC] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[NS_TI_IN_PCROSS; IN_UNIV; CENTRE_IN_BALL; REAL_LT_01];
    ALL_TAC] THEN
  ASM_SIMP_TAC[] THEN REWRITE_TAC[SMOOTH_MAP_ON_OPEN_UNIV] THEN GEN_TAC THEN
  SIMP_TAC[CONTINUOUSLY_DIFFERENTIABLE_LOCAL_OPEN; OPEN_UNIV; IN_UNIV; SUBSET_UNIV] THEN
  X_GEN_TAC `p0:real^(3,2)finite_sum` THEN
  EXISTS_TAC `ball(fstcart(p0:real^(3,2)finite_sum),&1) PCROSS (:real^2)` THEN
  SIMP_TAC[OPEN_PCROSS; OPEN_BALL; OPEN_UNIV] THEN CONJ_TAC THENL
   [REWRITE_TAC[NS_TI_IN_PCROSS; IN_UNIV; CENTRE_IN_BALL; REAL_LT_01];
    ASM_MESON_TAC[smooth_map_on]]);;

print_string "NS_TORUS_INV_F9_LOADED\n";;

(* ========================================================================= *)
(* Fragment f10: the torus inverse.  The series ns_ti_ser F0 is periodic,    *)
(* has zero fibre means and solves v_t . d_y u = F0 fibrewise; the solution  *)
(* is unique among smooth periodic zero-mean maps, so ns_tinv F0 is the      *)
(* series; finally NS_TI_INVERSE (Lemma 8.6, (8.19)) with a loss             *)
(* of four derivatives.                                                      *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Periodicity and fibre means of the series.                                *)
(* ------------------------------------------------------------------------- *)

let NS_TI_TERM_ZPER = prove
 (`!(G:real^(3,2)finite_sum->real^N) k. ns_zvec k ==> ns_zper (ns_ti_term G k)`,
  SIMP_TAC[ns_zper; ns_ti_term; ns_tshift; FSTCART_PASTECART; SNDCART_PASTECART;
           NS_TI_COS_SIN_PER]);;

let NS_TI_SER_ZPER = prove
 (`!G:real^(3,2)finite_sum->real^N. ns_zper (ns_ti_ser G)`,
  GEN_TAC THEN REWRITE_TAC[ns_zper; ns_ti_ser; ns_ti_tsh] THEN REPEAT STRIP_TAC THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `m:num` THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:real^2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`G:real^(3,2)finite_sum->real^N`; `k:real^2`] NS_TI_TERM_ZPER) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[NS_TI_SHELL_ZVEC]; ALL_TAC] THEN
  REWRITE_TAC[ns_zper] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let NS_TI_INT_TERM = prove
 (`!(G:real^(3,2)finite_sum->real^N) k x.
     ns_zvec k
     ==> integral (interval[vec 0,vec 1]) (\y. ns_ti_term G k (pastecart x y)) = vec 0`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `k:real^2 = vec 0` THENL
   [ASM_REWRITE_TAC[NS_TI_TERM_0; INTEGRAL_0]; ALL_TAC] THEN
  REWRITE_TAC[ns_ti_term; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  SUBGOAL_THEN
   `!c:real^2->real (A:real^N).
       (\y. lift(c y)) continuous_on (:real^2)
       ==> (\y. c y % A) integrable_on interval[vec 0,vec 1]`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_TI_CONT_INTEGRABLE THEN
    MATCH_MP_TAC CONTINUOUS_ON_MUL THEN ASM_REWRITE_TAC[o_DEF; CONTINUOUS_ON_CONST];
    ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRAL_CMUL; INTEGRABLE_SUB; INTEGRAL_SUB; NS_TI_CONT_LIFT_COS_SIN] THEN
  ASM_SIMP_TAC[NS_TI_INTEGRAL_REAL_MUL; NS_TI_CONT_INTEGRABLE; NS_TI_CONT_LIFT_COS_SIN] THEN
  ASM_SIMP_TAC[NS_TI_INT_MODE; DROP_VEC; VECTOR_MUL_LZERO; VECTOR_SUB_REFL;
               VECTOR_MUL_RZERO]);;

let NS_TI_SER_MEAN = prove
 (`!G:real^(3,2)finite_sum->real^N.
     smooth_map_on (:real^(3,2)finite_sum) G /\ ns_zper G
     ==> !x. integral (interval[vec 0,vec 1]) (\y. ns_ti_ser G (pastecart x y)) = vec 0`,
  GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:real^3` THEN
  SUBGOAL_THEN
   `?M. !j q. (j = 1 \/ j = 2) /\ fstcart q = x
              ==> norm(iterated_partial (REPLICATE 4 (j + 3))
                         (G:real^(3,2)finite_sum->real^N) q) <= M`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ISPECL [`iterated_partial (REPLICATE 4 (1 + 3)) (G:real^(3,2)finite_sum->real^N)`;
                   `x:real^3`; `&1`] NS_TI_ZPER_BOUND) THEN
    MP_TAC(ISPECL [`iterated_partial (REPLICATE 4 (2 + 3)) (G:real^(3,2)finite_sum->real^N)`;
                   `x:real^3`; `&1`] NS_TI_ZPER_BOUND) THEN
    ASM_SIMP_TAC[NS_TI_ZPER_ITERATED; NS_TI_SMOOTH_ITERATED;
                 SMOOTH_MAP_ON_CONTINUOUS_ON] THEN
    DISCH_THEN(X_CHOOSE_TAC `M2:real`) THEN DISCH_THEN(X_CHOOSE_TAC `M1:real`) THEN
    EXISTS_TAC `max M1 M2` THEN REPEAT GEN_TAC THEN
    DISCH_THEN(CONJUNCTS_THEN2 (DISJ_CASES_THEN SUBST1_TAC) ASSUME_TAC) THEN
    MATCH_MP_TAC(REAL_ARITH `x <= a \/ x <= b ==> x <= max a b`) THENL
     [DISJ1_TAC; DISJ2_TAC] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[CENTRE_IN_CBALL; REAL_POS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\m y. ns_ti_tsh (G:real^(3,2)finite_sum->real^N) m (pastecart x y)`;
                 `\m. M * inv(&m pow 2)`] NS_TI_MTEST) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
      MP_TAC(ISPEC `ns_ti_tsh (G:real^(3,2)finite_sum->real^N) m` NS_TI_SMOOTH_SLOTS) THEN
      ASM_SIMP_TAC[NS_TI_TSH_SMOOTH];
      MP_TAC(SPECL [`0`; `2`] REAL_SUMMABLE_ZETA_INTEGER) THEN
      REWRITE_TAC[REAL_SUMMABLE; o_DEF; LE_REFL] THEN
      DISCH_THEN(MP_TAC o SPEC `M:real` o MATCH_MP SUMMABLE_CMUL) THEN
      REWRITE_TAC[LIFT_CMUL];
      REPEAT GEN_TAC THEN MATCH_MP_TAC NS_TI_TSH_BOUND THEN
      ASM_REWRITE_TAC[FSTCART_PASTECART]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`vec 0:real^2`; `vec 1:real^2`] o
    CONJUNCT2 o CONJUNCT2 o CONJUNCT2) THEN
  REWRITE_TAC[GSYM ns_ti_ser] THEN
  SUBGOAL_THEN
   `!m. integral (interval[vec 0,vec 1])
          (\y. ns_ti_tsh (G:real^(3,2)finite_sum->real^N) m (pastecart x y)) = vec 0`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[ns_ti_tsh] THEN
    MP_TAC(BETA_RULE(ISPECL
      [`\(k:real^2) (y:real^2). ns_ti_term (G:real^(3,2)finite_sum->real^N) k (pastecart x y)`;
       `interval[vec 0:real^2,vec 1]`; `ns_ti_shell m`] INTEGRAL_VSUM)) THEN
    REWRITE_TAC[NS_TI_SHELL_FINITE] THEN ANTS_TAC THENL
     [X_GEN_TAC `k:real^2` THEN DISCH_TAC THEN MATCH_MP_TAC NS_TI_CONT_INTEGRABLE THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
      MP_TAC(ISPECL [`ns_ti_term (G:real^(3,2)finite_sum->real^N) k`] NS_TI_SMOOTH_SLOTS) THEN
      ASM_SIMP_TAC[NS_TI_TERM_SMOOTH];
      DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC VSUM_EQ_0 THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC NS_TI_INT_TERM THEN
      ASM_MESON_TAC[NS_TI_SHELL_ZVEC]];
    ALL_TAC] THEN
  MESON_TAC[SERIES_UNIQUE; SERIES_0]);;

(* ------------------------------------------------------------------------- *)
(* The equation: v_t . d_y applied to the series gives back F0.              *)
(* ------------------------------------------------------------------------- *)

let NS_TI_TSH_TORUS = prove
 (`!(F0:real^(3,2)finite_sum->real^N) m x y.
     smooth_map_on (:real^(3,2)finite_sum) F0 /\ ns_zper F0 /\ ns_ymean F0 x = vec 0
     ==> ns_vt$1 % ns_ti_tsh (partial_derivative 4 F0) m (pastecart x y) +
         ns_vt$2 % ns_ti_tsh (partial_derivative 5 F0) m (pastecart x y) =
         ns_ti_fsh (\y. F0(pastecart x y)) m y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ns_ti_tsh; ns_ti_fsh; GSYM VSUM_LMUL] THEN
  SIMP_TAC[GSYM VSUM_ADD; NS_TI_SHELL_FINITE] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:real^2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `ns_zvec(k:real^2)` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_TI_SHELL_ZVEC]; ALL_TAC] THEN
  REWRITE_TAC[ns_ti_term; ns_ti_mode; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  MP_TAC(CONV_RULE NUM_REDUCE_CONV (ISPECL
    [`F0:real^(3,2)finite_sum->real^N`; `k:real^2`; `1`; `x:real^3`] NS_TI_AC_TORUS_PD)) THEN
  MP_TAC(CONV_RULE NUM_REDUCE_CONV (ISPECL
    [`F0:real^(3,2)finite_sum->real^N`; `k:real^2`; `2`; `x:real^3`] NS_TI_AC_TORUS_PD)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[GSYM ns_ti_ac; GSYM ns_ti_as] THEN
  ASM_CASES_TAC `k:real^2 = vec 0` THENL
   [ASM_REWRITE_TAC[DOT_RZERO; DOT_LZERO; REAL_MUL_RZERO; REAL_INV_0; VECTOR_MUL_LZERO;
                    VECTOR_MUL_RZERO; VECTOR_ADD_RID; COS_0; SIN_0; VECTOR_MUL_LID] THEN
    UNDISCH_TAC `ns_ymean (F0:real^(3,2)finite_sum->real^N) x = vec 0` THEN
    REWRITE_TAC[ns_ymean; ns_ti_ac; ns_ti_cf; DOT_LZERO; REAL_MUL_RZERO; COS_0;
                VECTOR_MUL_LID; ETA_AX] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ns_vt dot (k:real^2) = &0)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_TI_VT_DOT_NZ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(&2 * pi * (ns_vt dot k) = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_ENTIRE; PI_NZ; REAL_OF_NUM_EQ; ARITH_EQ]; ALL_TAC] THEN
  ABBREV_TAC `c = inv(&2 * pi * (ns_vt dot k))` THEN
  SUBGOAL_THEN
   `ns_vt$1 * c * (&2 * pi * (k:real^2)$1) + ns_vt$2 * c * (&2 * pi * k$2) = &1`
  ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN
    SUBGOAL_THEN
     `ns_vt$1 * inv(&2 * pi * (ns_vt dot k)) * (&2 * pi * (k:real^2)$1) +
      ns_vt$2 * inv(&2 * pi * (ns_vt dot k)) * (&2 * pi * k$2) =
      inv(&2 * pi * (ns_vt dot k)) * (&2 * pi * (ns_vt dot k))`
    SUBST1_TAC THENL [REWRITE_TAC[DOT_2] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_MUL_LINV THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP (REAL_ARITH
   `a * c * b + d * c * e = &1 ==> a * c * b + d * c * e = &1`)) THEN
  ABBREV_TAC `s = sin(&2 * pi * ((k:real^2) dot y))` THEN
  ABBREV_TAC `co = cos(&2 * pi * ((k:real^2) dot y))` THEN
  ABBREV_TAC `aa = ns_ti_ac (F0:real^(3,2)finite_sum->real^N) k x` THEN
  ABBREV_TAC `bb = ns_ti_as (F0:real^(3,2)finite_sum->real^N) k x` THEN
  ABBREV_TAC `v1 = ns_vt$1` THEN ABBREV_TAC `v2 = ns_vt$2` THEN
  ABBREV_TAC `k1 = (k:real^2)$1` THEN ABBREV_TAC `k2 = (k:real^2)$2` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `v1 % (c % (s % ((&2 * pi * k1) % bb) - co % (--(&2 * pi * k1) % aa))) +
    v2 % (c % (s % ((&2 * pi * k2) % bb) - co % (--(&2 * pi * k2) % aa))) =
    (v1 * c * (&2 * pi * k1) + v2 * c * (&2 * pi * k2)) % (co % aa + s % (bb:real^N))`
  SUBST1_TAC THENL [VECTOR_ARITH_TAC; ASM_REWRITE_TAC[VECTOR_MUL_LID]]);;

let NS_TI_SER_EQUATION = prove
 (`!F0:real^(3,2)finite_sum->real^N.
     smooth_map_on (:real^(3,2)finite_sum) F0 /\ ns_zper F0 /\
     (!x. ns_ymean F0 x = vec 0)
     ==> !x y. ns_vt$1 % partial_derivative 1 (\y. ns_ti_ser F0 (pastecart x y)) y +
               ns_vt$2 % partial_derivative 2 (\y. ns_ti_ser F0 (pastecart x y)) y =
               F0(pastecart x y)`,
  GEN_TAC THEN STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`x:real^3`; `y:real^2`] THEN
  MP_TAC(ISPEC `F0:real^(3,2)finite_sum->real^N` NS_TI_SER_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_ti_ser (F0:real^(3,2)finite_sum->real^N)`; `x:real^3`; `1`]
    NS_TI_PD_FIBRE) THEN
  MP_TAC(ISPECL [`ns_ti_ser (F0:real^(3,2)finite_sum->real^N)`; `x:real^3`; `2`]
    NS_TI_PD_FIBRE) THEN
  ASM_REWRITE_TAC[ARITH] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(MP_TAC o SPECL [`[4]`; `pastecart (x:real^3) (y:real^2)`]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`[5]`; `pastecart (x:real^3) (y:real^2)`]) THEN
  REWRITE_TAC[ALL; ARITH; iterated_partial] THEN
  DISCH_THEN(ASSUME_TAC o BETA_RULE o SPEC `ns_vt$2` o MATCH_MP SERIES_CMUL) THEN
  DISCH_THEN(ASSUME_TAC o BETA_RULE o SPEC `ns_vt$1` o MATCH_MP SERIES_CMUL) THEN
  MP_TAC(ISPECL [`\m. ns_vt$1 % ns_ti_tsh (partial_derivative 4 (F0:real^(3,2)finite_sum->real^N)) m (pastecart x y)`;
                 `ns_vt$1 % partial_derivative 4 (ns_ti_ser (F0:real^(3,2)finite_sum->real^N)) (pastecart x y)`;
                 `\m. ns_vt$2 % ns_ti_tsh (partial_derivative 5 (F0:real^(3,2)finite_sum->real^N)) m (pastecart x y)`;
                 `ns_vt$2 % partial_derivative 5 (ns_ti_ser (F0:real^(3,2)finite_sum->real^N)) (pastecart x y)`;
                 `from 0`] SERIES_ADD) THEN
  ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[NS_TI_TSH_TORUS] THEN DISCH_TAC THEN
  MATCH_MP_TAC SERIES_UNIQUE THEN
  MAP_EVERY EXISTS_TAC [`\m. ns_ti_fsh (\y. (F0:real^(3,2)finite_sum->real^N)(pastecart x y)) m y`;
                        `from 0`] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPEC `\y. (F0:real^(3,2)finite_sum->real^N)(pastecart x y)` NS_TI_FOURIER_SERIES) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_TI_ZPER_FIBRE] THEN
    MP_TAC(CONJUNCT1(MATCH_MP NS_TI_SMOOTH_SLOTS (ASSUME
      `smooth_map_on (:real^(3,2)finite_sum) (F0:real^(3,2)finite_sum->real^N)`))) THEN
    SIMP_TAC[smooth_map_on];
    SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Uniqueness of the smooth periodic zero-mean solution on a fibre.          *)
(* ------------------------------------------------------------------------- *)

let NS_TI_CF_LINEAR2 = prove
 (`!(f:real^2->real^N) g a b k.
     f continuous_on (:real^2) /\ g continuous_on (:real^2)
     ==> ns_ti_cf (\y. a % f y + b % g y) k = a % ns_ti_cf f k + b % ns_ti_cf g k /\
         ns_ti_sf (\y. a % f y + b % g y) k = a % ns_ti_sf f k + b % ns_ti_sf g k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_ti_cf; ns_ti_sf] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\y. cos(&2 * pi * (k dot y)) % (a % (f:real^2->real^N) y + b % g y)) =
      (\y. a % (cos(&2 * pi * (k dot y)) % f y) + b % (cos(&2 * pi * (k dot y)) % g y))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM] THEN VECTOR_ARITH_TAC; ALL_TAC];
    SUBGOAL_THEN
     `(\y. sin(&2 * pi * (k dot y)) % (a % (f:real^2->real^N) y + b % g y)) =
      (\y. a % (sin(&2 * pi * (k dot y)) % f y) + b % (sin(&2 * pi * (k dot y)) % g y))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM] THEN VECTOR_ARITH_TAC; ALL_TAC]] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) INTEGRAL_ADD o lhand o snd) THEN
  (ANTS_TAC THENL
    [CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_CMUL THEN MATCH_MP_TAC NS_TI_CONT_INTEGRABLE THEN
     ASM_SIMP_TAC[NS_TI_CONT_MODE_MUL];
     DISCH_THEN SUBST1_TAC]) THEN
  BINOP_TAC THEN MATCH_MP_TAC INTEGRAL_CMUL THEN MATCH_MP_TAC NS_TI_CONT_INTEGRABLE THEN
  ASM_SIMP_TAC[NS_TI_CONT_MODE_MUL]);;

(* A periodic zero-mean C^1 map annihilated by v_t . d_y has no Fourier      *)
(* coefficients (the divisors 2 pi v_t.k never vanish for k <> 0).            *)
let NS_TI_NULL_COEFFS = prove
 (`!d:real^2->real^N.
     continuously_differentiable 1 (:real^2) d /\ ns_ti_per d /\
     integral (interval[vec 0,vec 1]) d = vec 0 /\
     (!y. ns_vt$1 % partial_derivative 1 d y + ns_vt$2 % partial_derivative 2 d y = vec 0)
     ==> !k. ns_zvec k ==> ns_ti_cf d k = vec 0 /\ ns_ti_sf d k = vec 0`,
  GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `k:real^2` THEN DISCH_TAC THEN
  ASM_CASES_TAC `k:real^2 = vec 0` THENL
   [ASM_REWRITE_TAC[ns_ti_cf; ns_ti_sf; DOT_LZERO; REAL_MUL_RZERO; COS_0; SIN_0;
                    VECTOR_MUL_LID; VECTOR_MUL_LZERO; INTEGRAL_0; ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. partial_derivative j (d:real^2->real^N) continuous_on (:real^2)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_TI_CD_PARTIAL_CONTINUOUS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`partial_derivative 1 (d:real^2->real^N)`;
                 `partial_derivative 2 (d:real^2->real^N)`;
                 `ns_vt$1`; `ns_vt$2`; `k:real^2`] NS_TI_CF_LINEAR2) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `(\y. ns_vt$1 % partial_derivative 1 (d:real^2->real^N) y +
         ns_vt$2 % partial_derivative 2 d y) = (\y. vec 0)`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
  REWRITE_TAC[ns_ti_cf; ns_ti_sf; VECTOR_MUL_RZERO; INTEGRAL_0] THEN
  REWRITE_TAC[GSYM ns_ti_cf; GSYM ns_ti_sf; ETA_AX] THEN
  MP_TAC(ISPECL [`d:real^2->real^N`; `k:real^2`; `1`] NS_TI_CF_PARTIAL) THEN
  MP_TAC(ISPECL [`d:real^2->real^N`; `k:real^2`; `2`] NS_TI_CF_PARTIAL) THEN
  ASM_REWRITE_TAC[ARITH] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  REWRITE_TAC[VECTOR_MUL_ASSOC; GSYM VECTOR_ADD_RDISTRIB] THEN
  SUBGOAL_THEN
   `ns_vt$1 * &2 * pi * (k:real^2)$1 + ns_vt$2 * &2 * pi * k$2 =
    &2 * pi * (ns_vt dot k) /\
    ns_vt$1 * --(&2 * pi * (k:real^2)$1) + ns_vt$2 * --(&2 * pi * k$2) =
    --(&2 * pi * (ns_vt dot k))`
  (fun th -> REWRITE_TAC[th]) THENL [REWRITE_TAC[DOT_2] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(ns_vt dot (k:real^2) = &0)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_TI_VT_DOT_NZ THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(&2 * pi * (ns_vt dot k) = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_ENTIRE; PI_NZ; REAL_OF_NUM_EQ; ARITH_EQ]; ALL_TAC] THEN
  REWRITE_TAC[VECTOR_ARITH `vec 0:real^N = x <=> x = vec 0`] THEN
  ASM_REWRITE_TAC[VECTOR_MUL_EQ_0; REAL_NEG_EQ_0] THEN CONV_TAC TAUT);;

let NS_TI_UNIQUE = prove
 (`!(u:real^2->real^N) w g.
     smooth_map_on (:real^2) u /\ ns_ti_per u /\
     integral (interval[vec 0,vec 1]) u = vec 0 /\
     (!y. ns_vt$1 % partial_derivative 1 u y + ns_vt$2 % partial_derivative 2 u y = g y) /\
     smooth_map_on (:real^2) w /\ ns_ti_per w /\
     integral (interval[vec 0,vec 1]) w = vec 0 /\
     (!y. ns_vt$1 % partial_derivative 1 w y + ns_vt$2 % partial_derivative 2 w y = g y)
     ==> u = w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `d = \y. (u:real^2->real^N) y - w y` THEN
  SUBGOAL_THEN `smooth_map_on (:real^2) (d:real^2->real^N)` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN
    ASM_REWRITE_TAC[OPEN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `continuously_differentiable 1 (:real^2) (d:real^2->real^N) /\
                (d:real^2->real^N) continuous_on (:real^2)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `smooth_map_on (:real^2) (d:real^2->real^N)` THEN
      SIMP_TAC[smooth_map_on];
      MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_ti_per (d:real^2->real^N)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_ti_per] THEN EXPAND_TAC "d" THEN REPEAT STRIP_TAC THEN
    BETA_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[ns_ti_per]) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. partial_derivative j (d:real^2->real^N) =
                    (\y. partial_derivative j u y - partial_derivative j w y)`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "d" THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    MATCH_MP_TAC PARTIAL_DERIVATIVE_SUB THEN
    CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `(:real^2)` THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\y. ns_vt$1 % partial_derivative 1 (d:real^2->real^N) y +
         ns_vt$2 % partial_derivative 2 d y) = (\y. vec 0)`
  ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:real^2` THEN
    REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `y:real^2` o
      check (fun th -> can (find_term ((=) `g:real^2->real^N`)) (concl th)))) THEN
    VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. partial_derivative j (d:real^2->real^N) continuous_on (:real^2)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_TI_CD_PARTIAL_CONTINUOUS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. (d:real^2->real^N) y = vec 0` MP_TAC THENL
   [MATCH_MP_TAC NS_TI_COMPLETE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_TI_NULL_COEFFS THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [EXPAND_TAC "d" THEN
      ASM_SIMP_TAC[INTEGRAL_SUB; NS_TI_CONT_INTEGRABLE; SMOOTH_MAP_ON_CONTINUOUS_ON;
                   ETA_AX; VECTOR_SUB_REFL];
      UNDISCH_TAC
       `(\y. ns_vt$1 % partial_derivative 1 (d:real^2->real^N) y +
             ns_vt$2 % partial_derivative 2 d y) = (\y. vec 0)` THEN
      ASM_REWRITE_TAC[FUN_EQ_THM]];
    ALL_TAC] THEN
  EXPAND_TAC "d" THEN REWRITE_TAC[VECTOR_SUB_EQ; FUN_EQ_THM]);;

(* ------------------------------------------------------------------------- *)
(* Identification of ns_tinv with the series, and NS_TI_INVERSE.             *)
(* ------------------------------------------------------------------------- *)

let NS_TI_TINV_SER = prove
 (`!F0:real^(3,2)finite_sum->real^N.
     smooth_map_on (:real^(3,2)finite_sum) F0 /\ ns_zper F0 /\
     (!x. ns_ymean F0 x = vec 0)
     ==> ns_tinv F0 = ns_ti_ser F0`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `F0:real^(3,2)finite_sum->real^N` NS_TI_SER_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; ns_tinv] THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN
  ABBREV_TAC `u0 = \y. ns_ti_ser (F0:real^(3,2)finite_sum->real^N)
                         (pastecart (fstcart (p:real^(3,2)finite_sum)) (y:real^2))` THEN
  SUBGOAL_THEN
   `smooth_map_on (:real^2) (u0:real^2->real^N) /\
    (!y a. ns_zvec a ==> u0(y + a) = u0 y) /\
    integral (interval[vec 0,vec 1]) u0 = vec 0 /\
    (!y. ns_vt$1 % partial_derivative 1 u0 y + ns_vt$2 % partial_derivative 2 u0 y =
         F0(pastecart (fstcart (p:real^(3,2)finite_sum)) y))`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "u0" THEN REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[NS_TI_SMOOTH_SLOTS];
      REWRITE_TAC[GSYM ns_ti_per] THEN MATCH_MP_TAC NS_TI_ZPER_FIBRE THEN
      REWRITE_TAC[NS_TI_SER_ZPER];
      ASM_SIMP_TAC[NS_TI_SER_MEAN];
      MP_TAC(ISPEC `F0:real^(3,2)finite_sum->real^N` NS_TI_SER_EQUATION) THEN
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(@u:real^2->real^N.
       smooth_map_on (:real^2) u /\ (!y a. ns_zvec a ==> u(y + a) = u y) /\
       integral (interval[vec 0,vec 1]) u = vec 0 /\
       (!y. ns_vt$1 % partial_derivative 1 u y + ns_vt$2 % partial_derivative 2 u y =
            F0(pastecart (fstcart (p:real^(3,2)finite_sum)) y))) = u0`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SELECT_UNIQUE THEN X_GEN_TAC `u:real^2->real^N` THEN BETA_TAC THEN
    EQ_TAC THENL
     [STRIP_TAC THEN MATCH_MP_TAC NS_TI_UNIQUE THEN
      EXISTS_TAC `\y. (F0:real^(3,2)finite_sum->real^N)(pastecart (fstcart (p:real^(3,2)finite_sum)) y)` THEN
      ASM_REWRITE_TAC[ns_ti_per];
      DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[]];
    EXPAND_TAC "u0" THEN REWRITE_TAC[PASTECART_FST_SND]]);;

let NS_TI_INVERSE = prove
 (`!l. ALL (\i. 1 <= i /\ i <= 5) l
      ==> ?C. !(F0:real^(3,2)finite_sum->real^N) B p.
                smooth_map_on (:real^(3,2)finite_sum) F0 /\ ns_zper F0 /\ (!x. ns_ymean F0 x = vec 0) /\
                (!l' q. ALL (\i. 1 <= i /\ i <= 5) l' /\ LENGTH l' <= LENGTH l + 4 /\ fstcart q = fstcart p
                        ==> norm(iterated_partial l' F0 q) <= B)
                ==> smooth_map_on (:real^(3,2)finite_sum) (ns_tinv F0) /\ ns_zper (ns_tinv F0) /\
                    (!x. ns_ymean (ns_tinv F0) x = vec 0) /\ (!q. ns_tdir ns_vt (ns_tinv F0) q = F0 q) /\
                    norm(iterated_partial l (ns_tinv F0) p) <= C * B`,
  GEN_TAC THEN DISCH_TAC THEN
  EXISTS_TAC `real_infsum (from 0) (\m. inv(&m pow 2))` THEN
  MAP_EVERY X_GEN_TAC [`F0:real^(3,2)finite_sum->real^N`; `B:real`;
                       `p:real^(3,2)finite_sum`] THEN
  STRIP_TAC THEN
  MP_TAC(ISPEC `F0:real^(3,2)finite_sum->real^N` NS_TI_TINV_SER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPEC `F0:real^(3,2)finite_sum->real^N` NS_TI_SER_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[NS_TI_SER_ZPER] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ns_ymean] THEN ASM_SIMP_TAC[NS_TI_SER_MEAN];
    X_GEN_TAC `q:real^(3,2)finite_sum` THEN
    MP_TAC(ISPEC `F0:real^(3,2)finite_sum->real^N` NS_TI_SER_EQUATION) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`fstcart(q:real^(3,2)finite_sum)`; `sndcart(q:real^(3,2)finite_sum)`]) THEN
    REWRITE_TAC[PASTECART_FST_SND] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    REWRITE_TAC[ns_tdir] THEN
    MP_TAC(ISPECL [`ns_ti_ser (F0:real^(3,2)finite_sum->real^N)`; `fstcart(q:real^(3,2)finite_sum)`; `1`]
      NS_TI_PD_FIBRE) THEN
    MP_TAC(ISPECL [`ns_ti_ser (F0:real^(3,2)finite_sum->real^N)`; `fstcart(q:real^(3,2)finite_sum)`; `2`]
      NS_TI_PD_FIBRE) THEN
    ASM_REWRITE_TAC[ARITH] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    REWRITE_TAC[PASTECART_FST_SND];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:num list`; `p:real^(3,2)finite_sum`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC SERIES_BOUND THEN
  MAP_EVERY EXISTS_TAC
   [`\m. ns_ti_tsh (iterated_partial l (F0:real^(3,2)finite_sum->real^N)) m p`;
    `\m. B * inv(&m pow 2)`; `from 0`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `real_infsum (from 0) (\m. inv(&m pow 2)) * B =
                  B * real_infsum (from 0) (\m. inv(&m pow 2))` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_MUL_SYM]; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_SUMS] THEN
    MATCH_MP_TAC REAL_SERIES_LMUL THEN REWRITE_TAC[REAL_SUMS_INFSUM] THEN
    MATCH_MP_TAC REAL_SUMMABLE_ZETA_INTEGER THEN REWRITE_TAC[LE_REFL];
    ALL_TAC] THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_TI_TSH_BOUND THEN
  ASM_SIMP_TAC[NS_TI_SMOOTH_ITERATED; NS_TI_ZPER_ITERATED] THEN
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM ITERATED_PARTIAL_APPEND] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[ALL_APPEND; LENGTH_APPEND; LENGTH_REPLICATE] THEN
  (CONJ_TAC THENL [ALL_TAC; ARITH_TAC]) THEN
  REWRITE_TAC[num_CONV `4`; num_CONV `3`; num_CONV `2`; num_CONV `1`; REPLICATE; ALL] THEN
  ASM_ARITH_TAC);;

print_string "NS_TORUS_INV_F10_LOADED\n";;

