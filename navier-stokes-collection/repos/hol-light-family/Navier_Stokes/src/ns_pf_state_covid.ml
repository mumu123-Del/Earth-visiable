(* ========================================================================= *)
(* ns_pf_state_covid.ml: part of unit ns_pf_state.                           *)
(*                                                                           *)
(* Contents: the covariance identity NS_PF_STATE_COV_IDENTITY (for first     *)
(* bands n0 >= 6) and its helpers: angular means of products of real         *)
(* harmonic waves (g1), the velocity and chart reading for zero mean fields  *)
(* (g2), the harmonic structure of the wave field at a chart point (g3), one *)
(* active label per lifted point via the slot system (g4), and the assembly  *)
(* (g5).                                                                     *)
(*                                                                           *)
(* Needs ns_pf_state_p81.ml (Proposition 8.1, COV_INVARIANT, ...) and        *)
(* NS_PF_WAVE_CURL from ns_pf_wavecurl_f0.ml.                                *)
(* ========================================================================= *)

needs "src/ns_pf_state_p81.ml";;
needs "src/ns_pf_wavecurl_f0.ml";;

prioritize_real();;

type_invention_error := true;;

(* ========================================================================= *)
(* Fragment g1: angular means of products of real harmonic waves.  For an   *)
(* integer K <> 0 and coefficients with b(-m) = cnj(b m) on a symmetric      *)
(* finite harmonic set H, the angular mean over [0, 2 pi] of               *)
(*   (sum_m Re(b1 m e^(i m K s))) (sum_m Re(b2 m e^(i m K s)))              *)
(* is sum_m Re(b1 m cnj(b2 m)) (the pairs m' = m and m' = -m contribute     *)
(* one half each).  Also the diagonal reduction of a product of two finite   *)
(* sums whose off-diagonal products vanish.                                  *)
(* ========================================================================= *)

let NS_PF_STATE_RE_MUL_RE = prove
 (`!u v. Re u * Re v = Re(u * v) / &2 + Re(u * cnj v) / &2`,
  REWRITE_TAC[complex_mul; cnj; RE; IM] THEN REAL_ARITH_TAC);;

let NS_PF_STATE_MODE_PROD = prove
 (`!b1 b2 N N' s.
     Re(b1 * cexp(ii * Cx(N * s))) * Re(b2 * cexp(ii * Cx(N' * s))) =
     Re((b1 * b2) * cexp(ii * Cx((N + N') * s))) / &2 +
     Re((b1 * cnj b2) * cexp(ii * Cx((N - N') * s))) / &2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NS_PF_STATE_RE_MUL_RE] THEN BINOP_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[REAL_ADD_RDISTRIB; CX_ADD; COMPLEX_ADD_LDISTRIB; CEXP_ADD] THEN
    CONV_TAC COMPLEX_RING;
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[CNJ_MUL; CNJ_CEXP; CNJ_II; CNJ_CX] THEN
    REWRITE_TAC[REAL_SUB_RDISTRIB; real_sub; CX_ADD; CX_NEG; COMPLEX_ADD_LDISTRIB; CEXP_ADD] THEN
    SUBGOAL_THEN `--ii * Cx(N' * s) = ii * --Cx(N' * s)` SUBST1_TAC THENL
     [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    CONV_TAC COMPLEX_RING]);;

(* One harmonic: the angular integral of Re(B e^(i M s)), M an integer.     *)
let NS_PF_STATE_MODE_HAS = prove
 (`!B M. integer M
         ==> ((\s:real^1. lift(Re(B * cexp(ii * Cx(M * drop s))))) has_integral
              (if M = &0 then lift(&2 * pi * Re B) else vec 0))
             (interval[lift(&0),lift(&2 * pi)])`,
  REPEAT STRIP_TAC THEN COND_CASES_TAC THENL
   [ASM_REWRITE_TAC[REAL_MUL_LZERO; COMPLEX_MUL_RZERO; CEXP_0; COMPLEX_MUL_RID] THEN
    MP_TAC(ISPECL [`lift(&0)`; `lift(&2 * pi)`; `lift(Re B)`] HAS_INTEGRAL_CONST) THEN
    SUBGOAL_THEN `content(interval[lift(&0),lift(&2 * pi)]) = &2 * pi` SUBST1_TAC THENL
     [SIMP_TAC[CONTENT_1; LIFT_DROP; PI_POS; REAL_ARITH `&0 < pi ==> &0 <= &2 * pi`] THEN REAL_ARITH_TAC;
      REWRITE_TAC[GSYM LIFT_CMUL; REAL_MUL_ASSOC]];
    MATCH_MP_TAC NS_PF_STATE_RE_ANGULAR_HAS THEN ASM_REWRITE_TAC[]]);;

let NS_PF_STATE_HAS_INTEGRAL_VALUE = prove
 (`!(f:real^1->real^N) i j s. (f has_integral i) s /\ i = j ==> (f has_integral j) s`,
  MESON_TAC[]);;

(* Frequencies m K of a nonzero integer K.                                  *)
let NS_PF_STATE_FREQ_SUM_ZERO = prove
 (`!K (m:int) m'. ~(K = &0)
       ==> ((real_of_int m * K + real_of_int m' * K = &0) <=> m' = --m) /\
           ((real_of_int m * K - real_of_int m' * K = &0) <=> m' = m)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM REAL_ADD_RDISTRIB; GSYM REAL_SUB_RDISTRIB; REAL_ENTIRE] THEN
  ASM_REWRITE_TAC[int_eq; int_neg_th] THEN REAL_ARITH_TAC);;

let NS_PF_STATE_FREQ_INTEGER = prove
 (`!K (m:int) m'. integer K
       ==> integer(real_of_int m * K + real_of_int m' * K) /\
           integer(real_of_int m * K - real_of_int m' * K)`,
  SIMP_TAC[INTEGER_CLOSED; INTEGER_REAL_OF_INT]);;

let NS_PF_STATE_HALF_COND = prove
 (`!A B x y. inv(&2) % (if A then lift(&2 * pi * x) else vec 0) +
             inv(&2) % (if B then lift(&2 * pi * y) else vec 0) =
             lift((if A then pi * x else &0) + (if B then pi * y else &0))`,
  REPEAT GEN_TAC THEN MAP_EVERY BOOL_CASES_TAC [`A:bool`; `B:bool`] THEN
  REWRITE_TAC[VECTOR_MUL_RZERO; VECTOR_ADD_LID; VECTOR_ADD_RID; REAL_ADD_LID; REAL_ADD_RID; LIFT_NUM] THEN
  REWRITE_TAC[GSYM LIFT_CMUL; GSYM LIFT_ADD; LIFT_EQ] THEN REAL_ARITH_TAC);;

(* One pair of harmonics.                                                    *)
let NS_PF_STATE_PAIR_HAS = prove
 (`!K b1 b2 (m:int) m'.
     integer K /\ ~(K = &0)
     ==> ((\s:real^1. lift(Re(b1 * cexp(ii * Cx((real_of_int m * K) * drop s))) *
                           Re(b2 * cexp(ii * Cx((real_of_int m' * K) * drop s)))))
          has_integral
          lift((if m' = --m then pi * Re(b1 * b2) else &0) +
               (if m' = m then pi * Re(b1 * cnj b2) else &0)))
         (interval[lift(&0),lift(&2 * pi)])`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_STATE_HAS_INTEGRAL_VALUE THEN
  EXISTS_TAC `inv(&2) % (if real_of_int m * K + real_of_int m' * K = &0 then lift(&2 * pi * Re(b1 * b2))
                         else vec 0) +
              inv(&2) % (if real_of_int m * K - real_of_int m' * K = &0 then lift(&2 * pi * Re(b1 * cnj b2))
                         else vec 0)` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\s:real^1. lift(Re(b1 * cexp(ii * Cx((real_of_int m * K) * drop s))) *
                       Re(b2 * cexp(ii * Cx((real_of_int m' * K) * drop s))))) =
      (\s. inv(&2) % lift(Re((b1 * b2) * cexp(ii * Cx((real_of_int m * K + real_of_int m' * K) * drop s)))) +
           inv(&2) % lift(Re((b1 * cnj b2) * cexp(ii * Cx((real_of_int m * K - real_of_int m' * K) * drop s)))))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; NS_PF_STATE_MODE_PROD] THEN GEN_TAC THEN
      REWRITE_TAC[GSYM LIFT_CMUL; GSYM LIFT_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_INTEGRAL_ADD THEN CONJ_TAC THEN MATCH_MP_TAC HAS_INTEGRAL_CMUL THEN
    MATCH_MP_TAC NS_PF_STATE_MODE_HAS THEN ASM_SIMP_TAC[NS_PF_STATE_FREQ_INTEGER];
    REWRITE_TAC[NS_PF_STATE_HALF_COND] THEN ASM_SIMP_TAC[NS_PF_STATE_FREQ_SUM_ZERO]]);;

(* The pairing of harmonics: m' = -m and m' = m.                             *)
let NS_PF_STATE_PAIR_SUM = prove
 (`!(H:int->bool) (b1:int->complex) b2 m.
     FINITE H /\ m IN H /\ --m IN H /\ b2(--m) = cnj(b2 m)
     ==> sum H (\m'. (if m' = --m then pi * Re(b1 m * b2 m') else &0) +
                     (if m' = m then pi * Re(b1 m * cnj(b2 m')) else &0)) =
         &2 * pi * Re(b1 m * cnj(b2 m))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!m'. (if m' = --m then pi * Re((b1:int->complex) m * b2 m') else &0) =
                     (if m' = --m then pi * Re(b1 m * b2(--m)) else &0)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!m'. (if m' = m then pi * Re((b1:int->complex) m * cnj(b2 m')) else &0) =
                     (if m' = m then pi * Re(b1 m * cnj(b2 m)) else &0)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[SUM_ADD; SUM_DELTA] THEN REAL_ARITH_TAC);;

(* The angular mean of a product of two real harmonic waves of one label.   *)
let NS_PF_STATE_HW_PROD_HAS = prove
 (`!(H:int->bool) K (b1:int->complex) b2.
     FINITE H /\ (!m. m IN H ==> --m IN H) /\ integer K /\ ~(K = &0) /\
     (!m. m IN H ==> b2(--m) = cnj(b2 m))
     ==> ((\s:real^1. lift(sum H (\m. Re(b1 m * cexp(ii * Cx((real_of_int m * K) * drop s)))) *
                           sum H (\m. Re(b2 m * cexp(ii * Cx((real_of_int m * K) * drop s))))))
          has_integral lift(&2 * pi * sum H (\m. Re(b1 m * cnj(b2 m)))))
         (interval[lift(&0),lift(&2 * pi)])`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_STATE_HAS_INTEGRAL_VALUE THEN
  EXISTS_TAC `vsum H (\m:int. vsum H (\m'. lift((if m' = --m then pi * Re(b1 m * b2 m') else &0) +
                                              (if m' = m then pi * Re(b1 m * cnj(b2 m')) else &0))))` THEN
  CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\s:real^1. lift(sum H (\m. Re(b1 m * cexp(ii * Cx((real_of_int m * K) * drop s)))) *
                       sum H (\m. Re(b2 m * cexp(ii * Cx((real_of_int m * K) * drop s)))))) =
      (\s. vsum H (\m:int. vsum H (\m'. lift(Re(b1 m * cexp(ii * Cx((real_of_int m * K) * drop s))) *
                                           Re(b2 m' * cexp(ii * Cx((real_of_int m' * K) * drop s)))))))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN ASM_SIMP_TAC[REAL_MUL_SUM] THEN
      REWRITE_TAC[LIFT_SUM; o_DEF];
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_INTEGRAL_VSUM THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `m:int` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    MATCH_MP_TAC HAS_INTEGRAL_VSUM THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `m':int` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_STATE_PAIR_HAS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum H (\m:int. vsum H (\m'. lift((if m' = --m then pi * Re(b1 m * b2 m') else &0) +
                                    (if m' = m then pi * Re(b1 m * cnj(b2 m')) else &0)))) =
    lift(sum H (\m. sum H (\m'. (if m' = --m then pi * Re(b1 m * b2 m') else &0) +
                                (if m' = m then pi * Re(b1 m * cnj(b2 m')) else &0))))`
  SUBST1_TAC THENL [REWRITE_TAC[LIFT_SUM; o_DEF]; ALL_TAC] THEN
  AP_TERM_TAC THEN REWRITE_TAC[GSYM SUM_LMUL] THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `m:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_STATE_PAIR_SUM THEN ASM_SIMP_TAC[]);;

(* Products of two finite sums with vanishing off-diagonal products.        *)
let NS_PF_STATE_SUM_DIAG = prove
 (`!(L:A->bool) f g.
     FINITE L /\ (!a b. a IN L /\ b IN L /\ ~(a = b) ==> f a * g b = &0)
     ==> sum L f * sum L g = sum L (\a. f a * g a)`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_MUL_SUM] THEN MATCH_MP_TAC SUM_EQ THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS `sum L (\b:A. if b = a then (f:A->real) a * (g:A->real) a else &0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_EQ THEN X_GEN_TAC `b:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[];
    ASM_REWRITE_TAC[SUM_DELTA]]);;

(* A real harmonic wave without zero mode has angular mean zero.            *)
let NS_PF_STATE_HW_HAS0 = prove
 (`!(H:int->bool) K (b:int->complex).
     FINITE H /\ ~(&0 IN H) /\ integer K /\ ~(K = &0)
     ==> ((\s:real^1. lift(sum H (\m. Re(b m * cexp(ii * Cx((real_of_int m * K) * drop s))))))
          has_integral vec 0) (interval[lift(&0),lift(&2 * pi)])`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_SUM; o_DEF] THEN
  MATCH_MP_TAC NS_PF_STATE_HAS_INTEGRAL_VSUM_0 THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `m:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_STATE_RE_ANGULAR_HAS THEN
  ASM_SIMP_TAC[INTEGER_CLOSED; INTEGER_REAL_OF_INT; REAL_ENTIRE] THEN
  UNDISCH_TAC `~((&0:int) IN H)` THEN UNDISCH_TAC `(m:int) IN H` THEN
  REWRITE_TAC[GSYM int_of_num_th; GSYM int_eq] THEN MESON_TAC[]);;

(* Label sums of harmonic waves: angular mean zero, and the angular mean of *)
(* a product when distinct labels never carry amplitudes together.          *)
let NS_PF_STATE_LW_HAS0 = prove
 (`!(L:A->bool) (H:int->bool) K (B:A->int->complex) (cf:A->real).
     FINITE L /\ FINITE H /\ ~(&0 IN H) /\ (!l. l IN L ==> integer(K l) /\ ~(K l = &0))
     ==> ((\s:real^1. lift(sum L (\l. cf l * sum H (\m. Re(B l m * cexp(ii * Cx((real_of_int m * K l) * drop s)))))))
          has_integral vec 0) (interval[lift(&0),lift(&2 * pi)])`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\s:real^1. lift(sum (L:A->bool) (\l. (cf:A->real) l *
                       sum (H:int->bool) (\m. Re((B:A->int->complex) l m *
                                                 cexp(ii * Cx((real_of_int m * (K:A->real) l) * drop s))))))) =
    (\s. vsum L (\l. cf l % lift(sum H (\m. Re(B l m * cexp(ii * Cx((real_of_int m * K l) * drop s)))))))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; LIFT_SUM; o_DEF; LIFT_CMUL]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_STATE_HAS_INTEGRAL_VSUM_0 THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `l:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_STATE_HAS_INTEGRAL_CMUL_0 THEN
  MATCH_MP_TAC NS_PF_STATE_HW_HAS0 THEN ASM_SIMP_TAC[]);;

let NS_PF_STATE_HW_ZERO = prove
 (`!(H:int->bool) K (b:int->complex) t.
     (!m. m IN H ==> b m = Cx(&0))
     ==> sum H (\m. Re(b m * cexp(ii * Cx((real_of_int m * K) * t)))) = &0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SUM_EQ_0 THEN
  ASM_SIMP_TAC[COMPLEX_MUL_LZERO; RE_CX]);;

let NS_PF_STATE_LW_PROD_HAS = prove
 (`!(L:A->bool) (H:int->bool) K (B1:A->int->complex) B2 (cf:A->real).
     FINITE L /\ FINITE H /\ (!m. m IN H ==> --m IN H) /\
     (!l. l IN L ==> integer(K l) /\ ~(K l = &0)) /\
     (!l m. l IN L /\ m IN H ==> B2 l (--m) = cnj(B2 l m)) /\
     (!l l'. l IN L /\ l' IN L /\ ~(l = l')
             ==> (!m. m IN H ==> B1 l m = Cx(&0)) \/ (!m. m IN H ==> B2 l' m = Cx(&0)))
     ==> ((\s:real^1. lift(sum L (\l. cf l * sum H (\m. Re(B1 l m * cexp(ii * Cx((real_of_int m * K l) * drop s))))) *
                           sum L (\l. cf l * sum H (\m. Re(B2 l m * cexp(ii * Cx((real_of_int m * K l) * drop s)))))))
          has_integral lift(&2 * pi * sum L (\l. cf l pow 2 * sum H (\m. Re(B1 l m * cnj(B2 l m))))))
         (interval[lift(&0),lift(&2 * pi)])`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\s:real^1. lift(sum (L:A->bool) (\l. (cf:A->real) l * sum (H:int->bool) (\m. Re((B1:A->int->complex) l m * cexp(ii * Cx((real_of_int m * (K:A->real) l) * drop s))))) *
                     sum L (\l. cf l * sum H (\m. Re((B2:A->int->complex) l m * cexp(ii * Cx((real_of_int m * K l) * drop s))))))) =
    (\s. vsum L (\l:A. cf l pow 2 %
                       lift(sum H (\m. Re(B1 l m * cexp(ii * Cx((real_of_int m * K l) * drop s)))) *
                            sum H (\m. Re(B2 l m * cexp(ii * Cx((real_of_int m * K l) * drop s)))))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `s:real^1` THEN
    W(MP_TAC o PART_MATCH (lhand o rand) NS_PF_STATE_SUM_DIAG o rand o lhand o snd) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`l:A`; `l':A`] THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`l:A`; `l':A`]) THEN ASM_REWRITE_TAC[] THEN
      STRIP_TAC THEN ASM_SIMP_TAC[NS_PF_STATE_HW_ZERO; REAL_MUL_LZERO; REAL_MUL_RZERO];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[LIFT_SUM; o_DEF; GSYM LIFT_CMUL] THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `l:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_STATE_HAS_INTEGRAL_VALUE THEN
  EXISTS_TAC `vsum (L:A->bool) (\l:A. (cf:A->real) l pow 2 %
                 lift(&2 * pi * sum (H:int->bool) (\m. Re((B1:A->int->complex) l m * cnj((B2:A->int->complex) l m)))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC HAS_INTEGRAL_VSUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `l:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN MATCH_MP_TAC HAS_INTEGRAL_CMUL THEN
    MATCH_MP_TAC NS_PF_STATE_HW_PROD_HAS THEN ASM_SIMP_TAC[];
    REWRITE_TAC[GSYM LIFT_CMUL] THEN
    SUBGOAL_THEN
     `&2 * pi * sum (L:A->bool) (\l. (cf:A->real) l pow 2 *
                    sum (H:int->bool) (\m. Re((B1:A->int->complex) l m * cnj((B2:A->int->complex) l m)))) =
      sum L (\l. cf l pow 2 * (&2 * pi * sum H (\m. Re(B1 l m * cnj(B2 l m)))))`
    SUBST1_TAC THENL
     [REWRITE_TAC[REAL_ARITH `c * (&2 * pi * x) = (&2 * pi) * (c * x)`; SUM_LMUL] THEN REAL_ARITH_TAC;
      REWRITE_TAC[LIFT_SUM; o_DEF]]]);;

(* ========================================================================= *)
(* Fragment g2: the velocity of a state with zero mean fields, off the axis, *)
(* is u_B plus the wave field of the velocity amplitudes (NS_PF_WAVE_CURL),  *)
(* and its band chart reading at angle th, in polar form, is                 *)
(* Q^A (bcyl + wcyl(th)) with wcyl the cylindrical components of the wave    *)
(* field.  GCURL_ZFIELD, WAVE_DIFF and VEL00 are copied, renamed, from       *)
(* ns_pf_meanc_rows.ml (NS_PF_MR_GCURL_ZFIELD, NS_PF_MR_WAVE_DIFF,           *)
(* NS_PF_MR_VEL00), which cannot be loaded here (it loads this file).        *)
(* ========================================================================= *)

let NS_PF_STATE_GCURL_ZFIELD = prove
 (`!h (F0:real^(3,1)finite_sum->real^3) z y.
     ns_gcurl h (\z y. F0 z) z y = ns_curl F0 z`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_gcurl; ns_gpartial; ns_curl; ETA_AX; FRECHET_DERIVATIVE_CONST_AT] THEN
  REWRITE_TAC[VECTOR_ADD_RID]);;

let NS_PF_STATE_WAVE_DIFF = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) a P alpha
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (z:real^(3,1)finite_sum) (y:real^2).
     ns69_setup c g us /\ FINITE Hs /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g P alpha (\lab. f lab m i)) /\
     &0 < ns_rr2 z /\ drop(sndcart z) < &1
     ==> (\w. ns_wave_field c g us Hs a f (fstcart w) (sndcart w)) differentiable (at (pastecart z y))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
  EXISTS_TAC `{w:real^((3,1)finite_sum,2)finite_sum |
                 &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) (ns_qq (ns69_h c) z + &1)}` THEN
  ASM_SIMP_TAC[NS_PF_SB_OPEN_LIFT] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_WAVE_FIELD_LIFT_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`P:num#(int#int#int)#bool->real->real`; `alpha:real`] THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART; ns_local_domain] THEN ASM_REAL_ARITH_TAC]);;

(* The velocity of a state with zero mean fields, off the axis.             *)
let NS_PF_STATE_VEL00 = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) alpha
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (z:real^(3,1)finite_sum) (y:real^2).
     ns69_setup c g us /\ FINITE Hs /\ ~(&0 IN Hs) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. wpot lab m i)) /\
     &0 < ns_rr2 z /\ drop(sndcart z) < &1
     ==> ns_st_vel c g us Hs wpot (\q. vec 0) (\q. vec 0) z y =
         ns69_uB c z + ns_wave_field c g us Hs (ns_aexp (ns69_h c)) (\lab m i p. ns_vamp c g us wpot lab m i p) z y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_BASE_FACTS) THEN
  REWRITE_TAC[ns_st_vel; ns_st_pot; DROP_VEC; VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN
  MP_TAC(ISPECL [`ns69_h c`; `\z:real^(3,1)finite_sum. \y:real^2. ns69_AB c z`;
                 `ns_wave_pot c g us Hs wpot`; `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_STATE_GCURL_ADD) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `(\w:real^((3,1)finite_sum,2)finite_sum. ns69_AB c (fstcart w)) = ns69_AB c o fstcart`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN
      SIMP_TAC[DIFFERENTIABLE_LINEAR; LINEAR_FSTCART; FSTCART_PASTECART] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
      ASM_REWRITE_TAC[NS_PF_SB_OPEN_T1; IN_ELIM_THM];
      REWRITE_TAC[ns_wave_pot] THEN MATCH_MP_TAC NS_PF_STATE_WAVE_DIFF THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `alpha:real`] THEN ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[NS_PF_STATE_GCURL_ZFIELD; ETA_AX] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_WAVE_CURL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`Hs:int->bool`;
    `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
    `z:real^(3,1)finite_sum`; `y:real^2`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `alpha:real` THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[ns69_uB; ETA_AX] THEN VECTOR_ARITH_TAC);;

(* The chart reading of the velocity with zero mean fields, polar form.     *)
let NS_PF_STATE_CCYL00 = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) alpha
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) n (p:real^(3,2)finite_sum) th.
     ns69_setup c g us /\ FINITE Hs /\ ~(&0 IN Hs) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. wpot lab m i)) /\
     p IN ns_ldom (ns69_h c)
     ==> ns_ccyl (ns69_h c) n (ns_aexp (ns69_h c)) (ns_st_vel c g us Hs wpot (\q. vec 0) (\q. vec 0)) p th =
         ns_bQ n rpow ns_aexp (ns69_h c) %
         (ns_bcyl c (ns_unchart (ns69_h c) n (fstcart p)) +
          ns_pfpol_cyl (\z. ns_wave_field c g us Hs (ns_aexp (ns69_h c)) (\lab m i p. ns_vamp c g us wpot lab m i p)
                              z (ns_Jipow (ns_clev (ns69_h c) n) (sndcart p)))
                       (pastecart (ns_unchart (ns69_h c) n (fstcart p)) (lift th)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  ABBREV_TAC `m0 = ns_unchart (ns69_h c) n (fstcart (p:real^(3,2)finite_sum))` THEN
  ABBREV_TAC `y0 = ns_Jipow (ns_clev (ns69_h c) n) (sndcart (p:real^(3,2)finite_sum))` THEN
  SUBGOAL_THEN `&0 < (m0:real^3)$1 /\ m0$3 < &1` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
    REWRITE_TAC[ns_ldom; ns_cdom; IN_ELIM_THM] THEN EXPAND_TAC "m0" THEN
    REWRITE_TAC[ns_unchart; VECTOR_3] THEN STRIP_TAC THEN
    MP_TAC(SPEC `n:num` NS_PF_POLAR_BQ_POS) THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[SQRT_POS_LT];
      SUBGOAL_THEN `&0 < ns_bQ n * (fstcart (p:real^(3,2)finite_sum))$3` MP_TAC THENL
       [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns_aexp (ns69_h c)`;
                 `ns_st_vel c g us Hs wpot (\q. vec 0) (\q. vec 0)`; `p:real^(3,2)finite_sum`; `th:real`]
                NS_PF_STATE_CCYL_AS_CYL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN
   `ns_st_vel c g us Hs wpot (\q. vec 0) (\q. vec 0) (ns_pfpol_pol(pastecart m0 (lift th))) y0 =
    ns69_uB c (ns_pfpol_pol(pastecart m0 (lift th))) +
    ns_wave_field c g us Hs (ns_aexp (ns69_h c)) (\lab m i p. ns_vamp c g us wpot lab m i p)
                  (ns_pfpol_pol(pastecart m0 (lift th))) y0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_STATE_VEL00 THEN EXISTS_TAC `alpha:real` THEN
    ASM_REWRITE_TAC[NS_PF_POLAR_POL_RR2; FSTCART_PASTECART; NS_PF_POLAR_POL_COMPONENTS] THEN
    ASM_SIMP_TAC[REAL_POW_LT] THEN
    REWRITE_TAC[ns_pfpol_pol; SNDCART_PASTECART; FSTCART_PASTECART; LIFT_DROP] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_pfpol_cyl (\z. ns_st_vel c g us Hs wpot (\q. vec 0) (\q. vec 0) z y0) (pastecart m0 (lift th)) =
    ns_pfpol_cyl (\z. ns69_uB c z +
                      ns_wave_field c g us Hs (ns_aexp (ns69_h c)) (\lab m i p. ns_vamp c g us wpot lab m i p) z y0)
                 (pastecart m0 (lift th))`
  SUBST1_TAC THENL [REWRITE_TAC[ns_pfpol_cyl] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[NS_PF_STATE_CYL_ADD; ETA_AX] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC NS_PF_STATE_BASE_CYL THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Fragment g3: the harmonic structure of the wave field at a chart point.  *)
(* The integer angular frequency of harmonic m of a label is m kap, kap a    *)
(* nonzero integer; the phases are odd in m; the velocity amplitudes are    *)
(* conjugate-symmetric when the potential amplitudes are; the cylindrical   *)
(* components of the wave field along a polar circle are label sums of      *)
(* real harmonic waves Re(b e^(i m kap th)).                                 *)
(* ========================================================================= *)

let ns_pfst_kap = new_definition
 `ns_pfst_kap (c:ns69ctx) (g:ns69geo) us (lab:num#(int#int#int)#bool) =
    ns_rnz(ns_kfreq (ns69_h c) (ns_lband lab) * (ns69g_x0 g lab)$1 * ns_lptil c g us lab$1)`;;

let NS_PF_STATE_AINT_KAP = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int).
     ns_pf_sb_aint c g us lab m = real_of_int m * ns_pfst_kap c g us lab /\
     integer(ns_pfst_kap c g us lab) /\ ~(ns_pfst_kap c g us lab = &0)`,
  REWRITE_TAC[ns_pf_sb_aint; ns_pfst_kap; NS_PF_SB_RNZ_INTEGER; NS_PF_STATE_RNZ_NZ]);;

let NS_PF_STATE_KMPHASE_NEG = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int) (z:real^(3,1)finite_sum) (y:real^2).
     ns_kmphase c g us lab (--m) z y = --(ns_kmphase c g us lab m z y)`,
  REWRITE_TAC[ns_kmphase; int_neg_th] THEN REAL_ARITH_TAC);;

let NS_PF_STATE_CCROSS_CNJ = prove
 (`!(n:real^3) (t:num->complex) i. ns_ccross n (\k. cnj(t k)) i = cnj(ns_ccross n t i)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_ccross] THEN
  ASM_CASES_TAC `i = 1` THEN ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `i = 2` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CNJ_SUB; CNJ_MUL; CNJ_CX]);;

let NS_PF_STATE_PD_CNJ = prove
 (`!j (C:real^(3,2)finite_sum->complex) p.
     C differentiable (at p)
     ==> partial_derivative j (\q. cnj(C q)) p = cnj(partial_derivative j C p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\q. cnj((C:real^(3,2)finite_sum->complex) q)) = cnj o C` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) PARTIAL_DERIVATIVE_CHAIN o lhand o snd) THEN
  ASM_SIMP_TAC[DIFFERENTIABLE_LINEAR; LINEAR_CNJ] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `frechet_derivative cnj (at ((C:real^(3,2)finite_sum->complex) p)) = cnj`
    (fun th -> REWRITE_TAC[th]) THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC FRECHET_DERIVATIVE_AT THEN
  SIMP_TAC[HAS_DERIVATIVE_LINEAR; LINEAR_CNJ]);;

let NS_PF_STATE_CNJ_CMUL = prove
 (`!r (z:complex). cnj(r % z) = r % cnj z`,
  REWRITE_TAC[COMPLEX_CMUL; CNJ_MUL; CNJ_CX]);;

let NS_PF_STATE_CURLREM_CNJ = prove
 (`!h n (C:num->real^(3,2)finite_sum->complex) i p.
     (!k. 1 <= k /\ k <= 3 ==> C k differentiable (at p))
     ==> ns_curlrem h n (\k q. cnj(C k q)) i p = cnj(ns_curlrem h n C i p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!j k. 1 <= k /\ k <= 3
                      ==> partial_derivative j (\q. cnj((C:num->real^(3,2)finite_sum->complex) k q)) p =
                          cnj(partial_derivative j (C k) p)`
  ASSUME_TAC THENL [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_STATE_PD_CNJ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ns_curlrem; ns_cop_z; ns_cop_r; ns_tdir] THEN
  ASM_CASES_TAC `(p:real^(3,2)finite_sum) IN ns_ldom h` THEN ASM_REWRITE_TAC[CNJ_CX] THEN
  ASM_SIMP_TAC[ARITH] THEN
  ASM_CASES_TAC `i = 1` THEN ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `i = 2` THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CNJ_ADD; CNJ_SUB; CNJ_NEG; NS_PF_STATE_CNJ_CMUL]);;

(* Conjugate symmetry of the velocity amplitudes.                           *)
let NS_PF_STATE_VAMP_CONJ = prove
 (`!(c:ns69ctx) (g:ns69geo) us (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    lab (m:int) i p.
     (!k q. wpot lab (--m) k q = cnj(wpot lab m k q)) /\
     (!k. 1 <= k /\ k <= 3 ==> (wpot lab m k) differentiable (at p))
     ==> ns_vamp c g us wpot lab (--m) i p = cnj(ns_vamp c g us wpot lab m i p)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!k. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab (--m) k =
                    (\q. cnj(wpot lab m k q))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
  REWRITE_TAC[ns_vamp] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(\k q. cnj((wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k q)) =
                (\k q. cnj((\k. wpot lab m k) k q))` SUBST1_TAC THENL
   [REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_STATE_CURLREM_CNJ] THEN
  SUBGOAL_THEN `(\k. cnj((wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k p)) =
                (\k. cnj((\k. wpot lab m k p) k))` SUBST1_TAC THENL
   [REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[NS_PF_STATE_CCROSS_CNJ; CNJ_ADD; CNJ_MUL; CNJ_II; CNJ_CX; int_neg_th] THEN
  REWRITE_TAC[REAL_MUL_RNEG; CX_NEG] THEN CONV_TAC COMPLEX_RING);;

(* The cylindrical components of a wave field along a polar circle.        *)
let NS_PF_STATE_WCYL = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) a
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (m0:real^3) (y0:real^2) th k.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ FINITE Hs /\ &0 < m0$1 /\ 1 <= k /\ k <= 3
     ==> ns_pfpol_cyl (\z. ns_wave_field c g us Hs a f z y0) (pastecart m0 (lift th))$k =
         sum (ns_labs_at c g (ns_pfpol_pol(pastecart m0 (lift(&0)))) y0)
           (\lab. ns_bQ (ns_lband lab) rpow (--a) *
                  sum Hs (\m. Re((f lab m k (ns_lpt2 (ns69_h c) (ns_lband lab) (ns_pfpol_pol(pastecart m0 (lift(&0)))) y0) *
                                  cexp(ii * Cx(ns_kmphase c g us lab m (ns_pfpol_pol(pastecart m0 (lift(&0)))) y0))) *
                                 cexp(ii * Cx((real_of_int m * ns_pfst_kap c g us lab) * th)))))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `z0 = ns_pfpol_pol(pastecart (m0:real^3) (lift(&0)))` THEN
  SUBGOAL_THEN `&0 < ns_rr2 (z0:real^(3,1)finite_sum)` ASSUME_TAC THENL
   [EXPAND_TAC "z0" THEN REWRITE_TAC[NS_PF_POLAR_POL_RR2; FSTCART_PASTECART] THEN ASM_SIMP_TAC[REAL_POW_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `cos th pow 2 + sin th pow 2 = &1` ASSUME_TAC THENL
   [MESON_TAC[SIN_CIRCLE; REAL_ADD_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!Phi (b:num->complex).
      ns_wave_term Phi b (fstcart(ns_pfpol_pol(pastecart m0 (lift th)))) dot ns_pfpol_er th =
        Re(b 1 * cexp(ii * Cx Phi)) /\
      ns_wave_term Phi b (fstcart(ns_pfpol_pol(pastecart m0 (lift th)))) dot ns_pfpol_eth th =
        Re(b 2 * cexp(ii * Cx Phi)) /\
      ns_wave_term Phi b (fstcart(ns_pfpol_pol(pastecart m0 (lift th))))$3 = Re(b 3 * cexp(ii * Cx Phi))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN
    MP_TAC(ISPECL [`Phi:real`; `b:num->complex`; `pastecart (m0:real^3) (lift th)`] NS_PF_WC_WAVE_TERM_CYL) THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z y. FINITE (ns_labs_at c g z y)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_STATE_LABS_AT_FINITE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_pfpol_cyl (\z. ns_wave_field c g us Hs a f z y0) (pastecart m0 (lift th))$k =
    sum (ns_labs_at c g (ns_pfpol_pol(pastecart m0 (lift th))) y0)
      (\lab. ns_bQ (ns_lband lab) rpow (--a) *
             sum Hs (\m. Re(f lab m k (ns_lpt2 (ns69_h c) (ns_lband lab) (ns_pfpol_pol(pastecart m0 (lift th))) y0) *
                            cexp(ii * Cx(ns_kmphase c g us lab m (ns_pfpol_pol(pastecart m0 (lift th))) y0)))))`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `k = 1 \/ k = 2 \/ k = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ns_pfpol_cyl; VECTOR_3; SNDCART_PASTECART; LIFT_DROP; ns_wave_field] THEN
    ASM_SIMP_TAC[DOT_LSUM; DOT_LMUL; VSUM_COMPONENT; VECTOR_MUL_COMPONENT; DIMINDEX_3; ARITH];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_pfpol_pol(pastecart m0 (lift th)) = ns_rot (cos th) (sin th) z0` SUBST1_TAC THENL
   [EXPAND_TAC "z0" THEN MATCH_ACCEPT_TAC NS_PF_STATE_POL_ROT; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_STATE_LABS_AT_ROT; NS_PF_STATE_LPT2_ROT; NS_PF_STATE_KMPHASE_ROT] THEN
  REWRITE_TAC[NS_PF_STATE_AINT_KAP; COMPLEX_MUL_ASSOC]);;

(* ========================================================================= *)
(* Fragment g4: at most one label carries velocity amplitudes at a lifted    *)
(* point (slot system, Lemma 6.1), for bands >= 6.  The level monotonicity   *)
(* NS_PF_STATE_XN_MONO1, _XN_MONO, _ILEV_MONO is copied, renamed, from       *)
(* ns_pf_wavecurl_p91a.ml (NS_PF_WC_XN_MONO1 ..), itself copied from         *)
(* ns_pf_cov_l77.ml (NS_PF_COV_XN_MONO1 ..).  For a band-l label, the common *)
(* level clev l = ilev(l - 2) is at most ilev l once l >= 6; then a point of *)
(* the label's rectangle (common variable) lies in its absolute rectangle,   *)
(* and the slot system separates overlapping labels of ANY bands.  (For      *)
(* l = 5, clev 5 = ilev 3 is an unspecified value, since X_3 < 1; hence the  *)
(* bound n0 >= 6.)                                                           *)
(* ========================================================================= *)

let NS_PF_STATE_XN_MONO1 = prove
 (`!h k. &0 <= h /\ h <= &1 /\ 4 <= k
         ==> ns_bQ k rpow (--(&1 + h)) / ns_bS k <=
             ns_bQ (k + 1) rpow (--(&1 + h)) / ns_bS (k + 1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[NS_PF_LABELS_BQ_RPOW; ns_bS; REAL_POW_ADD; GSYM REAL_OF_NUM_ADD; REAL_POW_1] THEN
  MP_TAC(SPEC `h:real` NS_PF_LABELS_GAMMA_BOUNDS) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`&2 rpow (&1 + h)`, `ga:real`) THEN GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&4 <= &k` MP_TAC THENL [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  SPEC_TAC(`&k`, `x:real`) THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < ga pow k` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_LABELS_DIV_LE THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(x + &1) pow 2 <= ga * x pow 2` ASSUME_TAC THENL
   [SUBGOAL_THEN `&2 * x pow 2 <= ga * x pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
    SUBGOAL_THEN `&4 * x <= x * x` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ga pow k * (x + &1) pow 2 <= ga pow k * ga * x pow 2` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; REAL_ARITH_TAC]);;

let NS_PF_STATE_XN_MONO = prove
 (`!h k d. &0 <= h /\ h <= &1 /\ 4 <= k
           ==> ns_bQ k rpow (--(&1 + h)) / ns_bS k <=
               ns_bQ (k + d) rpow (--(&1 + h)) / ns_bS (k + d)`,
  GEN_TAC THEN GEN_TAC THEN INDUCT_TAC THEN REWRITE_TAC[ADD_CLAUSES; REAL_LE_REFL] THEN
  DISCH_TAC THEN TRANS_TAC REAL_LE_TRANS `ns_bQ (k + d) rpow (--(&1 + h)) / ns_bS (k + d)` THEN
  CONJ_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ADD1] THEN MATCH_MP_TAC NS_PF_STATE_XN_MONO1 THEN ASM_REWRITE_TAC[] THEN
  ASM_ARITH_TAC);;

let NS_PF_STATE_ILEV_MONO = prove
 (`!h m1 m2. &0 <= h /\ h <= &1 /\ 4 <= m1 /\ m1 <= m2 ==> ns_ilev h m1 <= ns_ilev h m2`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `m1:num`] NS_PF_LABELS_ILEV) THEN
  MP_TAC(SPECL [`h:real`; `m2:num`] NS_PF_LABELS_ILEV) THEN
  MP_TAC(SPECL [`h:real`; `m1:num`; `m2 - m1:num`] NS_PF_STATE_XN_MONO) THEN
  SUBGOAL_THEN `m1 + (m2 - m1) = m2 /\ 4 <= m2` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM LT_SUC_LE] THEN
  SUBGOAL_THEN `ns_Tg pow (ns_ilev h m1) < ns_Tg pow (SUC(ns_ilev h m2))` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[NOT_LT; REAL_NOT_LT] THEN
  DISCH_TAC THEN MATCH_MP_TAC REAL_POW_MONO THEN
  ASM_REWRITE_TAC[] THEN MP_TAC NS_PF_LABELS_TG THEN REAL_ARITH_TAC);;

(* The common level of a label of band >= 6 is at most its band level.     *)
let NS_PF_STATE_CLEV_LE_ILEV = prove
 (`!(c:ns69ctx) l. ns69_fixed c /\ 6 <= l ==> ns_clev (ns69_h c) l <= ns_ilev (ns69_h c) l`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  REWRITE_TAC[ns_clev] THEN MATCH_MP_TAC NS_PF_STATE_ILEV_MONO THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_ARITH_TAC]);;

(* Velocity amplitudes vanish where the potential amplitudes vanish nearby. *)
let NS_PF_STATE_CURLREM_ZERO_NEAR = prove
 (`!h n (C:num->real^(3,2)finite_sum->complex) i p U.
     open U /\ p IN U /\ (!k q. 1 <= k /\ k <= 3 /\ q IN U ==> C k q = Cx(&0))
     ==> ns_curlrem h n C i p = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!j k. 1 <= k /\ k <= 3
                      ==> partial_derivative j ((C:num->real^(3,2)finite_sum->complex) k) p = Cx(&0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    TRANS_TAC EQ_TRANS `partial_derivative j (\q:real^(3,2)finite_sum. Cx(&0)) p` THEN CONJ_TAC THENL
     [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `U:real^(3,2)finite_sum->bool` THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[GSYM COMPLEX_VEC_0; PARTIAL_DERIVATIVE_CONST]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. 1 <= k /\ k <= 3 ==> (C:num->real^(3,2)finite_sum->complex) k p = Cx(&0)` ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ns_curlrem; ns_cop_z; ns_cop_r; ns_tdir] THEN
  ASM_SIMP_TAC[ARITH] THEN
  REWRITE_TAC[GSYM COMPLEX_VEC_0; VECTOR_MUL_RZERO; VECTOR_ADD_LID; VECTOR_ADD_RID; VECTOR_NEG_0;
              VECTOR_SUB_REFL; COND_ID]);;

let NS_PF_STATE_VAMP_ZERO_NEAR = prove
 (`!(c:ns69ctx) (g:ns69geo) us (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    lab (m:int) i p U.
     open U /\ p IN U /\ (!k q. 1 <= k /\ k <= 3 /\ q IN U ==> wpot lab m k q = Cx(&0))
     ==> ns_vamp c g us wpot lab m i p = Cx(&0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_vamp] THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns_lband lab`;
                 `\k. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k`;
                 `i:num`; `p:real^(3,2)finite_sum`; `U:real^(3,2)finite_sum->bool`]
                NS_PF_STATE_CURLREM_ZERO_NEAR) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `!k. 1 <= k /\ k <= 3
                    ==> (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k p = Cx(&0)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ns_ccross] THEN ASM_SIMP_TAC[ARITH] THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_SUB_REFL; COND_ID; COMPLEX_ADD_RID]);;

(* Nonzero velocity amplitudes live on the closed slow support and the      *)
(* closed rectangle of their label.                                          *)
let NS_PF_STATE_VAMP_SUPPORT = prove
 (`!(c:ns69ctx) (g:ns69geo) us P alpha
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab (m:int) i p.
     lab IN ns_labels c g /\
     (!k. 1 <= k /\ k <= 3 ==> ns_wcls_cut c g P alpha (\lab. wpot lab m k)) /\
     ~(ns_vamp c g us wpot lab m i p = Cx(&0))
     ==> fstcart p IN ns_Kstar c g lab /\ sndcart p IN ns_rect c g (ns69g_r0 g) lab`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  UNDISCH_TAC `~(ns_vamp c g us wpot lab m i p = Cx(&0))` THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_STATE_VAMP_ZERO_NEAR THEN
  EXISTS_TAC `{q:real^(3,2)finite_sum | ~(fstcart q IN ns_Kstar c g lab /\
                                          sndcart q IN ns_rect c g (ns69g_r0 g) lab)}` THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `{q:real^(3,2)finite_sum | ~(fstcart q IN ns_Kstar c g lab /\ sndcart q IN ns_rect c g (ns69g_r0 g) lab)} =
      (:real^(3,2)finite_sum) DIFF
      ({q | fstcart q IN ns_Kstar c g lab} INTER {q | sndcart q IN ns_rect c g (ns69g_r0 g) lab})`
    SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[GSYM closed] THEN MATCH_MP_TAC CLOSED_INTER THEN CONJ_TAC THEN
    MATCH_MP_TAC CONTINUOUS_CLOSED_PREIMAGE_UNIV THEN
    SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART; LINEAR_SNDCART; NS_PF_CLASSES_CLOSED_RECT;
             ns_Kstar; CLOSED_CLOSURE];
    MAP_EVERY X_GEN_TAC [`k:num`; `q:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                   `\lab. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k`;
                   `lab:num#(int#int#int)#bool`] NS_PF_SB_SUPPORT_OF_CUT) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `q:real^(3,2)finite_sum` o CONJUNCT2) THEN
    REWRITE_TAC[COMPLEX_VEC_0] THEN ASM_MESON_TAC[]]);;

(* Slot system: two distinct labels of bands >= 6 cannot both have a point *)
(* of their slow support and rectangle above the same lifted point.         *)
let NS_PF_STATE_ONE_LABEL_X = prove
 (`!(c:ns69ctx) (g:ns69geo) lab lab' (z:real^(3,1)finite_sum) (y:real^2).
     ns_slot_system c g /\ lab IN ns_labels c g /\ lab' IN ns_labels c g /\ ~(lab = lab') /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab) /\
     ns_clev (ns69_h c) (ns_lband lab') <= ns_ilev (ns69_h c) (ns_lband lab') /\
     fstcart(ns_lpt2 (ns69_h c) (ns_lband lab) z y) IN ns_Kstar c g lab /\
     sndcart(ns_lpt2 (ns69_h c) (ns_lband lab) z y) IN ns_rect c g (ns69g_r0 g) lab /\
     fstcart(ns_lpt2 (ns69_h c) (ns_lband lab') z y) IN ns_Kstar c g lab' /\
     sndcart(ns_lpt2 (ns69_h c) (ns_lband lab') z y) IN ns_rect c g (ns69g_r0 g) lab'
     ==> F`,
  REWRITE_TAC[ns_lpt2; FSTCART_PASTECART; SNDCART_PASTECART] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL [ASM_MESON_TAC[ns_slot_system]; ALL_TAC] THEN
  SUBGOAL_THEN `~(ns_Kphys c g lab INTER ns_Kphys c g lab' = {})` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTER; ns_Kphys; IN_IMAGE] THEN
    EXISTS_TAC `ns_mer (z:real^(3,1)finite_sum)` THEN CONJ_TAC THENL
     [EXISTS_TAC `ns_chart (ns69_h c) (ns_lband lab) (ns_mer (z:real^(3,1)finite_sum))`;
      EXISTS_TAC `ns_chart (ns69_h c) (ns_lband lab') (ns_mer (z:real^(3,1)finite_sum))`] THEN
    ASM_REWRITE_TAC[NS_PF_WC_UNCHART_CHART];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!l. ns_clev (ns69_h c) (ns_lband l) <= ns_ilev (ns69_h c) (ns_lband l) /\
        ns_Jpow (ns_clev (ns69_h c) (ns_lband l)) (y:real^2) IN ns_rect c g (ns69g_r0 g) l
        ==> y IN ns_arect c g (&2 * ns69g_r0 g) l`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `l:num#(int#int#int)#bool`;
                   `ns_Jpow (ns_clev (ns69_h c) (ns_lband l)) (y:real^2)`] NS_PF_CLASSES_RECT_ARECT) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ns_ilev (ns69_h c) (ns_lband l) -
                  (ns_ilev (ns69_h c) (ns_lband l) - ns_clev (ns69_h c) (ns_lband l)) =
                  ns_clev (ns69_h c) (ns_lband l)` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[NS_PF_SB_JIPOW_JPOW];
    ALL_TAC] THEN
  SUBGOAL_THEN `(y:real^2) IN ns_arect c g (&2 * ns69g_r0 g) lab /\ y IN ns_arect c g (&2 * ns69g_r0 g) lab'`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `ns_slot_system c g` THEN REWRITE_TAC[ns_slot_system] THEN
  DISCH_THEN(MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `lab':num#(int#int#int)#bool`] o
             CONJUNCT2 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[EXTENSION; IN_INTER; NOT_IN_EMPTY] THEN ASM_MESON_TAC[]);;

(* Exclusivity of the velocity amplitudes of distinct labels at a point.   *)
let NS_PF_STATE_VAMP_EXCL = prove
 (`!(c:ns69ctx) (g:ns69geo) us P alpha (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab lab'
    (z:real^(3,1)finite_sum) (y:real^2).
     ns69_setup c g us /\ 6 <= ns69g_n0 g /\
     (!m k. m IN Hs /\ 1 <= k /\ k <= 3 ==> ns_wcls_cut c g P alpha (\lab. wpot lab m k)) /\
     lab IN ns_labels c g /\ lab' IN ns_labels c g /\ ~(lab = lab')
     ==> (!m i. m IN Hs /\ 1 <= i /\ i <= 3
                ==> ns_vamp c g us wpot lab m i (ns_lpt2 (ns69_h c) (ns_lband lab) z y) = Cx(&0)) \/
         (!m i. m IN Hs /\ 1 <= i /\ i <= 3
                ==> ns_vamp c g us wpot lab' m i (ns_lpt2 (ns69_h c) (ns_lband lab') z y) = Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ ns_slot_system c g` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  SUBGOAL_THEN `!l. l IN ns_labels c g ==> ns_clev (ns69_h c) (ns_lband l) <= ns_ilev (ns69_h c) (ns_lband l)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_STATE_CLEV_LE_ILEV THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `(l:num#(int#int#int)#bool) IN ns_labels c g` THEN REWRITE_TAC[ns_labels; IN_ELIM_THM] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC(TAUT `(~p /\ ~q ==> F) ==> p \/ q`) THEN
  REWRITE_TAC[NOT_FORALL_THM; NOT_IMP] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `m1:int` (X_CHOOSE_THEN `i1:num` STRIP_ASSUME_TAC))
    (X_CHOOSE_THEN `m2:int` (X_CHOOSE_THEN `i2:num` STRIP_ASSUME_TAC))) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `lab:num#(int#int#int)#bool`; `m1:int`; `i1:num`;
                 `ns_lpt2 (ns69_h c) (ns_lband lab) z y`] NS_PF_STATE_VAMP_SUPPORT) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `lab':num#(int#int#int)#bool`; `m2:int`; `i2:num`;
                 `ns_lpt2 (ns69_h c) (ns_lband lab') z y`] NS_PF_STATE_VAMP_SUPPORT) THEN
  ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_STATE_ONE_LABEL_X THEN
  MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `lab':num#(int#int#int)#bool`;
                        `z:real^(3,1)finite_sum`; `y:real^2`] THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* Fragment g5: the covariance identity NS_PF_STATE_COV_IDENTITY (with       *)
(* 6 <= n0, see g4).  For zero mean fields the band-n chart                  *)
(* reading of the velocity at angle th is Q^A (bcyl + wcyl(th)); the wave   *)
(* part has angular mean zero, so the fluctuation is Q^A wcyl(th); the      *)
(* covariance is the angular mean of products of label sums of real         *)
(* harmonic waves, with one active label (g4) and paired harmonics m, -m    *)
(* (g1).  A general state reduces to zero mean fields by COV_INVARIANT.     *)
(* ========================================================================= *)

let NS_PF_STATE_CONST_HAS = prove
 (`!c:real^N. ((\s:real^1. c) has_integral (&2 * pi) % c) (interval[lift(&0),lift(&2 * pi)])`,
  GEN_TAC THEN MP_TAC(ISPECL [`lift(&0)`; `lift(&2 * pi)`; `c:real^N`] HAS_INTEGRAL_CONST) THEN
  SUBGOAL_THEN `content(interval[lift(&0),lift(&2 * pi)]) = &2 * pi` (fun th -> REWRITE_TAC[th]) THEN
  SIMP_TAC[CONTENT_1; LIFT_DROP; PI_POS; REAL_ARITH `&0 < pi ==> &0 <= &2 * pi`] THEN REAL_ARITH_TAC);;

let NS_PF_STATE_PHASE_CANCEL = prove
 (`!a b t. Re((a * cexp(ii * Cx t)) * cnj(b * cexp(ii * Cx t))) = Re(a * cnj b)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CNJ_MUL; CNJ_CEXP; CNJ_II; CNJ_CX; COMPLEX_MUL_LNEG] THEN
  SUBGOAL_THEN `(a * cexp(ii * Cx t)) * (cnj b * cexp(--(ii * Cx t))) =
                (a * cnj b) * (cexp(ii * Cx t) * cexp(--(ii * Cx t)))` SUBST1_TAC THENL
   [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  REWRITE_TAC[CEXP_NEG_RMUL; COMPLEX_MUL_RID]);;

let NS_PF_STATE_BCONJ = prove
 (`!(c:ns69ctx) (g:ns69geo) us (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    lab (m:int) j p (z:real^(3,1)finite_sum) (y:real^2).
     (!k q. wpot lab (--m) k q = cnj(wpot lab m k q)) /\
     (!k. 1 <= k /\ k <= 3 ==> (wpot lab m k) differentiable (at p))
     ==> ns_vamp c g us wpot lab (--m) j p * cexp(ii * Cx(ns_kmphase c g us lab (--m) z y)) =
         cnj(ns_vamp c g us wpot lab m j p * cexp(ii * Cx(ns_kmphase c g us lab m z y)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_PF_STATE_VAMP_CONJ; NS_PF_STATE_KMPHASE_NEG] THEN
  REWRITE_TAC[CNJ_MUL; CNJ_CEXP; CNJ_II; CNJ_CX; CX_NEG; COMPLEX_MUL_LNEG; COMPLEX_MUL_RNEG]);;

(* A state with zero mean fields is regular when the state is.             *)
let NS_PF_STATE_ZERO_REGULAR = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm.
     ns_st_regular c g us Hs wpot wpr Psi vth pm
     ==> ns_st_regular c g us Hs wpot wpr (\q. vec 0) (\q. vec 0) pm`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_st_regular; IN_INSERT; NOT_IN_EMPTY] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `G:real^(3,2)finite_sum->real^1` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN ASM_MESON_TAC[]);;

(* The potential amplitudes of an active label are differentiable at its   *)
(* lifted chart point.                                                       *)
let NS_PF_STATE_WPOT_DIFF_AT = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (m:int) lab
    (z:real^(3,1)finite_sum) (y:real^2) k.
     ns69_fixed c /\ ns_wcls_cut c g P alpha (\lab. wpot lab m k) /\ lab IN ns_labs_at c g z y
     ==> (wpot lab m k) differentiable (at (ns_lpt2 (ns69_h c) (ns_lband lab) z y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  UNDISCH_TAC `(lab:num#(int#int#int)#bool) IN ns_labs_at c g z y` THEN
  REWRITE_TAC[ns_labs_at; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                 `\lab. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k`;
                 `lab:num#(int#int#int)#bool`] NS_PF_SB_SUPPORT_OF_CUT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_EDOM_LDOM) THEN
  ASM SET_TAC[]);;

(* The covariance for zero mean fields.                                     *)
let NS_PF_STATE_COV00 = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) n p i j.
     ns69_setup c g us /\ 6 <= ns69g_n0 g /\ FINITE Hs /\ ~(&0 IN Hs) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) (&0) (\lab. wpot lab m i)) /\
     (!m. m IN Hs ==> --m IN Hs) /\
     (!lab m k q. wpot lab (--m) k q = cnj(wpot lab m k q)) /\
     p IN ns_ldom (ns69_h c) /\ 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
     ==> ns_st_cov c g us Hs wpot (\q. vec 0) (\q. vec 0) n i j p =
         lift(sum (ns_labs_at c g (ns_cpoint (ns69_h c) n p (&0)) (ns_Jipow (ns_clev (ns69_h c) n) (sndcart p)))
               (\lab. (ns_bQ n rpow ns_aexp (ns69_h c) * ns_bQ (ns_lband lab) rpow (--(ns_aexp (ns69_h c)))) pow 2 *
                      sum Hs (\m. Re(ns_vamp c g us wpot lab m i
                                       (ns_lpt2 (ns69_h c) (ns_lband lab) (ns_cpoint (ns69_h c) n p (&0))
                                                (ns_Jipow (ns_clev (ns69_h c) n) (sndcart p))) *
                                     cnj(ns_vamp c g us wpot lab m j
                                       (ns_lpt2 (ns69_h c) (ns_lband lab) (ns_cpoint (ns69_h c) n p (&0))
                                                (ns_Jipow (ns_clev (ns69_h c) n) (sndcart p))))))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ ns_slot_system c g /\ 1 <= ns69g_n0 g` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL [ASM_MESON_TAC[ns69_setup]; ASM_MESON_TAC[ns69_setup]; ASM_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `&0`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `n:num`;
                 `p:real^(3,2)finite_sum`] NS_PF_STATE_CCYL00) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[NS_PF_POLAR_CPOINT_POL] THEN
  ABBREV_TAC `m0 = ns_unchart (ns69_h c) n (fstcart (p:real^(3,2)finite_sum))` THEN
  ABBREV_TAC `y0 = ns_Jipow (ns_clev (ns69_h c) n) (sndcart (p:real^(3,2)finite_sum))` THEN
  ABBREV_TAC `Q = ns_bQ n rpow ns_aexp (ns69_h c)` THEN
  SUBGOAL_THEN `&0 < (m0:real^3)$1` ASSUME_TAC THENL
   [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
    REWRITE_TAC[ns_ldom; ns_cdom; IN_ELIM_THM] THEN EXPAND_TAC "m0" THEN
    REWRITE_TAC[ns_unchart; VECTOR_3] THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[SQRT_POS_LT; NS_PF_POLAR_BQ_POS];
    ALL_TAC] THEN
  ABBREV_TAC `z0 = ns_pfpol_pol(pastecart (m0:real^3) (lift(&0)))` THEN
  (* S2: the wave components *)
  SUBGOAL_THEN
   `!th k. 1 <= k /\ k <= 3
           ==> ns_pfpol_cyl (\z. ns_wave_field c g us Hs (ns_aexp (ns69_h c))
                                   (\lab m i p. ns_vamp c g us wpot lab m i p) z y0) (pastecart m0 (lift th))$k =
               sum (ns_labs_at c g z0 y0)
                 (\lab. ns_bQ (ns_lband lab) rpow (--(ns_aexp (ns69_h c))) *
                        sum Hs (\m. Re((ns_vamp c g us wpot lab m k (ns_lpt2 (ns69_h c) (ns_lband lab) z0 y0) *
                                        cexp(ii * Cx(ns_kmphase c g us lab m z0 y0))) *
                                       cexp(ii * Cx((real_of_int m * ns_pfst_kap c g us lab) * th)))))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "z0" THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `ns_aexp (ns69_h c)`;
                   `\lab m i p. ns_vamp c g us wpot lab m i p`; `m0:real^3`; `y0:real^2`; `th:real`; `k:num`]
                  NS_PF_STATE_WCYL) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* name the wave part *)
  SUBGOAL_THEN
   `?w:real->real^3. !th. ns_pfpol_cyl (\z. ns_wave_field c g us Hs (ns_aexp (ns69_h c))
                                              (\lab m i p. ns_vamp c g us wpot lab m i p) z y0)
                                       (pastecart m0 (lift th)) = w th`
  (X_CHOOSE_THEN `w:real->real^3` (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th]))) THENL
   [EXISTS_TAC `\th. ns_pfpol_cyl (\z. ns_wave_field c g us Hs (ns_aexp (ns69_h c))
                                         (\lab m i p. ns_vamp c g us wpot lab m i p) z y0)
                                  (pastecart m0 (lift th))` THEN REWRITE_TAC[];
    ALL_TAC] THEN
  (* S3, S4: the wave part has angular mean zero *)
  SUBGOAL_THEN `((\s. (w:real->real^3) (drop s)) has_integral vec 0) (interval[lift(&0),lift(&2 * pi)])`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[HAS_INTEGRAL_COMPONENTWISE] THEN
    REWRITE_TAC[DIMINDEX_3; VEC_COMPONENT; LIFT_NUM] THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`ns_labs_at c g z0 y0`; `Hs:int->bool`;
                   `\lab:num#(int#int#int)#bool. ns_pfst_kap c g us lab`;
                   `\lab (m:int). ns_vamp c g us wpot lab m k (ns_lpt2 (ns69_h c) (ns_lband lab) z0 y0) *
                                  cexp(ii * Cx(ns_kmphase c g us lab m z0 y0))`;
                   `\lab:num#(int#int#int)#bool. ns_bQ (ns_lband lab) rpow (--(ns_aexp (ns69_h c)))`]
                  NS_PF_STATE_LW_HAS0) THEN
    REWRITE_TAC[LIFT_NUM] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[NS_PF_STATE_LABS_AT_FINITE; NS_PF_STATE_AINT_KAP];
    ALL_TAC] THEN
  (* S5: the mean chart reading *)
  SUBGOAL_THEN
   `ns_cmean (ns69_h c) n (ns_aexp (ns69_h c)) (ns_st_vel c g us Hs wpot (\q. vec 0) (\q. vec 0)) p =
    Q % ns_bcyl c m0`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_cmean; ns_thmean] THEN
    SUBGOAL_THEN
     `((\s. ns_ccyl (ns69_h c) n (ns_aexp (ns69_h c)) (ns_st_vel c g us Hs wpot (\q. vec 0) (\q. vec 0)) p (drop s))
       has_integral ((&2 * pi) % (Q % ns_bcyl c m0))) (interval[lift(&0),lift(&2 * pi)])`
    ASSUME_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_STATE_HAS_INTEGRAL_VALUE THEN
      EXISTS_TAC `(Q:real) % ((&2 * pi) % ns_bcyl c m0 + vec 0)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC HAS_INTEGRAL_CMUL THEN MATCH_MP_TAC HAS_INTEGRAL_ADD THEN
        ASM_REWRITE_TAC[NS_PF_STATE_CONST_HAS];
        VECTOR_ARITH_TAC];
      ALL_TAC] THEN
    FIRST_ASSUM(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
    REWRITE_TAC[VECTOR_MUL_ASSOC] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC PI_POS THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  (* S6: the fluctuation is the wave part *)
  SUBGOAL_THEN
   `!th. ns_ccyl (ns69_h c) n (ns_aexp (ns69_h c)) (ns_st_vel c g us Hs wpot (\q. vec 0) (\q. vec 0)) p th -
         ns_cmean (ns69_h c) n (ns_aexp (ns69_h c)) (ns_st_vel c g us Hs wpot (\q. vec 0) (\q. vec 0)) p =
         Q % (w:real->real^3) th`
  (LABEL_TAC "fluct") THENL
   [ASM_REWRITE_TAC[] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
  (* S9: the angular integral of the wave products *)
  SUBGOAL_THEN
   `((\s. lift((w:real->real^3) (drop s)$i * w (drop s)$j)) has_integral
     lift(&2 * pi * sum (ns_labs_at c g z0 y0)
                    (\lab. (ns_bQ (ns_lband lab) rpow (--(ns_aexp (ns69_h c)))) pow 2 *
                           sum Hs (\m. Re((ns_vamp c g us wpot lab m i (ns_lpt2 (ns69_h c) (ns_lband lab) z0 y0) *
                                           cexp(ii * Cx(ns_kmphase c g us lab m z0 y0))) *
                                          cnj(ns_vamp c g us wpot lab m j (ns_lpt2 (ns69_h c) (ns_lband lab) z0 y0) *
                                              cexp(ii * Cx(ns_kmphase c g us lab m z0 y0))))))))
    (interval[lift(&0),lift(&2 * pi)])`
  (LABEL_TAC "s9") THENL
   [ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`ns_labs_at c g z0 y0`; `Hs:int->bool`;
                   `\lab:num#(int#int#int)#bool. ns_pfst_kap c g us lab`;
                   `\lab (m:int). ns_vamp c g us wpot lab m i (ns_lpt2 (ns69_h c) (ns_lband lab) z0 y0) *
                                  cexp(ii * Cx(ns_kmphase c g us lab m z0 y0))`;
                   `\lab (m:int). ns_vamp c g us wpot lab m j (ns_lpt2 (ns69_h c) (ns_lband lab) z0 y0) *
                                  cexp(ii * Cx(ns_kmphase c g us lab m z0 y0))`;
                   `\lab:num#(int#int#int)#bool. ns_bQ (ns_lband lab) rpow (--(ns_aexp (ns69_h c)))`]
                  NS_PF_STATE_LW_PROD_HAS) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[NS_PF_STATE_LABS_AT_FINITE; NS_PF_STATE_AINT_KAP] THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `m:int`] THEN STRIP_TAC THEN
      MATCH_MP_TAC NS_PF_STATE_BCONJ THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `k:num` THEN STRIP_TAC THEN MATCH_MP_TAC NS_PF_STATE_WPOT_DIFF_AT THEN
      MAP_EVERY EXISTS_TAC [`g:ns69geo`; `ns_lenv c g us`; `&0`] THEN ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `lab':num#(int#int#int)#bool`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `ns_lenv c g us`; `&0`; `Hs:int->bool`;
                     `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                     `lab:num#(int#int#int)#bool`; `lab':num#(int#int#int)#bool`;
                     `z0:real^(3,1)finite_sum`; `y0:real^2`] NS_PF_STATE_VAMP_EXCL) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[] THEN
        UNDISCH_TAC `(lab:num#(int#int#int)#bool) IN ns_labs_at c g z0 y0` THEN
        UNDISCH_TAC `(lab':num#(int#int#int)#bool) IN ns_labs_at c g z0 y0` THEN
        SIMP_TAC[ns_labs_at; IN_ELIM_THM];
        ALL_TAC] THEN
      STRIP_TAC THENL [DISJ1_TAC; DISJ2_TAC] THEN REPEAT STRIP_TAC THEN
      ASM_SIMP_TAC[COMPLEX_MUL_LZERO]];
    ALL_TAC] THEN
  (* S10: the covariance *)
  REWRITE_TAC[ns_st_cov; ns_thmean] THEN USE_THEN "fluct" (fun th -> REWRITE_TAC[th]) THEN
  REWRITE_TAC[VECTOR_MUL_COMPONENT] THEN
  SUBGOAL_THEN
   `(\s:real^1. lift((Q * (w:real->real^3) (drop s)$i) * (Q * w (drop s)$j))) =
    (\s. (Q pow 2) % lift(w (drop s)$i * w (drop s)$j))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; GSYM LIFT_CMUL] THEN GEN_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "s9" (MP_TAC o SPEC `(Q:real) pow 2` o MATCH_MP HAS_INTEGRAL_CMUL) THEN
  REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
  REWRITE_TAC[NS_PF_STATE_PHASE_CANCEL] THEN
  REWRITE_TAC[GSYM LIFT_CMUL; LIFT_EQ] THEN
  REWRITE_TAC[REAL_POW_MUL; GSYM REAL_MUL_ASSOC; SUM_LMUL] THEN
  MP_TAC PI_POS THEN CONV_TAC REAL_FIELD);;

(* The covariance identity.                                                  *)
let NS_PF_STATE_COV_IDENTITY = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm n p i j.
    ns69_setup c g us /\ 6 <= ns69g_n0 g /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
    (!m. m IN Hs ==> --m IN Hs) /\
    (!lab m k q. wpot lab (--m) k q = cnj(wpot lab m k q)) /\
    ns69g_n0 g <= n /\ p IN ns_ldom (ns69_h c) /\ 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
    ==> let h = ns69_h c in
        let z0 = ns_cpoint h n p (&0) and y0 = ns_Jipow (ns_clev h n) (sndcart p) in
        ns_st_cov c g us Hs wpot Psi vth n i j p =
        lift(sum (ns_labs_at c g z0 y0)
               (\lab. (ns_bQ n rpow ns_aexp h * ns_bQ (ns_lband lab) rpow (--(ns_aexp h))) pow 2 *
                      sum Hs (\m. Re(ns_vamp c g us wpot lab m i (ns_lpt2 h (ns_lband lab) z0 y0) *
                                     cnj(ns_vamp c g us wpot lab m j (ns_lpt2 h (ns_lband lab) z0 y0))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                 `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                 `pm:real^(3,2)finite_sum->real^1`;
                 `\q:real^(3,2)finite_sum. --((Psi:real^(3,2)finite_sum->real^1) q)`;
                 `\q:real^(3,2)finite_sum. --((vth:real^(3,2)finite_sum->real^1) q)`;
                 `n:num`; `p:real^(3,2)finite_sum`; `i:num`; `j:num`] NS_PF_STATE_COV_INVARIANT) THEN
  REWRITE_TAC[VECTOR_ADD_RINV] THEN
  ANTS_TAC THENL [ASM_MESON_TAC[NS_PF_STATE_ZERO_REGULAR]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC NS_PF_STATE_COV00 THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ns_st_regular c g us Hs wpot wpr Psi vth pm` THEN
  REWRITE_TAC[ns_st_regular] THEN SIMP_TAC[]);;

