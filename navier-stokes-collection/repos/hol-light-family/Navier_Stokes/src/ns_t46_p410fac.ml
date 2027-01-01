(* ========================================================================= *)
(* Unit ns_t46_p410fac: the first-collar factorization clause of p410_stage2 *)
(* (App B, (B.30)), theorem NS_T46P410B_FACTOR, part of the proof of Props   *)
(* B.3-B.6.                                                                  *)
(* Built on ns_t46_p410b_core.ml (the construction: p410b_set, p410b_cF,     *)
(* p410b_cU, the collar field identities and the integral forms) and on      *)
(* Lemma A.9 (NS_T46L49_A9 of ns_t46_flatprim.ml).                           *)
(* Route: on the first collar, with y = log(X / X0), X0 = 4 / Lam, every    *)
(* difference between the constructed and the natural profile is the flat   *)
(* factor flatw(t1^2, y) times a smooth coefficient; Lemma A.9 (c = t1^2,  *)
(* j = 0) integrates this class into flatw y^3 times smooth.  The stress is *)
(* T0 = flatw(t1^2, y) (ga(y) (F a, -F bs)(X0) + y^3 smooth), whence the   *)
(* factorization, the lower bound by compactness and the jet bounds by      *)
(* weighted jet classes (as in ns_t46_l49x, Prop A.10).                      *)
(* ========================================================================= *)

needs "src/ns_t46_p410b_core.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Flat classes in the collar variable w = (y, eta).  p410fac_sm e1 f: f is  *)
(* smooth near the closed strip [-e1, e1] x [-1, 1]; p410fac_fl t1 e1 f:    *)
(* f = flatw(t1^2, y) r with r smooth, for y <= e1 and abs eta <= 1;        *)
(* p410fac_fl3: the same with the factor flatw(t1^2, y) y^3.                *)
(* ------------------------------------------------------------------------- *)

let p410fac_sm = new_definition
 `p410fac_sm e1 (f:real^2->real) <=>
    ?W. open W /\ ns_bp_cstrip (--e1) e1 SUBSET W /\ smooth_map_on W (\w. lift(f w))`;;

let p410fac_fl = new_definition
 `p410fac_fl t1 e1 (f:real^2->real) <=>
    ?r. p410fac_sm e1 r /\
        !w:real^2. w$1 <= e1 /\ abs(w$2) <= &1 ==> f w = ns_bp_flatw (t1 pow 2) (w$1) * r w`;;

let p410fac_fl3 = new_definition
 `p410fac_fl3 t1 e1 (f:real^2->real) <=>
    ?r. p410fac_sm e1 r /\
        !w:real^2. w$1 <= e1 /\ abs(w$2) <= &1
                   ==> f w = ns_bp_flatw (t1 pow 2) (w$1) * w$1 pow 3 * r w`;;

let NS_T46P410FAC_SM_INTER = prove
 (`!e1 (f:real^2->real) g.
     p410fac_sm e1 f /\ p410fac_sm e1 g
     ==> ?W. open W /\ ns_bp_cstrip (--e1) e1 SUBSET W /\
             smooth_map_on W (\w. lift(f w)) /\ smooth_map_on W (\w. lift(g w))`,
  REWRITE_TAC[p410fac_sm] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `W INTER W':real^2->bool` THEN ASM_SIMP_TAC[OPEN_INTER; SUBSET_INTER] THEN
  CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
  ASM_MESON_TAC[INTER_SUBSET]);;

let NS_T46P410FAC_SM_ADD = prove
 (`!e1 (f:real^2->real) g.
     p410fac_sm e1 f /\ p410fac_sm e1 g ==> p410fac_sm e1 (\w. f w + g w)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP NS_T46P410FAC_SM_INTER) THEN
  STRIP_TAC THEN REWRITE_TAC[p410fac_sm] THEN EXISTS_TAC `W:real^2->bool` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46L49X_SL_ADD THEN ASM_REWRITE_TAC[]);;

let NS_T46P410FAC_SM_SUB = prove
 (`!e1 (f:real^2->real) g.
     p410fac_sm e1 f /\ p410fac_sm e1 g ==> p410fac_sm e1 (\w. f w - g w)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP NS_T46P410FAC_SM_INTER) THEN
  STRIP_TAC THEN REWRITE_TAC[p410fac_sm] THEN EXISTS_TAC `W:real^2->bool` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46L49X_SL_SUB THEN ASM_REWRITE_TAC[]);;

let NS_T46P410FAC_SM_MUL = prove
 (`!e1 (f:real^2->real) g.
     p410fac_sm e1 f /\ p410fac_sm e1 g ==> p410fac_sm e1 (\w. f w * g w)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP NS_T46P410FAC_SM_INTER) THEN
  STRIP_TAC THEN REWRITE_TAC[p410fac_sm] THEN EXISTS_TAC `W:real^2->bool` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46L49X_SL_MUL THEN ASM_REWRITE_TAC[]);;

let NS_T46P410FAC_SM_NEG = prove
 (`!e1 (f:real^2->real). p410fac_sm e1 f ==> p410fac_sm e1 (\w. --(f w))`,
  REWRITE_TAC[p410fac_sm] THEN REPEAT STRIP_TAC THEN EXISTS_TAC `W:real^2->bool` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46L49X_SL_NEG THEN ASM_REWRITE_TAC[]);;

let NS_T46P410FAC_SM_CONST = prove
 (`!e1 c. p410fac_sm e1 (\w:real^2. c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410fac_sm] THEN EXISTS_TAC `(:real^2)` THEN
  REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV; NS_T46L49X_SL_CONST]);;

let NS_T46P410FAC_SM_COORD = prove
 (`!e1 k. p410fac_sm e1 (\w:real^2. w$k)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410fac_sm] THEN EXISTS_TAC `(:real^2)` THEN
  SIMP_TAC[OPEN_UNIV; SUBSET_UNIV; NS_T46L49X_SL_COORD]);;

let NS_T46P410FAC_SM_POW = prove
 (`!e1 (f:real^2->real) n. p410fac_sm e1 f ==> p410fac_sm e1 (\w. f w pow n)`,
  REWRITE_TAC[p410fac_sm] THEN REPEAT STRIP_TAC THEN EXISTS_TAC `W:real^2->bool` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46L49X_SL_POW THEN ASM_REWRITE_TAC[]);;

let NS_T46P410FAC_SM_FLATW = prove
 (`!e1 c. &0 < c ==> p410fac_sm e1 (\w:real^2. ns_bp_flatw c (w$1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410fac_sm] THEN EXISTS_TAC `(:real^2)` THEN
  REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN MATCH_MP_TAC NS_T46L49X_SL_COMP THEN
  ASM_SIMP_TAC[OPEN_UNIV; NS_T46L49X_SL_COORD; NS_T46L49X_FLATW_SMOOTH]);;

(* The flat classes: closure rules.                                          *)
let NS_T46P410FAC_FL_ADD = prove
 (`!t1 e1 (f:real^2->real) g.
     p410fac_fl t1 e1 f /\ p410fac_fl t1 e1 g ==> p410fac_fl t1 e1 (\w. f w + g w)`,
  REWRITE_TAC[p410fac_fl] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `\w:real^2. r w + r' w` THEN ASM_SIMP_TAC[NS_T46P410FAC_SM_ADD] THEN
  REAL_ARITH_TAC);;

let NS_T46P410FAC_FL_SUB = prove
 (`!t1 e1 (f:real^2->real) g.
     p410fac_fl t1 e1 f /\ p410fac_fl t1 e1 g ==> p410fac_fl t1 e1 (\w. f w - g w)`,
  REWRITE_TAC[p410fac_fl] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `\w:real^2. r w - r' w` THEN ASM_SIMP_TAC[NS_T46P410FAC_SM_SUB] THEN
  REAL_ARITH_TAC);;

let NS_T46P410FAC_FL_NEG = prove
 (`!t1 e1 (f:real^2->real). p410fac_fl t1 e1 f ==> p410fac_fl t1 e1 (\w. --(f w))`,
  REWRITE_TAC[p410fac_fl] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `\w:real^2. --(r w)` THEN ASM_SIMP_TAC[NS_T46P410FAC_SM_NEG] THEN
  REAL_ARITH_TAC);;

let NS_T46P410FAC_FL_LMUL = prove
 (`!t1 e1 (a:real^2->real) f.
     p410fac_sm e1 a /\ p410fac_fl t1 e1 f ==> p410fac_fl t1 e1 (\w. a w * f w)`,
  REWRITE_TAC[p410fac_fl] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `\w:real^2. a w * r w` THEN ASM_SIMP_TAC[NS_T46P410FAC_SM_MUL] THEN
  REAL_ARITH_TAC);;

let NS_T46P410FAC_FL_RMUL = prove
 (`!t1 e1 (a:real^2->real) f.
     p410fac_fl t1 e1 f /\ p410fac_sm e1 a ==> p410fac_fl t1 e1 (\w. f w * a w)`,
  REWRITE_TAC[p410fac_fl] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `\w:real^2. r w * a w` THEN ASM_SIMP_TAC[NS_T46P410FAC_SM_MUL] THEN
  REAL_ARITH_TAC);;

let NS_T46P410FAC_FL_MUL = prove
 (`!t1 e1 (f:real^2->real) g.
     &0 < t1 /\ p410fac_fl t1 e1 f /\ p410fac_fl t1 e1 g ==> p410fac_fl t1 e1 (\w. f w * g w)`,
  REWRITE_TAC[p410fac_fl] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `\w:real^2. r w * ns_bp_flatw (t1 pow 2) (w$1) * r' w` THEN
  ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410FAC_SM_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46P410FAC_SM_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46P410FAC_SM_FLATW THEN ASM_SIMP_TAC[REAL_POW_LT];
    REAL_ARITH_TAC]);;

let NS_T46P410FAC_FL3_FL = prove
 (`!t1 e1 (f:real^2->real). p410fac_fl3 t1 e1 f ==> p410fac_fl t1 e1 f`,
  REWRITE_TAC[p410fac_fl; p410fac_fl3] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `\w:real^2. w$1 pow 3 * r w` THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC NS_T46P410FAC_SM_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_T46P410FAC_SM_POW THEN REWRITE_TAC[NS_T46P410FAC_SM_COORD]);;

let NS_T46P410FAC_FL3_ADD = prove
 (`!t1 e1 (f:real^2->real) g.
     p410fac_fl3 t1 e1 f /\ p410fac_fl3 t1 e1 g ==> p410fac_fl3 t1 e1 (\w. f w + g w)`,
  REWRITE_TAC[p410fac_fl3] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `\w:real^2. r w + r' w` THEN ASM_SIMP_TAC[NS_T46P410FAC_SM_ADD] THEN
  REAL_ARITH_TAC);;

let NS_T46P410FAC_FL3_SUB = prove
 (`!t1 e1 (f:real^2->real) g.
     p410fac_fl3 t1 e1 f /\ p410fac_fl3 t1 e1 g ==> p410fac_fl3 t1 e1 (\w. f w - g w)`,
  REWRITE_TAC[p410fac_fl3] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `\w:real^2. r w - r' w` THEN ASM_SIMP_TAC[NS_T46P410FAC_SM_SUB] THEN
  REAL_ARITH_TAC);;

let NS_T46P410FAC_FL3_LMUL = prove
 (`!t1 e1 (a:real^2->real) f.
     p410fac_sm e1 a /\ p410fac_fl3 t1 e1 f ==> p410fac_fl3 t1 e1 (\w. a w * f w)`,
  REWRITE_TAC[p410fac_fl3] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `\w:real^2. a w * r w` THEN ASM_SIMP_TAC[NS_T46P410FAC_SM_MUL] THEN
  REAL_ARITH_TAC);;

let NS_T46P410FAC_FL3_RMUL = prove
 (`!t1 e1 (a:real^2->real) f.
     p410fac_fl3 t1 e1 f /\ p410fac_sm e1 a ==> p410fac_fl3 t1 e1 (\w. f w * a w)`,
  REWRITE_TAC[p410fac_fl3] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `\w:real^2. r w * a w` THEN ASM_SIMP_TAC[NS_T46P410FAC_SM_MUL] THEN
  REAL_ARITH_TAC);;

let NS_T46P410FAC_FL_EQ = prove
 (`!t1 e1 (f:real^2->real) g.
     (!w:real^2. w$1 <= e1 /\ abs(w$2) <= &1 ==> f w = g w) /\ p410fac_fl t1 e1 g
     ==> p410fac_fl t1 e1 f`,
  REWRITE_TAC[p410fac_fl] THEN REPEAT STRIP_TAC THEN EXISTS_TAC `r:real^2->real` THEN
  ASM_SIMP_TAC[]);;

let NS_T46P410FAC_FL3_EQ = prove
 (`!t1 e1 (f:real^2->real) g.
     (!w:real^2. w$1 <= e1 /\ abs(w$2) <= &1 ==> f w = g w) /\ p410fac_fl3 t1 e1 g
     ==> p410fac_fl3 t1 e1 f`,
  REWRITE_TAC[p410fac_fl3] THEN REPEAT STRIP_TAC THEN EXISTS_TAC `r:real^2->real` THEN
  ASM_SIMP_TAC[]);;

(* Lemma A.9 with c = t1^2, j = 0: the primitive from 0 of a flat function. *)
let NS_T46P410FAC_FL3_PRIM = prove
 (`!t1 e1 (r:real^2->real).
     &0 < t1 /\ &0 < e1 /\ p410fac_sm e1 r
     ==> ?B. p410fac_sm e1 B /\
             !w:real^2. w$1 <= e1 /\ abs(w$2) <= &1
                        ==> (\u. ns_bp_flatw (t1 pow 2) u * r(vector[u; w$2]))
                              real_integrable_on real_interval[&0, w$1] /\
                            real_integral (real_interval[&0, w$1])
                              (\u. ns_bp_flatw (t1 pow 2) u * r(vector[u; w$2])) =
                            ns_bp_flatw (t1 pow 2) (w$1) * w$1 pow 3 * B w`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`t1 pow 2`; `0`; `e1:real`; `\w:real^2. lift(r w)`] NS_T46L49_A9) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_POW_LT] THEN UNDISCH_TAC `p410fac_sm e1 r` THEN
    REWRITE_TAC[p410fac_sm];
    ALL_TAC] THEN
  REWRITE_TAC[LIFT_DROP; real_pow; REAL_INV_1; REAL_MUL_LID; REAL_SUB_RZERO; RPOW_POW] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real^2->real^1`
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `W:real^2->bool` STRIP_ASSUME_TAC)
                     (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "id")))) THEN
  EXISTS_TAC `\w:real^2. inv(&2) * drop(B w)` THEN CONJ_TAC THENL
   [REWRITE_TAC[p410fac_sm] THEN EXISTS_TAC `W:real^2->bool` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[LIFT_CMUL; LIFT_DROP] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
  ASM_CASES_TAC `&0 < (w:real^2)$1` THENL
   [USE_THEN "id" (MP_TAC o SPECL [`(w:real^2)$1`; `(w:real^2)$2`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[NS_T46P410_VECTOR2_ETA] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_bp_flatw (t1 pow 2) ((w:real^2)$1) = &0` SUBST1_TAC THENL
   [REWRITE_TAC[ns_bp_flatw] THEN COND_CASES_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_LZERO] THEN
  ASM_CASES_TAC `(w:real^2)$1 = &0` THENL
   [ASM_REWRITE_TAC[REAL_INTEGRAL_REFL; REAL_INTEGRABLE_ON_REFL];
    SUBGOAL_THEN `real_interval[&0, (w:real^2)$1] = {}` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_INTERVAL_EQ_EMPTY] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_INTEGRAL_EMPTY; REAL_INTEGRABLE_ON_EMPTY]]]);;

(* A function k(t) with k(X0 e^u) X0 e^u = flatw(t1^2, u) r(u, eta) for     *)
(* u <= e1: its integral over [0, X0 e^y] is flatw(t1^2, y) y^3 B(y, eta).   *)
let NS_T46P410FAC_K_ZERO = prove
 (`!t1 X0 (r:real^2->real) (k:real->real) eta e1.
     &0 < X0 /\ &0 <= e1 /\
     (!u. u <= e1 ==> k(X0 * exp u) * (X0 * exp u) = ns_bp_flatw (t1 pow 2) u * r(vector[u; eta]))
     ==> !x. &0 < x /\ x <= X0 ==> k x = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:real` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `log(x / X0)`) THEN
  SUBGOAL_THEN `log(x / X0) <= &0` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410B_LOG_NONPOS THEN ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_LDIV_EQ] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `X0 * exp(log(x / X0)) = x` SUBST1_TAC THENL
   [ASM_SIMP_TAC[EXP_LOG; REAL_LT_DIV] THEN UNDISCH_TAC `&0 < X0` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_bp_flatw (t1 pow 2) (log(x / X0)) = &0` SUBST1_TAC THENL
   [REWRITE_TAC[ns_bp_flatw] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_ENTIRE] THEN ASM_REAL_ARITH_TAC);;

let NS_T46P410FAC_K_INT0 = prove
 (`!(k:real->real) a. (!x. &0 < x /\ x <= a ==> k x = &0)
                      ==> real_integral (real_interval[&0,a]) k = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:real->real`; `\x:real. &0`; `{&0}`; `real_interval[&0,a]`]
                REAL_INTEGRAL_SPIKE) THEN
  REWRITE_TAC[REAL_NEGLIGIBLE_SING; REAL_INTEGRAL_0; IN_DIFF; IN_SING; IN_REAL_INTERVAL] THEN
  DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC);;

(* Continuity along the first coordinate of a map smooth near the strip.  *)
let NS_T46P410FAC_SM_LINE_CONT = prove
 (`!e1 (r:real^2->real) eta a b.
     p410fac_sm e1 r /\ --e1 <= a /\ b <= e1 /\ abs eta <= &1
     ==> (\u. r(vector[u; eta])) real_continuous_on real_interval[a,b]`,
  REWRITE_TAC[p410fac_sm] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`W:real^2->bool`; `\w:real^2. lift(r w)`; `eta:real`; `real_interval[a,b]`]
                NSMF_PV_CONT) THEN
  ASM_REWRITE_TAC[ns_pv; LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
  REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC);;

let NS_T46P410FAC_FLATW_CONT = prove
 (`!c s. &0 < c ==> (ns_bp_flatw c) real_continuous_on s`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN
  EXISTS_TAC `(:real)` THEN REWRITE_TAC[SUBSET_UNIV; REAL_CONTINUOUS_ON] THEN
  REWRITE_TAC[IMAGE_LIFT_UNIV] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
  ASM_SIMP_TAC[NS_T46L49X_FLATW_SMOOTH]);;

let NS_T46P410FAC_T_INT = prove
 (`!t1 e1 Lam (r:real^2->real).
     &0 < t1 /\ &0 < e1 /\ &0 < Lam /\ p410fac_sm e1 r
     ==> ?B. p410fac_sm e1 B /\
             !(k:real->real) eta.
               abs eta <= &1 /\
               (!u. u <= e1 ==> k(&4 / Lam * exp u) * (&4 / Lam * exp u) =
                                ns_bp_flatw (t1 pow 2) u * r(vector[u; eta]))
               ==> !y. y <= e1
                       ==> real_integral (real_interval[&0, &4 / Lam * exp y]) k =
                           ns_bp_flatw (t1 pow 2) y * y pow 3 * B(vector[y; eta])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `e1:real`; `r:real^2->real`] NS_T46P410FAC_FL3_PRIM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real^2->real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "prim"))) THEN
  EXISTS_TAC `B:real^2->real` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`k:real->real`; `eta:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "kid")) THEN
  X_GEN_TAC `y:real` THEN DISCH_TAC THEN
  ABBREV_TAC `X0 = &4 / Lam` THEN
  SUBGOAL_THEN `&0 < X0` ASSUME_TAC THENL
   [EXPAND_TAC "X0" THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`t1:real`; `X0:real`; `r:real^2->real`; `k:real->real`; `eta:real`; `e1:real`]
                NS_T46P410FAC_K_ZERO) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN USE_THEN "kid" ACCEPT_TAC; DISCH_TAC] THEN
  ASM_CASES_TAC `&0 < y` THENL
   [ALL_TAC;
    SUBGOAL_THEN `ns_bp_flatw (t1 pow 2) y = &0` SUBST1_TAC THENL
     [REWRITE_TAC[ns_bp_flatw] THEN COND_CASES_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_LZERO] THEN MATCH_MP_TAC NS_T46P410FAC_K_INT0 THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `X0 * exp y` THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    ASM_REAL_ARITH_TAC] THEN
  SUBGOAL_THEN `X0 <= X0 * exp y` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN GEN_REWRITE_TAC LAND_CONV [GSYM REAL_EXP_0] THEN
    REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `f = \u. ns_bp_flatw (t1 pow 2) u * (r:real^2->real)(vector[u; eta])` THEN
  SUBGOAL_THEN `f real_continuous_on real_interval[&0,y]` ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN
    ASM_SIMP_TAC[NS_T46P410FAC_FLATW_CONT; REAL_POW_LT; ETA_AX] THEN
    MATCH_MP_TAC NS_T46P410FAC_SM_LINE_CONT THEN EXISTS_TAC `e1:real` THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the substitution u = log(s / X0) on [X0, X0 e^y] *)
  SUBGOAL_THEN `log(X0 / X0) = &0 /\ log((X0 * exp y) / X0) = y` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_DIV_REFL; REAL_LT_IMP_NZ; LOG_1] THEN
    SUBGOAL_THEN `(X0 * exp y) / X0 = exp y` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < X0` THEN CONV_TAC REAL_FIELD; REWRITE_TAC[LOG_EXP]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!s. &0 < s ==> ((\s. log(s / X0)) has_real_derivative inv s) (atreal s)`
  ASSUME_TAC THENL
   [X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < s / X0 /\ ~(X0 = &0)` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_IMP_NZ]; ALL_TAC] THEN
    MP_TAC(DISCH_ALL(REAL_DIFF_CONV `((\s. log(s / X0)) has_real_derivative f) (atreal s)`)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    UNDISCH_TAC `&0 < s` THEN UNDISCH_TAC `&0 < X0` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `(\s. log(s / X0)) real_continuous_on real_interval[X0, X0 * exp y]` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN; IN_REAL_INTERVAL] THEN
    X_GEN_TAC `s:real` THEN STRIP_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_WITHINREAL THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_IMP_CONTINUOUS_ATREAL THEN EXISTS_TAC `inv s` THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (\s. log(s / X0)) (real_interval[X0, X0 * exp y]) SUBSET real_interval[&0,y]`
  ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_REAL_INTERVAL] THEN X_GEN_TAC `s:real` THEN
    STRIP_TAC THEN SUBGOAL_THEN `&0 < s` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_MUL_LID];
      SUBST1_TAC(SYM(ASSUME `log((X0 * exp y) / X0) = y`)) THEN
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_DIV2_EQ] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`f:real->real`; `\s. log(s / X0)`; `\s:real. inv s`; `X0:real`; `X0 * exp y`;
                 `&0`; `y:real`; `{}:real->bool`] HAS_REAL_INTEGRAL_SUBSTITUTION) THEN
  ASM_REWRITE_TAC[COUNTABLE_EMPTY; DIFF_EMPTY] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN FIRST_ASSUM MATCH_MP_TAC THEN
      ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `(k has_real_integral real_integral (real_interval[&0,y]) f)
                (real_interval[X0, X0 * exp y])` ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN
    EXISTS_TAC `\s. f(log(s / X0)) * inv s` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[IN_REAL_INTERVAL] THEN X_GEN_TAC `s:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < s` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `log(s / X0) <= e1` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `y:real` THEN ASM_REWRITE_TAC[] THEN
      SUBST1_TAC(SYM(ASSUME `log((X0 * exp y) / X0) = y`)) THEN
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN
      ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_DIV2_EQ];
      ALL_TAC] THEN
    USE_THEN "kid" (MP_TAC o C MATCH_MP (ASSUME `log(s / X0) <= e1`) o SPEC `log(s / X0)`) THEN
    SUBGOAL_THEN `X0 * exp(log(s / X0)) = s` SUBST1_TAC THENL
     [ASM_SIMP_TAC[EXP_LOG; REAL_LT_DIV] THEN UNDISCH_TAC `&0 < X0` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    EXPAND_TAC "f" THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    UNDISCH_TAC `&0 < s` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `(k has_real_integral &0) (real_interval[&0, X0])` ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_REAL_INTEGRAL_SPIKE THEN
    MAP_EVERY EXISTS_TAC [`\x:real. &0`; `{&0}`] THEN
    REWRITE_TAC[REAL_NEGLIGIBLE_SING; HAS_REAL_INTEGRAL_0; IN_DIFF; IN_SING; IN_REAL_INTERVAL] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:real->real`; `&0`; `real_integral (real_interval[&0,y]) f`; `&0`;
                 `X0 * exp y`; `X0:real`] HAS_REAL_INTEGRAL_COMBINE) THEN
  ASM_REWRITE_TAC[REAL_ADD_LID] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  USE_THEN "prim" (MP_TAC o SPEC `vector[y; eta]:real^2`) THEN
  REWRITE_TAC[VECTOR_2] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXPAND_TAC "f" THEN SIMP_TAC[]);;

(* The flat class integrates into flatw(t1^2, y) y^3 smooth along the rays. *)
let NS_T46P410FAC_T_FL3 = prove
 (`!t1 e1 Lam (k:real->real->real).
     &0 < t1 /\ &0 < e1 /\ &0 < Lam /\
     p410fac_fl t1 e1 (\w. k (w$2) (&4 / Lam * exp(w$1)) * (&4 / Lam * exp(w$1)))
     ==> p410fac_fl3 t1 e1
           (\w. real_integral (real_interval[&0, &4 / Lam * exp(w$1)]) (k (w$2)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410fac_fl] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `r:real^2->real` STRIP_ASSUME_TAC)))) THEN
  MP_TAC(SPECL [`t1:real`; `e1:real`; `Lam:real`; `r:real^2->real`] NS_T46P410FAC_T_INT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `B:real^2->real` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[p410fac_fl3] THEN EXISTS_TAC `B:real^2->real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`(k:real->real->real) ((w:real^2)$2)`; `(w:real^2)$2`] o check
    (fun th -> can (find_term ((=) `B:real^2->real`)) (concl th) && is_forall(concl th))) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `u:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `vector[u; (w:real^2)$2]:real^2`) THEN
    REWRITE_TAC[VECTOR_2] THEN ASM_REWRITE_TAC[];
    DISCH_THEN(MP_TAC o SPEC `(w:real^2)$1`) THEN
    ASM_REWRITE_TAC[NS_T46P410_VECTOR2_ETA]]);;

(* ------------------------------------------------------------------------- *)
(* The collar variable: t = X0 e^u (X0 = 4 / Lam), the natural point        *)
(* p(u) = psi(t) = t exp(-Ea(u)), and the flat atoms ea = flatw(t1^2, u) ga *)
(* and exp(-Ea) - 1 = flatw(t1^2, u) u^3 B.                                  *)
(* ------------------------------------------------------------------------- *)

let p410fac_t = new_definition
 `p410fac_t Lam u = &4 / Lam * exp u`;;

let p410fac_p = new_definition
 `p410fac_p t1 k0 Lam u = p410b_psi t1 k0 Lam (p410fac_t Lam u)`;;

let p410fac_ga = new_definition
 `p410fac_ga t1 k0 u = (&1 - k0) / (ns_bp_flatw (t1 pow 2) u + ns_bp_flatw (&1) (&1 - u / t1))`;;

let p410fac_par = new_definition
 `p410fac_par t1 k0 Lam <=>
    &0 < t1 /\ &0 <= k0 /\ k0 <= &1 /\ &1 < &3 * Lam /\ t1 <= log(&3 * Lam)`;;

let NS_T46P410FAC_T_POS = prove
 (`!Lam u. &0 < Lam ==> &0 < p410fac_t Lam u`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410fac_t] THEN MATCH_MP_TAC REAL_LT_MUL THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_EXP_POS_LT; REAL_ARITH `&0 < &4`]);;

let NS_T46P410FAC_LG_T = prove
 (`!Lam (g:real->real) u.
     &0 < Lam /\ (!y. y <= &0 ==> g y = &0) ==> p410b_lg Lam g (p410fac_t Lam u) = g u`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410b_lg; p410fac_t] THEN COND_CASES_TAC THENL
   [UNDISCH_TAC `&4 / Lam * exp u <= &2 / Lam` THEN
    SUBGOAL_THEN `&2 / Lam = &4 / Lam * (&1 / &2)` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < &4 / Lam` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < &4`]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LMUL_EQ] THEN DISCH_TAC THEN
    CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `~(&0 < u) ==> u <= &0`) THEN DISCH_TAC THEN
    MP_TAC(SPEC `u:real` REAL_EXP_LE_X) THEN ASM_REAL_ARITH_TAC;
    AP_TERM_TAC THEN
    SUBGOAL_THEN `(&4 / Lam * exp u) * Lam / &4 = exp u` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD; REWRITE_TAC[LOG_EXP]]]);;

let NS_T46P410FAC_COLLAR_FORMS = prove
 (`!t1 k0 Lam u.
     p410fac_par t1 k0 Lam
     ==> &0 < Lam /\ &0 < p410fac_t Lam u /\
         p410b_lg Lam (p410b_ea t1 k0 Lam) (p410fac_t Lam u) = p410b_ea t1 k0 Lam u /\
         p410b_lg Lam (p410b_Ea t1 k0 Lam) (p410fac_t Lam u) = p410b_Ea t1 k0 Lam u /\
         p410fac_p t1 k0 Lam u = p410fac_t Lam u * exp(--(p410b_Ea t1 k0 Lam u)) /\
         p410b_psid t1 k0 Lam (p410fac_t Lam u) =
         exp(--(p410b_Ea t1 k0 Lam u)) * (&1 - p410b_ea t1 k0 Lam u) /\
         &0 < p410fac_p t1 k0 Lam u /\
         p410fac_t Lam u * p410b_psid t1 k0 Lam (p410fac_t Lam u) =
         (&1 - p410b_ea t1 k0 Lam u) * p410fac_p t1 k0 Lam u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410fac_par] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_EA_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_EA_INT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `p410b_lg Lam (p410b_ea t1 k0 Lam) (p410fac_t Lam u) = p410b_ea t1 k0 Lam u /\
                p410b_lg Lam (p410b_Ea t1 k0 Lam) (p410fac_t Lam u) = p410b_Ea t1 k0 Lam u`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_T46P410FAC_LG_T THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`Lam:real`; `u:real`] NS_T46P410FAC_T_POS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  SUBGOAL_THEN `p410fac_p t1 k0 Lam u = p410fac_t Lam u * exp(--(p410b_Ea t1 k0 Lam u))`
  ASSUME_TAC THENL [ASM_REWRITE_TAC[p410fac_p; p410b_psi]; ALL_TAC] THEN
  SUBGOAL_THEN `p410b_psid t1 k0 Lam (p410fac_t Lam u) =
                exp(--(p410b_Ea t1 k0 Lam u)) * (&1 - p410b_ea t1 k0 Lam u)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[p410b_psid]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[REAL_EXP_POS_LT]; REAL_ARITH_TAC]);;

(* The flat atom ea = flatw(t1^2, u) ga(u) on u <= e1 <= t1 / 2.            *)
let NS_T46P410FAC_FLATW1_SCALE = prove
 (`!t1 u. &0 < t1 ==> ns_bp_flatw (&1) (u / t1) = ns_bp_flatw (t1 pow 2) u`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_flatw] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LZERO] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `~(u = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `&0 < t1` THEN CONV_TAC REAL_FIELD);;

let NS_T46P410FAC_GA_DEN = prove
 (`!t1 u. &0 < t1 /\ u < t1
          ==> &0 < ns_bp_flatw (t1 pow 2) u + ns_bp_flatw (&1) (&1 - u / t1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t1 pow 2`; `u:real`] NS_T46P410B_FLATW_POS_LE) THEN
  MP_TAC(SPECL [`&1`; `&1 - u / t1`] NS_T46P410B_FLATW_POS) THEN ANTS_TAC THENL
   [REWRITE_TAC[REAL_SUB_LT] THEN ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_MUL_LID]; ALL_TAC] THEN
  REAL_ARITH_TAC);;

let NS_T46P410FAC_SM_GA = prove
 (`!t1 k0 e1. &0 < t1 /\ e1 < t1 ==> p410fac_sm e1 (\w. p410fac_ga t1 k0 (w$1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410fac_sm; p410fac_ga] THEN
  EXISTS_TAC `{w:real^2 | w$1 < t1}` THEN
  REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; ns_bp_cstrip; IN_ELIM_THM] THEN ASM_MESON_TAC[REAL_LET_TRANS];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46L49X_SL_DIV THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT] THEN
  REWRITE_TAC[NS_T46L49X_SL_CONST; IN_ELIM_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46L49X_SL_ADD THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT] THEN
    CONJ_TAC THEN MATCH_MP_TAC NS_T46L49X_SL_COMP THEN
    ASM_SIMP_TAC[OPEN_HALFSPACE_COMPONENT_LT; NS_T46L49X_FLATW_SMOOTH; REAL_POW_LT;
                 REAL_LT_01] THEN
    TRY(MATCH_MP_TAC NS_T46L49X_SL_COORD THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT]) THEN
    MATCH_MP_TAC NS_T46L49X_SL_SUB THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT] THEN
    REWRITE_TAC[NS_T46L49X_SL_CONST] THEN MATCH_MP_TAC NS_T46L49X_SL_DIV THEN
    SIMP_TAC[OPEN_HALFSPACE_COMPONENT_LT; NS_T46L49X_SL_CONST; NS_T46L49X_SL_COORD] THEN
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
    MATCH_MP_TAC NS_T46P410FAC_GA_DEN THEN ASM_REWRITE_TAC[]]);;

let NS_T46P410FAC_EA_FORM = prove
 (`!t1 k0 Lam u.
     p410fac_par t1 k0 Lam /\ u < t1
     ==> p410b_ea t1 k0 Lam u = ns_bp_flatw (t1 pow 2) u * p410fac_ga t1 k0 u`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410fac_par] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_EA_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:real`) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[p410b_st; p410fac_ga] THEN
  ASM_SIMP_TAC[NS_T46P410FAC_FLATW1_SCALE] THEN
  MP_TAC(SPECL [`t1:real`; `u:real`] NS_T46P410FAC_GA_DEN) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ns_bp_flatw (t1 pow 2) u`, `a:real`) THEN
  SPEC_TAC(`ns_bp_flatw (&1) (&1 - u / t1)`, `b:real`) THEN
  REPEAT GEN_TAC THEN CONV_TAC REAL_FIELD);;

let NS_T46P410FAC_FL_EA = prove
 (`!t1 k0 Lam e1.
     p410fac_par t1 k0 Lam /\ e1 < t1 ==> p410fac_fl t1 e1 (\w. p410b_ea t1 k0 Lam (w$1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410fac_fl] THEN
  EXISTS_TAC `\w:real^2. p410fac_ga t1 k0 (w$1)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410FAC_SM_GA THEN ASM_MESON_TAC[p410fac_par]; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN BETA_TAC THEN MATCH_MP_TAC NS_T46P410FAC_EA_FORM THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

(* Copied from NS_T46L49X_SL_INV of ns_t46_l49x.ml, renamed. *)
let NS_T46P410FAC_SL_INV = prove
 (`!s (f:real^M->real). open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> ~(f x = &0))
     ==> smooth_map_on s (\x. lift(inv(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_INV) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

(* Smoothness of the functions of u alone that enter the coefficients.     *)
let NS_T46P410FAC_SM_U = prove
 (`!e1 (g:real->real). smooth_map_on (:real^1) (lift o g o drop)
                       ==> p410fac_sm e1 (\w. g(w$1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410fac_sm] THEN EXISTS_TAC `(:real^2)` THEN
  REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN MATCH_MP_TAC NS_T46L49X_SL_COMP THEN
  ASM_SIMP_TAC[OPEN_UNIV; NS_T46L49X_SL_COORD]);;

let NS_T46P410FAC_SM_EXPF = prove
 (`!e1 (f:real^2->real). p410fac_sm e1 f ==> p410fac_sm e1 (\w. exp(f w))`,
  REWRITE_TAC[p410fac_sm] THEN REPEAT STRIP_TAC THEN EXISTS_TAC `W:real^2->bool` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46L49X_SL_EXP THEN ASM_REWRITE_TAC[]);;

let NS_T46P410FAC_SM_EA = prove
 (`!t1 k0 Lam e1.
     p410fac_par t1 k0 Lam
     ==> p410fac_sm e1 (\w. p410b_ea t1 k0 Lam (w$1)) /\
         p410fac_sm e1 (\w. p410b_Ea t1 k0 Lam (w$1)) /\
         p410fac_sm e1 (\w. exp(--(p410b_Ea t1 k0 Lam (w$1)))) /\
         p410fac_sm e1 (\w. p410fac_t Lam (w$1)) /\
         (&0 < Lam ==> p410fac_sm e1 (\w. inv(p410fac_t Lam (w$1))))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410fac_par] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_EA_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_EA_INT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `p410fac_sm e1 (\w. p410b_ea t1 k0 Lam (w$1))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410FAC_SM_U THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  SUBGOAL_THEN `p410fac_sm e1 (\w. p410b_Ea t1 k0 Lam (w$1))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410FAC_SM_U THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  SUBGOAL_THEN `p410fac_sm e1 (\w. exp(--(p410b_Ea t1 k0 Lam (w$1))))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410FAC_SM_EXPF THEN MATCH_MP_TAC NS_T46P410FAC_SM_NEG THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (:real^2) (\w. lift(p410fac_t Lam (w$1)))` ASSUME_TAC THENL
   [REWRITE_TAC[p410fac_t] THEN
    MATCH_MP_TAC NS_T46L49X_SL_MUL THEN REWRITE_TAC[OPEN_UNIV; NS_T46L49X_SL_CONST] THEN
    MATCH_MP_TAC NS_T46L49X_SL_EXP THEN SIMP_TAC[OPEN_UNIV; NS_T46L49X_SL_COORD];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[p410fac_sm] THEN CONJ_TAC THEN TRY DISCH_TAC THEN
  EXISTS_TAC `(:real^2)` THEN ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN
  MATCH_MP_TAC NS_T46P410FAC_SL_INV THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN
  GEN_TAC THEN MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
  ASM_SIMP_TAC[NS_T46P410FAC_T_POS]);;

(* The flat atom exp(-Ea) - 1 = flatw(t1^2, u) u^3 B (FTC and Lemma A.9).   *)
let NS_T46P410FAC_EXPEA_DERIV = prove
 (`!t1 k0 Lam x.
     p410fac_par t1 k0 Lam
     ==> ((\u. exp(--(p410b_Ea t1 k0 Lam u))) has_real_derivative
          exp(--(p410b_Ea t1 k0 Lam x)) * --(p410b_ea t1 k0 Lam x)) (atreal x)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_EA_INT) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[p410fac_par]; STRIP_TAC] THEN
  SUBGOAL_THEN `(\u. exp(--(p410b_Ea t1 k0 Lam u))) = exp o (\u. --(p410b_Ea t1 k0 Lam u))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_DIFF_CHAIN_ATREAL THEN REWRITE_TAC[HAS_REAL_DERIVATIVE_EXP] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_NEG THEN ASM_REWRITE_TAC[ETA_AX]);;

let NS_T46P410FAC_FL3_E1 = prove
 (`!t1 k0 Lam e1.
     p410fac_par t1 k0 Lam /\ &0 < e1 /\ e1 < t1
     ==> p410fac_fl3 t1 e1 (\w. exp(--(p410b_Ea t1 k0 Lam (w$1))) - &1)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p410fac_par]) THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `e1:real`] NS_T46P410FAC_SM_EA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `e1:real`;
                `\w:real^2. --(p410fac_ga t1 k0 (w$1) * exp(--(p410b_Ea t1 k0 Lam (w$1))))`]
               NS_T46P410FAC_FL3_PRIM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46P410FAC_SM_NEG THEN
    MATCH_MP_TAC NS_T46P410FAC_SM_MUL THEN ASM_SIMP_TAC[NS_T46P410FAC_SM_GA];
    ALL_TAC] THEN
  REWRITE_TAC[VECTOR_2] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real^2->real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "prim"))) THEN
  REWRITE_TAC[p410fac_fl3] THEN EXISTS_TAC `B:real^2->real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
  USE_THEN "prim" (MP_TAC o SPEC `w:real^2`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  ABBREV_TAC `y = (w:real^2)$1` THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_EA_INT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `y <= &0` THENL
   [ASM_SIMP_TAC[REAL_INTEGRAL_NULL; REAL_NEG_0; REAL_EXP_0] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN
  EXISTS_TAC `\u. exp(--(p410b_Ea t1 k0 Lam u)) * --(p410b_ea t1 k0 Lam u)` THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL] THEN X_GEN_TAC `u:real` THEN STRIP_TAC THEN BETA_TAC THEN
    MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `u:real`] NS_T46P410FAC_EA_FORM) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(--(p410b_Ea t1 k0 Lam y)) - &1 =
                exp(--(p410b_Ea t1 k0 Lam y)) - exp(--(p410b_Ea t1 k0 Lam (&0)))` SUBST1_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_REFL; REAL_NEG_0; REAL_EXP_0]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\u. exp(--(p410b_Ea t1 k0 Lam u))`;
                 `\u. exp(--(p410b_Ea t1 k0 Lam u)) * --(p410b_ea t1 k0 Lam u)`; `&0`; `y:real`]
                REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
  MATCH_MP_TAC NS_T46P410FAC_EXPEA_DERIV THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Smoothness of the natural quantities at (p(u), eta) near the collar strip *)
(* (through the box of p410b_set), the smoothness and flat-class tactics,    *)
(* and continuity along the radial rays.                                     *)
(* ------------------------------------------------------------------------- *)

let p410fac_Wn = new_definition
 `p410fac_Wn t1 e = {w:real^2 | w$1 < t1 /\ abs(w$2) < &1 + e}`;;

let NS_T46P410FAC_WN_OPEN = prove
 (`!t1 e. open(p410fac_Wn t1 e)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `p410fac_Wn t1 e = {w:real^2 | w$1 < t1} INTER {w | w$2 < &1 + e} INTER
                                  {w | w$2 > --(&1 + e)}` SUBST1_TAC THENL
   [REWRITE_TAC[p410fac_Wn; EXTENSION; IN_INTER; IN_ELIM_THM; real_gt] THEN REAL_ARITH_TAC;
    REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
    REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; OPEN_HALFSPACE_COMPONENT_GT]]);;

let NS_T46P410FAC_WN_CSTRIP = prove
 (`!t1 e e1. &0 < e /\ e1 < t1 ==> ns_bp_cstrip (--e1) e1 SUBSET p410fac_Wn t1 e`,
  REWRITE_TAC[SUBSET; ns_bp_cstrip; p410fac_Wn; IN_ELIM_THM] THEN REAL_ARITH_TAC);;

let NS_T46P410FAC_P_SMOOTH = prove
 (`!t1 k0 Lam. p410fac_par t1 k0 Lam
               ==> smooth_map_on (:real^2) (\w. lift(p410fac_t Lam (w$1))) /\
                   smooth_map_on (:real^2) (\w. lift(p410fac_p t1 k0 Lam (w$1)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `smooth_map_on (:real^2) (\w. lift(p410fac_t Lam (w$1)))` ASSUME_TAC THENL
   [REWRITE_TAC[p410fac_t] THEN
    MATCH_MP_TAC NS_T46L49X_SL_MUL THEN REWRITE_TAC[OPEN_UNIV; NS_T46L49X_SL_CONST] THEN
    MATCH_MP_TAC NS_T46L49X_SL_EXP THEN SIMP_TAC[OPEN_UNIV; NS_T46L49X_SL_COORD];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[p410fac_p] THEN MATCH_MP_TAC NS_T46L49X_SL_COMP THEN
  ASM_REWRITE_TAC[OPEN_UNIV] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSI_PROPS) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[p410fac_par]; SIMP_TAC[]]);;

let NS_T46P410FAC_WN_BOX = prove
 (`!t1 k0 Lam e b (w:real^2).
     p410fac_par t1 k0 Lam /\ &0 < e /\ &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) < b /\
     w IN p410fac_Wn t1 e
     ==> vector[p410fac_p t1 k0 Lam (w$1); w$2] IN ns_bp_box (--e) b (&1 + e)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410fac_par; p410fac_Wn; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `e:real`; `b:real`] NS_T46P410B_PSI_IN_BOX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `vector[p410fac_t Lam ((w:real^2)$1); w$2]:real^2`) THEN
  REWRITE_TAC[VECTOR_2; p410fac_p] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[p410b_H; IN_ELIM_THM; VECTOR_2] THEN
  MP_TAC(SPECL [`Lam:real`; `(w:real^2)$1`] NS_T46P410FAC_T_POS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]);;

let NS_T46P410FAC_SM_NAT = prove
 (`!t1 k0 Lam e b e1 (Q:real->real->real).
     p410fac_par t1 k0 Lam /\ &0 < e /\ &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) < b /\
     e1 < t1 /\ smooth_map_on (ns_bp_box (--e) b (&1 + e)) (\v. lift(Q (v$1) (v$2)))
     ==> smooth_map_on (p410fac_Wn t1 e) (\w. lift(Q (p410fac_p t1 k0 Lam (w$1)) (w$2))) /\
         p410fac_sm e1 (\w. Q (p410fac_p t1 k0 Lam (w$1)) (w$2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (p410fac_Wn t1 e) (\w. lift(Q (p410fac_p t1 k0 Lam (w$1)) (w$2)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`p410fac_Wn t1 e`; `ns_bp_box (--e) b (&1 + e)`;
                   `\w:real^2. p410fac_p t1 k0 Lam (w$1)`; `\w:real^2. w$2`;
                   `\v:real^2. lift(Q (v$1) (v$2))`] NS_T46L49X_SL_COMPOSE2) THEN
    REWRITE_TAC[VECTOR_2; NS_T46P410FAC_WN_OPEN] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[ns_bp_box] THEN
      SUBGOAL_THEN `{w:real^2 | --e < w$1 /\ w$1 < b /\ abs(w$2) < &1 + e} =
                    {w | w$1 > --e} INTER {w | w$1 < b} INTER {w | w$2 < &1 + e} INTER
                    {w | w$2 > --(&1 + e)}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt] THEN REAL_ARITH_TAC;
        REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
        REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; OPEN_HALFSPACE_COMPONENT_GT]];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^2)` THEN
      REWRITE_TAC[SUBSET_UNIV] THEN
      MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410FAC_P_SMOOTH) THEN
      ASM_SIMP_TAC[];
      SIMP_TAC[NS_T46L49X_SL_COORD; NS_T46P410FAC_WN_OPEN];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410FAC_WN_BOX THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[p410fac_sm] THEN EXISTS_TAC `p410fac_Wn t1 e` THEN
  ASM_SIMP_TAC[NS_T46P410FAC_WN_OPEN; NS_T46P410FAC_WN_CSTRIP]);;

(* Smoothness of point values and first partials of a smooth profile map.  *)
let NS_T46P410FAC_BOX_PV = prove
 (`!B (G:real^2->real^1).
     open B /\ smooth_map_on B G
     ==> smooth_map_on B (\v. lift(ns_pv G (v$1) (v$2))) /\
         smooth_map_on B (\v. lift(ns_pX G (v$1) (v$2))) /\
         smooth_map_on B (\v. lift(ns_peta G (v$1) (v$2)))`,
  REWRITE_TAC[ns_pv; ns_pX; ns_peta; LIFT_DROP; NS_T46P410_VECTOR2_ETA; ETA_AX] THEN
  SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]);;

(* The smoothness tactic for p410fac_sm goals built from atoms in the        *)
(* assumptions by sums, differences, products, negation and powers.          *)
let P410FAC_SM_TAC : tactic =
  let rec tac g =
    (FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE
     MATCH_ACCEPT_TAC NS_T46P410FAC_SM_CONST ORELSE
     MATCH_ACCEPT_TAC NS_T46P410FAC_SM_COORD ORELSE
     (MATCH_MP_TAC NS_T46P410FAC_SM_ADD THEN CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_T46P410FAC_SM_SUB THEN CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_T46P410FAC_SM_MUL THEN CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_T46P410FAC_SM_NEG THEN tac) ORELSE
     (MATCH_MP_TAC NS_T46P410FAC_SM_POW THEN tac)) g in
  tac;;

(* The flat-class tactics.                                                   *)
let P410FAC_FL_TAC : tactic =
  let rec fl g =
    (FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE
     (MATCH_MP_TAC NS_T46P410FAC_FL3_FL THEN FIRST_ASSUM MATCH_ACCEPT_TAC) ORELSE
     (MATCH_MP_TAC NS_T46P410FAC_FL_ADD THEN CONJ_TAC THEN fl) ORELSE
     (MATCH_MP_TAC NS_T46P410FAC_FL_SUB THEN CONJ_TAC THEN fl) ORELSE
     (MATCH_MP_TAC NS_T46P410FAC_FL_NEG THEN fl) ORELSE
     (MATCH_MP_TAC NS_T46P410FAC_FL_LMUL THEN CONJ_TAC THENL [P410FAC_SM_TAC; fl]) ORELSE
     (MATCH_MP_TAC NS_T46P410FAC_FL_RMUL THEN CONJ_TAC THENL [fl; P410FAC_SM_TAC]) ORELSE
     (MATCH_MP_TAC NS_T46P410FAC_FL_MUL THEN REPEAT CONJ_TAC THENL
       [FIRST_ASSUM ACCEPT_TAC; fl; fl])) g in
  fl;;

let P410FAC_FL3_TAC : tactic =
  let rec fl3 g =
    (FIRST_ASSUM MATCH_ACCEPT_TAC ORELSE
     (MATCH_MP_TAC NS_T46P410FAC_FL3_ADD THEN CONJ_TAC THEN fl3) ORELSE
     (MATCH_MP_TAC NS_T46P410FAC_FL3_SUB THEN CONJ_TAC THEN fl3) ORELSE
     (MATCH_MP_TAC NS_T46P410FAC_FL3_LMUL THEN CONJ_TAC THENL [P410FAC_SM_TAC; fl3]) ORELSE
     (MATCH_MP_TAC NS_T46P410FAC_FL3_RMUL THEN CONJ_TAC THENL [fl3; P410FAC_SM_TAC])) g in
  fl3;;

(* ------------------------------------------------------------------------- *)
(* The smooth atoms at the natural point: basic fields and averages, and   *)
(* the derived profile quantities W, l, Hc, Sq, Sn, a, bs.                  *)
(* ------------------------------------------------------------------------- *)

(* Copied from NS_T46L49X_SL_SQRT of ns_t46_l49x.ml, renamed. *)
let NS_T46P410FAC_SL_SQRT = prove
 (`!s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> &0 < f x)
     ==> smooth_map_on s (\x. lift(sqrt(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_SQRT) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46P410FAC_SET_PAR = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1) e b.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b
     ==> p410fac_par t1 k0 Lam /\ &0 < h /\ h < &1 / &100 /\ &0 < e /\ &0 < Lam /\
         &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1)) < b /\ t1 <= &1 / &100 /\
         smooth_map_on (ns_bp_box (--e) b (&1 + e)) Fn /\
         smooth_map_on (ns_bp_box (--e) b (&1 + e)) Un /\
         (!w:real^2. w IN ns_bp_box (--e) b (&1 + e) ==> &0 < drop(Fn w))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410b_set; p410fac_par] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NS_T46P410FAC_NAT_ATOMS = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam (K:real) (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b e1.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ e1 < t1
     ==> p410fac_sm e1 (\w. ns_pv Fn (p410fac_p t1 k0 Lam (w$1)) (w$2)) /\
         p410fac_sm e1 (\w. ns_pX Fn (p410fac_p t1 k0 Lam (w$1)) (w$2)) /\
         p410fac_sm e1 (\w. ns_peta Fn (p410fac_p t1 k0 Lam (w$1)) (w$2)) /\
         p410fac_sm e1 (\w. ns_pv Un (p410fac_p t1 k0 Lam (w$1)) (w$2)) /\
         p410fac_sm e1 (\w. ns_pX Un (p410fac_p t1 k0 Lam (w$1)) (w$2)) /\
         p410fac_sm e1 (\w. ns_peta Un (p410fac_p t1 k0 Lam (w$1)) (w$2)) /\
         p410fac_sm e1 (\w. ns_avg Un (p410fac_p t1 k0 Lam (w$1)) (w$2)) /\
         p410fac_sm e1 (\w. ns_avg_eta Un (p410fac_p t1 k0 Lam (w$1)) (w$2)) /\
         p410fac_sm e1 (\w. ns_pv (p410_press Pi0 Fn) (p410fac_p t1 k0 Lam (w$1)) (w$2)) /\
         p410fac_sm e1 (\w. ns_pX (p410_press Pi0 Fn) (p410fac_p t1 k0 Lam (w$1)) (w$2)) /\
         p410fac_sm e1 (\w. ns_peta (p410_press Pi0 Fn) (p410fac_p t1 k0 Lam (w$1)) (w$2)) /\
         p410fac_sm e1 (\w. inv(ns_pv Fn (p410fac_p t1 k0 Lam (w$1)) (w$2))) /\
         p410fac_sm e1 (\w. p410fac_p t1 k0 Lam (w$1)) /\
         p410fac_sm e1 (\w. inv(sqrt(&2 * p410fac_p t1 k0 Lam (w$1)))) /\
         p410fac_sm e1 (\w. ns_dd (w$2)) /\
         p410fac_sm e1 (\w. inv(ns_Lh h (w$2)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`]
               NS_T46P410FAC_SET_PAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`]
               NS_T46P410B_SET_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `B = ns_bp_box (--e) b (&1 + e)` THEN
  SUBGOAL_THEN `!Q:real->real->real. smooth_map_on B (\v:real^2. lift(Q (v$1) (v$2)))
                  ==> smooth_map_on (p410fac_Wn t1 e) (\w. lift(Q (p410fac_p t1 k0 Lam (w$1)) (w$2))) /\
                      p410fac_sm e1 (\w. Q (p410fac_p t1 k0 Lam (w$1)) (w$2))`
  (LABEL_TAC "natW") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NS_T46P410FAC_SM_NAT THEN
    EXISTS_TAC `b:real` THEN EXPAND_TAC "B" THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!Q:real->real->real. smooth_map_on B (\v:real^2. lift(Q (v$1) (v$2)))
                  ==> p410fac_sm e1 (\w. Q (p410fac_p t1 k0 Lam (w$1)) (w$2))`
  (LABEL_TAC "nat") THENL
   [GEN_TAC THEN DISCH_TAC THEN USE_THEN "natW" (MP_TAC o SPEC `Q:real->real->real`) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`B:real^2->bool`; `Fn:real^2->real^1`] NS_T46P410FAC_BOX_PV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`B:real^2->bool`; `Un:real^2->real^1`] NS_T46P410FAC_BOX_PV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`B:real^2->bool`; `p410_press Pi0 (Fn:real^2->real^1)`] NS_T46P410FAC_BOX_PV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`B:real^2->bool`; `Un:real^2->real^1`] NS_AVG_SMOOTH) THEN
  MP_TAC(ISPECL [`B:real^2->bool`; `Un:real^2->real^1`] NS_AVG_ETA_SMOOTH) THEN
  UNDISCH_TAC `ns_bp_star B` THEN REWRITE_TAC[ns_bp_star] THEN DISCH_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  REPEAT CONJ_TAC THEN TRY(USE_THEN "nat" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
  REWRITE_TAC[p410fac_sm] THENL
   [EXISTS_TAC `p410fac_Wn t1 e` THEN
    ASM_SIMP_TAC[NS_T46P410FAC_WN_OPEN; NS_T46P410FAC_WN_CSTRIP] THEN
    MATCH_MP_TAC NS_T46P410FAC_SL_INV THEN REWRITE_TAC[NS_T46P410FAC_WN_OPEN] THEN
    CONJ_TAC THENL
     [USE_THEN "natW" (MP_TAC o SPEC `ns_pv (Fn:real^2->real^1)`) THEN ASM_SIMP_TAC[];
      X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN REWRITE_TAC[ns_pv] THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (term_match [] `!w:real^2. w IN B ==> &0 < drop((Fn:real^2->real^1) w)`) (concl th))) THEN
      EXPAND_TAC "B" THEN MATCH_MP_TAC NS_T46P410FAC_WN_BOX THEN ASM_REWRITE_TAC[]];
    EXISTS_TAC `(:real^2)` THEN REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN
    MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410FAC_P_SMOOTH) THEN
    ASM_SIMP_TAC[];
    EXISTS_TAC `(:real^2)` THEN REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THEN
    MATCH_MP_TAC NS_T46P410FAC_SL_INV THEN REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410FAC_SL_SQRT THEN REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46L49X_SL_MUL THEN REWRITE_TAC[OPEN_UNIV; NS_T46L49X_SL_CONST] THEN
        MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410FAC_P_SMOOTH) THEN
        ASM_SIMP_TAC[];
        X_GEN_TAC `w:real^2` THEN MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_ARITH `&0 < &2`] THEN
        MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `(w:real^2)$1`] NS_T46P410FAC_COLLAR_FORMS) THEN
        ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC THEN ASM_REWRITE_TAC[]]];
      X_GEN_TAC `w:real^2` THEN MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
      MATCH_MP_TAC SQRT_POS_LT THEN MATCH_MP_TAC REAL_LT_MUL THEN
      REWRITE_TAC[REAL_ARITH `&0 < &2`] THEN
      MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `(w:real^2)$1`] NS_T46P410FAC_COLLAR_FORMS) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC THEN ASM_REWRITE_TAC[]]];
    EXISTS_TAC `(:real^2)` THEN REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV; ns_dd] THEN
    MATCH_MP_TAC NS_T46L49X_SL_SUB THEN
    SIMP_TAC[OPEN_UNIV; NS_T46L49X_SL_CONST; NS_T46L49X_SL_POW; NS_T46L49X_SL_COORD];
    EXISTS_TAC `{w:real^2 | abs(w$2) < &2}` THEN CONJ_TAC THENL
     [SUBGOAL_THEN `{w:real^2 | abs(w$2) < &2} = {w | w$2 > -- &2} INTER {w | w$2 < &2}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER; real_gt] THEN REAL_ARITH_TAC;
        MATCH_MP_TAC OPEN_INTER THEN
        REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; ns_bp_cstrip; IN_ELIM_THM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410FAC_SL_INV THEN CONJ_TAC THENL
     [SUBGOAL_THEN `{w:real^2 | abs(w$2) < &2} = {w | w$2 > -- &2} INTER {w | w$2 < &2}`
      SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER; real_gt] THEN REAL_ARITH_TAC;
        MATCH_MP_TAC OPEN_INTER THEN
        REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[ns_Lh] THEN MATCH_MP_TAC NS_T46L49X_SL_SUB THEN
      SIMP_TAC[NS_T46L49X_SL_CONST] THEN CONJ_TAC THENL
       [SUBGOAL_THEN `{w:real^2 | abs(w$2) < &2} = {w | w$2 > -- &2} INTER {w | w$2 < &2}`
        SUBST1_TAC THENL
         [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER; real_gt] THEN REAL_ARITH_TAC;
          MATCH_MP_TAC OPEN_INTER THEN
          REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT]];
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^2)` THEN
        REWRITE_TAC[SUBSET_UNIV] THEN
        MATCH_MP_TAC NS_T46L49X_SL_MUL THEN REWRITE_TAC[OPEN_UNIV; NS_T46L49X_SL_CONST] THEN
        MATCH_MP_TAC NS_T46L49X_SL_MUL THEN REWRITE_TAC[OPEN_UNIV; NS_T46L49X_SL_CONST] THEN
        SIMP_TAC[OPEN_UNIV; NS_T46L49X_SL_POW; NS_T46L49X_SL_COORD]];
      REWRITE_TAC[IN_ELIM_THM; ns_Lh] THEN X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `&2 * h * x < &1 ==> ~(&1 - &2 * h * x = &0)`) THEN
      MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `&2 * h * &4` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN
        SUBGOAL_THEN `&4 = &2 pow 2` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC]]]);;

let NS_T46P410FAC_NAT_COMP = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam (K:real) (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b e1.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ e1 < t1
     ==> p410fac_sm e1 (\w. ns_profW h Un (p410fac_p t1 k0 Lam (w$1)) (w$2)) /\
         p410fac_sm e1 (\w. ns_profl Fn (p410fac_p t1 k0 Lam (w$1)) (w$2)) /\
         p410fac_sm e1 (\w. ns_profSq h Fn Un (p410fac_p t1 k0 Lam (w$1)) (w$2)) /\
         p410fac_sm e1 (\w. ns_profSn h Un (p410_press Pi0 Fn) (p410fac_p t1 k0 Lam (w$1)) (w$2)) /\
         p410fac_sm e1 (\w. ns_profa Fn (p410fac_p t1 k0 Lam (w$1)) (w$2)) /\
         p410fac_sm e1 (\w. ns_profbs Fn Un (p410fac_p t1 k0 Lam (w$1)) (w$2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_NAT_ATOMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_profW; ns_profl; ns_profSq; ns_profHc; ns_profSn; ns_profa; ns_profbs;
              ns_profE; real_div; REAL_INV_MUL] THEN
  REPEAT CONJ_TAC THEN P410FAC_SM_TAC);;

(* ------------------------------------------------------------------------- *)
(* The deviation integrals D_Q(X) = int_0^X Q(psi s) (1 - psid s) ds, the   *)
(* splitting int_0^X Q(psi) = int_0^psi(X) Q + D_Q, and the fields of the   *)
(* constructed profile at t = X0 e^u in terms of the natural point p(u).    *)
(* ------------------------------------------------------------------------- *)

let p410fac_D = new_definition
 `p410fac_D t1 k0 Lam (Q:real->real->real) X eta =
    real_integral (real_interval[&0,X])
      (\s. Q (p410b_psi t1 k0 Lam s) eta * (&1 - p410b_psid t1 k0 Lam s))`;;

(* Continuity of s -> Q(psi s, eta) and of x -> Q(x, eta) on [0, X0 e^t1]. *)
let NS_T46P410FAC_CONT_NAT = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b (Q:real->real->real) X eta.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\
     smooth_map_on (ns_bp_box (--e) b (&1 + e)) (\v. lift(Q (v$1) (v$2))) /\
     &0 <= X /\ X <= &4 / Lam * exp t1 /\ abs eta <= &1
     ==> (\s. Q s eta) real_continuous_on real_interval[&0,X] /\
         (\s. Q (p410b_psi t1 k0 Lam s) eta) real_continuous_on real_interval[&0,X]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`]
               NS_T46P410FAC_SET_PAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p410fac_par]) THEN
  SUBGOAL_THEN `X < b` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `&4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1))` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&4 / Lam * exp t1` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LT_DIV; REAL_ARITH `&0 < &4`; REAL_EXP_MONO_LE] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> t1 <= t1 + x`) THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= x + &1`) THEN MATCH_MP_TAC LOG_POS THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!s. s IN real_interval[&0,X] ==> vector[s; eta]:real^2 IN ns_bp_box (--e) b (&1 + e)`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL; ns_bp_box; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(\s. (Q:real->real->real) s eta) real_continuous_on real_interval[&0,X]` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_bp_box (--e) b (&1 + e)`; `\v:real^2. lift(Q (v$1) (v$2))`; `eta:real`;
                   `real_interval[&0,X]`] NSMF_PV_CONT) THEN
    ASM_REWRITE_TAC[ns_pv; LIFT_DROP; VECTOR_2; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[ns_bp_box] THEN
    SUBGOAL_THEN `{w:real^2 | --e < w$1 /\ w$1 < b /\ abs(w$2) < &1 + e} =
                  {w | w$1 > --e} INTER {w | w$1 < b} INTER {w | w$2 < &1 + e} INTER
                  {w | w$2 > --(&1 + e)}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt] THEN REAL_ARITH_TAC;
      REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
      REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; OPEN_HALFSPACE_COMPONENT_GT]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSID_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSI_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\s. (Q:real->real->real) (p410b_psi t1 k0 Lam s) eta) = (\s. Q s eta) o p410b_psi t1 k0 Lam`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410B_DERIV_CONT_ON THEN EXISTS_TAC `p410b_psid t1 k0 Lam` THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `real_interval[&0,X]` THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_REAL_INTERVAL] THEN
    X_GEN_TAC `s:real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s:real` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `p410b_psi t1 k0 Lam X <= X`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

let NS_T46P410FAC_INT_SPLIT = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b (Q:real->real->real) X eta.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\
     smooth_map_on (ns_bp_box (--e) b (&1 + e)) (\v. lift(Q (v$1) (v$2))) /\
     &0 <= X /\ X <= &4 / Lam * exp t1 /\ abs eta <= &1
     ==> (\s. Q (p410b_psi t1 k0 Lam s) eta) real_integrable_on real_interval[&0,X] /\
         real_integral (real_interval[&0,X]) (\s. Q (p410b_psi t1 k0 Lam s) eta) =
         real_integral (real_interval[&0, p410b_psi t1 k0 Lam X]) (\s. Q s eta) +
         p410fac_D t1 k0 Lam Q X eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`]
               NS_T46P410FAC_SET_PAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p410fac_par]) THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSI_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= p410b_psi t1 k0 Lam X /\ p410b_psi t1 k0 Lam X <= X` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                 `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                 `Q:real->real->real`; `X:real`; `eta:real`] NS_T46P410FAC_CONT_NAT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\s. (Q:real->real->real) s eta) real_continuous_on real_interval[&0, p410b_psi t1 k0 Lam X]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `real_interval[&0,X]` THEN
    ASM_REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`t1:real`; `k0:real`; `Lam:real`; `\s:real. (Q:real->real->real) s eta`;
                 `X:real`] NS_T46P410B_PSI_SUBST) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\s. (Q:real->real->real) (p410b_psi t1 k0 Lam s) eta) real_integrable_on real_interval[&0,X]`
  ASSUME_TAC THENL [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[p410fac_D] THEN
  SUBGOAL_THEN
   `((\s. (Q:real->real->real) (p410b_psi t1 k0 Lam s) eta * (&1 - p410b_psid t1 k0 Lam s)) has_real_integral
     (real_integral (real_interval[&0,X]) (\s. Q (p410b_psi t1 k0 Lam s) eta) -
      real_integral (real_interval[&0, p410b_psi t1 k0 Lam X]) (\s. Q s eta)))
    (real_interval[&0,X])` MP_TAC THENL
   [MATCH_MP_TAC HAS_REAL_INTEGRAL_EQ THEN
    EXISTS_TAC `\s. (Q:real->real->real) (p410b_psi t1 k0 Lam s) eta -
                    Q (p410b_psi t1 k0 Lam s) eta * p410b_psid t1 k0 Lam s` THEN
    CONJ_TAC THENL [REPEAT STRIP_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_INTEGRAL_SUB THEN ASM_REWRITE_TAC[] THEN
    ASM_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL];
    DISCH_THEN(SUBST1_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The constructed fields, averages and pressure at t <= X0 e^t1 in terms   *)
(* of the natural ones at psi(t), with the deviation integrals.             *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410FAC_FIELDS = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b s eta.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\
     &0 <= s /\ s <= &4 / Lam * exp t1 /\ abs eta <= &1
     ==> ns_pv (p410b_cF t1 k0 Lam Fn) s eta = ns_pv Fn (p410b_psi t1 k0 Lam s) eta /\
         ns_pX (p410b_cF t1 k0 Lam Fn) s eta =
         p410b_psid t1 k0 Lam s * ns_pX Fn (p410b_psi t1 k0 Lam s) eta /\
         ns_peta (p410b_cF t1 k0 Lam Fn) s eta = ns_peta Fn (p410b_psi t1 k0 Lam s) eta /\
         ns_pv (p410b_cU t1 k0 tau Lam K Zs Fn Un) s eta = ns_pv Un (p410b_psi t1 k0 Lam s) eta /\
         ns_pX (p410b_cU t1 k0 tau Lam K Zs Fn Un) s eta =
         p410b_psid t1 k0 Lam s * ns_pX Un (p410b_psi t1 k0 Lam s) eta /\
         ns_peta (p410b_cU t1 k0 tau Lam K Zs Fn Un) s eta = ns_peta Un (p410b_psi t1 k0 Lam s) eta`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410b_set] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_T46P410B_P1_FIELDS THEN
  MAP_EVERY EXISTS_TAC [`e:real`; `b:real`] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[p410b_H; IN_ELIM_THM; VECTOR_2] THEN ASM_REAL_ARITH_TAC);;

(* Facts about psi on [0, X0 e^t1] and the domains of the integral forms.  *)
let NS_T46P410FAC_PSI_FACTS = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b s eta.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\
     &0 <= s /\ s <= &4 / Lam * exp t1 /\ abs eta <= &1
     ==> &0 <= p410b_psi t1 k0 Lam s /\ p410b_psi t1 k0 Lam s <= s /\
         vector[s; eta]:real^2 IN p410b_H e /\
         vector[p410b_psi t1 k0 Lam s; eta]:real^2 IN ns_bp_box (--e) b (&1 + e) /\
         (&0 < s ==> &0 < p410b_psi t1 k0 Lam s) /\
         (!x. &0 <= x /\ x <= s ==> vector[x; eta]:real^2 IN p410b_H e) /\
         (!x. &0 <= x /\ x <= p410b_psi t1 k0 Lam s
              ==> vector[x; eta]:real^2 IN ns_bp_box (--e) b (&1 + e))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`]
               NS_T46P410FAC_SET_PAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p410fac_par]) THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSI_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= p410b_psi t1 k0 Lam s /\ p410b_psi t1 k0 Lam s <= s` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `s < b` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LET_TRANS THEN
    EXISTS_TAC `&4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1))` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&4 / Lam * exp t1` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LT_DIV; REAL_ARITH `&0 < &4`; REAL_EXP_MONO_LE] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> t1 <= t1 + x`) THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= x + &1`) THEN MATCH_MP_TAC LOG_POS THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[p410b_H; ns_bp_box; IN_ELIM_THM; VECTOR_2] THEN
  REPEAT CONJ_TAC THEN TRY(REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC) THEN
  DISCH_TAC THEN REWRITE_TAC[p410b_psi] THEN MATCH_MP_TAC REAL_LT_MUL THEN
  ASM_REWRITE_TAC[REAL_EXP_POS_LT]);;

let NS_T46P410FAC_AVG_C = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b t eta.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\
     &0 <= t /\ t <= &4 / Lam * exp t1 /\ abs eta <= &1
     ==> t * ns_avg (p410b_cU t1 k0 tau Lam K Zs Fn Un) t eta =
         p410b_psi t1 k0 Lam t * ns_avg Un (p410b_psi t1 k0 Lam t) eta +
         p410fac_D t1 k0 Lam (ns_pv Un) t eta /\
         t * ns_avg_eta (p410b_cU t1 k0 tau Lam K Zs Fn Un) t eta =
         p410b_psi t1 k0 Lam t * ns_avg_eta Un (p410b_psi t1 k0 Lam t) eta +
         p410fac_D t1 k0 Lam (ns_peta Un) t eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`]
               NS_T46P410B_SET_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `t:real`; `eta:real`] NS_T46P410FAC_PSI_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`]
               NS_T46P410FAC_SET_PAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`p410b_H e`; `p410b_cU t1 k0 tau Lam K Zs Fn Un`; `t:real`; `eta:real`]
                NS_T46P410B_AVG_INT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL [`ns_bp_box (--e) b (&1 + e)`; `Un:real^2->real^1`; `p410b_psi t1 k0 Lam t`;
                 `eta:real`] NS_T46P410B_AVG_INT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL [`ns_bp_box (--e) b (&1 + e)`; `Un:real^2->real^1`] NS_T46P410FAC_BOX_PV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                   `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                   `ns_pv (Un:real^2->real^1)`; `t:real`; `eta:real`] NS_T46P410FAC_INT_SPLIT);
    MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                   `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                   `ns_peta (Un:real^2->real^1)`; `t:real`; `eta:real`] NS_T46P410FAC_INT_SPLIT)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
  MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
  X_GEN_TAC `s:real` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `s:real`; `eta:real`] NS_T46P410FAC_FIELDS) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; SIMP_TAC[]]));;

let NS_T46P410FAC_PRESS_C = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam (K:real) (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b t eta.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\
     &0 <= t /\ t <= &4 / Lam * exp t1 /\ abs eta <= &1
     ==> ns_pv (p410_press Pi0 (p410b_cF t1 k0 Lam Fn)) t eta =
         ns_pv (p410_press Pi0 Fn) (p410b_psi t1 k0 Lam t) eta +
         p410fac_D t1 k0 Lam (\x e. ns_pv Fn x e pow 2) t eta /\
         ns_peta (p410_press Pi0 (p410b_cF t1 k0 Lam Fn)) t eta =
         ns_peta (p410_press Pi0 Fn) (p410b_psi t1 k0 Lam t) eta +
         p410fac_D t1 k0 Lam (\x e. &2 * ns_pv Fn x e * ns_peta Fn x e) t eta /\
         ns_pX (p410_press Pi0 (p410b_cF t1 k0 Lam Fn)) t eta =
         ns_pv Fn (p410b_psi t1 k0 Lam t) eta pow 2 /\
         ns_pX (p410_press Pi0 Fn) (p410b_psi t1 k0 Lam t) eta =
         ns_pv Fn (p410b_psi t1 k0 Lam t) eta pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`]
               NS_T46P410B_SET_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `t:real`; `eta:real`] NS_T46P410FAC_PSI_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`]
               NS_T46P410FAC_SET_PAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p410b_set] o check (fun th ->
    can (find_term ((=) `p410b_set`)) (concl th))) THEN
  ABBREV_TAC `B = ns_bp_box (--e) b (&1 + e)` THEN
  ABBREV_TAC `Fc = p410b_cF t1 k0 Lam Fn` THEN
  ABBREV_TAC `p = p410b_psi t1 k0 Lam t` THEN
  (* the pointwise field identities on [0, t] *)
  SUBGOAL_THEN `!s. s IN real_interval[&0,t]
                    ==> ns_pv Fc s eta = ns_pv Fn (p410b_psi t1 k0 Lam s) eta /\
                        ns_peta Fc s eta = ns_peta Fn (p410b_psi t1 k0 Lam s) eta`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_REAL_INTERVAL] THEN X_GEN_TAC `s:real` THEN STRIP_TAC THEN
    EXPAND_TAC "Fc" THEN
    MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                  `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                  `s:real`; `eta:real`] NS_T46P410FAC_FIELDS) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`B:real^2->bool`; `Fn:real^2->real^1`] NS_T46P410FAC_BOX_PV) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REPEAT CONJ_TAC THENL
   [(* the value *)
    REWRITE_TAC[ns_pv; p410_press; VECTOR_2; LIFT_DROP] THEN
    REWRITE_TAC[REAL_ARITH `(a + x) = (a + y) + d <=> x = y + d`] THEN
    MP_TAC(ISPECL [`p410b_H e`; `p410_sq (Fc:real^2->real^1)`; `t:real`; `eta:real`]
                  NS_T46P410B_AVG_INT) THEN
    MP_TAC(ISPECL [`B:real^2->bool`; `p410_sq (Fn:real^2->real^1)`; `p:real`; `eta:real`]
                  NS_T46P410B_AVG_INT) THEN
    ASM_SIMP_TAC[NS_T46P410_SQ_SMOOTH] THEN
    DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
    REWRITE_TAC[p410_sq; ns_pv; LIFT_DROP] THEN REWRITE_TAC[GSYM ns_pv] THEN
    MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                   `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                   `\x e. ns_pv (Fn:real^2->real^1) x e pow 2`; `t:real`; `eta:real`]
                  NS_T46P410FAC_INT_SPLIT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC NS_T46L49X_SL_POW THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "B" THEN
      REWRITE_TAC[ns_bp_box] THEN
      SUBGOAL_THEN `{w:real^2 | --e < w$1 /\ w$1 < b /\ abs(w$2) < &1 + e} =
                    {w | w$1 > --e} INTER {w | w$1 < b} INTER {w | w$2 < &1 + e} INTER
                    {w | w$2 > --(&1 + e)}` SUBST1_TAC THENL
       [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt] THEN REAL_ARITH_TAC;
        REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
        REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; OPEN_HALFSPACE_COMPONENT_GT]];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    BETA_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s:real` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `ns_peta Fc s eta`)) (concl th))) THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[ns_pv];
    (* the eta-derivative *)
    MP_TAC(ISPECL [`Pi0:real->real`; `Fc:real^2->real^1`; `p410b_H e`; `t:real`; `eta:real`]
                  NS_T46P410B_PRESS_PETA) THEN
    MP_TAC(ISPECL [`Pi0:real->real`; `Fn:real^2->real^1`; `B:real^2->bool`; `p:real`; `eta:real`]
                  NS_T46P410B_PRESS_PETA) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[REAL_ARITH `(a + x) = (a + y) + d <=> x = y + d`] THEN
    MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                   `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                   `\x e. &2 * ns_pv (Fn:real^2->real^1) x e * ns_peta Fn x e`; `t:real`; `eta:real`]
                  NS_T46P410FAC_INT_SPLIT) THEN
    ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
     [MATCH_MP_TAC NS_T46L49X_SL_MUL THEN REWRITE_TAC[NS_T46L49X_SL_CONST] THEN
      MATCH_MP_TAC(TAUT `a /\ (a ==> b) ==> a /\ b`) THEN CONJ_TAC THENL
       [EXPAND_TAC "B" THEN REWRITE_TAC[ns_bp_box] THEN
        SUBGOAL_THEN `{w:real^2 | --e < w$1 /\ w$1 < b /\ abs(w$2) < &1 + e} =
                      {w | w$1 > --e} INTER {w | w$1 < b} INTER {w | w$2 < &1 + e} INTER
                      {w | w$2 > --(&1 + e)}` SUBST1_TAC THENL
         [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt] THEN REAL_ARITH_TAC;
          REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
          REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; OPEN_HALFSPACE_COMPONENT_GT]];
        DISCH_TAC THEN MATCH_MP_TAC NS_T46L49X_SL_MUL THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN
    MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    BETA_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s:real` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `ns_peta Fc s eta`)) (concl th))) THEN
    ASM_SIMP_TAC[];
    (* the X-derivatives *)
    MP_TAC(ISPECL [`Pi0:real->real`; `Fc:real^2->real^1`; `p410b_H e`] NS_T46P410B_PRESS_PX) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `vector[t; eta]:real^2` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[VECTOR_2] THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "Fc" THEN
    MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                  `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                  `t:real`; `eta:real`] NS_T46P410FAC_FIELDS) THEN
    ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`Pi0:real->real`; `Fn:real^2->real^1`; `B:real^2->bool`] NS_T46P410B_PRESS_PX) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `vector[p; eta]:real^2` o CONJUNCT2) THEN
    ASM_REWRITE_TAC[VECTOR_2]]);;

(* ------------------------------------------------------------------------- *)
(* The flat atoms of the collar: 1 - psid, the deviation integrals D_Q, and *)
(* the differences of W, Sq and Sn between the constructed profile at t and *)
(* the natural profile at p(u).                                              *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410FAC_T_ALT = prove
 (`!Lam u t1 k0. &4 / Lam * exp u = p410fac_t Lam u /\
                 p410b_psi t1 k0 Lam (p410fac_t Lam u) = p410fac_p t1 k0 Lam u`,
  REWRITE_TAC[p410fac_t; p410fac_p]);;

(* The common hypotheses of the collar lemmas.                               *)
let p410fac_hyp = new_definition
 `p410fac_hyp h (Pi0:real->real) t1 k0 tau Lam (Zs:real->real) (Fn:real^2->real^1)
              (Un:real^2->real^1) e b e1 <=>
    p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &0 < e1 /\ e1 <= t1 / &2`;;

let NS_T46P410FAC_HYP_FACTS = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1) e b e1.
     p410fac_hyp h Pi0 t1 k0 tau Lam Zs Fn Un e b e1
     ==> p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ p410fac_par t1 k0 Lam /\
         &0 < e1 /\ e1 < t1 /\ &0 < Lam /\ &0 < t1 /\ &0 < h /\ h < &1 / &100 /\
         (!u. u <= e1 ==> &0 <= p410fac_t Lam u /\ p410fac_t Lam u <= &4 / Lam * exp t1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410fac_hyp] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`]
               NS_T46P410FAC_SET_PAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p410fac_par]) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
  X_GEN_TAC `u:real` THEN DISCH_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_SIMP_TAC[NS_T46P410FAC_T_POS];
    REWRITE_TAC[p410fac_t] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LT_DIV; REAL_ARITH `&0 < &4`; REAL_EXP_MONO_LE] THEN
    ASM_REAL_ARITH_TAC]);;

let NS_T46P410FAC_FL_1MPSD = prove
 (`!t1 k0 Lam e1.
     p410fac_par t1 k0 Lam /\ &0 < e1 /\ e1 < t1
     ==> p410fac_fl t1 e1 (\w. &1 - p410b_psid t1 k0 Lam (p410fac_t Lam (w$1)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `e1:real`] NS_T46P410FAC_FL_EA) THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `e1:real`] NS_T46P410FAC_FL3_E1) THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `e1:real`] NS_T46P410FAC_SM_EA) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NS_T46P410FAC_FL_EQ THEN
  EXISTS_TAC `\w:real^2. exp(--(p410b_Ea t1 k0 Lam (w$1))) * p410b_ea t1 k0 Lam (w$1) -
                         (exp(--(p410b_Ea t1 k0 Lam (w$1))) - &1)` THEN
  CONJ_TAC THENL [ALL_TAC; P410FAC_FL_TAC] THEN
  X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN BETA_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `(w:real^2)$1`] NS_T46P410FAC_COLLAR_FORMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* The deviation integrals are in flatw u^3 C^infinity.                       *)
let NS_T46P410FAC_FL3_D = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b e1 (Q:real->real->real).
     p410fac_hyp h Pi0 t1 k0 tau Lam Zs Fn Un e b e1 /\
     smooth_map_on (ns_bp_box (--e) b (&1 + e)) (\v. lift(Q (v$1) (v$2)))
     ==> p410fac_fl3 t1 e1 (\w. p410fac_D t1 k0 Lam Q (p410fac_t Lam (w$1)) (w$2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_HYP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`]
               NS_T46P410FAC_SET_PAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `e:real`; `b:real`; `e1:real`;
                `Q:real->real->real`] NS_T46P410FAC_SM_NAT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `e1:real`] NS_T46P410FAC_FL_1MPSD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `e1:real`] NS_T46P410FAC_SM_EA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`t1:real`; `e1:real`; `Lam:real`;
                 `\eta s. (Q:real->real->real) (p410b_psi t1 k0 Lam s) eta *
                          (&1 - p410b_psid t1 k0 Lam s)`] NS_T46P410FAC_T_FL3) THEN
  ASM_REWRITE_TAC[NS_T46P410FAC_T_ALT; p410fac_D] THEN DISCH_THEN MATCH_MP_TAC THEN
  P410FAC_FL_TAC);;

(* The collar facts at a point u <= e1, for the pointwise identities.       *)
let NS_T46P410FAC_PT_FACTS = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b e1 u eta.
     p410fac_hyp h Pi0 t1 k0 tau Lam Zs Fn Un e b e1 /\ u <= e1 /\ abs eta <= &1
     ==> &0 < p410fac_t Lam u /\ &0 < p410fac_p t1 k0 Lam u /\
         p410fac_t Lam u * p410b_psid t1 k0 Lam (p410fac_t Lam u) =
         (&1 - p410b_ea t1 k0 Lam u) * p410fac_p t1 k0 Lam u /\
         &0 < ns_pv Fn (p410fac_p t1 k0 Lam u) eta /\
         ns_pv (p410b_cF t1 k0 Lam Fn) (p410fac_t Lam u) eta = ns_pv Fn (p410fac_p t1 k0 Lam u) eta /\
         ns_pX (p410b_cF t1 k0 Lam Fn) (p410fac_t Lam u) eta =
         p410b_psid t1 k0 Lam (p410fac_t Lam u) * ns_pX Fn (p410fac_p t1 k0 Lam u) eta /\
         ns_peta (p410b_cF t1 k0 Lam Fn) (p410fac_t Lam u) eta =
         ns_peta Fn (p410fac_p t1 k0 Lam u) eta /\
         ns_pv (p410b_cU t1 k0 tau Lam K Zs Fn Un) (p410fac_t Lam u) eta =
         ns_pv Un (p410fac_p t1 k0 Lam u) eta /\
         ns_pX (p410b_cU t1 k0 tau Lam K Zs Fn Un) (p410fac_t Lam u) eta =
         p410b_psid t1 k0 Lam (p410fac_t Lam u) * ns_pX Un (p410fac_p t1 k0 Lam u) eta /\
         ns_peta (p410b_cU t1 k0 tau Lam K Zs Fn Un) (p410fac_t Lam u) eta =
         ns_peta Un (p410fac_p t1 k0 Lam u) eta /\
         p410fac_t Lam u * ns_avg (p410b_cU t1 k0 tau Lam K Zs Fn Un) (p410fac_t Lam u) eta =
         p410fac_p t1 k0 Lam u * ns_avg Un (p410fac_p t1 k0 Lam u) eta +
         p410fac_D t1 k0 Lam (ns_pv Un) (p410fac_t Lam u) eta /\
         p410fac_t Lam u * ns_avg_eta (p410b_cU t1 k0 tau Lam K Zs Fn Un) (p410fac_t Lam u) eta =
         p410fac_p t1 k0 Lam u * ns_avg_eta Un (p410fac_p t1 k0 Lam u) eta +
         p410fac_D t1 k0 Lam (ns_peta Un) (p410fac_t Lam u) eta /\
         ns_pv (p410_press Pi0 (p410b_cF t1 k0 Lam Fn)) (p410fac_t Lam u) eta =
         ns_pv (p410_press Pi0 Fn) (p410fac_p t1 k0 Lam u) eta +
         p410fac_D t1 k0 Lam (\x e. ns_pv Fn x e pow 2) (p410fac_t Lam u) eta /\
         ns_peta (p410_press Pi0 (p410b_cF t1 k0 Lam Fn)) (p410fac_t Lam u) eta =
         ns_peta (p410_press Pi0 Fn) (p410fac_p t1 k0 Lam u) eta +
         p410fac_D t1 k0 Lam (\x e. &2 * ns_pv Fn x e * ns_peta Fn x e) (p410fac_t Lam u) eta /\
         ns_pX (p410_press Pi0 (p410b_cF t1 k0 Lam Fn)) (p410fac_t Lam u) eta =
         ns_pv Fn (p410fac_p t1 k0 Lam u) eta pow 2 /\
         ns_pX (p410_press Pi0 Fn) (p410fac_p t1 k0 Lam u) eta =
         ns_pv Fn (p410fac_p t1 k0 Lam u) eta pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_HYP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:real`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `u:real`] NS_T46P410FAC_COLLAR_FORMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `p410fac_t Lam u`; `eta:real`] NS_T46P410FAC_FIELDS) THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `p410fac_t Lam u`; `eta:real`] NS_T46P410FAC_AVG_C) THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `p410fac_t Lam u`; `eta:real`] NS_T46P410FAC_PRESS_C) THEN
  ASM_REWRITE_TAC[NS_T46P410FAC_T_ALT] THEN REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `p410fac_t Lam u`; `eta:real`] NS_T46P410FAC_PSI_FACTS) THEN
  ASM_REWRITE_TAC[NS_T46P410FAC_T_ALT] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`]
               NS_T46P410FAC_SET_PAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pv] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let NS_T46P410FAC_PT_QE = prove
 (`!t1 k0 Lam u.
     p410fac_par t1 k0 Lam
     ==> p410fac_p t1 k0 Lam u = p410fac_t Lam u * exp(--(p410b_Ea t1 k0 Lam u)) /\
         p410b_psid t1 k0 Lam (p410fac_t Lam u) =
         exp(--(p410b_Ea t1 k0 Lam u)) * (&1 - p410b_ea t1 k0 Lam u)`,
  SIMP_TAC[NS_T46P410FAC_COLLAR_FORMS]);;

(* All smooth and flat atoms of the collar computation.                     *)
let NS_T46P410FAC_ATOMS = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam (K:real) (Zs:real->real) (Fn:real^2->real^1)
    (Un:real^2->real^1) e b e1.
     p410fac_hyp h Pi0 t1 k0 tau Lam Zs Fn Un e b e1
     ==> p410fac_sm e1 (\w. p410b_ea t1 k0 Lam (w$1)) /\
         p410fac_sm e1 (\w. exp(--(p410b_Ea t1 k0 Lam (w$1)))) /\
         p410fac_sm e1 (\w. p410fac_t Lam (w$1)) /\
         p410fac_sm e1 (\w. inv(p410fac_t Lam (w$1))) /\
         p410fac_sm e1 (\w. p410fac_ga t1 k0 (w$1)) /\
         p410fac_fl t1 e1 (\w. p410b_ea t1 k0 Lam (w$1)) /\
         p410fac_fl t1 e1 (\w. &1 - p410b_psid t1 k0 Lam (p410fac_t Lam (w$1))) /\
         p410fac_sm e1 (\w. &1 - p410b_psid t1 k0 Lam (p410fac_t Lam (w$1))) /\
         p410fac_fl3 t1 e1 (\w. exp(--(p410b_Ea t1 k0 Lam (w$1))) - &1) /\
         p410fac_fl3 t1 e1 (\w. p410fac_D t1 k0 Lam (ns_pv Un) (p410fac_t Lam (w$1)) (w$2)) /\
         p410fac_fl3 t1 e1 (\w. p410fac_D t1 k0 Lam (ns_peta Un) (p410fac_t Lam (w$1)) (w$2)) /\
         p410fac_fl3 t1 e1 (\w. p410fac_D t1 k0 Lam (\x e. ns_pv Fn x e pow 2)
                                  (p410fac_t Lam (w$1)) (w$2)) /\
         p410fac_fl3 t1 e1 (\w. p410fac_D t1 k0 Lam (\x e. &2 * ns_pv Fn x e * ns_peta Fn x e)
                                  (p410fac_t Lam (w$1)) (w$2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_HYP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`]
               NS_T46P410FAC_SET_PAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `e1:real`] NS_T46P410FAC_SM_EA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ns_bp_box (--e) b (&1 + e)`; `Fn:real^2->real^1`] NS_T46P410FAC_BOX_PV) THEN
  MP_TAC(ISPECL [`ns_bp_box (--e) b (&1 + e)`; `Un:real^2->real^1`] NS_T46P410FAC_BOX_PV) THEN
  SUBGOAL_THEN `open(ns_bp_box (--e) b (&1 + e))` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bp_box] THEN
    SUBGOAL_THEN `{w:real^2 | --e < w$1 /\ w$1 < b /\ abs(w$2) < &1 + e} =
                  {w | w$1 > --e} INTER {w | w$1 < b} INTER {w | w$2 < &1 + e} INTER
                  {w | w$2 > --(&1 + e)}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt] THEN REAL_ARITH_TAC;
      REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
      REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; OPEN_HALFSPACE_COMPONENT_GT]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC NS_T46P410FAC_SM_GA THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_T46P410FAC_FL_EA THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_T46P410FAC_FL_1MPSD THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `(\w. &1 - p410b_psid t1 k0 Lam (p410fac_t Lam (w$1))) =
                  (\w:real^2. &1 - exp(--(p410b_Ea t1 k0 Lam (w$1))) * (&1 - p410b_ea t1 k0 Lam (w$1)))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `w:real^2` THEN
      MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `(w:real^2)$1`] NS_T46P410FAC_COLLAR_FORMS) THEN
      ASM_SIMP_TAC[];
      P410FAC_SM_TAC];
    MATCH_MP_TAC NS_T46P410FAC_FL3_E1 THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_T46P410FAC_FL3_D THEN
    MAP_EVERY EXISTS_TAC [`h:real`; `Pi0:real->real`; `tau:real`; `Zs:real->real`;
                          `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_T46P410FAC_FL3_D THEN
    MAP_EVERY EXISTS_TAC [`h:real`; `Pi0:real->real`; `tau:real`; `Zs:real->real`;
                          `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_T46P410FAC_FL3_D THEN
    MAP_EVERY EXISTS_TAC [`h:real`; `Pi0:real->real`; `tau:real`; `Zs:real->real`;
                          `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46L49X_SL_POW THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_T46P410FAC_FL3_D THEN
    MAP_EVERY EXISTS_TAC [`h:real`; `Pi0:real->real`; `tau:real`; `Zs:real->real`;
                          `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46L49X_SL_MUL THEN ASM_REWRITE_TAC[NS_T46L49X_SL_CONST] THEN
    MATCH_MP_TAC NS_T46L49X_SL_MUL THEN ASM_REWRITE_TAC[]]);;

let NS_T46P410FAC_AVG_ALG = prove
 (`!tt qq ee x a d. &0 < tt /\ qq = tt * ee /\ tt * x = qq * a + d ==> x = ee * a + d * inv tt`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `tt * x = qq * a + d` THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `&0 < tt` THEN CONV_TAC REAL_FIELD);;

(* The difference of the W-coefficients is flat.                           *)
let NS_T46P410FAC_FL_DW = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b e1.
     p410fac_hyp h Pi0 t1 k0 tau Lam Zs Fn Un e b e1
     ==> p410fac_fl t1 e1
           (\w. ns_profW h (p410b_cU t1 k0 tau Lam K Zs Fn Un) (p410fac_t Lam (w$1)) (w$2) -
                ns_profW h Un (p410fac_p t1 k0 Lam (w$1)) (w$2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_ATOMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_HYP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_NAT_ATOMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_T46P410FAC_FL_EQ THEN
  EXISTS_TAC
   `\w:real^2. --(&2 * (&1 / &2 - h) * w$2 *
                 (ns_avg Un (p410fac_p t1 k0 Lam (w$1)) (w$2) *
                  (exp(--(p410b_Ea t1 k0 Lam (w$1))) - &1) +
                  p410fac_D t1 k0 Lam (ns_pv Un) (p410fac_t Lam (w$1)) (w$2) *
                  inv(p410fac_t Lam (w$1)))) -
               ns_dd (w$2) *
                (ns_avg_eta Un (p410fac_p t1 k0 Lam (w$1)) (w$2) *
                 (exp(--(p410b_Ea t1 k0 Lam (w$1))) - &1) +
                 p410fac_D t1 k0 Lam (ns_peta Un) (p410fac_t Lam (w$1)) (w$2) *
                 inv(p410fac_t Lam (w$1)))` THEN
  CONJ_TAC THENL [ALL_TAC; P410FAC_FL_TAC] THEN
  X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN BETA_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`; `(w:real^2)$1`; `(w:real^2)$2`] NS_T46P410FAC_PT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `(w:real^2)$1`] NS_T46P410FAC_PT_QE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[ns_profW] THEN
  MP_TAC(SPECL [`p410fac_t Lam ((w:real^2)$1)`; `p410fac_p t1 k0 Lam ((w:real^2)$1)`;
                `exp(--(p410b_Ea t1 k0 Lam ((w:real^2)$1)))`;
                `ns_avg (p410b_cU t1 k0 tau Lam K Zs Fn Un) (p410fac_t Lam ((w:real^2)$1)) (w$2)`;
                `ns_avg Un (p410fac_p t1 k0 Lam ((w:real^2)$1)) (w$2)`;
                `p410fac_D t1 k0 Lam (ns_pv Un) (p410fac_t Lam ((w:real^2)$1)) (w$2)`]
               NS_T46P410FAC_AVG_ALG) THEN
  MP_TAC(SPECL [`p410fac_t Lam ((w:real^2)$1)`; `p410fac_p t1 k0 Lam ((w:real^2)$1)`;
                `exp(--(p410b_Ea t1 k0 Lam ((w:real^2)$1)))`;
                `ns_avg_eta (p410b_cU t1 k0 tau Lam K Zs Fn Un) (p410fac_t Lam ((w:real^2)$1)) (w$2)`;
                `ns_avg_eta Un (p410fac_p t1 k0 Lam ((w:real^2)$1)) (w$2)`;
                `p410fac_D t1 k0 Lam (ns_peta Un) (p410fac_t Lam ((w:real^2)$1)) (w$2)`]
               NS_T46P410FAC_AVG_ALG) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN REAL_ARITH_TAC);;

let NS_T46P410FAC_SQ_ALG = prove
 (`!wc wn tt psd ea qq fx ff hh eta uu hc fe.
     ~(ff = &0) /\ tt * psd = (&1 - ea) * qq
     ==> (--(wc * (&1 + tt * (psd * fx) / ff)) - hh * (&1 - &2 * eta * uu) - hc * fe / ff) -
         (--(wn * (&1 + qq * fx / ff)) - hh * (&1 - &2 * eta * uu) - hc * fe / ff) =
         wn * ea * qq * fx * inv ff - (wc - wn) * (&1 + (&1 - ea) * qq * fx * inv ff)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `tt * (psd * fx) / ff = (&1 - ea) * qq * fx * inv ff` SUBST1_TAC THENL
   [REWRITE_TAC[real_div] THEN UNDISCH_TAC `tt * psd = (&1 - ea) * qq` THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

(* The difference of the sources Sq is flat.                                *)
let NS_T46P410FAC_FL_DSQ = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b e1.
     p410fac_hyp h Pi0 t1 k0 tau Lam Zs Fn Un e b e1
     ==> p410fac_fl t1 e1
           (\w. ns_profSq h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                  (p410fac_t Lam (w$1)) (w$2) -
                ns_profSq h Fn Un (p410fac_p t1 k0 Lam (w$1)) (w$2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_ATOMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_HYP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_NAT_ATOMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_NAT_COMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_FL_DW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_T46P410FAC_FL_EQ THEN
  EXISTS_TAC
   `\w:real^2. ns_profW h Un (p410fac_p t1 k0 Lam (w$1)) (w$2) * p410b_ea t1 k0 Lam (w$1) *
               p410fac_p t1 k0 Lam (w$1) * ns_pX Fn (p410fac_p t1 k0 Lam (w$1)) (w$2) *
               inv(ns_pv Fn (p410fac_p t1 k0 Lam (w$1)) (w$2)) -
               (ns_profW h (p410b_cU t1 k0 tau Lam K Zs Fn Un) (p410fac_t Lam (w$1)) (w$2) -
                ns_profW h Un (p410fac_p t1 k0 Lam (w$1)) (w$2)) *
               (&1 + (&1 - p410b_ea t1 k0 Lam (w$1)) * p410fac_p t1 k0 Lam (w$1) *
                ns_pX Fn (p410fac_p t1 k0 Lam (w$1)) (w$2) *
                inv(ns_pv Fn (p410fac_p t1 k0 Lam (w$1)) (w$2)))` THEN
  CONJ_TAC THENL [ALL_TAC; P410FAC_FL_TAC] THEN
  X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN BETA_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`; `(w:real^2)$1`; `(w:real^2)$2`] NS_T46P410FAC_PT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_profSq; ns_profl; ns_profHc] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_T46P410FAC_SQ_ALG THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ]);;

let NS_T46P410FAC_SN_ALG = prove
 (`!wc wn tt qq psd ea ee ux uu ue dd pe dpe pp dp ff hh eta.
     tt * psd = (&1 - ea) * qq /\ qq = tt * ee
     ==> (--(wc * tt * (psd * ux)) - (&1 / &2 + hh) * (&1 - &2 * eta * uu) * uu -
          ((&1 / &2 - hh) * eta + dd * uu) * ue - dd * (pe + dpe) +
          &4 * (&1 / &2 + hh) * eta * (pp + dp) + &2 * eta * tt * ff pow 2) -
         (--(wn * qq * ux) - (&1 / &2 + hh) * (&1 - &2 * eta * uu) * uu -
          ((&1 / &2 - hh) * eta + dd * uu) * ue - dd * pe +
          &4 * (&1 / &2 + hh) * eta * pp + &2 * eta * qq * ff pow 2) =
         qq * ux * (wn * ea - (wc - wn) * (&1 - ea)) - dd * dpe +
         &4 * (&1 / &2 + hh) * eta * dp - &2 * eta * tt * (ee - &1) * ff pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `wc * tt * (psd * ux) = wc * ((&1 - ea) * qq) * ux` SUBST1_TAC THENL
   [UNDISCH_TAC `tt * psd = (&1 - ea) * qq` THEN CONV_TAC REAL_RING; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING);;

(* The difference of the sources Sn (with the pressures p410_press) is flat. *)
let NS_T46P410FAC_FL_DSN = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b e1.
     p410fac_hyp h Pi0 t1 k0 tau Lam Zs Fn Un e b e1
     ==> p410fac_fl t1 e1
           (\w. ns_profSn h (p410b_cU t1 k0 tau Lam K Zs Fn Un) (p410_press Pi0 (p410b_cF t1 k0 Lam Fn))
                  (p410fac_t Lam (w$1)) (w$2) -
                ns_profSn h Un (p410_press Pi0 Fn) (p410fac_p t1 k0 Lam (w$1)) (w$2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_ATOMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_HYP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_NAT_ATOMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_NAT_COMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_FL_DW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_T46P410FAC_FL_EQ THEN
  EXISTS_TAC
   `\w:real^2. p410fac_p t1 k0 Lam (w$1) * ns_pX Un (p410fac_p t1 k0 Lam (w$1)) (w$2) *
               (ns_profW h Un (p410fac_p t1 k0 Lam (w$1)) (w$2) * p410b_ea t1 k0 Lam (w$1) -
                (ns_profW h (p410b_cU t1 k0 tau Lam K Zs Fn Un) (p410fac_t Lam (w$1)) (w$2) -
                 ns_profW h Un (p410fac_p t1 k0 Lam (w$1)) (w$2)) *
                (&1 - p410b_ea t1 k0 Lam (w$1))) -
               ns_dd (w$2) * p410fac_D t1 k0 Lam (\x e. &2 * ns_pv Fn x e * ns_peta Fn x e)
                               (p410fac_t Lam (w$1)) (w$2) +
               &4 * (&1 / &2 + h) * w$2 *
               p410fac_D t1 k0 Lam (\x e. ns_pv Fn x e pow 2) (p410fac_t Lam (w$1)) (w$2) -
               &2 * w$2 * p410fac_t Lam (w$1) * (exp(--(p410b_Ea t1 k0 Lam (w$1))) - &1) *
               ns_pv Fn (p410fac_p t1 k0 Lam (w$1)) (w$2) pow 2` THEN
  CONJ_TAC THENL [ALL_TAC; P410FAC_FL_TAC] THEN
  X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN BETA_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`; `(w:real^2)$1`; `(w:real^2)$2`] NS_T46P410FAC_PT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `(w:real^2)$1`] NS_T46P410FAC_PT_QE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  REWRITE_TAC[ns_profSn; ns_profHc] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_T46P410FAC_SN_ALG THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The integrands g1, g2 of the stress deviation (constructed source minus  *)
(* natural source transported by psi): flat in the collar variable, so their *)
(* integrals are flatw u^3 smooth.                                            *)
(* ------------------------------------------------------------------------- *)

let p410fac_g1 = new_definition
 `p410fac_g1 h t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1) eta s =
    ns_profH (p410b_cF t1 k0 Lam Fn) s eta *
    ns_profSq h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) s eta -
    (ns_profH Fn (p410b_psi t1 k0 Lam s) eta * ns_profSq h Fn Un (p410b_psi t1 k0 Lam s) eta) *
    p410b_psid t1 k0 Lam s`;;

let p410fac_g2 = new_definition
 `p410fac_g2 h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1)
             (Un:real^2->real^1) eta s =
    ns_profSn h (p410b_cU t1 k0 tau Lam K Zs Fn Un) (p410_press Pi0 (p410b_cF t1 k0 Lam Fn)) s eta -
    ns_profSn h Un (p410_press Pi0 Fn) (p410b_psi t1 k0 Lam s) eta * p410b_psid t1 k0 Lam s`;;

let NS_T46P410FAC_G1_ALG = prove
 (`!tt qq ff sc sn psd ee ea.
     qq = tt * ee /\ psd = ee * (&1 - ea)
     ==> (&2 * tt * ff * sc - (&2 * qq * ff * sn) * psd) * tt =
         &2 * ff * tt pow 2 * ((sc - sn) + (--((ee - &1) * (ee + &1)) + ee pow 2 * ea) * sn)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RING);;

let NS_T46P410FAC_FL_G1T = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b e1.
     p410fac_hyp h Pi0 t1 k0 tau Lam Zs Fn Un e b e1
     ==> p410fac_fl t1 e1
           (\w. p410fac_g1 h t1 k0 tau Lam K Zs Fn Un (w$2) (p410fac_t Lam (w$1)) *
                p410fac_t Lam (w$1))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_ATOMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_HYP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_NAT_ATOMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_NAT_COMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_FL_DSQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_T46P410FAC_FL_EQ THEN
  EXISTS_TAC
   `\w:real^2. &2 * ns_pv Fn (p410fac_p t1 k0 Lam (w$1)) (w$2) * p410fac_t Lam (w$1) pow 2 *
               ((ns_profSq h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                   (p410fac_t Lam (w$1)) (w$2) -
                 ns_profSq h Fn Un (p410fac_p t1 k0 Lam (w$1)) (w$2)) +
                (--((exp(--(p410b_Ea t1 k0 Lam (w$1))) - &1) *
                    (exp(--(p410b_Ea t1 k0 Lam (w$1))) + &1)) +
                 exp(--(p410b_Ea t1 k0 Lam (w$1))) pow 2 * p410b_ea t1 k0 Lam (w$1)) *
                ns_profSq h Fn Un (p410fac_p t1 k0 Lam (w$1)) (w$2))` THEN
  CONJ_TAC THENL [ALL_TAC; P410FAC_FL_TAC] THEN
  X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN BETA_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`; `(w:real^2)$1`; `(w:real^2)$2`] NS_T46P410FAC_PT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `(w:real^2)$1`] NS_T46P410FAC_PT_QE) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[p410fac_g1; ns_profH; NS_T46P410FAC_T_ALT] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC REAL_RING);;

let NS_T46P410FAC_FL_G2T = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b e1.
     p410fac_hyp h Pi0 t1 k0 tau Lam Zs Fn Un e b e1
     ==> p410fac_fl t1 e1
           (\w. p410fac_g2 h Pi0 t1 k0 tau Lam K Zs Fn Un (w$2) (p410fac_t Lam (w$1)) *
                p410fac_t Lam (w$1))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_ATOMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_NAT_COMP) THEN
  ANTS_TAC THENL
   [MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                  `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                  `e1:real`] NS_T46P410FAC_HYP_FACTS) THEN
    ASM_SIMP_TAC[];
    STRIP_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_FL_DSN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_T46P410FAC_FL_EQ THEN
  EXISTS_TAC
   `\w:real^2. ((ns_profSn h (p410b_cU t1 k0 tau Lam K Zs Fn Un) (p410_press Pi0 (p410b_cF t1 k0 Lam Fn))
                   (p410fac_t Lam (w$1)) (w$2) -
                 ns_profSn h Un (p410_press Pi0 Fn) (p410fac_p t1 k0 Lam (w$1)) (w$2)) +
                (&1 - p410b_psid t1 k0 Lam (p410fac_t Lam (w$1))) *
                ns_profSn h Un (p410_press Pi0 Fn) (p410fac_p t1 k0 Lam (w$1)) (w$2)) *
               p410fac_t Lam (w$1)` THEN
  CONJ_TAC THENL [ALL_TAC; P410FAC_FL_TAC] THEN
  X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN BETA_TAC THEN
  REWRITE_TAC[p410fac_g2; NS_T46P410FAC_T_ALT] THEN CONV_TAC REAL_RING);;

let NS_T46P410FAC_FL3_G = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b e1.
     p410fac_hyp h Pi0 t1 k0 tau Lam Zs Fn Un e b e1
     ==> p410fac_fl3 t1 e1
           (\w. real_integral (real_interval[&0, p410fac_t Lam (w$1)])
                  (p410fac_g1 h t1 k0 tau Lam K Zs Fn Un (w$2))) /\
         p410fac_fl3 t1 e1
           (\w. real_integral (real_interval[&0, p410fac_t Lam (w$1)])
                  (p410fac_g2 h Pi0 t1 k0 tau Lam K Zs Fn Un (w$2)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_HYP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[p410fac_t] THEN CONJ_TAC THEN MATCH_MP_TAC NS_T46P410FAC_T_FL3 THEN
  ASM_REWRITE_TAC[GSYM p410fac_t] THENL
   [MATCH_MP_TAC NS_T46P410FAC_FL_G1T THEN
    MAP_EVERY EXISTS_TAC [`Pi0:real->real`; `e:real`; `b:real`];
    MATCH_MP_TAC NS_T46P410FAC_FL_G2T THEN MAP_EVERY EXISTS_TAC [`e:real`; `b:real`]] THEN
  ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The stress on the first collar: T0 = F a (e^(-Ea) - 1 + ea) + G1/(2 L t), *)
(* T0z = -ea F bs sqrt(e^(-Ea)) + G2/(L sqrt(2t)), from the integral forms   *)
(* (NS_T46P410B_INT_FORM), the transport by psi (NS_T46P410B_PSI_SUBST) and *)
(* the stress-free natural profile (NS_T46P410B_T0_INT_ID).                  *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410FAC_T0_PREP = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b e1 u eta.
     p410fac_hyp h Pi0 t1 k0 tau Lam Zs Fn Un e b e1 /\ u <= e1 /\ abs eta <= &1
     ==> ns_bp_ps1m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
           (p410fac_t Lam u) eta =
         (real_integral (real_interval[&0, p410fac_t Lam u])
            (p410fac_g1 h t1 k0 tau Lam K Zs Fn Un eta) +
          ns_profa Fn (p410fac_p t1 k0 Lam u) eta * ns_Lh h eta *
          ns_profH Fn (p410fac_p t1 k0 Lam u) eta) /
         (ns_Lh h eta * ns_profH (p410b_cF t1 k0 Lam Fn) (p410fac_t Lam u) eta) /\
         ns_bp_ps2m h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
           (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) (p410fac_t Lam u) eta =
         (real_integral (real_interval[&0, p410fac_t Lam u])
            (p410fac_g2 h Pi0 t1 k0 tau Lam K Zs Fn Un eta) +
          --(ns_profbs Fn Un (p410fac_p t1 k0 Lam u) eta) * ns_Lh h eta *
          ns_profE Fn (p410fac_p t1 k0 Lam u) eta) /
         (ns_Lh h eta * ns_profE (p410b_cF t1 k0 Lam Fn) (p410fac_t Lam u) eta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_HYP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p410fac_par]) THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `u:real`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`]
               NS_T46P410B_SET_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p410b_set] o check (fun th ->
    can (find_term ((=) `p410b_set`)) (concl th))) THEN
  ABBREV_TAC `t = p410fac_t Lam u` THEN
  SUBGOAL_THEN `&0 < t` ASSUME_TAC THENL
   [EXPAND_TAC "t" THEN ASM_SIMP_TAC[NS_T46P410FAC_T_POS]; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `t:real`; `eta:real`] NS_T46P410FAC_PSI_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `p410fac_p t1 k0 Lam u = p410b_psi t1 k0 Lam t` SUBST1_TAC THENL
   [EXPAND_TAC "t" THEN REWRITE_TAC[p410fac_p]; ALL_TAC] THEN
  ABBREV_TAC `q = p410b_psi t1 k0 Lam t` THEN
  ABBREV_TAC `Fc = p410b_cF t1 k0 Lam Fn` THEN
  ABBREV_TAC `Uc = p410b_cU t1 k0 tau Lam K Zs Fn Un` THEN
  ABBREV_TAC `Bx = ns_bp_box (--e) b (&1 + e)` THEN
  SUBGOAL_THEN `!x. x IN p410b_H e ==> ~(drop(Fc x) = &0)` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN Bx ==> ~(drop((Fn:real^2->real^1) x) = &0)` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the integral forms of the constructed coefficients *)
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `p410b_H e`; `Fc:real^2->real^1`; `Uc:real^2->real^1`;
                 `t:real`; `eta:real`] NS_T46P410B_INT_FORM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
      GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_pv] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC)] THEN
  (* the natural integral identities at q *)
  SUBGOAL_THEN `&4 / Lam * exp t1 <= &4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LT_DIV; REAL_ARITH `&0 < &4`; REAL_EXP_MONO_LE] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> t1 <= t1 + x`) THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= x + &1`) THEN MATCH_MP_TAC LOG_POS THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_bp_T0thm h Fn Un q eta = &0 /\
                ns_bp_T0zm h Fn Un (ns_bp_press Pi0 Fn) q eta = &0` STRIP_ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `ns_bp_T0thm h Fn Un s eta`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Pi0:real->real`; `Bx:real^2->bool`; `Fn:real^2->real^1`;
                 `Un:real^2->real^1`; `q:real`; `eta:real`] NS_T46P410B_T0_INT_ID) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
      GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_pv] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM))] THEN
  (* the smooth integrands and their continuity *)
  MP_TAC(ISPECL [`h:real`; `Bx:real^2->bool`; `Fn:real^2->real^1`; `Un:real^2->real^1`;
                 `p410_press Pi0 (Fn:real^2->real^1)`] NS_T46P410B_HSQ_SN_SMOOTH) THEN
  MP_TAC(ISPECL [`h:real`; `p410b_H e`; `Fc:real^2->real^1`; `Uc:real^2->real^1`;
                 `p410_press Pi0 (Fc:real^2->real^1)`] NS_T46P410B_HSQ_SN_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\s. ns_profH Fc s eta * ns_profSq h Fc Uc s eta) real_continuous_on real_interval[&0,t] /\
    (\s. ns_profSn h Uc (p410_press Pi0 Fc) s eta) real_continuous_on real_interval[&0,t] /\
    (\s. ns_profH Fn s eta * ns_profSq h Fn Un s eta) real_continuous_on real_interval[&0,q] /\
    (\s. ns_profSn h Un (p410_press Pi0 Fn) s eta) real_continuous_on real_interval[&0,q]`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`p410b_H e`;
        `\w:real^2. lift(ns_profH Fc (w$1) (w$2) * ns_profSq h Fc Uc (w$1) (w$2))`;
        `eta:real`; `real_interval[&0,t]`] NSMF_PV_CONT);
      MP_TAC(ISPECL [`p410b_H e`;
        `\w:real^2. lift(ns_profSn h Uc (p410_press Pi0 Fc) (w$1) (w$2))`;
        `eta:real`; `real_interval[&0,t]`] NSMF_PV_CONT);
      MP_TAC(ISPECL [`Bx:real^2->bool`;
        `\w:real^2. lift(ns_profH Fn (w$1) (w$2) * ns_profSq h Fn Un (w$1) (w$2))`;
        `eta:real`; `real_interval[&0,q]`] NSMF_PV_CONT);
      MP_TAC(ISPECL [`Bx:real^2->bool`;
        `\w:real^2. lift(ns_profSn h Un (p410_press Pi0 Fn) (w$1) (w$2))`;
        `eta:real`; `real_interval[&0,q]`] NSMF_PV_CONT)] THEN
    ASM_SIMP_TAC[IN_REAL_INTERVAL; ns_pv; VECTOR_2; LIFT_DROP; ETA_AX];
    ALL_TAC] THEN
  ABBREV_TAC `fc1 = \s. ns_profH Fc s eta * ns_profSq h Fc Uc s eta` THEN
  ABBREV_TAC `fc2 = \s. ns_profSn h Uc (p410_press Pi0 Fc) s eta` THEN
  ABBREV_TAC `fn1 = \s. ns_profH Fn s eta * ns_profSq h Fn Un s eta` THEN
  ABBREV_TAC `fn2 = \s. ns_profSn h Un (p410_press Pi0 Fn) s eta` THEN
  MP_TAC(ISPECL [`t1:real`; `k0:real`; `Lam:real`; `fn1:real->real`; `t:real`] NS_T46P410B_PSI_SUBST) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE[ASSUME `p410b_psi t1 k0 Lam t = q`] o CONJUNCT2)] THEN
  MP_TAC(ISPECL [`t1:real`; `k0:real`; `Lam:real`; `fn2:real->real`; `t:real`] NS_T46P410B_PSI_SUBST) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN(ASSUME_TAC o REWRITE_RULE[ASSUME `p410b_psi t1 k0 Lam t = q`] o CONJUNCT2)] THEN
  SUBGOAL_THEN `p410fac_g1 h t1 k0 tau Lam K Zs Fn Un eta =
                (\s. fc1 s - fn1(p410b_psi t1 k0 Lam s) * p410b_psid t1 k0 Lam s) /\
                p410fac_g2 h Pi0 t1 k0 tau Lam K Zs Fn Un eta =
                (\s. fc2 s - fn2(p410b_psi t1 k0 Lam s) * p410b_psid t1 k0 Lam s)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [REWRITE_TAC[FUN_EQ_THM; p410fac_g1; p410fac_g2] THEN
    MAP_EVERY EXPAND_TAC ["fc1"; "fc2"; "fn1"; "fn2"; "Fc"; "Uc"] THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real_integral (real_interval[&0,t])
      (\s. fc1 s - fn1(p410b_psi t1 k0 Lam s) * p410b_psid t1 k0 Lam s) =
    real_integral (real_interval[&0,t]) fc1 - real_integral (real_interval[&0,q]) fn1 /\
    real_integral (real_interval[&0,t])
      (\s. fc2 s - fn2(p410b_psi t1 k0 Lam s) * p410b_psid t1 k0 Lam s) =
    real_integral (real_interval[&0,t]) fc2 - real_integral (real_interval[&0,q]) fn2`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
    MATCH_MP_TAC HAS_REAL_INTEGRAL_SUB THEN ASM_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN
    MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_SUB_ADD]);;

let NS_T46P410FAC_T0THM_ALG = prove
 (`!ff fx tt qq psd ea ee ll g1.
     ~(ff = &0) /\ ~(tt = &0) /\ ~(ll = &0) /\ tt * psd = (&1 - ea) * qq /\ qq = tt * ee
     ==> ff * ((g1 + --(&2 * qq * fx / ff) * ll * (&2 * qq * ff)) / (ll * (&2 * tt * ff)) -
               --(&2 * tt * (psd * fx) / ff)) =
         ff * --(&2 * qq * fx / ff) * (ee - &1 + ea) + inv(&2 * ll * tt) * g1`,
  CONV_TAC REAL_FIELD);;

let NS_T46P410FAC_T0ZM_ALG = prove
 (`!ff s2t sE ll tt psd ea qq s2q g2 ux.
     ~(ff = &0) /\ ~(s2t = &0) /\ ~(sE = &0) /\ ~(ll = &0) /\ tt * psd = (&1 - ea) * qq /\
     s2q = s2t * sE
     ==> ff * ((g2 + --(&2 * qq * ux / (s2q * ff)) * ll * (s2q * ff)) / (ll * (s2t * ff)) +
               &2 * tt * (psd * ux) / (s2t * ff)) =
         --(ea * ff * (&2 * qq * ux / (s2q * ff)) * sE) + inv(ll * s2t) * g2`,
  CONV_TAC REAL_FIELD);;

let NS_T46P410FAC_T0F = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b e1 u eta.
     p410fac_hyp h Pi0 t1 k0 tau Lam Zs Fn Un e b e1 /\ u <= e1 /\ abs eta <= &1
     ==> ns_bp_T0thm h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
           (p410fac_t Lam u) eta =
         ns_pv Fn (p410fac_p t1 k0 Lam u) eta * ns_profa Fn (p410fac_p t1 k0 Lam u) eta *
         (exp(--(p410b_Ea t1 k0 Lam u)) - &1 + p410b_ea t1 k0 Lam u) +
         inv(&2 * ns_Lh h eta * p410fac_t Lam u) *
         real_integral (real_interval[&0, p410fac_t Lam u])
           (p410fac_g1 h t1 k0 tau Lam K Zs Fn Un eta) /\
         ns_bp_T0zm h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
           (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) (p410fac_t Lam u) eta =
         --(p410b_ea t1 k0 Lam u * ns_pv Fn (p410fac_p t1 k0 Lam u) eta *
            ns_profbs Fn Un (p410fac_p t1 k0 Lam u) eta * sqrt(exp(--(p410b_Ea t1 k0 Lam u)))) +
         inv(ns_Lh h eta * sqrt(&2 * p410fac_t Lam u)) *
         real_integral (real_interval[&0, p410fac_t Lam u])
           (p410fac_g2 h Pi0 t1 k0 tau Lam K Zs Fn Un eta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_HYP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`; `u:real`; `eta:real`] NS_T46P410FAC_PT_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `u:real`] NS_T46P410FAC_PT_QE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`; `u:real`; `eta:real`] NS_T46P410FAC_T0_PREP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `eta:real`] NS_T46P410B_LH_POS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ABBREV_TAC `tt = p410fac_t Lam u` THEN
  ABBREV_TAC `qq = p410fac_p t1 k0 Lam u` THEN
  ABBREV_TAC `ee = exp(--(p410b_Ea t1 k0 Lam u))` THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> concl th = `qq = tt * ee`)) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < ee` ASSUME_TAC THENL [EXPAND_TAC "ee" THEN REWRITE_TAC[REAL_EXP_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(&2 * qq) = sqrt(&2 * tt) * sqrt ee /\ &0 < sqrt(&2 * tt) /\ &0 < sqrt ee`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_MUL_ASSOC; SQRT_MUL];
      MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POS_LT THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  UNDISCH_TAC `qq = tt * ee` THEN DISCH_TAC THEN
  SUBGOAL_THEN `tt * ee = qq` (LABEL_TAC "qe") THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `qq = tt * ee` THEN DISCH_THEN(K ALL_TAC) THEN
  REWRITE_TAC[ns_bp_T0thm; ns_bp_T0zm] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_profa; ns_profbs; ns_profH; ns_profE] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410FAC_T0THM_ALG THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC) THEN USE_THEN "qe" (ACCEPT_TAC o SYM);
    MATCH_MP_TAC NS_T46P410FAC_T0ZM_ALG THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The flat factorization of the stress on the first collar:                *)
(* T0 = flatw(t1^2, u) (ga(u) (F a, -F bs sqrt(e^(-Ea)))(p(u)) + u^3 R).    *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410FAC_SM_EXTRA = prove
 (`!t1 k0 Lam e1.
     p410fac_par t1 k0 Lam
     ==> p410fac_sm e1 (\w. sqrt(exp(--(p410b_Ea t1 k0 Lam (w$1))))) /\
         p410fac_sm e1 (\w. inv(sqrt(&2 * p410fac_t Lam (w$1))))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p410fac_par]) THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `e1:real`] NS_T46P410FAC_SM_EA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410FAC_P_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Lam` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[p410fac_sm] THEN CONJ_TAC THEN EXISTS_TAC `(:real^2)` THEN
  REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV] THENL
   [MATCH_MP_TAC NS_T46P410FAC_SL_SQRT THEN REWRITE_TAC[OPEN_UNIV; IN_UNIV; REAL_EXP_POS_LT] THEN
    MATCH_MP_TAC NS_T46L49X_SL_EXP THEN REWRITE_TAC[OPEN_UNIV] THEN
    MATCH_MP_TAC NS_T46L49X_SL_NEG THEN REWRITE_TAC[OPEN_UNIV] THEN
    MATCH_MP_TAC NS_T46L49X_SL_COMP THEN SIMP_TAC[OPEN_UNIV; NS_T46L49X_SL_COORD] THEN
    MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_EA_INT) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_T46P410FAC_SL_INV THEN REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410FAC_SL_SQRT THEN REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46L49X_SL_MUL THEN ASM_REWRITE_TAC[OPEN_UNIV; NS_T46L49X_SL_CONST];
        GEN_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[NS_T46P410FAC_T_POS] THEN
        REAL_ARITH_TAC];
      GEN_TAC THEN MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
      MATCH_MP_TAC SQRT_POS_LT THEN MATCH_MP_TAC REAL_LT_MUL THEN
      ASM_SIMP_TAC[NS_T46P410FAC_T_POS] THEN REAL_ARITH_TAC]]);;

let NS_T46P410FAC_FLAT_T0 = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b e1.
     p410fac_hyp h Pi0 t1 k0 tau Lam Zs Fn Un e b e1
     ==> ?R1 R2.
           p410fac_sm e1 R1 /\ p410fac_sm e1 R2 /\
           !w:real^2. w$1 <= e1 /\ abs(w$2) <= &1
             ==> ns_bp_T0thm h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                   (p410fac_t Lam (w$1)) (w$2) =
                 ns_bp_flatw (t1 pow 2) (w$1) *
                 (ns_pv Fn (p410fac_p t1 k0 Lam (w$1)) (w$2) *
                  ns_profa Fn (p410fac_p t1 k0 Lam (w$1)) (w$2) * p410fac_ga t1 k0 (w$1) +
                  w$1 pow 3 * R1 w) /\
                 ns_bp_T0zm h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                   (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) (p410fac_t Lam (w$1)) (w$2) =
                 ns_bp_flatw (t1 pow 2) (w$1) *
                 (--(ns_pv Fn (p410fac_p t1 k0 Lam (w$1)) (w$2) *
                     ns_profbs Fn Un (p410fac_p t1 k0 Lam (w$1)) (w$2) *
                     sqrt(exp(--(p410b_Ea t1 k0 Lam (w$1))))) * p410fac_ga t1 k0 (w$1) +
                  w$1 pow 3 * R2 w)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_HYP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_ATOMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_NAT_ATOMS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_NAT_COMP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `e1:real`] NS_T46P410FAC_SM_EXTRA) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_FL3_G) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `p410fac_fl3 t1 e1
      (\w. ns_bp_T0thm h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
             (p410fac_t Lam (w$1)) (w$2) -
           ns_bp_flatw (t1 pow 2) (w$1) *
           (ns_pv Fn (p410fac_p t1 k0 Lam (w$1)) (w$2) *
            ns_profa Fn (p410fac_p t1 k0 Lam (w$1)) (w$2) * p410fac_ga t1 k0 (w$1))) /\
    p410fac_fl3 t1 e1
      (\w. ns_bp_T0zm h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
             (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) (p410fac_t Lam (w$1)) (w$2) -
           ns_bp_flatw (t1 pow 2) (w$1) *
           (--(ns_pv Fn (p410fac_p t1 k0 Lam (w$1)) (w$2) *
               ns_profbs Fn Un (p410fac_p t1 k0 Lam (w$1)) (w$2) *
               sqrt(exp(--(p410b_Ea t1 k0 Lam (w$1))))) * p410fac_ga t1 k0 (w$1)))`
  MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_T46P410FAC_FL3_EQ THENL
     [EXISTS_TAC
       `\w:real^2. ns_pv Fn (p410fac_p t1 k0 Lam (w$1)) (w$2) *
                   ns_profa Fn (p410fac_p t1 k0 Lam (w$1)) (w$2) *
                   (exp(--(p410b_Ea t1 k0 Lam (w$1))) - &1) +
                   (inv(&2) * inv(ns_Lh h (w$2)) * inv(p410fac_t Lam (w$1))) *
                   real_integral (real_interval[&0, p410fac_t Lam (w$1)])
                     (p410fac_g1 h t1 k0 tau Lam K Zs Fn Un (w$2))`;
      EXISTS_TAC
       `\w:real^2. (inv(ns_Lh h (w$2)) * inv(sqrt(&2 * p410fac_t Lam (w$1)))) *
                   real_integral (real_interval[&0, p410fac_t Lam (w$1)])
                     (p410fac_g2 h Pi0 t1 k0 tau Lam K Zs Fn Un (w$2))`] THEN
    (CONJ_TAC THENL [ALL_TAC; P410FAC_FL3_TAC]) THEN
    X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN BETA_TAC THEN
    MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                  `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                  `e1:real`; `(w:real^2)$1`; `(w:real^2)$2`] NS_T46P410FAC_T0F) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
    MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `(w:real^2)$1`] NS_T46P410FAC_EA_FORM) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC]) THEN
    REWRITE_TAC[REAL_INV_MUL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[p410fac_fl3] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `R1:real^2->real` STRIP_ASSUME_TAC)
                             (X_CHOOSE_THEN `R2:real^2->real` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`R1:real^2->real`; `R2:real^2->real`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `w:real^2` o check (fun th -> is_forall(concl th) &&
    can (find_term ((=) `R1:real^2->real`)) (concl th) ||
    is_forall(concl th) && can (find_term ((=) `R2:real^2->real`)) (concl th)))) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* Copied from ns_t46_l49x (the weighted jet classes of Prop A.10 (A.51)),  *)
(* renamed: pointwise weighted jet bounds p410fac_wjb and the weighted      *)
(* classes p410fac_wc with their product, derivative, uniform and vector     *)
(* rules, and the partials of functions of the first coordinate.             *)
(* ------------------------------------------------------------------------- *)
(* ------------------------------------------------------------------------- *)
(* Pointwise (weighted) jet bounds.  p410fac_wjb m s f A                     *)
(* bounds all iterated partials of order <= m at x IN s by A(x); the        *)
(* Leibniz bound for products is that of NS_JET_BOUND_MUL (ns_jet_bounds),  *)
(* with the same proof, pointwise.                                           *)
(* ------------------------------------------------------------------------- *)

let p410fac_wjb = new_definition
 `p410fac_wjb m (s:real^M->bool) (f:real^M->real^N) (A:real^M->real) <=>
    !l x. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ LENGTH l <= m /\ x IN s
          ==> norm(iterated_partial l f x) <= A x`;;

let NS_T46P410FAC_WJB_MONO = prove
 (`!m n s (f:real^M->real^N) A B.
      p410fac_wjb m s f A /\ n <= m /\ (!x. x IN s ==> A x <= B x)
      ==> p410fac_wjb n s f B`,
  REWRITE_TAC[p410fac_wjb] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `(A:real^M->real) x` THEN ASM_SIMP_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC);;

let NS_T46P410FAC_WJB_EQ_OPEN = prove
 (`!m s (f:real^M->real^N) g A.
      open s /\ (!x. x IN s ==> f x = g x) /\ p410fac_wjb m s f A
      ==> p410fac_wjb m s g A`,
  REWRITE_TAC[p410fac_wjb] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `iterated_partial l (g:real^M->real^N) x = iterated_partial l f x`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_MESON_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let NS_T46P410FAC_WJB_0 = prove
 (`!s (f:real^M->real^N) A.
      p410fac_wjb 0 s f A <=> !x. x IN s ==> norm(f x) <= A x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410fac_wjb; LE; LENGTH_EQ_NIL] THEN
  EQ_TAC THEN REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`[]:num list`; `x:real^M`]) THEN
    ASM_REWRITE_TAC[ALL; iterated_partial];
    ASM_SIMP_TAC[ALL; iterated_partial]]);;

let NS_T46P410FAC_WJB_SUC = prove
 (`!m s (f:real^M->real^N) A.
      p410fac_wjb (SUC m) s f A <=>
      (!x. x IN s ==> norm(f x) <= A x) /\
      (!i. 1 <= i /\ i <= dimindex(:M) ==> p410fac_wjb m s (partial_derivative i f) A)`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [REWRITE_TAC[p410fac_wjb] THEN DISCH_TAC THEN CONJ_TAC THENL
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
    REWRITE_TAC[p410fac_wjb] THEN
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
       `p410fac_wjb m s (partial_derivative i (f:real^M->real^N)) A`
      MP_TAC THENL
       [USE_THEN "d" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      REWRITE_TAC[p410fac_wjb] THEN DISCH_THEN MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]]);;

let NS_T46P410FAC_WJB_SUC_IMP = prove
 (`!m s (f:real^M->real^N) A.
      p410fac_wjb (SUC m) s f A ==> p410fac_wjb m s f A`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410FAC_WJB_MONO THEN
  MAP_EVERY EXISTS_TAC [`SUC m`; `A:real^M->real`] THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN ARITH_TAC);;

let NS_T46P410FAC_WJB_ADD = prove
 (`!m s (f:real^M->real^N) g A B.
    open s /\ smooth_map_on s f /\ smooth_map_on s g /\
    p410fac_wjb m s f A /\ p410fac_wjb m s g B
    ==> p410fac_wjb m s (\x. f x + g x) (\x. A x + B x)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410fac_wjb] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `x:real^M`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `iterated_partial l (\x. (f:real^M->real^N) x + g x) x =
    iterated_partial l f x + iterated_partial l g x`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`l:num list`; `s:real^M->bool`; `f:real^M->real^N`;
                   `g:real^M->real^N`] NS_JET_ITERATED_PARTIAL_ADD) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC(NORM_ARITH
     `norm(a:real^N) <= A /\ norm(b:real^N) <= B ==> norm(a + b) <= A + B`) THEN
    ASM_SIMP_TAC[]]);;

let NS_T46P410FAC_WJB_MUL = prove
 (`!m s (f:real^M->real^1) (g:real^M->real^N) A B.
    open s /\ smooth_map_on s f /\ smooth_map_on s g /\
    (!x. x IN s ==> &0 <= A x /\ &0 <= B x) /\
    p410fac_wjb m s f A /\ p410fac_wjb m s g B
    ==> p410fac_wjb m s (\x. drop(f x) % g x) (\x. &2 pow m * A x * B x)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[NS_T46P410FAC_WJB_0; real_pow; REAL_MUL_LID] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[NORM_MUL] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE; GSYM NORM_1] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "IH") THEN
  MAP_EVERY X_GEN_TAC
   [`s:real^M->bool`; `f:real^M->real^1`; `g:real^M->real^N`;
    `A:real^M->real`; `B:real^M->real`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `p410fac_wjb m s (f:real^M->real^1) A /\
    p410fac_wjb m s (g:real^M->real^N) B`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_T46P410FAC_WJB_SUC_IMP]; ALL_TAC] THEN
  UNDISCH_TAC `p410fac_wjb (SUC m) s (g:real^M->real^N) B` THEN
  UNDISCH_TAC `p410fac_wjb (SUC m) s (f:real^M->real^1) A` THEN
  REWRITE_TAC[NS_T46P410FAC_WJB_SUC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f0") (LABEL_TAC "f1")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "g0") (LABEL_TAC "g1")) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `norm((f:real^M->real^1) x) <= A x /\ norm((g:real^M->real^N) x) <= B x /\
      &0 <= (A:real^M->real) x /\ &0 <= (B:real^M->real) x`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[NORM_MUL; GSYM NORM_1] THEN
    MATCH_MP_TAC NS_JET_MUL_ARITH0 THEN ASM_REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_T46P410FAC_WJB_EQ_OPEN THEN
  EXISTS_TAC
   `\x. drop((f:real^M->real^1) x) % partial_derivative i (g:real^M->real^N) x +
        drop(partial_derivative i f x) % g x` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    X_GEN_TAC `y:real^M` THEN DISCH_TAC THEN BETA_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_JET_PARTIAL_MUL_OPEN THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410FAC_WJB_MONO THEN
  EXISTS_TAC `m:num` THEN
  EXISTS_TAC `\x:real^M. &2 pow m * A x * B x + &2 pow m * A x * B x` THEN
  REWRITE_TAC[LE_REFL] THEN CONJ_TAC THENL
   [ALL_TAC; REWRITE_TAC[real_pow] THEN REPEAT STRIP_TAC THEN REAL_ARITH_TAC] THEN
  MATCH_MP_TAC NS_T46P410FAC_WJB_ADD THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_MUL_DROP_OPEN; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE;
               ETA_AX] THEN
  CONJ_TAC THEN USE_THEN "IH" MATCH_MP_TAC THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX]);;

(* ------------------------------------------------------------------------- *)
(* Weighted jet classes: p410fac_wc n s ww vv f means f smooth on s and all *)
(* partials of order <= n bounded by C ww vv^k.                              *)
(* ------------------------------------------------------------------------- *)

let p410fac_wc = new_definition
 `p410fac_wc n (s:real^M->bool) (ww:real^M->real) (vv:real^M->real) (f:real^M->real^N) <=>
    smooth_map_on s f /\
    ?C k. &0 <= C /\ p410fac_wjb n s f (\x. C * ww x * vv x pow k)`;;

(* Partials of a function of the first coordinate only.                     *)
let NS_T46P410FAC_LINE1_PD = prove
 (`!(g:real->real) g' (x:real^2).
     (g has_real_derivative g') (atreal (x$1))
     ==> partial_derivative 1 (\w:real^2. lift(g(w$1))) x = lift g' /\
         partial_derivative 2 (\w:real^2. lift(g(w$1))) x = vec 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[HAS_REAL_FRECHET_DERIVATIVE_AT] THEN DISCH_TAC THEN
  SUBGOAL_THEN `((\w:real^2. lift(g(w$1))) has_derivative (\v:real^2. g' % lift(v$1))) (at x)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(\w:real^2. lift(g(w$1))) = (lift o g o drop) o (\w:real^2. lift(w$1))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
    SUBGOAL_THEN `(\v:real^2. g' % lift(v$1)) = (\y:real^1. g' % y) o (\w:real^2. lift(w$1))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC DIFF_CHAIN_AT THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN REWRITE_TAC[LINEAR_LIFT_COMPONENT];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE th]) THEN
  BETA_TAC THEN SIMP_TAC[BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN
  REWRITE_TAC[GSYM LIFT_CMUL; REAL_MUL_RID; REAL_MUL_RZERO; LIFT_NUM]);;

let NS_T46P410FAC_WEIGHT_LE = prove
 (`!C D w v k m. &0 <= C /\ C <= D /\ &0 <= w /\ &1 <= v /\ k <= m
                 ==> C * w * v pow k <= D * w * v pow m`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LE THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[]]);;

let NS_T46P410FAC_JB_WJB = prove
 (`!m s (f:real^M->real^N) A. ns_jet_bound m s f A <=> p410fac_wjb m s f (\x. A)`,
  REWRITE_TAC[ns_jet_bound; p410fac_wjb]);;

let NS_T46P410FAC_WC_EQ = prove
 (`!n s ww vv (f:real^M->real^N) g.
     open s /\ (!x. x IN s ==> f x = g x) /\ p410fac_wc n s ww vv f
     ==> p410fac_wc n s ww vv g`,
  REWRITE_TAC[p410fac_wc] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN EXISTS_TAC `f:real^M->real^N` THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY EXISTS_TAC [`C:real`; `k:num`] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46P410FAC_WJB_EQ_OPEN THEN EXISTS_TAC `f:real^M->real^N` THEN
    ASM_REWRITE_TAC[]]);;

let NS_T46P410FAC_WC_MUL = prove
 (`!n s ww1 ww2 ww3 vv (f:real^M->real^1) (g:real^M->real^1).
     open s /\
     (!x. x IN s ==> &0 <= ww1 x /\ &0 <= ww2 x /\ &1 <= vv x /\ ww1 x * ww2 x = ww3 x) /\
     p410fac_wc n s ww1 vv f /\ p410fac_wc n s ww2 vv g
     ==> p410fac_wc n s ww3 vv (\x. lift(drop(f x) * drop(g x)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410fac_wc] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`&2 pow n * C * C'`; `k + k':num`] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_MUL; REAL_POW_LE; REAL_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `(\x:real^M. lift(drop(f x) * drop(g x))) = (\x. drop(f x) % g x)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; LIFT_CMUL; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410FAC_WJB_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`; `\x:real^M. &2 pow n * (C * ww1 x * vv x pow k) * (C' * ww2 x * vv x pow k')`] THEN
  REWRITE_TAC[LE_REFL] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`n:num`; `s:real^M->bool`; `f:real^M->real^1`; `g:real^M->real^1`;
                   `\x:real^M. C * ww1 x * vv x pow k`; `\x:real^M. C' * ww2 x * vv x pow k'`]
                  NS_T46P410FAC_WJB_MUL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    CONJ_TAC THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN TRY CONJ_TAC) THEN
    MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[REAL_POW_ADD] THEN
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN CONV_TAC REAL_RING]);;

let NS_T46P410FAC_WC_SUC = prove
 (`!n s ww vv (f:real^2->real^N).
     open s /\ (!x. x IN s ==> &0 <= ww x /\ &1 <= vv x) /\
     p410fac_wc 0 s ww vv f /\
     p410fac_wc n s ww vv (partial_derivative 1 f) /\
     p410fac_wc n s ww vv (partial_derivative 2 f)
     ==> p410fac_wc (SUC n) s ww vv f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410fac_wc] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`C + C' + C'':real`; `k + k' + k'':num`] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[NS_T46P410FAC_WJB_SUC; DIMINDEX_2] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
    UNDISCH_TAC `p410fac_wjb 0 s (f:real^2->real^N) (\x. C * ww x * vv x pow k)` THEN
    REWRITE_TAC[NS_T46P410FAC_WJB_0] THEN DISCH_THEN(MP_TAC o SPEC `x:real^2`) THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
    MATCH_MP_TAC NS_T46P410FAC_WEIGHT_LE THEN ASM_SIMP_TAC[] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ARITH_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `i = 1 \/ i = 2` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; FIRST_X_ASSUM SUBST_ALL_TAC; FIRST_X_ASSUM SUBST_ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410FAC_WJB_MONO THENL
   [MAP_EVERY EXISTS_TAC [`n:num`; `\x:real^2. C' * ww x * vv x pow k'`];
    MAP_EVERY EXISTS_TAC [`n:num`; `\x:real^2. C'' * ww x * vv x pow k''`]] THEN
  ASM_REWRITE_TAC[LE_REFL] THEN X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_T46P410FAC_WEIGHT_LE THEN ASM_SIMP_TAC[] THEN
  CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC) THEN ARITH_TAC);;

let NS_T46P410FAC_WC_UNIF = prove
 (`!n s vv (f:real^M->real^N) v kk.
     open s /\ open v /\ smooth_map_on v f /\ compact kk /\ kk SUBSET v /\ s SUBSET kk
     ==> p410fac_wc n s (\x. &1) vv f`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410fac_wc] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `v:real^M->bool` THEN
    ASM_REWRITE_TAC[] THEN ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`n:num`; `f:real^M->real^N`; `v:real^M->bool`; `kk:real^M->bool`;
                 `s:real^M->bool`] NS_T46L49X_JET_BOUND_COMPACT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `A:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`A:real`; `0`] THEN
  ASM_REWRITE_TAC[real_pow; REAL_MUL_RID; GSYM NS_T46P410FAC_JB_WJB]);;

let NS_T46P410FAC_WC_ZERO = prove
 (`!n s ww vv. p410fac_wc n (s:real^M->bool) ww vv (\x. vec 0:real^N)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410fac_wc; SMOOTH_MAP_ON_CONST] THEN
  MAP_EVERY EXISTS_TAC [`&0`; `0`] THEN
  REWRITE_TAC[REAL_LE_REFL; REAL_MUL_LZERO] THEN
  MP_TAC(ISPECL [`n:num`; `s:real^M->bool`; `vec 0:real^N`] NS_T46L49X_JET_BOUND_CONST) THEN
  REWRITE_TAC[NORM_0; NS_T46P410FAC_JB_WJB]);;

let NS_T46P410FAC_WC_VEC2 = prove
 (`!n s ww vv (f1:real^M->real^1) f2.
     open s /\ (!x. x IN s ==> &0 <= ww x /\ &1 <= vv x) /\
     p410fac_wc n s ww vv f1 /\ p410fac_wc n s ww vv f2
     ==> p410fac_wc n s ww vv (\x. vector[drop(f1 x); drop(f2 x)]:real^2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410fac_wc] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46L49X_SMOOTH_VECTOR2 THEN ASM_REWRITE_TAC[LIFT_DROP; ETA_AX];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`&2 pow n * (C + C')`; `k + k':num`] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\x:real^M. vector[drop(f1 x); drop(f2 x)]:real^2) =
    (\x. (\x. drop(f1 x) % basis 1) x + (\x. drop(f2 x) % basis 2) x)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT] THEN
    SIMP_TAC[BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!c:real^2. p410fac_wjb n (s:real^M->bool) (\x. c) (\x. norm c)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM NS_T46P410FAC_JB_WJB; NS_T46L49X_JET_BOUND_CONST]; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410FAC_WJB_MONO THEN
  MAP_EVERY EXISTS_TAC
   [`n:num`; `\x:real^M. (\x. &2 pow n * (C * ww x * vv x pow k) * norm(basis 1:real^2)) x +
                         (\x. &2 pow n * (C' * ww x * vv x pow k') * norm(basis 2:real^2)) x`] THEN
  REWRITE_TAC[LE_REFL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410FAC_WJB_ADD THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST];
      MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST];
      MATCH_MP_TAC NS_T46P410FAC_WJB_MUL THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
      X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REWRITE_TAC[NORM_POS_LE] THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN TRY CONJ_TAC) THEN
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC NS_T46P410FAC_WJB_MUL THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
      X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      REWRITE_TAC[NORM_POS_LE] THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN TRY CONJ_TAC) THEN
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(basis 1:real^2) = &1 /\ norm(basis 2:real^2) = &1` STRIP_ASSUME_TAC THENL
   [SIMP_TAC[NORM_BASIS; DIMINDEX_2; ARITH]; ALL_TAC] THEN
  X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN ASM_REWRITE_TAC[REAL_MUL_RID] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real^M`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM REAL_ADD_LDISTRIB; GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  SIMP_TAC[REAL_POW_LE; REAL_POS] THEN
  MATCH_MP_TAC(REAL_ARITH `a <= C * w * v /\ b <= C' * w * v ==> a + b <= (C + C') * w * v`) THEN
  CONJ_TAC THEN MATCH_MP_TAC NS_T46P410FAC_WEIGHT_LE THEN ASM_REWRITE_TAC[REAL_LE_REFL] THEN
  ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The collar region p410fac_rr X0 e1 = (X0, X0 e^e1) x (-1, 1) with         *)
(* y = log(X / X0) in (0, e1): the base functions inv y and                  *)
(* exp(-c / y^2) lie in every weighted class (adapted from ns_t46_l49x,     *)
(* fragment f14, where the edge variable was log(Xb / X)).                   *)
(* ------------------------------------------------------------------------- *)

let p410fac_rr = new_definition
 `p410fac_rr X0 e1 = {w:real^2 | X0 < w$1 /\ w$1 < X0 * exp e1 /\ abs(w$2) < &1}`;;

let NS_T46P410FAC_RR_OPEN = prove
 (`!X0 e1. open(p410fac_rr X0 e1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410fac_rr] THEN
  SUBGOAL_THEN
   `{w:real^2 | X0 < w$1 /\ w$1 < X0 * exp e1 /\ abs(w$2) < &1} =
    {w | w$1 > X0} INTER {w | w$1 < X0 * exp e1} INTER
    {w | w$2 > -- &1} INTER {w | w$2 < &1}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTER; real_gt] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
  REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT]);;

let NS_T46P410FAC_RR_PROPS = prove
 (`!X0 e1 (w:real^2). &0 < X0 /\ e1 <= &1 /\ w IN p410fac_rr X0 e1
          ==> &0 < w$1 /\ X0 < w$1 /\ &0 < log(w$1 / X0) /\ log(w$1 / X0) < e1 /\
              &1 <= inv(log(w$1 / X0)) /\ abs(w$2) < &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410fac_rr; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (w:real^2)$1` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log((w:real^2)$1 / X0)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LID]; ALL_TAC] THEN
  SUBGOAL_THEN `log((w:real^2)$1 / X0) < e1` ASSUME_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM LOG_EXP] THEN MATCH_MP_TAC LOG_MONO_LT_IMP THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_LT_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_INV_1_LE THEN ASM_REAL_ARITH_TAC);;

let NS_T46P410FAC_DINVY = prove
 (`!X0 X. &0 < X0 /\ X0 < X
     ==> ((\x. inv(log(x / X0))) has_real_derivative
          --(inv(log(X / X0)) pow 2 * inv X)) (atreal X)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log(X / X0)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LID]; ALL_TAC] THEN
  SUBGOAL_THEN `~(X = &0) /\ ~(log(X / X0) = &0) /\ &0 < X / X0 /\ ~(X0 = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(DISCH_ALL(REAL_DIFF_CONV
    `((\x. inv(log(x / X0))) has_real_derivative f) (atreal X)`)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  UNDISCH_TAC `~(X = &0)` THEN UNDISCH_TAC `~(log(X / X0) = &0)` THEN
  UNDISCH_TAC `~(X0 = &0)` THEN CONV_TAC REAL_FIELD);;

let NS_T46P410FAC_DEY = prove
 (`!c X0 X. &0 < X0 /\ X0 < X
     ==> ((\x. exp(--(c / log(x / X0) pow 2))) has_real_derivative
          (&2 * c * exp(--(c / log(X / X0) pow 2)) * inv(log(X / X0)) pow 3 * inv X))
         (atreal X)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < log(X / X0)` ASSUME_TAC THENL
   [MATCH_MP_TAC LOG_POS_LT THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LID]; ALL_TAC] THEN
  SUBGOAL_THEN `~(X = &0) /\ ~(log(X / X0) = &0) /\ ~(log(X / X0) pow 2 = &0) /\
                &0 < X / X0 /\ ~(X0 = &0)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_POW_EQ_0] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(DISCH_ALL(REAL_DIFF_CONV
    `((\x. exp(--(c / log(x / X0) pow 2))) has_real_derivative f) (atreal X)`)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  UNDISCH_TAC `~(X = &0)` THEN UNDISCH_TAC `~(log(X / X0) = &0)` THEN
  UNDISCH_TAC `~(X0 = &0)` THEN CONV_TAC REAL_FIELD);;

let NS_T46P410FAC_OPEN_RHP = prove
 (`open {w:real^2 | &0 < w$1}`,
  REWRITE_TAC[GSYM real_gt; OPEN_HALFSPACE_COMPONENT_GT]);;

let NS_T46P410FAC_SL_Y = prove
 (`!X0. &0 < X0 ==> smooth_map_on {w:real^2 | &0 < w$1} (\w. lift(log(w$1 / X0)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46L49X_SL_LOG THEN
  REWRITE_TAC[NS_T46P410FAC_OPEN_RHP; IN_ELIM_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46L49X_SL_DIV THEN
    REWRITE_TAC[NS_T46P410FAC_OPEN_RHP; IN_ELIM_THM; NS_T46L49X_SL_CONST] THEN
    SIMP_TAC[NS_T46L49X_SL_COORD; NS_T46P410FAC_OPEN_RHP] THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LT_DIV]]);;

let NS_T46P410FAC_RR_SUB = prove
 (`!X0 e1. &0 < X0
           ==> p410fac_rr X0 e1 SUBSET {w:real^2 | &0 < w$1} /\
               p410fac_rr X0 e1 SUBSET ns_bp_cstrip X0 (X0 * exp e1) /\
               ns_bp_cstrip X0 (X0 * exp e1) SUBSET {w:real^2 | &0 < w$1}`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET; p410fac_rr; ns_bp_cstrip; IN_ELIM_THM] THEN
  ASM_REAL_ARITH_TAC);;

let NS_T46P410FAC_WC_UNIF_RR = prove
 (`!X0 e1 vv (f:real^2->real^N) v n.
     open v /\ ns_bp_cstrip X0 (X0 * exp e1) SUBSET v /\ smooth_map_on v f
     ==> p410fac_wc n (p410fac_rr X0 e1) (\x. &1) vv f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410FAC_WC_UNIF THEN
  MAP_EVERY EXISTS_TAC [`v:real^2->bool`; `ns_bp_cstrip X0 (X0 * exp e1)`] THEN
  ASM_REWRITE_TAC[NS_T46P410FAC_RR_OPEN; NS_T46L49X_CSTRIP_COMPACT] THEN
  REWRITE_TAC[SUBSET; p410fac_rr; ns_bp_cstrip; IN_ELIM_THM] THEN REAL_ARITH_TAC);;

let NS_T46P410FAC_WC_UNIF_RHP = prove
 (`!X0 e1 vv (f:real^2->real^N) n.
     &0 < X0 /\ smooth_map_on {w:real^2 | &0 < w$1} f
     ==> p410fac_wc n (p410fac_rr X0 e1) (\x. &1) vv f`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410FAC_WC_UNIF_RR THEN
  EXISTS_TAC `{w:real^2 | &0 < w$1}` THEN
  ASM_SIMP_TAC[NS_T46P410FAC_OPEN_RHP; NS_T46P410FAC_RR_SUB]);;

let NS_T46P410FAC_RR_WEIGHTS = prove
 (`!X0 e1 c. &0 < X0 /\ e1 <= &1
        ==> !x. x IN p410fac_rr X0 e1
                ==> &0 <= &1 /\ &1 <= inv(log(x$1 / X0)) /\
                    &0 <= exp(--(c / log(x$1 / X0) pow 2)) /\
                    &1 * &1 = &1 /\
                    exp(--(c / log(x$1 / X0) pow 2)) * &1 = exp(--(c / log(x$1 / X0) pow 2))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_POS; REAL_MUL_RID; REAL_EXP_POS_LE] THEN
  MP_TAC(SPECL [`X0:real`; `e1:real`; `x:real^2`] NS_T46P410FAC_RR_PROPS) THEN ASM_SIMP_TAC[]);;

let NS_T46P410FAC_WC_MUL1 = prove
 (`!X0 e1 n (f:real^2->real^1) g.
     &0 < X0 /\ e1 <= &1 /\
     p410fac_wc n (p410fac_rr X0 e1) (\x. &1) (\x. inv(log(x$1 / X0))) f /\
     p410fac_wc n (p410fac_rr X0 e1) (\x. &1) (\x. inv(log(x$1 / X0))) g
     ==> p410fac_wc n (p410fac_rr X0 e1) (\x. &1) (\x. inv(log(x$1 / X0)))
                    (\x. lift(drop(f x) * drop(g x)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410FAC_WC_MUL THEN
  MAP_EVERY EXISTS_TAC [`\x:real^2. &1`; `\x:real^2. &1`] THEN
  ASM_SIMP_TAC[NS_T46P410FAC_RR_OPEN; REAL_POS; REAL_MUL_LID; REAL_MUL_RID] THEN
  X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`X0:real`; `e1:real`; `x:real^2`] NS_T46P410FAC_RR_PROPS) THEN ASM_SIMP_TAC[]);;

let NS_T46P410FAC_WC_MULE = prove
 (`!X0 e1 c n (f:real^2->real^1) g.
     &0 < X0 /\ e1 <= &1 /\
     p410fac_wc n (p410fac_rr X0 e1) (\x. exp(--(c / log(x$1 / X0) pow 2)))
                (\x. inv(log(x$1 / X0))) f /\
     p410fac_wc n (p410fac_rr X0 e1) (\x. &1) (\x. inv(log(x$1 / X0))) g
     ==> p410fac_wc n (p410fac_rr X0 e1) (\x. exp(--(c / log(x$1 / X0) pow 2)))
                    (\x. inv(log(x$1 / X0)))
                    (\x. lift(drop(f x) * drop(g x)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410FAC_WC_MUL THEN
  MAP_EVERY EXISTS_TAC [`\x:real^2. exp(--(c / log(x$1 / X0) pow 2))`; `\x:real^2. &1`] THEN
  ASM_SIMP_TAC[NS_T46P410FAC_RR_OPEN; REAL_POS; REAL_MUL_LID; REAL_MUL_RID; REAL_EXP_POS_LE] THEN
  X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`X0:real`; `e1:real`; `x:real^2`] NS_T46P410FAC_RR_PROPS) THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* inv y and exp(-c / y^2) in every weighted class; the jets of a flat      *)
(* factorization flatw(c, y) (b1, b2)(y, eta) and the derivative bounds      *)
(* (A.51) on the first collar (adapted from ns_t46_l49x, f14 and f15).        *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410FAC_WC_INVY = prove
 (`!X0 e1. &0 < X0 /\ e1 <= &1
        ==> !n. p410fac_wc n (p410fac_rr X0 e1) (\x. &1) (\x. inv(log(x$1 / X0)))
                           (\w. lift(inv(log(w$1 / X0))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (p410fac_rr X0 e1) (\w:real^2. lift(log(w$1 / X0)))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{w:real^2 | &0 < w$1}` THEN
    ASM_SIMP_TAC[NS_T46P410FAC_RR_SUB; NS_T46P410FAC_SL_Y];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (p410fac_rr X0 e1) (\w:real^2. lift(inv(log(w$1 / X0))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410FAC_SL_INV THEN ASM_REWRITE_TAC[NS_T46P410FAC_RR_OPEN] THEN
    X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`X0:real`; `e1:real`; `w:real^2`] NS_T46P410FAC_RR_PROPS) THEN
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `p410fac_wc 0 (p410fac_rr X0 e1) (\x. &1) (\x. inv(log(x$1 / X0)))
                  (\w:real^2. lift(inv(log(w$1 / X0))))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[p410fac_wc; NS_T46P410FAC_WJB_0] THEN
    MAP_EVERY EXISTS_TAC [`&1`; `1`] THEN
    REWRITE_TAC[REAL_POS; REAL_POW_1; REAL_MUL_LID; NORM_LIFT] THEN
    X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`X0:real`; `e1:real`; `w:real^2`] NS_T46P410FAC_RR_PROPS) THEN
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `p410fac_wc n (p410fac_rr X0 e1) (\x. &1) (\x. inv(log(x$1 / X0)))
                  (\w:real^2. lift(--(inv(w$1))))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410FAC_WC_UNIF_RHP THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46L49X_SL_NEG THEN REWRITE_TAC[NS_T46P410FAC_OPEN_RHP] THEN
    MATCH_MP_TAC NS_T46P410FAC_SL_INV THEN REWRITE_TAC[NS_T46P410FAC_OPEN_RHP; IN_ELIM_THM] THEN
    SIMP_TAC[NS_T46L49X_SL_COORD; NS_T46P410FAC_OPEN_RHP] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `p410fac_wc n (p410fac_rr X0 e1) (\x. &1) (\x. inv(log(x$1 / X0)))
                  (\x:real^2. lift((inv(log(x$1 / X0)) * inv(log(x$1 / X0))) * --(inv(x$1))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`X0:real`; `e1:real`; `n:num`;
                   `\x:real^2. lift(inv(log(x$1 / X0)) * inv(log(x$1 / X0)))`;
                   `\w:real^2. lift(--(inv(w$1)))`] NS_T46P410FAC_WC_MUL1) THEN
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`X0:real`; `e1:real`; `n:num`; `\w:real^2. lift(inv(log(w$1 / X0)))`;
                   `\w:real^2. lift(inv(log(w$1 / X0)))`] NS_T46P410FAC_WC_MUL1) THEN
    ASM_REWRITE_TAC[LIFT_DROP];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410FAC_WC_SUC THEN ASM_REWRITE_TAC[NS_T46P410FAC_RR_OPEN] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN REWRITE_TAC[REAL_POS] THEN
    MP_TAC(SPECL [`X0:real`; `e1:real`; `x:real^2`] NS_T46P410FAC_RR_PROPS) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410FAC_WC_EQ THEN
    EXISTS_TAC `\x:real^2. lift((inv(log(x$1 / X0)) * inv(log(x$1 / X0))) * --(inv(x$1)))`;
    MATCH_MP_TAC NS_T46P410FAC_WC_EQ THEN EXISTS_TAC `\x:real^2. vec 0:real^1`] THEN
  ASM_REWRITE_TAC[NS_T46P410FAC_RR_OPEN; NS_T46P410FAC_WC_ZERO] THEN
  X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`X0:real`; `e1:real`; `w:real^2`] NS_T46P410FAC_RR_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\x. inv(log(x / X0))`; `--(inv(log((w:real^2)$1 / X0)) pow 2 * inv(w$1))`;
                 `w:real^2`] NS_T46P410FAC_LINE1_PD) THEN
  REWRITE_TAC[] THEN
  (ANTS_TAC THENL [MATCH_MP_TAC NS_T46P410FAC_DINVY THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  SIMP_TAC[REAL_POW_2] THEN DISCH_THEN(K ALL_TAC) THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

let NS_T46P410FAC_WC_EY = prove
 (`!X0 e1 c. &0 < X0 /\ e1 <= &1
        ==> !n. p410fac_wc n (p410fac_rr X0 e1) (\x. exp(--(c / log(x$1 / X0) pow 2)))
                           (\x. inv(log(x$1 / X0)))
                           (\w. lift(exp(--(c / log(w$1 / X0) pow 2))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (p410fac_rr X0 e1) (\w:real^2. lift(log(w$1 / X0)))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{w:real^2 | &0 < w$1}` THEN
    ASM_SIMP_TAC[NS_T46P410FAC_RR_SUB; NS_T46P410FAC_SL_Y];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (p410fac_rr X0 e1) (\w:real^2. lift(exp(--(c / log(w$1 / X0) pow 2))))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L49X_SL_EXP THEN REWRITE_TAC[NS_T46P410FAC_RR_OPEN] THEN
    MATCH_MP_TAC NS_T46L49X_SL_NEG THEN REWRITE_TAC[NS_T46P410FAC_RR_OPEN] THEN
    MATCH_MP_TAC NS_T46L49X_SL_DIV THEN REWRITE_TAC[NS_T46P410FAC_RR_OPEN; NS_T46L49X_SL_CONST] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46L49X_SL_POW THEN ASM_REWRITE_TAC[NS_T46P410FAC_RR_OPEN];
      X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
      MP_TAC(SPECL [`X0:real`; `e1:real`; `w:real^2`] NS_T46P410FAC_RR_PROPS) THEN
      ASM_SIMP_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[REAL_POW_EQ_0] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `p410fac_wc 0 (p410fac_rr X0 e1) (\x. exp(--(c / log(x$1 / X0) pow 2)))
                  (\x. inv(log(x$1 / X0)))
                  (\w:real^2. lift(exp(--(c / log(w$1 / X0) pow 2))))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[p410fac_wc; NS_T46P410FAC_WJB_0] THEN
    MAP_EVERY EXISTS_TAC [`&1`; `0`] THEN
    REWRITE_TAC[REAL_POS; real_pow; REAL_MUL_LID; REAL_MUL_RID; NORM_LIFT] THEN
    REWRITE_TAC[REAL_ABS_EXP; REAL_LE_REFL];
    ALL_TAC] THEN
  INDUCT_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`X0:real`; `e1:real`] NS_T46P410FAC_WC_INVY) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN DISCH_TAC THEN
  SUBGOAL_THEN `p410fac_wc n (p410fac_rr X0 e1) (\x. &1) (\x. inv(log(x$1 / X0)))
                  (\w:real^2. lift(&2 * c * inv(w$1)))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410FAC_WC_UNIF_RHP THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46L49X_SL_MUL THEN REWRITE_TAC[NS_T46P410FAC_OPEN_RHP; NS_T46L49X_SL_CONST] THEN
    MATCH_MP_TAC NS_T46L49X_SL_MUL THEN REWRITE_TAC[NS_T46P410FAC_OPEN_RHP; NS_T46L49X_SL_CONST] THEN
    MATCH_MP_TAC NS_T46P410FAC_SL_INV THEN REWRITE_TAC[NS_T46P410FAC_OPEN_RHP; IN_ELIM_THM] THEN
    SIMP_TAC[NS_T46L49X_SL_COORD; NS_T46P410FAC_OPEN_RHP] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `p410fac_wc n (p410fac_rr X0 e1) (\x. &1) (\x. inv(log(x$1 / X0)))
                  (\x:real^2. lift(inv(log(x$1 / X0)) * inv(log(x$1 / X0))))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`X0:real`; `e1:real`; `n:num`; `\w:real^2. lift(inv(log(w$1 / X0)))`;
                   `\w:real^2. lift(inv(log(w$1 / X0)))`] NS_T46P410FAC_WC_MUL1) THEN
    ASM_REWRITE_TAC[LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `p410fac_wc n (p410fac_rr X0 e1) (\x. &1) (\x. inv(log(x$1 / X0)))
                  (\x:real^2. lift((inv(log(x$1 / X0)) * inv(log(x$1 / X0))) * inv(log(x$1 / X0))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`X0:real`; `e1:real`; `n:num`;
                   `\x:real^2. lift(inv(log(x$1 / X0)) * inv(log(x$1 / X0)))`;
                   `\w:real^2. lift(inv(log(w$1 / X0)))`] NS_T46P410FAC_WC_MUL1) THEN
    ASM_REWRITE_TAC[LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `p410fac_wc n (p410fac_rr X0 e1) (\x. &1) (\x. inv(log(x$1 / X0)))
                  (\x:real^2. lift(((inv(log(x$1 / X0)) * inv(log(x$1 / X0))) * inv(log(x$1 / X0))) *
                                   (&2 * c * inv(x$1))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`X0:real`; `e1:real`; `n:num`;
                   `\x:real^2. lift((inv(log(x$1 / X0)) * inv(log(x$1 / X0))) * inv(log(x$1 / X0)))`;
                   `\w:real^2. lift(&2 * c * inv(w$1))`] NS_T46P410FAC_WC_MUL1) THEN
    ASM_REWRITE_TAC[LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `p410fac_wc n (p410fac_rr X0 e1) (\x. exp(--(c / log(x$1 / X0) pow 2)))
                  (\x. inv(log(x$1 / X0)))
                  (\x:real^2. lift(exp(--(c / log(x$1 / X0) pow 2)) *
                                   ((inv(log(x$1 / X0)) * inv(log(x$1 / X0))) * inv(log(x$1 / X0))) *
                                   (&2 * c * inv(x$1))))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`X0:real`; `e1:real`; `c:real`; `n:num`;
                   `\w:real^2. lift(exp(--(c / log(w$1 / X0) pow 2)))`;
                   `\x:real^2. lift(((inv(log(x$1 / X0)) * inv(log(x$1 / X0))) * inv(log(x$1 / X0))) *
                                    (&2 * c * inv(x$1)))`] NS_T46P410FAC_WC_MULE) THEN
    ASM_REWRITE_TAC[LIFT_DROP];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410FAC_WC_SUC THEN ASM_REWRITE_TAC[NS_T46P410FAC_RR_OPEN] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MP_TAC(SPECL [`X0:real`; `e1:real`; `x:real^2`] NS_T46P410FAC_RR_PROPS) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410FAC_WC_EQ THEN
    EXISTS_TAC `\x:real^2. lift(exp(--(c / log(x$1 / X0) pow 2)) *
                                ((inv(log(x$1 / X0)) * inv(log(x$1 / X0))) * inv(log(x$1 / X0))) *
                                (&2 * c * inv(x$1)))`;
    MATCH_MP_TAC NS_T46P410FAC_WC_EQ THEN EXISTS_TAC `\x:real^2. vec 0:real^1`] THEN
  ASM_REWRITE_TAC[NS_T46P410FAC_RR_OPEN; NS_T46P410FAC_WC_ZERO] THEN
  X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`X0:real`; `e1:real`; `w:real^2`] NS_T46P410FAC_RR_PROPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\x. exp(--(c / log(x / X0) pow 2))`;
                 `&2 * c * exp(--(c / log((w:real^2)$1 / X0) pow 2)) *
                  inv(log(w$1 / X0)) pow 3 * inv(w$1)`;
                 `w:real^2`] NS_T46P410FAC_LINE1_PD) THEN
  REWRITE_TAC[] THEN
  (ANTS_TAC THENL [MATCH_MP_TAC NS_T46P410FAC_DEY THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN AP_TERM_TAC THEN CONV_TAC REAL_RING);;

(* ------------------------------------------------------------------------- *)
(* Composition with S(w) = (log(w$1 / X0), w$2), the jets of the flat        *)
(* factorization and the derivative bounds on the first collar.              *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410FAC_CSTRIP_Y = prove
 (`!X0 e1 (w:real^2). &0 < X0 /\ w IN ns_bp_cstrip X0 (X0 * exp e1)
          ==> &0 < w$1 /\ &0 <= log(w$1 / X0) /\ log(w$1 / X0) <= e1 /\ abs(w$2) <= &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (w:real^2)$1` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC LOG_POS THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_MUL_LID];
    GEN_REWRITE_TAC RAND_CONV [GSYM LOG_EXP] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC]);;

let NS_T46P410FAC_COMPOSE_S = prove
 (`!X0 e1 (b:real^2->real).
     &0 < X0 /\ &0 <= e1 /\ p410fac_sm e1 b
     ==> ?v. open v /\ ns_bp_cstrip X0 (X0 * exp e1) SUBSET v /\
             smooth_map_on v (\w:real^2. lift(b(vector[log(w$1 / X0); w$2])))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410fac_sm] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `W:real^2->bool` STRIP_ASSUME_TAC))) THEN
  ABBREV_TAC `S = \w:real^2. vector[log(w$1 / X0); w$2]:real^2` THEN
  SUBGOAL_THEN `smooth_map_on {w:real^2 | &0 < w$1} (S:real^2->real^2)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC NS_T46L49X_SMOOTH_VECTOR2 THEN
    ASM_SIMP_TAC[NS_T46P410FAC_OPEN_RHP; NS_T46P410FAC_SL_Y; NS_T46L49X_SL_COORD];
    ALL_TAC] THEN
  SUBGOAL_THEN `open {w:real^2 | w IN {w:real^2 | &0 < w$1} /\ (S:real^2->real^2) w IN W}`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
    ASM_SIMP_TAC[NS_T46P410FAC_OPEN_RHP; SMOOTH_MAP_ON_CONTINUOUS_ON];
    ALL_TAC] THEN
  EXISTS_TAC `{w:real^2 | w IN {w:real^2 | &0 < w$1} /\ (S:real^2->real^2) w IN W}` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`X0:real`; `e1:real`; `w:real^2`] NS_T46P410FAC_CSTRIP_Y) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o GEN_REWRITE_RULE I [SUBSET]) THEN
    EXPAND_TAC "S" THEN REWRITE_TAC[NS_T46L49X_IN_CSTRIP] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(\w:real^2. lift((b:real^2->real)(vector[log(w$1 / X0); w$2]))) =
                (\w. lift(b w)) o S`
  SUBST1_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `W:real^2->bool` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{w:real^2 | &0 < w$1}` THEN
    ASM_REWRITE_TAC[] THEN SET_TAC[]]);;

let NS_T46P410FAC_PHI_JETS = prove
 (`!X0 e1 c (b1:real^2->real) (b2:real^2->real) n.
     &0 < X0 /\ &0 <= e1 /\ e1 <= &1 /\ p410fac_sm e1 b1 /\ p410fac_sm e1 b2
     ==> p410fac_wc n (p410fac_rr X0 e1) (\x. exp(--(c / log(x$1 / X0) pow 2)))
           (\x. inv(log(x$1 / X0)))
           (\w. vector[exp(--(c / log(w$1 / X0) pow 2)) * b1(vector[log(w$1 / X0); w$2]);
                       exp(--(c / log(w$1 / X0) pow 2)) * b2(vector[log(w$1 / X0); w$2])]:real^2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`X0:real`; `e1:real`; `c:real`] NS_T46P410FAC_WC_EY) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `n:num`) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`X0:real`; `e1:real`; `b1:real^2->real`] NS_T46P410FAC_COMPOSE_S) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `v1:real^2->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`X0:real`; `e1:real`; `b2:real^2->real`] NS_T46P410FAC_COMPOSE_S) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `v2:real^2->bool` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `p410fac_wc n (p410fac_rr X0 e1) (\x. &1) (\x. inv(log(x$1 / X0)))
                  (\w:real^2. lift((b1:real^2->real)(vector[log(w$1 / X0); w$2]))) /\
                p410fac_wc n (p410fac_rr X0 e1) (\x. &1) (\x. inv(log(x$1 / X0)))
                  (\w:real^2. lift((b2:real^2->real)(vector[log(w$1 / X0); w$2])))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_T46P410FAC_WC_UNIF_RR THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `p410fac_wc n (p410fac_rr X0 e1) (\x. exp(--(c / log(x$1 / X0) pow 2)))
      (\x. inv(log(x$1 / X0)))
      (\x:real^2. lift(exp(--(c / log(x$1 / X0) pow 2)) *
                       (b1:real^2->real)(vector[log(x$1 / X0); x$2]))) /\
    p410fac_wc n (p410fac_rr X0 e1) (\x. exp(--(c / log(x$1 / X0) pow 2)))
      (\x. inv(log(x$1 / X0)))
      (\x:real^2. lift(exp(--(c / log(x$1 / X0) pow 2)) *
                       (b2:real^2->real)(vector[log(x$1 / X0); x$2])))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`X0:real`; `e1:real`; `c:real`; `n:num`;
                     `\w:real^2. lift(exp(--(c / log(w$1 / X0) pow 2)))`;
                     `\w:real^2. lift((b1:real^2->real)(vector[log(w$1 / X0); w$2]))`]
                    NS_T46P410FAC_WC_MULE);
      MP_TAC(ISPECL [`X0:real`; `e1:real`; `c:real`; `n:num`;
                     `\w:real^2. lift(exp(--(c / log(w$1 / X0) pow 2)))`;
                     `\w:real^2. lift((b2:real^2->real)(vector[log(w$1 / X0); w$2]))`]
                    NS_T46P410FAC_WC_MULE)] THEN
    ASM_REWRITE_TAC[LIFT_DROP];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410FAC_WC_EQ THEN
  EXISTS_TAC `\x:real^2. vector[drop(lift(exp(--(c / log(x$1 / X0) pow 2)) *
                                   (b1:real^2->real)(vector[log(x$1 / X0); x$2])));
                                drop(lift(exp(--(c / log(x$1 / X0) pow 2)) *
                                   (b2:real^2->real)(vector[log(x$1 / X0); x$2])))]:real^2` THEN
  REWRITE_TAC[NS_T46P410FAC_RR_OPEN] THEN CONJ_TAC THENL
   [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410FAC_WC_VEC2 THEN REWRITE_TAC[NS_T46P410FAC_RR_OPEN] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MP_TAC(SPECL [`X0:real`; `e1:real`; `x:real^2`] NS_T46P410FAC_RR_PROPS) THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`X0:real`; `e1:real`; `c:real`; `n:num`;
                   `\w:real^2. lift(exp(--(c / log(w$1 / X0) pow 2)))`;
                   `\w:real^2. lift((b1:real^2->real)(vector[log(w$1 / X0); w$2]))`]
                  NS_T46P410FAC_WC_MULE) THEN
    MP_TAC(ISPECL [`X0:real`; `e1:real`; `c:real`; `n:num`;
                   `\w:real^2. lift(exp(--(c / log(w$1 / X0) pow 2)))`;
                   `\w:real^2. lift((b2:real^2->real)(vector[log(w$1 / X0); w$2]))`]
                  NS_T46P410FAC_WC_MULE) THEN
    ASM_REWRITE_TAC[LIFT_DROP] THEN SIMP_TAC[ETA_AX]]);;

(* The derivative bounds (A.51) on the first collar for any map equal to the *)
(* flat factorization on the open region.                                    *)
let NS_T46P410FAC_C3 = prove
 (`!X0 e1 c (Fv:real^2->real^2) (b1:real^2->real) (b2:real^2->real) eps.
     &0 < X0 /\ &0 < e1 /\ e1 <= &1 /\ &0 < eps /\ eps < e1 /\
     p410fac_sm e1 b1 /\ p410fac_sm e1 b2 /\
     (!w. w IN p410fac_rr X0 e1
          ==> Fv w = vector[exp(--(c / log(w$1 / X0) pow 2)) * b1(vector[log(w$1 / X0); w$2]);
                            exp(--(c / log(w$1 / X0) pow 2)) * b2(vector[log(w$1 / X0); w$2])])
     ==> !l. ALL (\i. 1 <= i /\ i <= 2) l
             ==> ?C m. !X eta. X0 < X /\ X <= X0 * exp eps /\ abs eta < &1
                       ==> norm(iterated_partial l Fv (vector[X; eta])) <=
                           C * exp(--(c / log(X / X0) pow 2)) * log(X / X0) rpow --(&m)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`X0:real`; `e1:real`; `c:real`; `b1:real^2->real`; `b2:real^2->real`;
                `LENGTH(l:num list)`] NS_T46P410FAC_PHI_JETS) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; p410fac_wc] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC
    (X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `p410fac_wjb (LENGTH(l:num list)) (p410fac_rr X0 e1) (Fv:real^2->real^2)
      (\x. C * exp(--(c / log(x$1 / X0) pow 2)) * inv(log(x$1 / X0)) pow k)`
  MP_TAC THENL
   [MATCH_MP_TAC NS_T46P410FAC_WJB_EQ_OPEN THEN
    EXISTS_TAC
     `\w:real^2. vector[exp(--(c / log(w$1 / X0) pow 2)) * (b1:real^2->real)(vector[log(w$1 / X0); w$2]);
                        exp(--(c / log(w$1 / X0) pow 2)) * (b2:real^2->real)(vector[log(w$1 / X0); w$2])]:real^2` THEN
    ASM_REWRITE_TAC[NS_T46P410FAC_RR_OPEN] THEN REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[p410fac_wjb] THEN DISCH_TAC THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `k:num`] THEN
  MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:num list`; `vector[X; eta]:real^2`]) THEN
  REWRITE_TAC[DIMINDEX_2; LE_REFL; VECTOR_2] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[p410fac_rr; IN_ELIM_THM; VECTOR_2] THEN
    MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `X0 * exp eps` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LT_LMUL THEN
    ASM_REWRITE_TAC[REAL_EXP_MONO_LT];
    REWRITE_TAC[RPOW_NEG; RPOW_POW; REAL_POW_INV]]);;

(* ------------------------------------------------------------------------- *)
(* A positive lower bound on the edge persists on a collar (compactness),   *)
(* and the factor ga as a map of real^1.                                     *)
(* ------------------------------------------------------------------------- *)

(* Copied from ns_t46_mfode.ml (NS_T46MF_DIST_VEC2_X), renamed.             *)
let NS_T46P410FAC_DIST_VEC2_X = prove
 (`!a b eta. dist(vector[a;eta]:real^2, vector[b;eta]) = abs(a - b)`,
  REWRITE_TAC[dist; vector_norm; DOT_2; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
  REWRITE_TAC[REAL_SUB_REFL; REAL_MUL_LZERO; REAL_ADD_RID] THEN
  REWRITE_TAC[GSYM REAL_POW_2; POW_2_SQRT_ABS]);;

let NS_T46P410FAC_LOWER = prove
 (`!(f:real^2->real) e1.
     &0 < e1 /\ (lift o f) continuous_on ns_bp_cstrip (&0) e1 /\
     (!eta. abs eta <= &1 ==> &0 < f(vector[&0; eta]))
     ==> ?eps c. &0 < eps /\ eps < e1 /\ &0 < c /\
                 !y eta. &0 <= y /\ y <= eps /\ abs eta <= &1 ==> c <= f(vector[y; eta])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^2->real`; `ns_bp_cstrip (&0) (&0)`] CONTINUOUS_ATTAINS_INF) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[NS_T46L49X_CSTRIP_COMPACT] THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM MEMBER_NOT_EMPTY] THEN EXISTS_TAC `vector[&0; &0]:real^2` THEN
      REWRITE_TAC[NS_T46L49X_IN_CSTRIP] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `ns_bp_cstrip (&0) e1` THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; ns_bp_cstrip; IN_ELIM_THM] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `x0:real^2` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "min"))) THEN
  SUBGOAL_THEN `&0 < f(x0:real^2)` ASSUME_TAC THENL
   [UNDISCH_TAC `(x0:real^2) IN ns_bp_cstrip (&0) (&0)` THEN
    REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM] THEN STRIP_TAC THEN
    SUBGOAL_THEN `x0 = vector[&0; (x0:real^2)$2]:real^2` SUBST1_TAC THENL
     [REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2] THEN ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`lift o (f:real^2->real)`; `ns_bp_cstrip (&0) e1`]
                COMPACT_UNIFORMLY_CONTINUOUS) THEN
  ASM_REWRITE_TAC[NS_T46L49X_CSTRIP_COMPACT; uniformly_continuous_on] THEN
  DISCH_THEN(MP_TAC o SPEC `f(x0:real^2) / &2`) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`min (e1 / &2) (d / &2)`; `f(x0:real^2) / &2`] THEN
  REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
  MAP_EVERY X_GEN_TAC [`y:real`; `eta:real`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`vector[&0; eta]:real^2`; `vector[y; eta]:real^2`]) THEN
  REWRITE_TAC[NS_T46L49X_IN_CSTRIP; NS_T46P410FAC_DIST_VEC2_X; o_THM; DIST_LIFT] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  USE_THEN "min" (MP_TAC o SPEC `vector[&0; eta]:real^2`) THEN
  REWRITE_TAC[NS_T46L49X_IN_CSTRIP] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REAL_ARITH_TAC);;

let NS_T46P410FAC_GA_POS = prove
 (`!t1 k0 u. &0 < t1 /\ k0 < &1 /\ u < t1 ==> &0 < p410fac_ga t1 k0 u`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410fac_ga] THEN MATCH_MP_TAC REAL_LT_DIV THEN
  ASM_SIMP_TAC[NS_T46P410FAC_GA_DEN] THEN ASM_REAL_ARITH_TAC);;

let NS_T46P410FAC_GA1_SMOOTH = prove
 (`!t1 k0. &0 < t1
           ==> open {v:real^1 | v$1 < t1} /\
               smooth_map_on {v:real^1 | v$1 < t1} (\v. lift(p410fac_ga t1 k0 (drop v)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT] THEN
  REWRITE_TAC[p410fac_ga; drop] THEN
  MATCH_MP_TAC NS_T46L49X_SL_DIV THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT] THEN
  REWRITE_TAC[NS_T46L49X_SL_CONST; IN_ELIM_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46L49X_SL_ADD THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT] THEN
    CONJ_TAC THEN MATCH_MP_TAC NS_T46L49X_SL_COMP THEN
    ASM_SIMP_TAC[OPEN_HALFSPACE_COMPONENT_LT; NS_T46L49X_FLATW_SMOOTH; REAL_POW_LT;
                 REAL_LT_01] THEN
    TRY(MATCH_MP_TAC NS_T46L49X_SL_COORD THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT]) THEN
    MATCH_MP_TAC NS_T46L49X_SL_SUB THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT] THEN
    REWRITE_TAC[NS_T46L49X_SL_CONST] THEN MATCH_MP_TAC NS_T46L49X_SL_DIV THEN
    SIMP_TAC[OPEN_HALFSPACE_COMPONENT_LT; NS_T46L49X_SL_CONST; NS_T46L49X_SL_COORD] THEN
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `v:real^1` THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
    MATCH_MP_TAC NS_T46P410FAC_GA_DEN THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The stress vector on the closed first collar (X0, X0 e^e1] x [-1, 1] as   *)
(* exp(-t1^2 / y^2) (b1, b2)(y, eta), y = log(X / X0), with b1, b2 smooth    *)
(* near [-e1, e1] x [-1, 1] and their values at y = 0.                       *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410FAC_EXP_LOG_T = prove
 (`!Lam X. &0 < Lam /\ &0 < X ==> p410fac_t Lam (log(X / (&4 / Lam))) = X`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410fac_t] THEN
  SUBGOAL_THEN `&0 < X / (&4 / Lam)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < &4`]; ALL_TAC] THEN
  ASM_SIMP_TAC[EXP_LOG] THEN UNDISCH_TAC `&0 < Lam` THEN CONV_TAC REAL_FIELD);;

let NS_T46P410FAC_SETUP = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b e1.
     p410fac_hyp h Pi0 t1 k0 tau Lam Zs Fn Un e b e1
     ==> ?b1 b2.
           p410fac_sm e1 b1 /\ p410fac_sm e1 b2 /\
           (!eta. abs eta <= &1
                  ==> b1(vector[&0; eta]) =
                      ns_pv Fn (&4 / Lam) eta * ns_profa Fn (&4 / Lam) eta * p410fac_ga t1 k0 (&0) /\
                      b2(vector[&0; eta]) =
                      --(ns_pv Fn (&4 / Lam) eta * ns_profbs Fn Un (&4 / Lam) eta) *
                      p410fac_ga t1 k0 (&0)) /\
           (!X eta. &4 / Lam < X /\ X <= &4 / Lam * exp e1 /\ abs eta <= &1
                    ==> ns_bp_T0vecm h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                          (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) (vector[X; eta]) =
                        vector[exp(--(t1 pow 2 / log(X / (&4 / Lam)) pow 2)) *
                               b1(vector[log(X / (&4 / Lam)); eta]);
                               exp(--(t1 pow 2 / log(X / (&4 / Lam)) pow 2)) *
                               b2(vector[log(X / (&4 / Lam)); eta])])`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_HYP_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p410fac_par]) THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_FLAT_T0) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `R1:real^2->real` (X_CHOOSE_THEN `R2:real^2->real`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "flat"))))) THEN
  EXISTS_TAC `\w:real^2. ns_pv Fn (p410fac_p t1 k0 Lam (w$1)) (w$2) *
                         ns_profa Fn (p410fac_p t1 k0 Lam (w$1)) (w$2) * p410fac_ga t1 k0 (w$1) +
                         w$1 pow 3 * R1 w` THEN
  EXISTS_TAC `\w:real^2. --(ns_pv Fn (p410fac_p t1 k0 Lam (w$1)) (w$2) *
                            ns_profbs Fn Un (p410fac_p t1 k0 Lam (w$1)) (w$2) *
                            sqrt(exp(--(p410b_Ea t1 k0 Lam (w$1))))) * p410fac_ga t1 k0 (w$1) +
                         w$1 pow 3 * R2 w` THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                  `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                  `e1:real`] NS_T46P410FAC_ATOMS) THEN
    MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                  `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                  `e1:real`] NS_T46P410FAC_NAT_ATOMS) THEN
    MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                  `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                  `e1:real`] NS_T46P410FAC_NAT_COMP) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN P410FAC_SM_TAC;
    MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                  `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                  `e1:real`] NS_T46P410FAC_ATOMS) THEN
    MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                  `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                  `e1:real`] NS_T46P410FAC_NAT_ATOMS) THEN
    MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                  `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                  `e1:real`] NS_T46P410FAC_NAT_COMP) THEN
    MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`; `e1:real`] NS_T46P410FAC_SM_EXTRA) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN P410FAC_SM_TAC;
    (* the values at y = 0 *)
    X_GEN_TAC `eta:real` THEN DISCH_TAC THEN REWRITE_TAC[VECTOR_2] THEN
    SUBGOAL_THEN `p410fac_p t1 k0 Lam (&0) = &4 / Lam /\ p410b_Ea t1 k0 Lam (&0) = &0`
    STRIP_ASSUME_TAC THENL
     [MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_EA_INT) THEN
      MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSI_PROPS) THEN
      ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
       [REWRITE_TAC[p410fac_p; p410fac_t; REAL_EXP_0; REAL_MUL_RID] THEN
        FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
          can (find_term ((=) `p410b_psi t1 k0 Lam X = X`)) (concl th))) THEN
        REAL_ARITH_TAC;
        FIRST_X_ASSUM MATCH_MP_TAC THEN REAL_ARITH_TAC];
      ASM_REWRITE_TAC[REAL_NEG_0; REAL_EXP_0; SQRT_1] THEN
      CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC];
    (* the identity on the collar *)
    MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < &4 / Lam` ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < &4`]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ABBREV_TAC `y = log(X / (&4 / Lam))` THEN
    SUBGOAL_THEN `&0 < y /\ y <= e1 /\ p410fac_t Lam y = X` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "y" THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC LOG_POS_LT THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LID];
        GEN_REWRITE_TAC RAND_CONV [GSYM LOG_EXP] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
        ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC NS_T46P410FAC_EXP_LOG_T THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    USE_THEN "flat" (MP_TAC o SPEC `vector[y; eta]:real^2`) THEN
    REWRITE_TAC[VECTOR_2] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[] THEN STRIP_TAC] THEN
    REWRITE_TAC[ns_bp_T0vecm; VECTOR_2] THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ns_bp_flatw (t1 pow 2) y = exp(--(t1 pow 2 / y pow 2))` SUBST1_TAC THENL
     [REWRITE_TAC[ns_bp_flatw] THEN COND_CASES_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Helpers for the final assembly: ga and inv ga on the half plane y < t1.   *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410FAC_GA2_SMOOTH = prove
 (`!t1 k0. &0 < t1
           ==> smooth_map_on {w:real^2 | w$1 < t1} (\w. lift(p410fac_ga t1 k0 (w$1)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410fac_ga] THEN
  MATCH_MP_TAC NS_T46L49X_SL_DIV THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT] THEN
  REWRITE_TAC[NS_T46L49X_SL_CONST; IN_ELIM_THM] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46L49X_SL_ADD THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT] THEN
    CONJ_TAC THEN MATCH_MP_TAC NS_T46L49X_SL_COMP THEN
    ASM_SIMP_TAC[OPEN_HALFSPACE_COMPONENT_LT; NS_T46L49X_FLATW_SMOOTH; REAL_POW_LT;
                 REAL_LT_01] THEN
    TRY(MATCH_MP_TAC NS_T46L49X_SL_COORD THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT]) THEN
    MATCH_MP_TAC NS_T46L49X_SL_SUB THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT] THEN
    REWRITE_TAC[NS_T46L49X_SL_CONST] THEN MATCH_MP_TAC NS_T46L49X_SL_DIV THEN
    SIMP_TAC[OPEN_HALFSPACE_COMPONENT_LT; NS_T46L49X_SL_CONST; NS_T46L49X_SL_COORD] THEN
    ASM_REAL_ARITH_TAC;
    X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
    MATCH_MP_TAC NS_T46P410FAC_GA_DEN THEN ASM_REWRITE_TAC[]]);;

let NS_T46P410FAC_SM_INVGA = prove
 (`!t1 k0 e1. &0 < t1 /\ k0 < &1 /\ e1 < t1
              ==> p410fac_sm e1 (\w. inv(p410fac_ga t1 k0 (w$1)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410fac_sm] THEN
  EXISTS_TAC `{w:real^2 | w$1 < t1}` THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; ns_bp_cstrip; IN_ELIM_THM] THEN ASM_MESON_TAC[REAL_LET_TRANS];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410FAC_SL_INV THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT; IN_ELIM_THM] THEN
  ASM_SIMP_TAC[NS_T46P410FAC_GA2_SMOOTH] THEN
  X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN MATCH_MP_TAC(REAL_ARITH `&0 < x ==> ~(x = &0)`) THEN
  MATCH_MP_TAC NS_T46P410FAC_GA_POS THEN ASM_REWRITE_TAC[]);;

(* Two smooth real components give a smooth map into real^2 near the strip. *)
let NS_T46P410FAC_SM_VEC2 = prove
 (`!e1 (f:real^2->real) g.
     p410fac_sm e1 f /\ p410fac_sm e1 g
     ==> ?W. open W /\ ns_bp_cstrip (--e1) e1 SUBSET W /\
             smooth_map_on W (\w. vector[f w; g w]:real^2)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP NS_T46P410FAC_SM_INTER) THEN
  STRIP_TAC THEN EXISTS_TAC `W:real^2->bool` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_T46L49X_SMOOTH_VECTOR2 THEN ASM_REWRITE_TAC[]);;

(* The constructed edge data at X0 = 4 / Lam are the natural ones.          *)
let NS_T46P410FAC_EDGE_DATA = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b eta.
     p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ abs eta <= &1
     ==> ns_pv (p410b_cF t1 k0 Lam Fn) (&4 / Lam) eta = ns_pv Fn (&4 / Lam) eta /\
         ns_profa (p410b_cF t1 k0 Lam Fn) (&4 / Lam) eta = ns_profa Fn (&4 / Lam) eta /\
         ns_profbs (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un) (&4 / Lam) eta =
         ns_profbs Fn Un (&4 / Lam) eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`]
               NS_T46P410FAC_SET_PAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p410fac_par]) THEN
  SUBGOAL_THEN `&0 < &4 / Lam` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < &4`]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &4 / Lam /\ &4 / Lam <= &4 / Lam * exp t1` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_EXP_0] THEN REWRITE_TAC[REAL_EXP_MONO_LE] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `&4 / Lam`; `eta:real`] NS_T46P410FAC_FIELDS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSI_PROPS) THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `Lam:real`] NS_T46P410B_PSID_PROPS) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `p410b_psi t1 k0 Lam (&4 / Lam) = &4 / Lam /\
                p410b_psid t1 k0 Lam (&4 / Lam) = &1` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (term_match [] `!x. x <= &4 / Lam ==> P x`) (concl th))) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_profa; ns_profbs; ns_profE] THEN ASM_REWRITE_TAC[REAL_MUL_LID]);;

(* ------------------------------------------------------------------------- *)
(* The positive lower bound of |(b1, b2)| on a collar, from the edge values. *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410FAC_B_LOWER = prove
 (`!e1 (b1:real^2->real) (b2:real^2->real) (fv:real->real) (av:real->real) (bv:real->real) g0.
     &0 < e1 /\ p410fac_sm e1 b1 /\ p410fac_sm e1 b2 /\ &0 < g0 /\
     (!eta. abs eta <= &1
            ==> b1(vector[&0; eta]) = fv eta * av eta * g0 /\
                b2(vector[&0; eta]) = --(fv eta * bv eta) * g0 /\
                &0 < fv eta /\ ~(av eta = &0 /\ bv eta = &0))
     ==> ?eps c. &0 < eps /\ eps < e1 /\ &0 < c /\
                 !y eta. &0 <= y /\ y <= eps /\ abs eta <= &1
                         ==> c <= norm(vector[b1(vector[y; eta]); b2(vector[y; eta])]:real^2)`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NS_T46P410FAC_LOWER THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPECL [`e1:real`; `b1:real^2->real`; `b2:real^2->real`] NS_T46P410FAC_SM_VEC2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC CONTINUOUS_ON_LIFT_NORM_COMPOSE THEN
    MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `W:real^2->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON] THEN
    MATCH_MP_TAC SUBSET_TRANS THEN EXISTS_TAC `ns_bp_cstrip (--e1) e1` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[SUBSET; ns_bp_cstrip; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `eta:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `eta:real`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[NORM_POS_LT] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VEC_COMPONENT] THEN
    REWRITE_TAC[REAL_ENTIRE; REAL_NEG_EQ_0; DE_MORGAN_THM] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* NS_T46P410B_FACTOR: the first-collar factorization clause of p410_stage2. *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410B_FACTOR = prove
 (`!h (Pi0:real->real) t1 k0 tau Lam K (Zs:real->real) (Fn:real^2->real^1) (Un:real^2->real^1)
    e b eps0.
   p410b_set h Pi0 t1 k0 tau Lam Zs Fn Un e b /\ &0 < k0 /\ k0 < &1 /\ &0 < eps0 /\
   (!eta. abs eta <= &1
          ==> ~(ns_profa Fn (&4 / Lam) eta = &0 /\ ns_profbs Fn Un (&4 / Lam) eta = &0))
   ==> ?eps (ga:real^1->real^1) (Ba:real^2->real^2) c.
         &0 < eps /\ eps <= eps0 /\ eps <= t1 /\ &0 < c /\
         (?W. open W /\ (!y. &0 <= y /\ y <= eps ==> lift y IN W) /\ smooth_map_on W ga) /\
         &0 < drop(ga(lift(&0))) /\
         (?W. open W /\ ns_bp_cstrip (&0) eps SUBSET W /\ smooth_map_on W Ba) /\
         (!eta. abs eta <= &1
                ==> Ba(vector[&0; eta]) =
                    ns_pv (p410b_cF t1 k0 Lam Fn) (&4 / Lam) eta %
                    vector[ns_profa (p410b_cF t1 k0 Lam Fn) (&4 / Lam) eta;
                           --ns_profbs (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                                       (&4 / Lam) eta]) /\
         (!X eta. &4 / Lam < X /\ X <= &4 / Lam * exp eps /\ abs eta <= &1
                  ==> ns_bp_T0vecm h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                        (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) (vector[X; eta]) =
                      (exp(--(t1 pow 2 / log(X / (&4 / Lam)) pow 2)) *
                       drop(ga(lift(log(X / (&4 / Lam)))))) %
                      Ba(vector[log(X / (&4 / Lam)); eta])) /\
         (!X eta. &4 / Lam < X /\ X <= &4 / Lam * exp eps /\ abs eta <= &1
                  ==> c * exp(--(t1 pow 2 / log(X / (&4 / Lam)) pow 2)) <=
                      norm(ns_bp_T0vecm h (p410b_cF t1 k0 Lam Fn) (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                             (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)) (vector[X; eta]))) /\
         (!l. ALL (\i. 1 <= i /\ i <= 2) l
              ==> ?C m. !X eta. &4 / Lam < X /\ X <= &4 / Lam * exp eps /\ abs eta < &1
                         ==> norm(iterated_partial l
                                    (ns_bp_T0vecm h (p410b_cF t1 k0 Lam Fn)
                                       (p410b_cU t1 k0 tau Lam K Zs Fn Un)
                                       (ns_bp_press Pi0 (p410b_cF t1 k0 Lam Fn)))
                                    (vector[X; eta])) <=
                             C * exp(--(t1 pow 2 / log(X / (&4 / Lam)) pow 2)) *
                             log(X / (&4 / Lam)) rpow --(&m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`]
               NS_T46P410FAC_SET_PAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p410fac_par]) THEN
  ABBREV_TAC `e1 = min (t1 / &2) eps0` THEN
  SUBGOAL_THEN `&0 < e1 /\ e1 <= t1 / &2 /\ e1 <= eps0 /\ e1 < t1 /\ e1 <= &1`
  STRIP_ASSUME_TAC THENL [EXPAND_TAC "e1" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `p410fac_hyp h Pi0 t1 k0 tau Lam Zs Fn Un e b e1` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[p410fac_hyp]; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                `e1:real`] NS_T46P410FAC_SETUP) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `b1:real^2->real` (X_CHOOSE_THEN `b2:real^2->real`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 (LABEL_TAC "b0") (LABEL_TAC "id")))))) THEN
  SUBGOAL_THEN `&0 < p410fac_ga t1 k0 (&0)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410FAC_GA_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &4 / Lam` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < &4`]; ALL_TAC] THEN
  (* the lower bound of |(b1, b2)| *)
  MP_TAC(ISPECL [`e1:real`; `b1:real^2->real`; `b2:real^2->real`;
                 `\eta. ns_pv (Fn:real^2->real^1) (&4 / Lam) eta`;
                 `\eta. ns_profa (Fn:real^2->real^1) (&4 / Lam) eta`;
                 `\eta. ns_profbs (Fn:real^2->real^1) Un (&4 / Lam) eta`;
                 `p410fac_ga t1 k0 (&0)`] NS_T46P410FAC_B_LOWER) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `eta:real` THEN DISCH_TAC THEN
    USE_THEN "b0" (MP_TAC o C MATCH_MP (ASSUME `abs eta <= &1`) o SPEC `eta:real`) THEN
    SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN CONJ_TAC THENL
     [REWRITE_TAC[ns_pv] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[ns_bp_box; IN_ELIM_THM; VECTOR_2] THEN
      SUBGOAL_THEN `&4 / Lam < b` MP_TAC THENL
       [MATCH_MP_TAC REAL_LET_TRANS THEN
        EXISTS_TAC `&4 / Lam * exp(t1 + k0 * (log(&3 * Lam) + &1))` THEN
        ASM_REWRITE_TAC[] THEN
        GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN MP_TAC(SPEC `t1 + k0 * (log(&3 * Lam) + &1)` REAL_EXP_LE_X) THEN
        SUBGOAL_THEN `&0 <= k0 * (log(&3 * Lam) + &1)` MP_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
          MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= x + &1`) THEN MATCH_MP_TAC LOG_POS THEN
          ASM_REAL_ARITH_TAC;
          ASM_REAL_ARITH_TAC];
        ASM_REAL_ARITH_TAC];
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
        can (find_term ((=) `ns_profbs Fn Un (&4 / Lam) eta`)) (concl th))) THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN(X_CHOOSE_THEN `eps1:real` (X_CHOOSE_THEN `c:real` STRIP_ASSUME_TAC))] THEN
  ABBREV_TAC `eps = min eps1 (e1 / &2)` THEN
  SUBGOAL_THEN `&0 < eps /\ eps <= eps1 /\ eps < e1 /\ eps <= eps0 /\ eps <= t1`
  STRIP_ASSUME_TAC THENL [EXPAND_TAC "eps" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&4 / Lam * exp eps <= &4 / Lam * exp e1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_EXP_MONO_LE];
    ALL_TAC] THEN
  MP_TAC(SPECL [`t1:real`; `k0:real`; `e1:real`] NS_T46P410FAC_SM_INVGA) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `p410fac_sm e1 (\w. (b1:real^2->real) w * inv(p410fac_ga t1 k0 (w$1))) /\
                p410fac_sm e1 (\w. (b2:real^2->real) w * inv(p410fac_ga t1 k0 (w$1)))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_T46P410FAC_SM_MUL THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  EXISTS_TAC `eps:real` THEN
  EXISTS_TAC `\v:real^1. lift(p410fac_ga t1 k0 (drop v))` THEN
  EXISTS_TAC `\w:real^2. vector[(b1:real^2->real) w * inv(p410fac_ga t1 k0 (w$1));
                                (b2:real^2->real) w * inv(p410fac_ga t1 k0 (w$1))]:real^2` THEN
  EXISTS_TAC `c:real` THEN
  ASM_REWRITE_TAC[LIFT_DROP] THEN REPEAT CONJ_TAC THENL
   [(* ga is smooth near [0, eps] *)
    EXISTS_TAC `{v:real^1 | v$1 < t1}` THEN
    ASM_SIMP_TAC[NS_T46P410FAC_GA1_SMOOTH; IN_ELIM_THM; LIFT_COMPONENT] THEN
    ASM_REAL_ARITH_TAC;
    (* Ba is smooth near the strip *)
    MP_TAC(SPECL [`e1:real`; `\w:real^2. (b1:real^2->real) w * inv(p410fac_ga t1 k0 (w$1))`;
                  `\w:real^2. (b2:real^2->real) w * inv(p410fac_ga t1 k0 (w$1))`] NS_T46P410FAC_SM_VEC2) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN EXISTS_TAC `W:real^2->bool` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUBSET_TRANS THEN
    EXISTS_TAC `ns_bp_cstrip (--e1) e1` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[SUBSET; ns_bp_cstrip; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
    (* the edge value *)
    X_GEN_TAC `eta:real` THEN DISCH_TAC THEN
    USE_THEN "b0" (MP_TAC o C MATCH_MP (ASSUME `abs eta <= &1`) o SPEC `eta:real`) THEN
    REWRITE_TAC[VECTOR_2] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`h:real`; `Pi0:real->real`; `t1:real`; `k0:real`; `tau:real`; `Lam:real`; `K:real`;
                  `Zs:real->real`; `Fn:real^2->real^1`; `Un:real^2->real^1`; `e:real`; `b:real`;
                  `eta:real`] NS_T46P410FAC_EDGE_DATA) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_MUL_COMPONENT] THEN
    UNDISCH_TAC `&0 < p410fac_ga t1 k0 (&0)` THEN CONV_TAC REAL_FIELD;
    (* the factorization *)
    MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < log(X / (&4 / Lam)) /\ log(X / (&4 / Lam)) <= eps` STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
       [MATCH_MP_TAC LOG_POS_LT THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LID];
        GEN_REWRITE_TAC RAND_CONV [GSYM LOG_EXP] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
        ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    USE_THEN "id" (MP_TAC o SPECL [`X:real`; `eta:real`]) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    SUBGOAL_THEN `&0 < p410fac_ga t1 k0 (log(X / (&4 / Lam)))` MP_TAC THENL
     [MATCH_MP_TAC NS_T46P410FAC_GA_POS THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_MUL_COMPONENT] THEN
    CONV_TAC REAL_FIELD;
    (* the lower bound *)
    MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < log(X / (&4 / Lam)) /\ log(X / (&4 / Lam)) <= eps` STRIP_ASSUME_TAC THENL
     [SUBGOAL_THEN `&0 < X` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL
       [MATCH_MP_TAC LOG_POS_LT THEN ASM_SIMP_TAC[REAL_LT_RDIV_EQ; REAL_MUL_LID];
        GEN_REWRITE_TAC RAND_CONV [GSYM LOG_EXP] THEN MATCH_MP_TAC LOG_MONO_LE_IMP THEN
        ASM_SIMP_TAC[REAL_LT_DIV; REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    USE_THEN "id" (MP_TAC o SPECL [`X:real`; `eta:real`]) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    ABBREV_TAC `y = log(X / (&4 / Lam))` THEN
    SUBGOAL_THEN `vector[exp(--(t1 pow 2 / y pow 2)) * (b1:real^2->real)(vector[y; eta]);
                         exp(--(t1 pow 2 / y pow 2)) * (b2:real^2->real)(vector[y; eta])]:real^2 =
                  exp(--(t1 pow 2 / y pow 2)) % vector[b1(vector[y; eta]); b2(vector[y; eta])]`
    SUBST1_TAC THENL
     [REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_MUL_COMPONENT]; ALL_TAC] THEN
    REWRITE_TAC[NORM_MUL; REAL_ABS_EXP] THEN
    GEN_REWRITE_TAC RAND_CONV [REAL_MUL_SYM] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    REWRITE_TAC[REAL_EXP_POS_LE] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    (* the derivative bounds *)
    MATCH_MP_TAC NS_T46P410FAC_C3 THEN
    MAP_EVERY EXISTS_TAC [`e1:real`; `b1:real^2->real`; `b2:real^2->real`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:real^2` THEN
    REWRITE_TAC[p410fac_rr; IN_ELIM_THM] THEN STRIP_TAC THEN
    USE_THEN "id" (MP_TAC o SPECL [`(w:real^2)$1`; `(w:real^2)$2`]) THEN
    REWRITE_TAC[NS_T46P410_VECTOR2_ETA] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC]);;

