(* ========================================================================= *)
(* Unit ns_pf_sum: the divergence-preserving Borel-type summation of Lemma  *)
(* 5.4 (paper Section 5), in a generic support-local form                  *)
(* NS_PF_SUM_GENERIC, its Navier-Stokes instance NS_LEMMA_5_4_NS for the     *)
(* stage sums of Proposition 9.9, and NS_CUTSUM_ONESIDED (one-sided compact  *)
(* jet bounds pass to the cut sums).  Also the scale-derivative bounds      *)
(* (5.28) for q = ns_qq h and the cutoff bounds |d^l chi(a q)| <= C q^-|l|  *)
(* uniform in the scale a (Step 1 of the proof of Lemma 5.4).               *)
(*                                                                           *)
(* Fragment f0: header; elementary real lemmas (log absorption, small       *)
(* powers), schedules a_(j+1) >= 2 a_j, unbounded sequences.                *)
(* ========================================================================= *)

needs "src/ns_sec69_base.ml";;
needs "src/ns_qscale.ml";;
needs "src/ns_jet_bounds.ml";;
needs "src/ns_time_ext.ml";;
needs "src/ns_cutoff.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Powers and logarithms of a scale 0 < q <= 1.                              *)
(* ------------------------------------------------------------------------- *)

let NS_PF_SUM_RPOW_NEG_GE1 = prove
 (`!q e. &0 < q /\ q <= &1 /\ &0 <= e ==> &1 <= q rpow (--e)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`&0`; `--e:real`; `q:real`] RPOW_MONO_INV) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[RPOW_0]);;

let NS_PF_SUM_LOG_LE_RPOW = prove
 (`!q e. &0 < q /\ q <= &1 /\ &0 < e ==> abs(log q) <= inv e * q rpow (--e)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `log q <= &0` ASSUME_TAC THENL
   [MP_TAC(SPECL [`q:real`; `&1`] LOG_MONO_LE_IMP) THEN
    ASM_REWRITE_TAC[LOG_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < q rpow (--e)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `log(q rpow (--e)) <= q rpow (--e) - &1` MP_TAC THENL
   [MP_TAC(SPEC `q rpow (--e) - &1` LOG_LE_STRONG) THEN
    REWRITE_TAC[REAL_ARITH `&1 + (x - &1) = x`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[LOG_RPOW] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[REAL_ARITH `l <= &0 ==> abs l = --l`] THEN
  ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
  ASM_SIMP_TAC[GSYM real_div; REAL_LE_RDIV_EQ] THEN
  ASM_REAL_ARITH_TAC);;

(* Logarithmic factors are absorbed by an arbitrarily small power loss.     *)
let NS_PF_SUM_LOG_ABSORB = prove
 (`!b e. &0 < e
         ==> ?C. &0 < C /\
                 !q. &0 < q /\ q <= &1
                     ==> (&1 + abs(log q)) pow b <= C * q rpow (--e)`,
  REPEAT STRIP_TAC THEN ASM_CASES_TAC `b = 0` THENL
   [EXISTS_TAC `&1` THEN ASM_REWRITE_TAC[real_pow; REAL_LT_01; REAL_MUL_LID] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_SUM_RPOW_NEG_GE1 THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `e' = e / &b` THEN
  SUBGOAL_THEN `&0 < e'` ASSUME_TAC THENL
   [EXPAND_TAC "e'" THEN MATCH_MP_TAC REAL_LT_DIV THEN
    ASM_REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `(&1 + inv e') pow b` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN
    MP_TAC(SPEC `e':real` REAL_LT_INV) THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `q:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `q rpow (--e) = (q rpow (--e')) pow b` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_POW; RPOW_RPOW; REAL_LT_IMP_LE] THEN
    AP_TERM_TAC THEN EXPAND_TAC "e'" THEN
    UNDISCH_TAC `~(b = 0)` THEN REWRITE_TAC[GSYM REAL_OF_NUM_EQ] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_POW_MUL] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`q:real`; `e':real`] NS_PF_SUM_LOG_LE_RPOW) THEN
  MP_TAC(SPECL [`q:real`; `e':real`] NS_PF_SUM_RPOW_NEG_GE1) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  SUBGOAL_THEN `&0 < inv e'` MP_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ADD_RDISTRIB; REAL_MUL_LID] THEN
  SPEC_TAC(`inv e'`,`u:real`) THEN SPEC_TAC(`q rpow --e'`,`y:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC(REAL_ARITH `&1 <= y /\ a <= u * y ==> &1 + a <= y + u * y`) THEN
  ASM_REWRITE_TAC[]);;

(* A log-weighted positive power is bounded on (0,1].                         *)
let NS_PF_SUM_LOG_RPOW_BOUNDED = prove
 (`!b e. &0 < e
         ==> ?C. &0 < C /\
                 !q. &0 < q /\ q <= &1
                     ==> (&1 + abs(log q)) pow b * q rpow e <= C`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `b:num` o MATCH_MP NS_PF_SUM_LOG_ABSORB) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `q:real` THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `(C * q rpow (--e)) * q rpow e` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE];
    ASM_SIMP_TAC[GSYM REAL_MUL_ASSOC; GSYM RPOW_ADD] THEN
    REWRITE_TAC[REAL_ADD_LINV; RPOW_0; REAL_MUL_RID; REAL_LE_REFL]]);;

(* For g > 0 a log-weighted power q^g is small for small q.                  *)
let NS_PF_SUM_SMALL = prove
 (`!C b g eps. &0 < g /\ &0 < eps
               ==> ?d. &0 < d /\ d <= &1 /\
                       !q. &0 < q /\ q <= d
                           ==> C * (&1 + abs(log q)) pow b * q rpow g <= eps`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`b:num`; `g / &2`] NS_PF_SUM_LOG_ABSORB) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `A = abs C * K` THEN
  SUBGOAL_THEN `&0 <= A` ASSUME_TAC THENL
   [EXPAND_TAC "A" THEN MATCH_MP_TAC REAL_LE_MUL THEN
    REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!q. &0 < q /\ q <= &1
        ==> C * (&1 + abs(log q)) pow b * q rpow g <= A * q rpow (g / &2)`
  ASSUME_TAC THENL
   [X_GEN_TAC `q:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= (&1 + abs(log q)) pow b` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= q rpow g` ASSUME_TAC THENL
     [ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE]; ALL_TAC] THEN
    TRANS_TAC REAL_LE_TRANS `abs C * ((&1 + abs(log q)) pow b * q rpow g)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    EXPAND_TAC "A" THEN REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    TRANS_TAC REAL_LE_TRANS `(K * q rpow (--(g / &2))) * q rpow g` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[];
      ASM_SIMP_TAC[GSYM REAL_MUL_ASSOC; GSYM RPOW_ADD] THEN
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `c = (eps / (A + &1)) rpow (&2 / g)` THEN
  SUBGOAL_THEN `&0 < eps / (A + &1)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < c` ASSUME_TAC THENL
   [EXPAND_TAC "c" THEN MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  EXISTS_TAC `min (&1) c` THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `q:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `q <= &1 /\ q <= c` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `q rpow (g / &2) <= eps / (A + &1)` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `c rpow (g / &2)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC;
      EXPAND_TAC "c" THEN ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE] THEN
      SUBGOAL_THEN `&2 / g * g / &2 = &1` SUBST1_TAC THENL
       [UNDISCH_TAC `&0 < g` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
      REWRITE_TAC[GSYM REAL_OF_NUM_EQ; RPOW_POW; REAL_POW_1; REAL_LE_REFL]];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `A * q rpow (g / &2)` THEN ASM_SIMP_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS `A * eps / (A + &1)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN REWRITE_TAC[GSYM real_div] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&0 <= A ==> &0 < A + &1`] THEN
    ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* Schedules a_(j+1) >= 2 a_j with a_1 > 0, and unbounded sequences.         *)
(* ------------------------------------------------------------------------- *)

let NS_PF_SUM_SCHED_POS = prove
 (`!a:num->real. &0 < a 1 /\ (!j. &2 * a j <= a (SUC j))
                 ==> !j. 1 <= j ==> &0 < a j`,
  GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN ASM_CASES_TAC `j = 0` THENL
   [ASM_REWRITE_TAC[GSYM ONE]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN REAL_ARITH_TAC);;

let NS_PF_SUM_SCHED_MONO = prove
 (`!a:num->real. &0 < a 1 /\ (!j. &2 * a j <= a (SUC j))
                 ==> !m n. 1 <= m /\ m <= n ==> a m <= a n`,
  GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "a1") (LABEL_TAC "dbl")) THEN
  SUBGOAL_THEN `!d m. 1 <= m ==> (a:num->real) m <= a (m + d)` ASSUME_TAC THENL
   [INDUCT_TAC THENL [REWRITE_TAC[ADD_CLAUSES; REAL_LE_REFL]; ALL_TAC] THEN
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `m:num`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    MP_TAC(SPEC `a:num->real` NS_PF_SUM_SCHED_POS) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `m + d:num`) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    USE_THEN "dbl" (MP_TAC o SPEC `m + d:num`) THEN
    REWRITE_TAC[ADD_CLAUSES] THEN ASM_REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n - m:num`; `m:num`]) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    AP_TERM_TAC THEN ASM_ARITH_TAC]);;

let NS_PF_SUM_SCHED_POW = prove
 (`!a:num->real. &0 < a 1 /\ (!j. &2 * a j <= a (SUC j))
                 ==> !n. &2 pow n * a 1 <= a (n + 1)`,
  GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[real_pow; REAL_MUL_LID; REAL_LE_REFL; ADD_CLAUSES] THEN
  TRANS_TAC REAL_LE_TRANS `&2 * a(n + 1)` THEN
  REWRITE_TAC[ADD1] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    FIRST_X_ASSUM(MP_TAC o SPEC `n + 1`) THEN REWRITE_TAC[ADD1]]);;

(* Eventually the scales exceed every bound.                                *)
let NS_PF_SUM_SCHED_EXCEEDS = prove
 (`!a:num->real. &0 < a 1 /\ (!j. &2 * a j <= a (SUC j))
                 ==> !M. ?N. 1 <= N /\ !j. N <= j ==> M < a j`,
  GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  MP_TAC(SPECL [`&2`; `M / a(1:num)`] REAL_ARCH_POW) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN EXISTS_TAC `N + 1` THEN
  CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  TRANS_TAC REAL_LTE_TRANS `(a:num->real)(N + 1)` THEN CONJ_TAC THENL
   [TRANS_TAC REAL_LTE_TRANS `&2 pow N * a(1:num)` THEN
    ASM_SIMP_TAC[NS_PF_SUM_SCHED_POW; GSYM REAL_LT_LDIV_EQ];
    MP_TAC(SPEC `a:num->real` NS_PF_SUM_SCHED_MONO) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC]);;

(* Every lower bound T is dominated by a doubling schedule.                  *)
let NS_PF_SUM_SCHED_EXISTS = prove
 (`!Tl:num->real. ?a. (!j. Tl j <= a j) /\ (!j. &0 < a j) /\ (!j. &2 * a j <= a (SUC j))`,
  GEN_TAC THEN
  MP_TAC(ISPECL [`max (&1) ((Tl:num->real) 0)`;
                 `\x:real n:num. max ((Tl:num->real) (SUC n)) (&2 * x)`]
         num_RECURSION) THEN
  REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `a:num->real` THEN
  SUBGOAL_THEN `!j. &0 < (a:num->real) j` ASSUME_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [INDUCT_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    GEN_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

(* An unbounded sequence is unbounded beyond every index.                    *)
let NS_PF_SUM_UNBOUNDED_TAIL = prove
 (`!rho:num->real. (!M. ?J. M <= rho J) ==> !J0 M. ?J. J0 <= J /\ M <= rho J`,
  GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [GEN_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `M:real`) THEN
    MATCH_MP_TAC MONO_EXISTS THEN REWRITE_TAC[LE_0];
    ALL_TAC] THEN
  X_GEN_TAC `M:real` THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `max M ((rho:num->real) J0 + &1)`) THEN
  DISCH_THEN(X_CHOOSE_THEN `J:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `J:num` THEN
  ASM_CASES_TAC `J:num = J0` THENL
   [UNDISCH_TAC `max M ((rho:num->real) J0 + &1) <= rho J` THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `max M ((rho:num->real) J0 + &1) <= rho J` THEN REAL_ARITH_TAC);;

(* Monotone unbounded gains: eventually above every bound.                   *)
let NS_PF_SUM_GAIN_EVENTUALLY = prove
 (`!g:num->real. (!i j. 1 <= i /\ i <= j ==> g i <= g j) /\ (!M. ?j. M <= g j)
                 ==> !M. ?J0. 1 <= J0 /\ !j. J0 <= j ==> M <= g j`,
  GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  MP_TAC(SPEC `g:num->real` NS_PF_SUM_UNBOUNDED_TAIL) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`1`; `M:real`]) THEN
  DISCH_THEN(X_CHOOSE_THEN `J:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `J:num` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `j:num` THEN DISCH_TAC THEN
  TRANS_TAC REAL_LE_TRANS `(g:num->real) J` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

print_string "NS_PF_SUM_F0_LOADED\n";;

(* ========================================================================= *)
(* Fragment f1: jet bounds on a subset t of an open set s on which the maps *)
(* are smooth (the case t = {x} gives POINTWISE jet bounds, which carry the *)
(* weights q(x)^g of (5.30)); sums, products (Leibniz), linear images,      *)
(* components, partial derivatives and the curl.  Uniform constants for the *)
(* finitely many index lists of bounded length.                             *)
(* ========================================================================= *)

let NS_PF_SUM_DERIV_EQ_IMP = prove
 (`!f a b net. a = b ==> (f has_real_derivative a) net ==> (f has_real_derivative b) net`,
  SIMP_TAC[]);;

let NS_PF_SUM_JET_EQ_OPEN_SUB = prove
 (`!m s t (f:real^M->real^N) g A.
      open s /\ t SUBSET s /\ (!x. x IN s ==> f x = g x) /\ ns_jet_bound m t f A
      ==> ns_jet_bound m t g A`,
  REWRITE_TAC[ns_jet_bound; SUBSET] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `iterated_partial l (g:real^M->real^N) x = iterated_partial l f x`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_MESON_TAC[];
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let NS_PF_SUM_JET_ADD_SUB = prove
 (`!m s t (f:real^M->real^N) g A B.
    open s /\ t SUBSET s /\ smooth_map_on s f /\ smooth_map_on s g /\
    ns_jet_bound m t f A /\ ns_jet_bound m t g B
    ==> ns_jet_bound m t (\x. f x + g x) (A + B)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_jet_bound; SUBSET] THEN STRIP_TAC THEN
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

let NS_PF_SUM_JET_SUB_SUB = prove
 (`!m s t (f:real^M->real^N) g A B.
    open s /\ t SUBSET s /\ smooth_map_on s f /\ smooth_map_on s g /\
    ns_jet_bound m t f A /\ ns_jet_bound m t g B
    ==> ns_jet_bound m t (\x. f x - g x) (A + B)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_jet_bound; SUBSET] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `x:real^M`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `iterated_partial l (\x. (f:real^M->real^N) x - g x) x =
    iterated_partial l f x - iterated_partial l g x`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`l:num list`; `s:real^M->bool`; `f:real^M->real^N`;
                   `g:real^M->real^N`] TEXT_ITERATED_PARTIAL_SUB_OPEN) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC(NORM_ARITH
     `norm(a:real^N) <= A /\ norm(b:real^N) <= B ==> norm(a - b) <= A + B`) THEN
    ASM_SIMP_TAC[]]);;

(* Leibniz rule bound, with the bounds holding only on t SUBSET s.          *)
let NS_PF_SUM_JET_MUL_SUB = prove
 (`!m s t (f:real^M->real^1) (g:real^M->real^N) A B.
    open s /\ t SUBSET s /\ smooth_map_on s f /\ smooth_map_on s g /\
    ns_jet_bound m t f A /\ ns_jet_bound m t g B
    ==> ns_jet_bound m t (\x. drop(f x) % g x) (&2 pow m * A * B)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[NS_JET_BOUND_0; real_pow; REAL_MUL_LID] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[NORM_MUL] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN
    REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE; GSYM NORM_1] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(LABEL_TAC "IH") THEN
  MAP_EVERY X_GEN_TAC
   [`s:real^M->bool`; `t:real^M->bool`; `f:real^M->real^1`; `g:real^M->real^N`;
    `A:real`; `B:real`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_jet_bound m t (f:real^M->real^1) A /\
    ns_jet_bound m t (g:real^M->real^N) B`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_JET_BOUND_SUC_IMP]; ALL_TAC] THEN
  UNDISCH_TAC `ns_jet_bound (SUC m) t (g:real^M->real^N) B` THEN
  UNDISCH_TAC `ns_jet_bound (SUC m) t (f:real^M->real^1) A` THEN
  REWRITE_TAC[NS_JET_BOUND_SUC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f0") (LABEL_TAC "f1")) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "g0") (LABEL_TAC "g1")) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN
    SUBGOAL_THEN
     `norm((f:real^M->real^1) x) <= A /\ norm((g:real^M->real^N) x) <= B`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[NORM_MUL; GSYM NORM_1] THEN
    MATCH_MP_TAC NS_JET_MUL_ARITH0 THEN ASM_REWRITE_TAC[NORM_POS_LE];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_SUM_JET_EQ_OPEN_SUB THEN
  EXISTS_TAC `s:real^M->bool` THEN
  EXISTS_TAC
   `\x. drop((f:real^M->real^1) x) % partial_derivative i (g:real^M->real^N) x +
        drop(partial_derivative i f x) % g x` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[];
    X_GEN_TAC `y:real^M` THEN DISCH_TAC THEN BETA_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_JET_PARTIAL_MUL_OPEN THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 pow SUC m * A * B = &2 pow m * A * B + &2 pow m * A * B`
  SUBST1_TAC THENL
   [REWRITE_TAC[real_pow] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_SUM_JET_ADD_SUB THEN EXISTS_TAC `s:real^M->bool` THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_MUL_DROP_OPEN; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE;
               ETA_AX] THEN
  CONJ_TAC THEN USE_THEN "IH" MATCH_MP_TAC THEN EXISTS_TAC `s:real^M->bool` THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX]);;

let NS_PF_SUM_JET_VSUM_SUB = prove
 (`!m s t (f:A->real^M->real^N) B k.
    open s /\ t SUBSET s /\ FINITE k /\
    (!a. a IN k ==> smooth_map_on s (f a) /\ ns_jet_bound m t (f a) (B a))
    ==> ns_jet_bound m t (\x. vsum k (\a. f a x)) (sum k B)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  REWRITE_TAC[IMP_CONJ] THEN SPEC_TAC(`k:A->bool`,`k:A->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN
  REWRITE_TAC[VSUM_CLAUSES; SUM_CLAUSES; NOT_IN_EMPTY] THEN CONJ_TAC THENL
   [REWRITE_TAC[ns_jet_bound; TEXT_ITERATED_PARTIAL_ZERO; NORM_0; REAL_LE_REFL];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`c:A`; `k:A->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[IN_INSERT] THEN DISCH_TAC THEN
  ASM_SIMP_TAC[VSUM_CLAUSES; SUM_CLAUSES] THEN
  MATCH_MP_TAC NS_PF_SUM_JET_ADD_SUB THEN EXISTS_TAC `s:real^M->bool` THEN
  SUBGOAL_THEN
   `!a. a IN k ==> smooth_map_on s ((f:A->real^M->real^N) a) /\ ns_jet_bound m t (f a) (B a)`
  ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[ETA_AX; SMOOTH_MAP_ON_VSUM_OPEN]);;

let NS_PF_SUM_JET_LINEAR_SUB = prove
 (`!m s t (f:real^M->real^N) (L:real^N->real^P) K A.
    open s /\ t SUBSET s /\ smooth_map_on s f /\ linear L /\ &0 <= K /\
    (!v. norm(L v) <= K * norm v) /\ ns_jet_bound m t f A
    ==> ns_jet_bound m t (\x. L(f x)) (K * A)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_jet_bound; SUBSET] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `x:real^M`] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `iterated_partial l (\x. (L:real^N->real^P) ((f:real^M->real^N) x)) x =
    L(iterated_partial l f x)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_FL_ITERATED_PARTIAL_LINEAR THEN
    EXISTS_TAC `s:real^M->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `K * norm(iterated_partial l (f:real^M->real^N) x)` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[]);;

let NS_PF_SUM_JET_CMUL_SUB = prove
 (`!m s t (f:real^M->real^N) c A.
    open s /\ t SUBSET s /\ smooth_map_on s f /\ ns_jet_bound m t f A
    ==> ns_jet_bound m t (\x. c % f x) (abs c * A)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:num`; `s:real^M->bool`; `t:real^M->bool`; `f:real^M->real^N`;
                 `\v:real^N. c % v`; `abs c`; `A:real`] NS_PF_SUM_JET_LINEAR_SUB) THEN
  ASM_REWRITE_TAC[REAL_ABS_POS; NORM_MUL; REAL_LE_REFL] THEN
  DISCH_THEN MATCH_MP_TAC THEN REWRITE_TAC[linear] THEN VECTOR_ARITH_TAC);;

let NS_PF_SUM_JET_COMPONENT_SUB = prove
 (`!m s t (f:real^M->real^N) k A.
    open s /\ t SUBSET s /\ smooth_map_on s f /\ ns_jet_bound m t f A
    ==> ns_jet_bound m t (\x. lift(f x$k)) A`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`m:num`; `s:real^M->bool`; `t:real^M->bool`; `f:real^M->real^N`;
                 `\v:real^N. lift(v$k)`; `&1`; `A:real`] NS_PF_SUM_JET_LINEAR_SUB) THEN
  ASM_REWRITE_TAC[REAL_POS; REAL_MUL_LID; NORM_LIFT; COMPONENT_LE_NORM;
                  LINEAR_LIFT_COMPONENT]);;

let NS_PF_SUM_JET_PARTIAL = prove
 (`!m t (f:real^M->real^N) i A.
    ns_jet_bound (SUC m) t f A /\ 1 <= i /\ i <= dimindex(:M)
    ==> ns_jet_bound m t (partial_derivative i f) A`,
  MESON_TAC[NS_JET_BOUND_SUC]);;

(* The curl as a sum of three linear images of the first partials.          *)
let NS_PF_SUM_CURL_SPLIT = prove
 (`!(a:real^(3,1)finite_sum->real^3).
     ns_curl a =
     (\z. (\v:real^3. vector[&0; --(v$3); v$2]:real^3) (partial_derivative 1 a z) +
          (\v:real^3. vector[v$3; &0; --(v$1)]:real^3) (partial_derivative 2 a z) +
          (\v:real^3. vector[--(v$2); v$1; &0]:real^3) (partial_derivative 3 a z))`,
  GEN_TAC THEN REWRITE_TAC[FUN_EQ_THM; ns_curl] THEN GEN_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_PF_SUM_ROT_NORM = prove
 (`(!v:real^3. norm(vector[&0; --(v$3); v$2]:real^3) <= &1 * norm v) /\
   (!v:real^3. norm(vector[v$3; &0; --(v$1)]:real^3) <= &1 * norm v) /\
   (!v:real^3. norm(vector[--(v$2); v$1; &0]:real^3) <= &1 * norm v)`,
  REWRITE_TAC[REAL_MUL_LID; NORM_LE; DOT_3; VECTOR_3] THEN
  REPEAT CONJ_TAC THEN GEN_TAC THEN
  MP_TAC(SPEC `(v:real^3)$1` REAL_LE_SQUARE) THEN
  MP_TAC(SPEC `(v:real^3)$2` REAL_LE_SQUARE) THEN
  MP_TAC(SPEC `(v:real^3)$3` REAL_LE_SQUARE) THEN REAL_ARITH_TAC);;

let NS_PF_SUM_ROT_LINEAR = prove
 (`linear (\v:real^3. vector[&0; --(v$3); v$2]:real^3) /\
   linear (\v:real^3. vector[v$3; &0; --(v$1)]:real^3) /\
   linear (\v:real^3. vector[--(v$2); v$1; &0]:real^3)`,
  REWRITE_TAC[linear; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3;
              VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_PF_SUM_JET_LIN3_SUB = prove
 (`!m s t (a:real^(3,1)finite_sum->real^3) (L1:real^3->real^3) L2 L3 A.
    open s /\ t SUBSET s /\ smooth_map_on s a /\
    linear L1 /\ linear L2 /\ linear L3 /\
    (!v. norm(L1 v) <= &1 * norm v) /\ (!v. norm(L2 v) <= &1 * norm v) /\
    (!v. norm(L3 v) <= &1 * norm v) /\ ns_jet_bound (SUC m) t a A
    ==> ns_jet_bound m t
          (\z. L1(partial_derivative 1 a z) + L2(partial_derivative 2 a z) +
               L3(partial_derivative 3 a z)) (&3 * A)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&3 * A = &1 * A + &1 * A + &1 * A` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. 1 <= i /\ i <= 3
        ==> smooth_map_on s (partial_derivative i (a:real^(3,1)finite_sum->real^3)) /\
            ns_jet_bound m t (partial_derivative i a) A`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE] THEN
    MATCH_MP_TAC NS_PF_SUM_JET_PARTIAL THEN
    ASM_REWRITE_TAC[TEXT_DIMINDEX_SPACETIME; DIMINDEX_3] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!(L:real^3->real^3) i. linear L /\ (!v. norm(L v) <= &1 * norm v) /\ 1 <= i /\ i <= 3
        ==> smooth_map_on s (\z. L(partial_derivative i (a:real^(3,1)finite_sum->real^3) z)) /\
            ns_jet_bound m t (\z. L(partial_derivative i a z)) (&1 * A)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
     [ONCE_REWRITE_TAC[GSYM o_DEF] THEN MATCH_MP_TAC SMOOTH_MAP_ON_LINEAR_O THEN
      ASM_SIMP_TAC[ETA_AX];
      MATCH_MP_TAC NS_PF_SUM_JET_LINEAR_SUB THEN EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
      ASM_SIMP_TAC[REAL_POS; ETA_AX]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_SUM_JET_ADD_SUB THEN EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
  ASM_SIMP_TAC[ARITH_RULE `1 <= 1 /\ 1 <= 3 /\ 1 <= 2 /\ 2 <= 3 /\ 3 <= 3`] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= 1 /\ 1 <= 3 /\ 1 <= 2 /\ 2 <= 3 /\ 3 <= 3`];
    MATCH_MP_TAC NS_PF_SUM_JET_ADD_SUB THEN EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
    ASM_SIMP_TAC[ARITH_RULE `1 <= 1 /\ 1 <= 3 /\ 1 <= 2 /\ 2 <= 3 /\ 3 <= 3`]]);;

let NS_PF_SUM_JET_CURL_SUB = prove
 (`!m s t (a:real^(3,1)finite_sum->real^3) A.
    open s /\ t SUBSET s /\ smooth_map_on s a /\ ns_jet_bound (SUC m) t a A
    ==> ns_jet_bound m t (ns_curl a) (&3 * A)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_SUM_CURL_SPLIT] THEN
  MP_TAC(ISPECL [`m:num`; `s:real^(3,1)finite_sum->bool`; `t:real^(3,1)finite_sum->bool`;
                 `a:real^(3,1)finite_sum->real^3`;
                 `\v:real^3. vector[&0; --(v$3); v$2]:real^3`;
                 `\v:real^3. vector[v$3; &0; --(v$1)]:real^3`;
                 `\v:real^3. vector[--(v$2); v$1; &0]:real^3`; `A:real`]
         NS_PF_SUM_JET_LIN3_SUB) THEN
  ASM_REWRITE_TAC[NS_PF_SUM_ROT_LINEAR; NS_PF_SUM_ROT_NORM]);;

(* ------------------------------------------------------------------------- *)
(* Finitely many index lists of bounded length: uniform constants.          *)
(* ------------------------------------------------------------------------- *)

let NS_PF_SUM_LISTS_MAX = prove
 (`!(Fl:(num)list->real) n m.
     ?E. !l. LENGTH l <= m /\ ALL (\i. 1 <= i /\ i <= n) l ==> Fl l <= E`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`Fl:(num)list->real`;
                 `{l:(num)list | LENGTH l <= m /\ ALL (\i. 1 <= i /\ i <= n) l}`]
         UPPER_BOUND_FINITE_SET_REAL) THEN
  REWRITE_TAC[TEXT_FINITE_LISTS; IN_ELIM_THM]);;

let NS_PF_SUM_LISTS_MAXN = prove
 (`!(Fl:(num)list->num) n m.
     ?E. !l. LENGTH l <= m /\ ALL (\i. 1 <= i /\ i <= n) l ==> Fl l <= E`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`Fl:(num)list->num`;
                 `{l:(num)list | LENGTH l <= m /\ ALL (\i. 1 <= i /\ i <= n) l}`]
         UPPER_BOUND_FINITE_SET) THEN
  REWRITE_TAC[TEXT_FINITE_LISTS; IN_ELIM_THM]);;

let NS_PF_SUM_ELL_SUM_LE = prove
 (`!(ell:num->real) k m. k <= m ==> ell k <= sum(0..m) (\i. abs(ell i))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `abs((ell:num->real) k)` THEN
  REWRITE_TAC[REAL_ABS_LE] THEN
  MP_TAC(ISPECL [`\i. abs((ell:num->real) i)`; `sum(0..m) (\i. abs((ell:num->real) i))`;
                 `0..m`] SUM_POS_BOUND) THEN
  REWRITE_TAC[FINITE_NUMSEG; REAL_ABS_POS; REAL_LE_REFL; IN_NUMSEG] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let NS_PF_SUM_ELL_SUM_MONO = prove
 (`!(ell:num->real) m n. m <= n
       ==> &0 <= sum(0..m) (\i. abs(ell i)) /\
           sum(0..m) (\i. abs(ell i)) <= sum(0..n) (\i. abs(ell i))`,
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN REWRITE_TAC[REAL_ABS_POS];
    MATCH_MP_TAC SUM_SUBSET_SIMPLE THEN
    REWRITE_TAC[FINITE_NUMSEG; REAL_ABS_POS; SUBSET_NUMSEG] THEN ASM_ARITH_TAC]);;

(* Weighted bounds per index list give pointwise jet bounds with uniform     *)
(* constants and the nondecreasing nonnegative loss sum(0..m) |ell|.         *)
let NS_PF_SUM_WJET = prove
 (`!(X:real^M->real^N) (w:real^M->real) S g (ell:num->real).
     (!z. z IN S ==> &0 < w z /\ w z <= &1) /\
     (!l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l
          ==> ?C b. !z. z IN S
                        ==> norm(iterated_partial l X z) <=
                            C * (&1 + abs(log(w z))) pow b * w z rpow (g - ell(LENGTH l)))
     ==> !m. ?C b. &0 <= C /\
                   !z. z IN S
                       ==> ns_jet_bound m {z} X
                             (C * (&1 + abs(log(w z))) pow b *
                              w z rpow (g - sum(0..m) (\i. abs(ell i))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `m:num` THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cf:(num)list->real` MP_TAC) THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `bf:(num)list->num` (LABEL_TAC "B")) THEN
  MP_TAC(ISPECL [`\l. abs((Cf:(num)list->real) l)`; `dimindex(:M)`; `m:num`]
         NS_PF_SUM_LISTS_MAX) THEN
  DISCH_THEN(X_CHOOSE_THEN `E:real` (LABEL_TAC "E")) THEN
  MP_TAC(ISPECL [`bf:(num)list->num`; `dimindex(:M)`; `m:num`] NS_PF_SUM_LISTS_MAXN) THEN
  DISCH_THEN(X_CHOOSE_THEN `bb:num` (LABEL_TAC "bb")) THEN
  MAP_EVERY EXISTS_TAC [`abs E`; `bb:num`] THEN REWRITE_TAC[REAL_ABS_POS] THEN
  X_GEN_TAC `z:real^M` THEN DISCH_TAC THEN
  REWRITE_TAC[ns_jet_bound; IN_SING] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `y:real^M`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  SUBGOAL_THEN `&0 < w(z:real^M) /\ w z <= &1` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  USE_THEN "B" (MP_TAC o SPEC `l:num list`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `z:real^M`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  ABBREV_TAC `L = &1 + abs(log(w(z:real^M)))` THEN
  SUBGOAL_THEN `&1 <= L` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs((Cf:(num)list->real) l) <= abs E` ASSUME_TAC THENL
   [USE_THEN "E" (MP_TAC o SPEC `l:num list`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `L pow ((bf:(num)list->num) l) <= L pow bb` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "bb" (MP_TAC o SPEC `l:num list`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `w(z:real^M) rpow (g - ell(LENGTH(l:num list))) <=
    w z rpow (g - sum(0..m) (\i. abs(ell i)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_MONO_INV THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> g - b <= g - a`) THEN
    MATCH_MP_TAC NS_PF_SUM_ELL_SUM_LE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= L pow ((bf:(num)list->num) l)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= w(z:real^M) rpow (g - ell(LENGTH(l:num list)))` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
    `abs((Cf:(num)list->real) l) * L pow ((bf:(num)list->num) l) *
     w(z:real^M) rpow (g - ell(LENGTH(l:num list)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_ABS_LE]; MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
  CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]);;

(* Unweighted version (bounded jets on a set).                               *)
let NS_PF_SUM_UJET = prove
 (`!(X:real^M->real^N) S.
     (!l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l
          ==> ?M. !z. z IN S ==> norm(iterated_partial l X z) <= M)
     ==> !m. ?M. &0 <= M /\ ns_jet_bound m S X M`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `m:num` THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `Mf:(num)list->real` (LABEL_TAC "B")) THEN
  MP_TAC(ISPECL [`Mf:(num)list->real`; `dimindex(:M)`; `m:num`]
         NS_PF_SUM_LISTS_MAX) THEN
  DISCH_THEN(X_CHOOSE_THEN `E:real` (LABEL_TAC "E")) THEN
  EXISTS_TAC `abs E` THEN REWRITE_TAC[REAL_ABS_POS; ns_jet_bound] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `y:real^M`] THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `(Mf:(num)list->real) l` THEN CONJ_TAC THENL
   [USE_THEN "B" (MP_TAC o SPEC `l:num list`) THEN ASM_SIMP_TAC[];
    USE_THEN "E" (MP_TAC o SPEC `l:num list`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC]]);;

print_string "NS_PF_SUM_F1_LOADED\n";;

(* ========================================================================= *)
(* Fragment f2: the scale monomials                                          *)
(*   c q^d (a q)^k phi_k(a q) eta^m Lh(eta)^(-n),                          *)
(* q = ns_qq h, eta = z q^(-D) = ns_eta h, Lh(eta) = 1 - 2h eta^2 >= 1 - 2h, *)
(* D = 1/2 - h, for a derivative sequence phi (phi 0 = a cutoff chi, or the *)
(* constant 1 for q itself).  Their partial derivatives in z3 and t are     *)
(* sums of monomials of degree d - D and d - 1 (homogeneity of (5.28)):      *)
(*   d_3 q = 2 eta q^(1-D) / Lh,  d_t q = -1 / Lh,                           *)
(*   d_3 eta = q^(-D) (1 - eta^2) / Lh,  d_t eta = D eta / (q Lh).           *)
(* The derivatives along coordinate lines come from ns_similarity.          *)
(* ========================================================================= *)

let ns_pfs_mono = new_definition
 `ns_pfs_mono h (phi:num->real->real) c d k m n (a:real) (z:real^(3,1)finite_sum) =
    c * ns_qq h z rpow d * (a * ns_qq h z) pow k * phi k (a * ns_qq h z) *
    ns_eta h z pow m * inv(ns_Lh h (ns_eta h z)) pow n`;;

let NS_PF_SUM_DERIV_EQ = prove
 (`!f a b net. (f has_real_derivative a) net /\ a = b ==> (f has_real_derivative b) net`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC SUBST1_TAC) THEN REWRITE_TAC[]);;

let NS_PF_SUM_DMUL th1 th2 =
  BETA_RULE (MATCH_MP HAS_REAL_DERIVATIVE_MUL_ATREAL (CONJ th1 th2));;

let NS_PF_SUM_MONO_1D = prove
 (`!h (phi:num->real->real) c d k m n a (qf:real->real) (ef:real->real) q' e' s0.
     (!k x. (phi k has_real_derivative phi (SUC k) x) (atreal x)) /\
     (qf has_real_derivative q') (atreal s0) /\ (ef has_real_derivative e') (atreal s0) /\
     &0 < qf s0 /\ ~(ns_Lh h (ef s0) = &0)
     ==> ((\s. c * qf s rpow d * (a * qf s) pow k * phi k (a * qf s) * ef s pow m *
               inv(ns_Lh h (ef s)) pow n) has_real_derivative
          c * (qf s0 rpow d *
               ((a * qf s0) pow k *
                (phi k (a * qf s0) *
                 (ef s0 pow m *
                  (&n * inv(ns_Lh h (ef s0)) pow (n - 1) *
                   (&4 * h * ef s0 * e' * inv(ns_Lh h (ef s0)) pow 2)) +
                  (&m * ef s0 pow (m - 1) * e') * inv(ns_Lh h (ef s0)) pow n) +
                 ((a * q') * phi (SUC k) (a * qf s0)) *
                 ef s0 pow m * inv(ns_Lh h (ef s0)) pow n) +
                (&k * (a * qf s0) pow (k - 1) * a * q') *
                phi k (a * qf s0) * ef s0 pow m * inv(ns_Lh h (ef s0)) pow n) +
               (q' * d * qf s0 rpow (d - &1)) *
               (a * qf s0) pow k * phi k (a * qf s0) * ef s0 pow m *
               inv(ns_Lh h (ef s0)) pow n))
         (atreal s0)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "phi")
   (CONJUNCTS_THEN2 (LABEL_TAC "q") (CONJUNCTS_THEN2 (LABEL_TAC "e")
     (CONJUNCTS_THEN2 (LABEL_TAC "qpos") (LABEL_TAC "L"))))) THEN
  SUBGOAL_THEN
   `((\s. (qf:real->real) s rpow d) has_real_derivative q' * d * qf s0 rpow (d - &1))
    (atreal s0)` (LABEL_TAC "d1") THENL
   [MATCH_MP_TAC NS_SIM_RPOW_CHAIN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `((\s. a * (qf:real->real) s) has_real_derivative a * q') (atreal s0)`
  (LABEL_TAC "dx") THENL
   [MP_TAC(ISPECL [`qf:real->real`; `q':real`; `a:real`; `s0:real`]
      HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\s. (a * (qf:real->real) s) pow k) has_real_derivative
     &k * (a * qf s0) pow (k - 1) * a * q') (atreal s0)` (LABEL_TAC "d2") THENL
   [MP_TAC(BETA_RULE(ISPECL [`\s. a * (qf:real->real) s`; `a * q':real`; `s0:real`; `k:num`]
      HAS_REAL_DERIVATIVE_POW_ATREAL)) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\s. (phi:num->real->real) k (a * (qf:real->real) s)) has_real_derivative
     (a * q') * phi (SUC k) (a * qf s0)) (atreal s0)` (LABEL_TAC "d3") THENL
   [MP_TAC(BETA_RULE(INST [`(phi:num->real->real) (SUC k)`,`g':real->real`;
                            `a * q':real`,`f':real`]
      (ISPECL [`\s. a * (qf:real->real) s`; `(phi:num->real->real) k`]
        HAS_REAL_DERIVATIVE_CHAIN_UNIV))) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `s0:real` o CONJUNCT2) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\s. (ef:real->real) s pow m) has_real_derivative &m * ef s0 pow (m - 1) * e')
    (atreal s0)` (LABEL_TAC "d4") THENL
   [MP_TAC(ISPECL [`ef:real->real`; `e':real`; `s0:real`; `m:num`]
      HAS_REAL_DERIVATIVE_POW_ATREAL) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\s. ns_Lh h ((ef:real->real) s)) has_real_derivative --(&4 * h * ef s0 * e'))
    (atreal s0)` (LABEL_TAC "dL") THENL
   [REWRITE_TAC[ns_Lh] THEN
    MP_TAC(ISPECL [`ef:real->real`; `e':real`; `s0:real`; `2`]
      HAS_REAL_DERIVATIVE_POW_ATREAL) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `&2 * h` o MATCH_MP HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
    DISCH_THEN(MP_TAC o MATCH_MP HAS_REAL_DERIVATIVE_SUB o
      CONJ (ISPECL [`&1`; `atreal s0`] HAS_REAL_DERIVATIVE_CONST)) THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC NS_PF_SUM_DERIV_EQ_IMP THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_POW_1] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\s. inv(ns_Lh h ((ef:real->real) s))) has_real_derivative
     &4 * h * ef s0 * e' * inv(ns_Lh h (ef s0)) pow 2) (atreal s0)` (LABEL_TAC "dLi") THENL
   [MP_TAC(BETA_RULE(ISPECL [`\s. ns_Lh h ((ef:real->real) s)`; `--(&4 * h * (ef:real->real) s0 * e')`;
                             `s0:real`] HAS_REAL_DERIVATIVE_INV_ATREAL)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_SUM_DERIV_EQ_IMP THEN
    REWRITE_TAC[REAL_POW_INV; real_div; REAL_NEG_NEG] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\s. inv(ns_Lh h ((ef:real->real) s)) pow n) has_real_derivative
     &n * inv(ns_Lh h (ef s0)) pow (n - 1) *
     (&4 * h * ef s0 * e' * inv(ns_Lh h (ef s0)) pow 2)) (atreal s0)` (LABEL_TAC "d5") THENL
   [MP_TAC(BETA_RULE(ISPECL [`\s. inv(ns_Lh h ((ef:real->real) s))`;
                             `&4 * h * (ef:real->real) s0 * e' * inv(ns_Lh h (ef s0)) pow 2`;
                             `s0:real`; `n:num`] HAS_REAL_DERIVATIVE_POW_ATREAL)) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  USE_THEN "d1" (fun t1 -> USE_THEN "d2" (fun t2 -> USE_THEN "d3" (fun t3 ->
    USE_THEN "d4" (fun t4 -> USE_THEN "d5" (fun t5 ->
      MP_TAC (BETA_RULE (SPEC `c:real` (MATCH_MP HAS_REAL_DERIVATIVE_LMUL_ATREAL
        (NS_PF_SUM_DMUL t1 (NS_PF_SUM_DMUL t2 (NS_PF_SUM_DMUL t3
          (NS_PF_SUM_DMUL t4 t5)))))))))))) THEN
  REWRITE_TAC[]);;

let NS_PF_SUM_COORD3_LINE = prove
 (`!z:real^(3,1)finite_sum.
     ((\s. fstcart(z + s % basis 3)$3) has_real_derivative &1) (atreal (&0)) /\
     ((\s. fstcart(z + s % basis 4)$3) has_real_derivative &0) (atreal (&0)) /\
     (!k. k = 1 \/ k = 2 ==> ((\s. fstcart(z + s % basis k)$3) has_real_derivative &0) (atreal (&0)))`,
  GEN_TAC THEN REWRITE_TAC[NS_SIM_LINE_FORMS] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SUM_DERIV_EQ THEN EXISTS_TAC `&0 + &1` THEN CONJ_TAC THENL
     [MATCH_MP_TAC HAS_REAL_DERIVATIVE_ADD THEN
      REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST; HAS_REAL_DERIVATIVE_ID];
      REAL_ARITH_TAC];
    REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST];
    GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[NS_SIM_LINE_FORMS; HAS_REAL_DERIVATIVE_CONST]]);;

let NS_PF_SUM_LH_BOUNDS = prove
 (`!h (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ drop(sndcart z) < &1
     ==> &1 - &2 * h <= ns_Lh h (ns_eta h z) /\ ns_Lh h (ns_eta h z) <= &1 /\
         &0 < ns_Lh h (ns_eta h z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_SIM_ETA_SQ_LT) THEN
  ASM_REWRITE_TAC[ns_Lh] THEN
  MP_TAC(SPEC `ns_eta h (z:real^(3,1)finite_sum)` REAL_LE_POW_2) THEN
  SPEC_TAC(`ns_eta h (z:real^(3,1)finite_sum) pow 2`,`y:real`) THEN
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `h * y <= h * &1 ==> &1 - &2 * h <= &1 - &2 * h * y`) THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH `&0 <= h * y ==> &1 - &2 * h * y <= &1`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC(REAL_ARITH `h * y <= h * &1 /\ h < &1 / &2 ==> &0 < &1 - &2 * h * y`) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]);;

let NS_PF_SUM_POW3 = prove
 (`!x. x pow 3 = x * x * x`,
  GEN_TAC THEN CONV_TAC REAL_RING);;

(* The field identity behind the derivative formulas, after the case split *)
(* of the exponents k, m, n into zero and successor.                       *)
let NS_PF_SUM_ALG_TAC =
  MAP_EVERY (fun v -> STRUCT_CASES_TAC (SPEC v num_CASES)) [`k:num`; `m:num`; `n:num`] THEN
  REWRITE_TAC[real_pow; SUC_SUB1; REAL_OF_NUM_SUC] THEN
  CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[real_pow; REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ADD_LID; REAL_ADD_RID;
              REAL_MUL_LID; REAL_MUL_RID; REAL_SUB_RZERO; REAL_NEG_0] THEN
  CONV_TAC REAL_FIELD;;

let NS_PF_SUM_MONO_SMOOTH = prove
 (`!h (phi:num->real->real) c d k m n a.
     &0 < h /\ h < &1 / &2 /\ (!k x. (phi k has_real_derivative phi (SUC k) x) (atreal x))
     ==> smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1}
                       (\z. lift(ns_pfs_mono h phi c d k m n a z))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfs_mono] THEN
  SUBGOAL_THEN
   `smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (\z. lift(a * ns_qq h z))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_SIM_SMOOTH_MUL THEN
    ASM_SIMP_TAC[NS_QSCALE_OPEN_TIME; SMOOTH_MAP_ON_CONST; NS_QQ_SMOOTH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1}
                  (\z. lift((phi:num->real->real) k (a * ns_qq h z)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`; `(:real^1)`;
                   `\z:real^(3,1)finite_sum. lift(a * ns_qq h z)`;
                   `(phi:num->real->real) k`] SMOOTH_MAP_ON_LIFT_COMPOSE_1D) THEN
    ASM_SIMP_TAC[LIFT_DROP; OPEN_UNIV; IN_UNIV; NS_QSCALE_OPEN_TIME;
                 TEXT_SMOOTH_REAL_SEQUENCE_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1}
                  (\z. lift(ns_Lh h (ns_eta h z)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_Lh] THEN MATCH_MP_TAC NS_SIM_SMOOTH_SUB THEN
    REWRITE_TAC[NS_QSCALE_OPEN_TIME; SMOOTH_MAP_ON_CONST] THEN
    MATCH_MP_TAC NS_SIM_SMOOTH_MUL THEN
    REWRITE_TAC[NS_QSCALE_OPEN_TIME; SMOOTH_MAP_ON_CONST] THEN
    MATCH_MP_TAC NS_SIM_SMOOTH_MUL THEN
    REWRITE_TAC[NS_QSCALE_OPEN_TIME; SMOOTH_MAP_ON_CONST] THEN
    MATCH_MP_TAC NS_SIM_SMOOTH_POW THEN
    ASM_SIMP_TAC[NS_QSCALE_OPEN_TIME; NS_SIM_ETA_SMOOTH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1}
                  (\z. lift(inv(ns_Lh h (ns_eta h z)) pow n))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_SIM_SMOOTH_POW THEN REWRITE_TAC[NS_QSCALE_OPEN_TIME] THEN
    MP_TAC(ISPECL [`{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`;
                   `\z:real^(3,1)finite_sum. lift(ns_Lh h (ns_eta h z))`]
           SMOOTH_MAP_ON_LIFT_INV) THEN
    ASM_SIMP_TAC[LIFT_DROP; NS_QSCALE_OPEN_TIME; IN_ELIM_THM; NS_PF_SUM_LH_BOUNDS;
                 REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_SIM_SMOOTH_MUL THEN
  REWRITE_TAC[NS_QSCALE_OPEN_TIME; SMOOTH_MAP_ON_CONST] THEN
  MATCH_MP_TAC NS_SIM_SMOOTH_MUL THEN
  ASM_SIMP_TAC[NS_QSCALE_OPEN_TIME; NS_SIM_QQ_RPOW_SMOOTH] THEN
  MATCH_MP_TAC NS_SIM_SMOOTH_MUL THEN
  ASM_SIMP_TAC[NS_QSCALE_OPEN_TIME; NS_SIM_SMOOTH_POW] THEN
  MATCH_MP_TAC NS_SIM_SMOOTH_MUL THEN
  ASM_SIMP_TAC[NS_QSCALE_OPEN_TIME] THEN
  MATCH_MP_TAC NS_SIM_SMOOTH_MUL THEN
  ASM_SIMP_TAC[NS_QSCALE_OPEN_TIME; NS_SIM_SMOOTH_POW; NS_SIM_ETA_SMOOTH]);;

let NS_PF_SUM_MONO_DIFF = prove
 (`!h (phi:num->real->real) c d k m n a (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ (!k x. (phi k has_real_derivative phi (SUC k) x) (atreal x)) /\
     drop(sndcart z) < &1
     ==> (\z. lift(ns_pfs_mono h phi c d k m n a z)) differentiable at z`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
  EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
  ASM_SIMP_TAC[NS_PF_SUM_MONO_SMOOTH; NS_QSCALE_OPEN_TIME; IN_ELIM_THM]);;

(* Rewriting the rpow atoms at the point into q^d, p = q^(-D) and q.         *)
let NS_PF_SUM_ATOMS_TAC =
  SUBGOAL_THEN `&0 < ns_qq h (z:real^(3,1)finite_sum)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_SIM_QQ_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_Lh h (ns_eta h (z:real^(3,1)finite_sum))` MP_TAC THENL
   [ASM_SIMP_TAC[NS_PF_SUM_LH_BOUNDS]; ALL_TAC] THEN
  REWRITE_TAC[ns_Lh; ns_eta] THEN
  SUBST1_TAC(MP (ISPECL [`ns_qq h (z:real^(3,1)finite_sum)`; `d:real`] NS_SIM_RPOW_PRED)
                (ASSUME `&0 < ns_qq h (z:real^(3,1)finite_sum)`)) THEN
  SUBST1_TAC(MP (ISPECL [`h:real`; `ns_qq h (z:real^(3,1)finite_sum)`; `d:real`] NS_SIM_RPOW_BD)
                (ASSUME `&0 < ns_qq h (z:real^(3,1)finite_sum)`)) THEN
  SUBST1_TAC(MP (ISPECL [`ns_qq h (z:real^(3,1)finite_sum)`; `--(&1 / &2 - h)`] NS_SIM_RPOW_PRED)
                (ASSUME `&0 < ns_qq h (z:real^(3,1)finite_sum)`)) THEN
  SUBST1_TAC(MP (ISPECL [`h:real`; `ns_qq h (z:real^(3,1)finite_sum)`] NS_SIM_RPOW_2H)
                (ASSUME `&0 < ns_qq h (z:real^(3,1)finite_sum)`)) THEN
  SUBST1_TAC(SYM(MP (ISPECL [`h:real`; `ns_qq h (z:real^(3,1)finite_sum)`] NS_SIM_RPOW_D_SQ)
                    (ASSUME `&0 < ns_qq h (z:real^(3,1)finite_sum)`))) THEN
  MP_TAC(ISPECL [`ns_qq h (z:real^(3,1)finite_sum)`; `--(&1 / &2 - h)`] RPOW_POS_LT) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`ns_qq h (z:real^(3,1)finite_sum)`; `d:real`] RPOW_POS_LT) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `&0 < ns_qq h (z:real^(3,1)finite_sum)` THEN
  SPEC_TAC(`ns_qq h (z:real^(3,1)finite_sum) rpow d`,`Qd:real`) THEN
  SPEC_TAC(`ns_qq h (z:real^(3,1)finite_sum) rpow --(&1 / &2 - h)`,`p:real`) THEN
  SPEC_TAC(`(phi:num->real->real) k (a * ns_qq h (z:real^(3,1)finite_sum))`,`F0:real`) THEN
  SPEC_TAC(`(phi:num->real->real) (SUC k) (a * ns_qq h (z:real^(3,1)finite_sum))`,`F1:real`) THEN
  SPEC_TAC(`ns_qq h (z:real^(3,1)finite_sum)`,`Q:real`) THEN
  SPEC_TAC(`fstcart(z:real^(3,1)finite_sum)$3`,`y:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[REAL_POW_ADD; REAL_POW_1; REAL_POW_2; NS_PF_SUM_POW3] THEN
  SUBGOAL_THEN `~(&1 - &2 * h * y pow 2 * p pow 2 = &0)` MP_TAC THENL
   [UNDISCH_TAC `&0 < &1 - &2 * h * (y * p) pow 2` THEN
    REWRITE_TAC[REAL_POW_MUL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `&0 < Q`;;

(* d_3 of a monomial: five monomials of degree d - D.                         *)
let NS_PF_SUM_MONO_PD3 = prove
 (`!h (phi:num->real->real) c d k m n a (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ (!k x. (phi k has_real_derivative phi (SUC k) x) (atreal x)) /\
     drop(sndcart z) < &1
     ==> partial_derivative 3 (\z. lift(ns_pfs_mono h phi c d k m n a z)) z =
         lift(ns_pfs_mono h phi (c * (&2 * d + &2 * &k - &m)) (d - (&1 / &2 - h))
                          k (m + 1) (n + 1) a z +
              ns_pfs_mono h phi (&2 * c) (d - (&1 / &2 - h)) (SUC k) (m + 1) (n + 1) a z +
              ns_pfs_mono h phi (c * &m) (d - (&1 / &2 - h)) k (m - 1) (n + 1) a z +
              ns_pfs_mono h phi (&4 * c * h * &n) (d - (&1 / &2 - h)) k (m + 1) (n + 2) a z +
              ns_pfs_mono h phi (--(&4 * c * h * &n)) (d - (&1 / &2 - h))
                          k (m + 3) (n + 2) a z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_SIM_PD_LINE THEN
  ASM_SIMP_TAC[NS_PF_SUM_MONO_DIFF] THEN REWRITE_TAC[LIFT_DROP; ns_pfs_mono] THEN
  MP_TAC(BETA_RULE(ISPECL
    [`h:real`; `phi:num->real->real`; `c:real`; `d:real`; `k:num`; `m:num`; `n:num`; `a:real`;
     `\s. ns_qq h ((z:real^(3,1)finite_sum) + s % basis 3)`;
     `\s. ns_eta h ((z:real^(3,1)finite_sum) + s % basis 3)`;
     `(&2 * fstcart (z:real^(3,1)finite_sum)$3 * ns_qq h z rpow (&2 * h)) /
      (&1 - &2 * h * fstcart z$3 pow 2 * ns_qq h z rpow (&2 * h - &1))`;
     `fstcart (z:real^(3,1)finite_sum)$3 *
      (((&2 * fstcart z$3 * ns_qq h z rpow (&2 * h)) /
        (&1 - &2 * h * fstcart z$3 pow 2 * ns_qq h z rpow (&2 * h - &1))) *
       --(&1 / &2 - h) * ns_qq h z rpow (--(&1 / &2 - h) - &1)) +
      &1 * ns_qq h z rpow (--(&1 / &2 - h))`;
     `&0`] NS_PF_SUM_MONO_1D)) THEN
  REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_SIM_QQ_LINE_Z; NS_SIM_QQ_POS; NS_PF_SUM_LH_BOUNDS; REAL_LT_IMP_NZ] THEN
    MATCH_MP_TAC NS_SIM_LINE_ETA THEN
    ASM_SIMP_TAC[NS_SIM_QQ_LINE_Z; NS_PF_SUM_COORD3_LINE];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_SUM_DERIV_EQ_IMP THEN
  NS_PF_SUM_ATOMS_TAC THEN NS_PF_SUM_ALG_TAC);;

(* d_t of a monomial: three monomials of degree d - 1.                         *)
let NS_PF_SUM_MONO_PD4 = prove
 (`!h (phi:num->real->real) c d k m n a (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ (!k x. (phi k has_real_derivative phi (SUC k) x) (atreal x)) /\
     drop(sndcart z) < &1
     ==> partial_derivative 4 (\z. lift(ns_pfs_mono h phi c d k m n a z)) z =
         lift(ns_pfs_mono h phi (c * (&m * (&1 / &2 - h) - d - &k)) (d - &1) k m (n + 1) a z +
              ns_pfs_mono h phi (--c) (d - &1) (SUC k) m (n + 1) a z +
              ns_pfs_mono h phi (&4 * c * h * &n * (&1 / &2 - h)) (d - &1)
                          k (m + 2) (n + 2) a z)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_SIM_PD_LINE THEN
  ASM_SIMP_TAC[NS_PF_SUM_MONO_DIFF] THEN REWRITE_TAC[LIFT_DROP; ns_pfs_mono] THEN
  MP_TAC(BETA_RULE(ISPECL
    [`h:real`; `phi:num->real->real`; `c:real`; `d:real`; `k:num`; `m:num`; `n:num`; `a:real`;
     `\s. ns_qq h ((z:real^(3,1)finite_sum) + s % basis 4)`;
     `\s. ns_eta h ((z:real^(3,1)finite_sum) + s % basis 4)`;
     `--inv(&1 - &2 * h * fstcart (z:real^(3,1)finite_sum)$3 pow 2 *
            ns_qq h z rpow (&2 * h - &1))`;
     `fstcart (z:real^(3,1)finite_sum)$3 *
      (--inv(&1 - &2 * h * fstcart z$3 pow 2 * ns_qq h z rpow (&2 * h - &1)) *
       --(&1 / &2 - h) * ns_qq h z rpow (--(&1 / &2 - h) - &1)) +
      &0 * ns_qq h z rpow (--(&1 / &2 - h))`;
     `&0`] NS_PF_SUM_MONO_1D)) THEN
  REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_SIM_QQ_LINE_TIME; NS_SIM_QQ_POS; NS_PF_SUM_LH_BOUNDS; REAL_LT_IMP_NZ] THEN
    MATCH_MP_TAC NS_SIM_LINE_ETA THEN
    ASM_SIMP_TAC[NS_SIM_QQ_LINE_TIME; NS_PF_SUM_COORD3_LINE];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_SUM_DERIV_EQ_IMP THEN
  NS_PF_SUM_ATOMS_TAC THEN NS_PF_SUM_ALG_TAC);;

(* d_1, d_2 of a monomial vanish (q and eta do not depend on x1, x2).          *)
let NS_PF_SUM_MONO_PD12 = prove
 (`!h (phi:num->real->real) c d k m n a (z:real^(3,1)finite_sum) i.
     &0 < h /\ h < &1 / &2 /\ (!k x. (phi k has_real_derivative phi (SUC k) x) (atreal x)) /\
     drop(sndcart z) < &1 /\ (i = 1 \/ i = 2)
     ==> partial_derivative i (\z. lift(ns_pfs_mono h phi c d k m n a z)) z = vec 0`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  REWRITE_TAC[GSYM LIFT_NUM] THEN MATCH_MP_TAC NS_SIM_PD_LINE THEN
  ASM_SIMP_TAC[NS_PF_SUM_MONO_DIFF] THEN REWRITE_TAC[LIFT_DROP; ns_pfs_mono] THEN
  MP_TAC(BETA_RULE(ISPECL
    [`h:real`; `phi:num->real->real`; `c:real`; `d:real`; `k:num`; `m:num`; `n:num`; `a:real`;
     `\s. ns_qq h ((z:real^(3,1)finite_sum) + s % basis i)`;
     `\s. ns_eta h ((z:real^(3,1)finite_sum) + s % basis i)`;
     `&0`;
     `fstcart (z:real^(3,1)finite_sum)$3 *
      (&0 * --(&1 / &2 - h) * ns_qq h z rpow (--(&1 / &2 - h) - &1)) +
      &0 * ns_qq h z rpow (--(&1 / &2 - h))`;
     `&0`] NS_PF_SUM_MONO_1D)) THEN
  REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_SIM_QQ_LINE_X; NS_SIM_QQ_POS; NS_PF_SUM_LH_BOUNDS; REAL_LT_IMP_NZ] THEN
    MATCH_MP_TAC NS_SIM_LINE_ETA THEN
    ASM_SIMP_TAC[NS_SIM_QQ_LINE_X; NS_PF_SUM_COORD3_LINE];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_SUM_DERIV_EQ_IMP THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_ADD_LID; REAL_ADD_RID]);;

print_string "NS_PF_SUM_F2_LOADED\n";;

(* ========================================================================= *)
(* Fragment f3: the class of finite sums of scale monomials of one degree d *)
(* (inductive), closed under d_1, d_2 (zero), d_3 (degree d - D) and d_t    *)
(* (degree d - 1); iterated partials; the bound |F| <= C q^d, uniform in   *)
(* the scale a > 0 when x^k phi_k(x) is bounded on x > 0.                   *)
(* ========================================================================= *)

let ns_pfs_cls_RULES,ns_pfs_cls_INDUCT,ns_pfs_cls_CASES = new_inductive_definition
 `(!h (phi:num->real->real) d c k m n. ns_pfs_cls h phi d (ns_pfs_mono h phi c d k m n)) /\
  (!h (phi:num->real->real) d (F1:real->real^(3,1)finite_sum->real) F2.
      ns_pfs_cls h phi d F1 /\ ns_pfs_cls h phi d F2
      ==> ns_pfs_cls h phi d (\a z. F1 a z + F2 a z))`;;

let NS_PF_SUM_CLS_MONO = prove
 (`!h (phi:num->real->real) d c k m n. ns_pfs_cls h phi d (ns_pfs_mono h phi c d k m n)`,
  REWRITE_TAC[ns_pfs_cls_RULES]);;

let NS_PF_SUM_CLS_ADD = prove
 (`!h (phi:num->real->real) d (F1:real->real^(3,1)finite_sum->real) F2.
      ns_pfs_cls h phi d F1 /\ ns_pfs_cls h phi d F2
      ==> ns_pfs_cls h phi d (\a z. F1 a z + F2 a z)`,
  REWRITE_TAC[ns_pfs_cls_RULES]);;

(* The zero function belongs to every class.                                 *)
let NS_PF_SUM_CLS_ZERO = prove
 (`!h (phi:num->real->real) d. ns_pfs_cls h phi d (\a z. &0)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`h:real`; `phi:num->real->real`; `d:real`; `&0`; `0`; `0`; `0`]
         NS_PF_SUM_CLS_MONO) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; ns_pfs_mono; REAL_MUL_LZERO]);;

(* Smoothness and first partials of class members.                          *)
let NS_PF_SUM_CLS_PD = prove
 (`!h (phi:num->real->real) d (Fc:real->real^(3,1)finite_sum->real).
     ns_pfs_cls h phi d Fc
     ==> &0 < h /\ h < &1 / &2 /\
         (!k x. (phi k has_real_derivative phi (SUC k) x) (atreal x))
         ==> (!a. smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1}
                                (\z. lift(Fc a z))) /\
             ?F3 F4. ns_pfs_cls h phi (d - (&1 / &2 - h)) F3 /\
                     ns_pfs_cls h phi (d - &1) F4 /\
                     !a z. drop(sndcart z) < &1
                           ==> partial_derivative 1 (\z. lift(Fc a z)) z = vec 0 /\
                               partial_derivative 2 (\z. lift(Fc a z)) z = vec 0 /\
                               partial_derivative 3 (\z. lift(Fc a z)) z = lift(F3 a z) /\
                               partial_derivative 4 (\z. lift(Fc a z)) z = lift(F4 a z)`,
  MATCH_MP_TAC ns_pfs_cls_INDUCT THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    ASM_SIMP_TAC[NS_PF_SUM_MONO_SMOOTH] THEN
    EXISTS_TAC
     `\a z. ns_pfs_mono h (phi:num->real->real) (c * (&2 * d + &2 * &k - &m))
                        (d - (&1 / &2 - h)) k (m + 1) (n + 1) a z +
            ns_pfs_mono h phi (&2 * c) (d - (&1 / &2 - h)) (SUC k) (m + 1) (n + 1) a z +
            ns_pfs_mono h phi (c * &m) (d - (&1 / &2 - h)) k (m - 1) (n + 1) a z +
            ns_pfs_mono h phi (&4 * c * h * &n) (d - (&1 / &2 - h)) k (m + 1) (n + 2) a z +
            ns_pfs_mono h phi (--(&4 * c * h * &n)) (d - (&1 / &2 - h))
                        k (m + 3) (n + 2) a z` THEN
    EXISTS_TAC
     `\a z. ns_pfs_mono h (phi:num->real->real) (c * (&m * (&1 / &2 - h) - d - &k)) (d - &1)
                        k m (n + 1) a z +
            ns_pfs_mono h phi (--c) (d - &1) (SUC k) m (n + 1) a z +
            ns_pfs_mono h phi (&4 * c * h * &n * (&1 / &2 - h)) (d - &1)
                        k (m + 2) (n + 2) a z` THEN
    REPEAT CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC NS_PF_SUM_CLS_ADD THEN CONJ_TAC) THEN
      REWRITE_TAC[ETA_AX; NS_PF_SUM_CLS_MONO];
      REPEAT(MATCH_MP_TAC NS_PF_SUM_CLS_ADD THEN CONJ_TAC) THEN
      REWRITE_TAC[ETA_AX; NS_PF_SUM_CLS_MONO];
      REPEAT GEN_TAC THEN DISCH_TAC THEN
      ASM_SIMP_TAC[NS_PF_SUM_MONO_PD12; NS_PF_SUM_MONO_PD3; NS_PF_SUM_MONO_PD4]];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN BETA_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "I1") (LABEL_TAC "I2")) THEN
  DISCH_THEN(fun th -> LABEL_TAC "H" th THEN
    REMOVE_THEN "I1" (MP_TAC o C MP th) THEN REMOVE_THEN "I2" (MP_TAC o C MP th)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "S2")
   (X_CHOOSE_THEN `G3:real->real^(3,1)finite_sum->real`
     (X_CHOOSE_THEN `G4:real->real^(3,1)finite_sum->real` STRIP_ASSUME_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "S1")
   (X_CHOOSE_THEN `E3:real->real^(3,1)finite_sum->real`
     (X_CHOOSE_THEN `E4:real->real^(3,1)finite_sum->real` STRIP_ASSUME_TAC))) THEN
  CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_SIM_SMOOTH_ADD THEN
    ASM_REWRITE_TAC[NS_QSCALE_OPEN_TIME];
    ALL_TAC] THEN
  EXISTS_TAC `\a z. (E3:real->real^(3,1)finite_sum->real) a z + G3 a z` THEN
  EXISTS_TAC `\a z. (E4:real->real^(3,1)finite_sum->real) a z + G4 a z` THEN
  ASM_SIMP_TAC[NS_PF_SUM_CLS_ADD] THEN
  MAP_EVERY X_GEN_TAC [`a:real`; `z:real^(3,1)finite_sum`] THEN DISCH_TAC THEN
  REWRITE_TAC[LIFT_ADD] THEN
  SUBGOAL_THEN
   `(\z. lift((F1:real->real^(3,1)finite_sum->real) a z)) differentiable at z /\
    (\z. lift((F2:real->real^(3,1)finite_sum->real) a z)) differentiable at z`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
    ASM_REWRITE_TAC[NS_QSCALE_OPEN_TIME; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_ADD; VECTOR_ADD_LID]);;

let NS_PF_SUM_FILTER_COUNTS = prove
 (`!i (t:num list).
     (i = 3 ==> LENGTH(FILTER (\j. j = 3) (CONS i t)) = SUC(LENGTH(FILTER (\j. j = 3) t)) /\
                LENGTH(FILTER (\j. j = 4) (CONS i t)) = LENGTH(FILTER (\j. j = 4) t)) /\
     (i = 4 ==> LENGTH(FILTER (\j. j = 3) (CONS i t)) = LENGTH(FILTER (\j. j = 3) t) /\
                LENGTH(FILTER (\j. j = 4) (CONS i t)) = SUC(LENGTH(FILTER (\j. j = 4) t))) /\
     (~(i = 3) /\ ~(i = 4)
      ==> LENGTH(FILTER (\j. j = 3) (CONS i t)) = LENGTH(FILTER (\j. j = 3) t) /\
          LENGTH(FILTER (\j. j = 4) (CONS i t)) = LENGTH(FILTER (\j. j = 4) t))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[FILTER] THEN
  REPEAT CONJ_TAC THEN DISCH_TAC THEN ASM_REWRITE_TAC[LENGTH] THEN
  CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[LENGTH]);;

(* Iterated partials of class members, with the exact degree bookkeeping of *)
(* (5.28): each d_3 lowers the degree by D, each d_t by 1, d_1 and d_2 give 0. *)
let NS_PF_SUM_CLS_ITER = prove
 (`!h (phi:num->real->real).
     &0 < h /\ h < &1 / &2 /\ (!k x. (phi k has_real_derivative phi (SUC k) x) (atreal x))
     ==> !l d (Fc:real->real^(3,1)finite_sum->real).
           ns_pfs_cls h phi d Fc /\ ALL (\i. 1 <= i /\ i <= 4) l
           ==> ?G. ns_pfs_cls h phi
                     (d - (&1 / &2 - h) * &(LENGTH(FILTER (\i. i = 3) l)) -
                      &(LENGTH(FILTER (\i. i = 4) l))) G /\
                   !a z. drop(sndcart z) < &1
                         ==> iterated_partial l (\z. lift(Fc a z)) z = lift(G a z)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `Fc:real->real^(3,1)finite_sum->real` THEN
    ASM_REWRITE_TAC[FILTER; LENGTH; iterated_partial; REAL_MUL_RZERO; REAL_SUB_RZERO];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`d:real`; `Fc:real->real^(3,1)finite_sum->real`] THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`d:real`; `Fc:real->real^(3,1)finite_sum->real`]) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:real->real^(3,1)finite_sum->real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`h:real`; `phi:num->real->real`;
                 `d - (&1 / &2 - h) * &(LENGTH(FILTER (\i. i = 3) t)) -
                  &(LENGTH(FILTER (\i. i = 4) t))`;
                 `G:real->real^(3,1)finite_sum->real`] NS_PF_SUM_CLS_PD) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "SG")
   (X_CHOOSE_THEN `G3:real->real^(3,1)finite_sum->real`
     (X_CHOOSE_THEN `G4:real->real^(3,1)finite_sum->real` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN
   `!a z. drop(sndcart z) < &1
          ==> iterated_partial (CONS h' t) (\z. lift((Fc:real->real^(3,1)finite_sum->real) a z)) z =
              partial_derivative h' (\z. lift((G:real->real^(3,1)finite_sum->real) a z)) z`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[iterated_partial] THEN
    MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
    ASM_SIMP_TAC[NS_QSCALE_OPEN_TIME; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `h' = 1 \/ h' = 2 \/ h' = 3 \/ h' = 4` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC;
    EXISTS_TAC `\a:real z:real^(3,1)finite_sum. &0` THEN
    ASM_SIMP_TAC[NS_PF_SUM_CLS_ZERO; LIFT_NUM];
    EXISTS_TAC `\a:real z:real^(3,1)finite_sum. &0` THEN
    ASM_SIMP_TAC[NS_PF_SUM_CLS_ZERO; LIFT_NUM];
    EXISTS_TAC `G3:real->real^(3,1)finite_sum->real` THEN ASM_SIMP_TAC[] THEN
    MP_TAC(SPECL [`h':num`; `t:num list`] NS_PF_SUM_FILTER_COUNTS) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `ns_pfs_cls h (phi:num->real->real)
        ((d - (&1 / &2 - h) * &(LENGTH(FILTER (\i. i = 3) t)) -
          &(LENGTH(FILTER (\i. i = 4) t))) - (&1 / &2 - h)) G3` THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN REAL_ARITH_TAC;
    EXISTS_TAC `G4:real->real^(3,1)finite_sum->real` THEN ASM_SIMP_TAC[] THEN
    MP_TAC(SPECL [`h':num`; `t:num list`] NS_PF_SUM_FILTER_COUNTS) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC
     `ns_pfs_cls h (phi:num->real->real)
        ((d - (&1 / &2 - h) * &(LENGTH(FILTER (\i. i = 3) t)) -
          &(LENGTH(FILTER (\i. i = 4) t))) - &1) G4` THEN
    MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_SUC] THEN REAL_ARITH_TAC]);;

let NS_PF_SUM_MONO_ABS_ARITH = prove
 (`!c q x f e l B L. &0 <= q /\ abs(x * f) <= B /\ abs e <= &1 /\ abs l <= L
     ==> abs(c * q * x * f * e * l) <= (abs c * B * L) * q`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abs(c * q * x * f * e * l) = (abs c * (abs(x * f) * (abs e * abs l))) * q`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN ASM_SIMP_TAC[REAL_ARITH `&0 <= q ==> abs q = q`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
  GEN_REWRITE_TAC RAND_CONV [REAL_ARITH `B * L = B * (&1 * L)`] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
  CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS]);;

(* The bound |F a z| <= C q^d, uniformly in a > 0.                          *)
let NS_PF_SUM_CLS_BOUND = prove
 (`!h (phi:num->real->real) d (Fc:real->real^(3,1)finite_sum->real).
     ns_pfs_cls h phi d Fc
     ==> &0 < h /\ h < &1 / &2 /\
         (!k. ?B. !x. &0 < x ==> abs(x pow k * phi k x) <= B)
         ==> ?C. &0 <= C /\
                 !a z. &0 < a /\ drop(sndcart z) < &1
                       ==> abs(Fc a z) <= C * ns_qq h z rpow d`,
  MATCH_MP_TAC ns_pfs_cls_INDUCT THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(X_CHOOSE_TAC `B:real` o SPEC `k:num`) THEN
    EXISTS_TAC `abs c * abs B * inv(&1 - &2 * h) pow n` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_LE_INV_EQ] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MAP_EVERY X_GEN_TAC [`a:real`; `z:real^(3,1)finite_sum`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_PF_SUM_LH_BOUNDS) THEN
    MP_TAC(SPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_SIM_ETA_SQ_LT) THEN
    MP_TAC(SPECL [`h:real`; `z:real^(3,1)finite_sum`] NS_SIM_QQ_POS) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[ns_pfs_mono] THEN MATCH_MP_TAC NS_PF_SUM_MONO_ABS_ARITH THEN
    REPEAT CONJ_TAC THENL
     [ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE];
      TRANS_TAC REAL_LE_TRANS `B:real` THEN REWRITE_TAC[REAL_ABS_LE] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[REAL_ABS_POW] THEN MATCH_MP_TAC REAL_POW_1_LE THEN
      REWRITE_TAC[REAL_ABS_POS] THEN
      MP_TAC(SPECL [`ns_eta h (z:real^(3,1)finite_sum)`; `&1`] REAL_LT_SQUARE_ABS) THEN
      ASM_REWRITE_TAC[REAL_ABS_NUM; REAL_POW_ONE] THEN REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ABS_POW] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
      REWRITE_TAC[REAL_ABS_POS; REAL_ABS_INV] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN BETA_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "I1") (LABEL_TAC "I2")) THEN
  DISCH_THEN(fun th ->
    REMOVE_THEN "I1" (MP_TAC o C MP th) THEN REMOVE_THEN "I2" (MP_TAC o C MP th)) THEN
  DISCH_THEN(X_CHOOSE_THEN `C2:real` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `C1 + C2:real` THEN ASM_SIMP_TAC[REAL_LE_ADD] THEN
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ADD_RDISTRIB] THEN
  MATCH_MP_TAC(REAL_ARITH
   `abs x <= a /\ abs y <= b ==> abs(x + y) <= a + b`) THEN
  ASM_SIMP_TAC[]);;

print_string "NS_PF_SUM_F3_LOADED\n";;

(* ========================================================================= *)
(* Fragment f4: the derivative sequence of a smooth cutoff, the scale        *)
(* derivative bounds (5.28) |d_z^a d_t^b q| <= C q^(1 - aD - b) for         *)
(* q = ns_qq h on t < 1, and the cutoff bounds                               *)
(*   |d^l chi(a q)| <= C q^(-(aD + b)),  uniformly in the scale a > 0         *)
(* (Step 1 of the proof of Lemma 5.4), for every smooth chi vanishing on     *)
(* [1, oo).                                                                   *)
(* ========================================================================= *)

(* Copied from NS_P55_SMOOTH1_DERIV of ns_p55_asm.ml, unchanged.             *)
let NS_PF_SUM_SMOOTH1_DERIV = prove
 (`!(f:real->real) x.
     smooth_map_on (:real^1) (lift o f o drop)
     ==> (f has_real_derivative drop(partial_derivative 1 (lift o f o drop) (lift x))) (atreal x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(lift o (f:real->real) o drop) differentiable at (lift x)` MP_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^1)` THEN
    ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  REWRITE_TAC[differentiable] THEN DISCH_THEN(X_CHOOSE_TAC `f':real^1->real^1`) THEN
  SUBGOAL_THEN `linear(f':real^1->real^1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[has_derivative]; ALL_TAC] THEN
  SUBGOAL_THEN `f' = (\h:real^1. drop((f':real^1->real^1)(lift(&1))) % h)` ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `h:real^1` THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM LIFT_DROP] THEN
    SUBGOAL_THEN `lift(drop(h:real^1)) = drop h % lift(&1)` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM LIFT_CMUL; REAL_MUL_RID]; ALL_TAC] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP LINEAR_CMUL th]) THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_1; FORALL_1; VECTOR_MUL_COMPONENT; GSYM drop] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `partial_derivative 1 (lift o (f:real->real) o drop) (lift x) =
                (f':real^1->real^1)(basis 1)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_HAS_DERIVATIVE_UNIQUE THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[HAS_REAL_FRECHET_DERIVATIVE_AT; TEXT_BASIS_1_LIFT] THEN
  FIRST_X_ASSUM(fun th ->
    MP_TAC(ONCE_REWRITE_RULE[th]
      (ASSUME `(lift o (f:real->real) o drop has_derivative f') (at (lift x))`))) THEN
  REWRITE_TAC[]);;

(* The derivative sequence of a smooth function of one real variable.       *)
let ns_pfs_dseq = new_definition
 `ns_pfs_dseq (f:real->real) k x =
    drop(iterated_partial (REPLICATE k 1) (lift o f o drop) (lift x))`;;

let NS_PF_SUM_DSEQ = prove
 (`!f:real->real.
     smooth_map_on (:real^1) (lift o f o drop)
     ==> ns_pfs_dseq f 0 = f /\
         (!k x. (ns_pfs_dseq f k has_real_derivative ns_pfs_dseq f (SUC k) x) (atreal x)) /\
         (!k. lift o ns_pfs_dseq f k o drop = iterated_partial (REPLICATE k 1) (lift o f o drop))`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `!k. lift o ns_pfs_dseq f k o drop = iterated_partial (REPLICATE k 1) (lift o f o drop)`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_pfs_dseq; LIFT_DROP]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_pfs_dseq; REPLICATE; iterated_partial; o_THM; LIFT_DROP];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`ns_pfs_dseq f k`; `x:real`] NS_PF_SUM_SMOOTH1_DERIV) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL; OPEN_UNIV] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[ns_pfs_dseq; REPLICATE; iterated_partial]);;

(* x^k phi_k(x) is bounded on x > 0 when f vanishes on [1, oo).               *)
let NS_PF_SUM_DSEQ_BOUND = prove
 (`!f:real->real.
     smooth_map_on (:real^1) (lift o f o drop) /\ (!s. &1 <= s ==> f s = &0)
     ==> !k. ?B. !x. &0 < x ==> abs(x pow k * ns_pfs_dseq f k x) <= B`,
  GEN_TAC THEN STRIP_TAC THEN GEN_TAC THEN
  ABBREV_TAC `g = iterated_partial (REPLICATE k 1) (lift o (f:real->real) o drop)` THEN
  SUBGOAL_THEN `smooth_map_on (:real^1) (g:real^1->real^1)` ASSUME_TAC THENL
   [EXPAND_TAC "g" THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL; OPEN_UNIV]; ALL_TAC] THEN
  SUBGOAL_THEN `bounded(IMAGE (g:real^1->real^1) (interval[lift(&0),lift(&1)]))` MP_TAC THENL
   [MATCH_MP_TAC COMPACT_IMP_BOUNDED THEN MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
    REWRITE_TAC[COMPACT_INTERVAL] THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `(:real^1)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON];
    ALL_TAC] THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `b:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `b:real` THEN X_GEN_TAC `x:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_pfs_dseq f k x = drop((g:real^1->real^1)(lift x))` SUBST1_TAC THENL
   [EXPAND_TAC "g" THEN REWRITE_TAC[ns_pfs_dseq]; ALL_TAC] THEN
  ASM_CASES_TAC `x <= &1` THENL
   [REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN SIMP_TAC[REAL_ABS_POS; REAL_POW_LE] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[ABS_DROP] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g:real^1->real^1)(lift x) = vec 0` SUBST1_TAC THENL
   [EXPAND_TAC "g" THEN MATCH_MP_TAC TEXT_ITERATED_PARTIAL_ZERO_OPEN THEN
    EXISTS_TAC `{y:real^1 | y$1 > &1}` THEN
    REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; IN_ELIM_THM; GSYM drop; LIFT_DROP] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `y:real^1` THEN DISCH_TAC THEN
    REWRITE_TAC[o_THM; GSYM LIFT_NUM; LIFT_EQ] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[DROP_VEC; REAL_MUL_RZERO; REAL_ABS_NUM] THEN ASM_REAL_ARITH_TAC]);;

(* The trivial derivative sequence 1, 0, 0, ... used for q itself.          *)
let NS_PF_SUM_ONESEQ = prove
 (`(!k x. ((\k x. if k = 0 then &1 else &0) k has_real_derivative
           (\k x. if k = 0 then &1 else &0) (SUC k) x) (atreal x)) /\
   (!k. ?B. !x. &0 < x ==> abs(x pow k * (\k x. if k = 0 then &1 else &0) k x) <= B)`,
  REWRITE_TAC[NOT_SUC] THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST];
    GEN_TAC THEN EXISTS_TAC `&1` THEN GEN_TAC THEN DISCH_TAC THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[real_pow; REAL_MUL_RID; REAL_MUL_RZERO] THEN
    REAL_ARITH_TAC]);;

(* (5.28): |d_z^a d_t^b q| <= C q^(1 - aD - b), a = number of 3s, b = number *)
(* of 4s in l (any 1 or 2 gives zero), D = 1/2 - h.                          *)
let NS_PF_SUM_QQ_DERIV = prove
 (`!h l. &0 < h /\ h < &1 / &2 /\ ALL (\i. 1 <= i /\ i <= 4) l
         ==> ?C. &0 <= C /\
                 !z:real^(3,1)finite_sum.
                   drop(sndcart z) < &1
                   ==> norm(iterated_partial l (\z. lift(ns_qq h z)) z) <=
                       C * ns_qq h z rpow (&1 - (&1 / &2 - h) * &(LENGTH(FILTER (\i. i = 3) l)) -
                                           &(LENGTH(FILTER (\i. i = 4) l)))`,
  REPEAT STRIP_TAC THEN MP_TAC NS_PF_SUM_ONESEQ THEN
  ABBREV_TAC `phi1 = \k:num x:real. if k = 0 then &1 else &0` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `phi1:num->real->real`] NS_PF_SUM_CLS_ITER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`l:num list`; `&1`; `ns_pfs_mono h phi1 (&1) (&1) 0 0 0`]) THEN
  ASM_REWRITE_TAC[NS_PF_SUM_CLS_MONO] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:real->real^(3,1)finite_sum->real` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_SUM_CLS_BOUND) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\z. lift(ns_qq h z)) = (\z:real^(3,1)finite_sum. lift(ns_pfs_mono h phi1 (&1) (&1) 0 0 0 (&1) z))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_pfs_mono] THEN EXPAND_TAC "phi1" THEN
    REWRITE_TAC[RPOW_POW; real_pow; REAL_POW_1; REAL_MUL_LID; REAL_MUL_RID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NORM_LIFT] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[REAL_LT_01]);;

(* Step 1 of Lemma 5.4: the cutoff derivative bounds, uniform in a > 0.      *)
let NS_PF_SUM_CHI_DERIV = prove
 (`!h (chi:real->real) l.
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (:real^1) (lift o chi o drop) /\
     (!s. &1 <= s ==> chi s = &0) /\ ALL (\i. 1 <= i /\ i <= 4) l
     ==> ?C. &0 <= C /\
             !a z:real^(3,1)finite_sum.
               &0 < a /\ drop(sndcart z) < &1
               ==> norm(iterated_partial l (\z. lift(chi(a * ns_qq h z))) z) <=
                   C * ns_qq h z rpow (--((&1 / &2 - h) * &(LENGTH(FILTER (\i. i = 3) l)) +
                                         &(LENGTH(FILTER (\i. i = 4) l))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `chi:real->real` NS_PF_SUM_DSEQ) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `chi:real->real` NS_PF_SUM_DSEQ_BOUND) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `ns_pfs_dseq chi`] NS_PF_SUM_CLS_ITER) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`l:num list`; `&0`; `ns_pfs_mono h (ns_pfs_dseq chi) (&1) (&0) 0 0 0`]) THEN
  ASM_REWRITE_TAC[NS_PF_SUM_CLS_MONO] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:real->real^(3,1)finite_sum->real` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_SUM_CLS_BOUND) THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`a:real`; `z:real^(3,1)finite_sum`] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(\z. lift((chi:real->real)(a * ns_qq h z))) =
                (\z:real^(3,1)finite_sum. lift(ns_pfs_mono h (ns_pfs_dseq chi) (&1) (&0) 0 0 0 a z))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_pfs_mono] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[RPOW_0; real_pow; REAL_MUL_LID; REAL_MUL_RID];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NORM_LIFT] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `C * ns_qq h z rpow (&0 - (&1 / &2 - h) * &(LENGTH(FILTER (\i. i = 3) l)) -
                                  &(LENGTH(FILTER (\i. i = 4) l)))` THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_EQ_IMP_LE THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

(* Convenient form for q <= 1: the loss is at most twice the order.          *)
let NS_PF_SUM_RPOW_COUNT_LE = prove
 (`!h l q. &0 < h /\ h < &1 / &2 /\ &0 < q /\ q <= &1
           ==> q rpow (--((&1 / &2 - h) * &(LENGTH(FILTER (\i. i = 3) l)) +
                         &(LENGTH(FILTER (\i. i = 4) l)))) <=
               q rpow (--(&2 * &(LENGTH(l:num list))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC RPOW_MONO_INV THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`\i:num. i = 3`; `l:num list`] LENGTH_FILTER) THEN
  MP_TAC(ISPECL [`\i:num. i = 4`; `l:num list`] LENGTH_FILTER) THEN
  REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
  MP_TAC(SPEC `LENGTH(FILTER (\i:num. i = 3) l)` REAL_POS) THEN
  MP_TAC(SPEC `LENGTH(FILTER (\i:num. i = 4) l)` REAL_POS) THEN
  SPEC_TAC(`&(LENGTH(FILTER (\i:num. i = 3) l))`,`u:real`) THEN
  SPEC_TAC(`&(LENGTH(FILTER (\i:num. i = 4) l))`,`v:real`) THEN
  SPEC_TAC(`&(LENGTH(l:num list))`,`w:real`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= (&1 / &2 + h) * u` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

print_string "NS_PF_SUM_F4_LOADED\n";;

(* ========================================================================= *)
(* Fragment f5: the generic cut sum (5.34) of increments j >= 1,             *)
(*   ns_pfs_cut h chi a X z = sum over {j >= 1 | a_j q < 1} of chi(a_j q) X_j, *)
(* its local finiteness, smoothness (also across q = q0 when 1/a_1 < q0),   *)
(* and the relation to ns_cutsum (stage 0 uncut).                           *)
(* ========================================================================= *)

let ns_pfs_cut = new_definition
 `ns_pfs_cut h (chi:real->real) (a:num->real) (X:num->real^(3,1)finite_sum->real^N) z =
    vsum {j | 1 <= j /\ a j * ns_qq h z < &1} (\j. chi(a j * ns_qq h z) % X j z)`;;

(* Open sets cut out by the scale (after NS_P55_OPEN_PREIMAGE/QQ_GT/QQ_LT of  *)
(* ns_p55_asm.ml).                                                            *)
let NS_PF_SUM_OPEN_PREIMAGE = prove
 (`!(f:real^(3,1)finite_sum->real^1) t.
     smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} f /\ open t
     ==> open {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ f z IN t}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^(3,1)finite_sum->real^1`;
                 `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`; `t:real^1->bool`]
         CONTINUOUS_OPEN_PREIMAGE) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON; NS_QSCALE_OPEN_TIME; IN_ELIM_THM]);;

let NS_PF_SUM_OPEN_QQ_GT = prove
 (`!h c. &0 < h /\ h < &1 / &2
         ==> open {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ c < ns_qq h z}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z:real^(3,1)finite_sum. lift(ns_qq h z)`; `{y:real^1 | y$1 > c}`]
         NS_PF_SUM_OPEN_PREIMAGE) THEN
  ASM_SIMP_TAC[NS_QQ_SMOOTH; OPEN_HALFSPACE_COMPONENT_GT; IN_ELIM_THM] THEN
  REWRITE_TAC[GSYM drop; LIFT_DROP; real_gt]);;

let NS_PF_SUM_OPEN_QQ_LT = prove
 (`!h c. &0 < h /\ h < &1 / &2
         ==> open {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ns_qq h z < c}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z:real^(3,1)finite_sum. lift(ns_qq h z)`; `{y:real^1 | y$1 < c}`]
         NS_PF_SUM_OPEN_PREIMAGE) THEN
  ASM_SIMP_TAC[NS_QQ_SMOOTH; OPEN_HALFSPACE_COMPONENT_LT; IN_ELIM_THM] THEN
  REWRITE_TAC[GSYM drop; LIFT_DROP]);;

let NS_PF_SUM_OPEN_DOMAIN = prove
 (`!h q0. &0 < h /\ h < &1 / &2 ==> open(ns_local_domain h q0)`,
  REWRITE_TAC[ns_local_domain] THEN SIMP_TAC[NS_PF_SUM_OPEN_QQ_LT]);;

let NS_PF_SUM_OPEN_QQ_BAND = prove
 (`!h c1 c2. &0 < h /\ h < &1 / &2
            ==> open {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ c1 < ns_qq h z /\
                                               ns_qq h z < c2}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ c1 < ns_qq h z /\ ns_qq h z < c2} =
    {z | drop(sndcart z) < &1 /\ c1 < ns_qq h z} INTER
    {z | drop(sndcart z) < &1 /\ ns_qq h z < c2}`
  SUBST1_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC OPEN_INTER THEN ASM_SIMP_TAC[NS_PF_SUM_OPEN_QQ_GT; NS_PF_SUM_OPEN_QQ_LT]);;

let NS_PF_SUM_DOMAIN_QQ = prove
 (`!h q0 (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ z IN ns_local_domain h q0
     ==> drop(sndcart z) < &1 /\ &0 < ns_qq h z /\ ns_qq h z < q0`,
  REWRITE_TAC[ns_local_domain; IN_ELIM_THM] THEN SIMP_TAC[NS_SIM_QQ_POS]);;

(* Smoothness of the cutoff factors chi(c q).                                *)
let NS_PF_SUM_CHIQ_SMOOTH = prove
 (`!h (chi:real->real) c.
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (:real^1) (lift o chi o drop)
     ==> smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1}
                       (\z. lift(chi(c * ns_qq h z)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`{z:real^(3,1)finite_sum | drop(sndcart z) < &1}`; `(:real^1)`;
                 `\z:real^(3,1)finite_sum. lift(c * ns_qq h z)`; `chi:real->real`]
         SMOOTH_MAP_ON_LIFT_COMPOSE_1D) THEN
  ASM_SIMP_TAC[LIFT_DROP; OPEN_UNIV; IN_UNIV; NS_QSCALE_OPEN_TIME] THEN
  DISCH_THEN MATCH_MP_TAC THEN MATCH_MP_TAC NS_SIM_SMOOTH_MUL THEN
  ASM_SIMP_TAC[NS_QSCALE_OPEN_TIME; SMOOTH_MAP_ON_CONST; NS_QQ_SMOOTH]);;

let NS_PF_SUM_CUT_TERM_SMOOTH = prove
 (`!h (chi:real->real) c s (Y:real^(3,1)finite_sum->real^N).
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (:real^1) (lift o chi o drop) /\
     open s /\ s SUBSET {z:real^(3,1)finite_sum | drop(sndcart z) < &1} /\ smooth_map_on s Y
     ==> smooth_map_on s (\z. chi(c * ns_qq h z) % Y z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\z:real^(3,1)finite_sum. chi(c * ns_qq h z) % (Y:real^(3,1)finite_sum->real^N) z) =
                (\z. drop(lift(chi(c * ns_qq h z))) % Y z)`
  SUBST1_TAC THENL [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
  EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
  ASM_SIMP_TAC[NS_PF_SUM_CHIQ_SMOOTH]);;

(* Local finiteness.                                                          *)
let NS_PF_SUM_CUT_FINITE = prove
 (`!h (chi:real->real) (a:num->real) (X:num->real^(3,1)finite_sum->real^N) n z.
     (!s. &1 <= s ==> chi s = &0) /\
     &0 < a 1 /\ (!j. &2 * a j <= a (SUC j)) /\ 1 <= n /\ inv(a n) < ns_qq h z
     ==> ns_pfs_cut h chi a X z = vsum(1..n) (\j. chi(a j * ns_qq h z) % X j z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfs_cut] THEN
  SUBGOAL_THEN `&0 < (a:num->real) n` ASSUME_TAC THENL
   [MP_TAC(SPEC `a:num->real` NS_PF_SUM_SCHED_POS) THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_qq h z` ASSUME_TAC THENL
   [TRANS_TAC REAL_LT_TRANS `inv((a:num->real) n)` THEN
    ASM_SIMP_TAC[REAL_LT_INV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 < (a:num->real) n * ns_qq h z` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&1`; `ns_qq h z`; `(a:num->real) n`] REAL_LT_LDIV_EQ) THEN
    ASM_REWRITE_TAC[real_div; REAL_MUL_LID] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_SUPERSET THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_NUMSEG] THEN X_GEN_TAC `j:num` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[GSYM NOT_LT] THEN DISCH_TAC THEN
    MP_TAC(SPEC `a:num->real` NS_PF_SUM_SCHED_MONO) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o SPECL [`n:num`; `j:num`]) THEN
    ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN DISCH_TAC THEN
    SUBGOAL_THEN `(a:num->real) n * ns_qq h z <= a j * ns_qq h z` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ASM_REAL_ARITH_TAC];
    REWRITE_TAC[IN_ELIM_THM; IN_NUMSEG] THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(chi:real->real)((a:num->real) j * ns_qq h z) = &0` SUBST1_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[REAL_NOT_LT];
      REWRITE_TAC[VECTOR_MUL_LZERO]]]);;

let NS_PF_SUM_CUT_LOCAL = prove
 (`!h (chi:real->real) (a:num->real) (X:num->real^(3,1)finite_sum->real^N) z0 N0.
     &0 < h /\ h < &1 / &2 /\ (!s. &1 <= s ==> chi s = &0) /\
     &0 < a 1 /\ (!j. &2 * a j <= a (SUC j)) /\ drop(sndcart z0) < &1
     ==> ?n. N0 <= n /\ 1 <= n /\
             !z. drop(sndcart z) < &1 /\ ns_qq h z0 / &2 < ns_qq h z
                 ==> ns_pfs_cut h chi a X z = vsum(1..n) (\j. chi(a j * ns_qq h z) % X j z)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_qq h z0` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_SIM_QQ_POS]; ALL_TAC] THEN
  MP_TAC(SPEC `a:num->real` NS_PF_SUM_SCHED_EXCEEDS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `&2 / ns_qq h z0`) THEN
  DISCH_THEN(X_CHOOSE_THEN `N:num` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `MAX N N0` THEN
  CONJ_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_SUM_CUT_FINITE THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&2 / ns_qq h z0 < (a:num->real)(MAX N N0)` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LTE_TRANS `ns_qq h z0 / &2` THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  MP_TAC(SPECL [`&2 / ns_qq h z0`; `(a:num->real)(MAX N N0)`] REAL_LT_INV2) THEN
  ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < &2`; REAL_INV_DIV]);;

(* ns_cutsum is stage 0 plus the generic cut sum.                            *)
let NS_PF_SUM_CUTSUM_EQ = prove
 (`!h (chi:real->real) (a:num->real) (X:num->real^(3,1)finite_sum->real^N) z.
     (!s. &1 <= s ==> chi s = &0)
     ==> ns_cutsum h chi a X z = X 0 z + ns_pfs_cut h chi a X z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_cutsum; ns_pfs_cut] THEN AP_TERM_TAC THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_SUPERSET THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    ASM_MESON_TAC[REAL_NOT_LT];
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `(chi:real->real)((a:num->real) j * ns_qq h z) = &0` SUBST1_TAC THENL
     [ASM_MESON_TAC[]; REWRITE_TAC[VECTOR_MUL_LZERO]]]);;

(* The cut sum vanishes where q > 1/a_1.                                      *)
let NS_PF_SUM_CUT_ZERO = prove
 (`!h (chi:real->real) (a:num->real) (X:num->real^(3,1)finite_sum->real^N) z.
     &0 < a 1 /\ (!j. &2 * a j <= a (SUC j)) /\ inv(a 1) < ns_qq h z
     ==> ns_pfs_cut h chi a X z = vec 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfs_cut] THEN
  SUBGOAL_THEN `{j | 1 <= j /\ (a:num->real) j * ns_qq h z < &1} = {}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; NOT_IN_EMPTY; DE_MORGAN_THM; REAL_NOT_LT] THEN
    X_GEN_TAC `j:num` THEN ASM_CASES_TAC `1 <= j` THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(a:num->real) 1 <= a j` ASSUME_TAC THENL
     [MP_TAC(SPEC `a:num->real` NS_PF_SUM_SCHED_MONO) THEN ASM_SIMP_TAC[LE_REFL];
      ALL_TAC] THEN
    SUBGOAL_THEN `&1 < (a:num->real) 1 * ns_qq h z` MP_TAC THENL
     [MP_TAC(SPECL [`&1`; `ns_qq h z`; `(a:num->real) 1`] REAL_LT_LDIV_EQ) THEN
      ASM_REWRITE_TAC[real_div; REAL_MUL_LID] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < ns_qq h z` ASSUME_TAC THENL
     [TRANS_TAC REAL_LT_TRANS `inv((a:num->real) 1)` THEN ASM_SIMP_TAC[REAL_LT_INV_EQ];
      ALL_TAC] THEN
    SUBGOAL_THEN `(a:num->real) 1 * ns_qq h z <= a j * ns_qq h z` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; REAL_ARITH_TAC];
    REWRITE_TAC[VSUM_CLAUSES]]);;

(* Smoothness of the cut sum: on the local domain, and on t < 1 when the     *)
(* first cutoff lives inside the domain (the added terms extend by zero      *)
(* across q = q0).                                                            *)
let NS_PF_SUM_CUT_SMOOTH = prove
 (`!h q0 (chi:real->real) (a:num->real) (X:num->real^(3,1)finite_sum->real^N).
     &0 < h /\ h < &1 / &2 /\
     smooth_map_on (:real^1) (lift o chi o drop) /\ (!s. &1 <= s ==> chi s = &0) /\
     &0 < a 1 /\ (!j. &2 * a j <= a (SUC j)) /\
     (!j. 1 <= j ==> smooth_map_on (ns_local_domain h q0) (X j))
     ==> smooth_map_on (ns_local_domain h q0) (ns_pfs_cut h chi a X) /\
         (inv(a 1) < q0
          ==> smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1}
                            (ns_pfs_cut h chi a X))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!z0. z0 IN ns_local_domain h q0
         ==> ?t. open t /\ z0 IN t /\ t SUBSET ns_local_domain h q0 /\
                 smooth_map_on t (ns_pfs_cut h chi a (X:num->real^(3,1)finite_sum->real^N))`
  ASSUME_TAC THENL
   [X_GEN_TAC `z0:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`h:real`; `q0:real`; `z0:real^(3,1)finite_sum`] NS_PF_SUM_DOMAIN_QQ) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real`; `chi:real->real`; `a:num->real`;
                   `X:num->real^(3,1)finite_sum->real^N`; `z0:real^(3,1)finite_sum`; `0`]
           NS_PF_SUM_CUT_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ns_qq h z0 / &2 < ns_qq h z /\
                                         ns_qq h z < q0}` THEN
    ASM_SIMP_TAC[NS_PF_SUM_OPEN_QQ_BAND; IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [REWRITE_TAC[SUBSET; IN_ELIM_THM; ns_local_domain] THEN MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `\z. vsum(1..n) (\j. (chi:real->real)((a:num->real) j * ns_qq h z) %
                                   (X:num->real^(3,1)finite_sum->real^N) j z)` THEN
    ASM_SIMP_TAC[NS_PF_SUM_OPEN_QQ_BAND; IN_ELIM_THM] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN
    ASM_SIMP_TAC[NS_PF_SUM_OPEN_QQ_BAND; FINITE_NUMSEG; IN_NUMSEG] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    MATCH_MP_TAC NS_PF_SUM_CUT_TERM_SMOOTH THEN
    ASM_SIMP_TAC[NS_PF_SUM_OPEN_QQ_BAND] THEN
    CONJ_TAC THENL [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_local_domain h q0` THEN
    ASM_SIMP_TAC[] THEN REWRITE_TAC[SUBSET; IN_ELIM_THM; ns_local_domain] THEN MESON_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_QSCALE_SMOOTH_LOCAL THEN ASM_SIMP_TAC[NS_PF_SUM_OPEN_DOMAIN]; ALL_TAC] THEN
  DISCH_TAC THEN MATCH_MP_TAC NS_QSCALE_SMOOTH_LOCAL THEN
  REWRITE_TAC[NS_QSCALE_OPEN_TIME] THEN
  X_GEN_TAC `z0:real^(3,1)finite_sum` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  ASM_CASES_TAC `ns_qq h z0 < q0` THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `z0:real^(3,1)finite_sum`) THEN
    ASM_REWRITE_TAC[ns_local_domain; IN_ELIM_THM] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `t:real^(3,1)finite_sum->bool` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `t SUBSET {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ns_qq h z < q0}` THEN
    SET_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ inv((a:num->real) 1) < ns_qq h z}` THEN
  ASM_SIMP_TAC[NS_PF_SUM_OPEN_QQ_GT; IN_ELIM_THM] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN EXISTS_TAC `\z:real^(3,1)finite_sum. vec 0:real^N` THEN
  ASM_SIMP_TAC[NS_PF_SUM_OPEN_QQ_GT; IN_ELIM_THM; SMOOTH_MAP_ON_CONST] THEN
  REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_PF_SUM_CUT_ZERO THEN
  ASM_REWRITE_TAC[]);;

print_string "NS_PF_SUM_F5_LOADED\n";;

(* ========================================================================= *)
(* Fragment f6: Steps 1-2 of the proof of Lemma 5.4.  Pointwise jet bounds  *)
(* of the cut terms chi(a q) X_j, uniform in a; the thresholds T_j making    *)
(* every derivative of order <= j of the j-th cut term at most              *)
(*   2^(-j) q^(g_j/2 - L(m)),   L(m) = sum(0..m) |ell| + 2m,                *)
(* on its support (5.37); the tail estimate (5.35) for every schedule        *)
(* a_j >= T_j, a_(j+1) >= 2 a_j.                                             *)
(* ========================================================================= *)

let NS_PF_SUM_DIM4 = prove
 (`dimindex(:(3,1)finite_sum) = 4`,
  REWRITE_TAC[TEXT_DIMINDEX_SPACETIME; DIMINDEX_3] THEN ARITH_TAC);;

let ns_pfs_loss = new_definition
 `ns_pfs_loss (ell:num->real) m = sum(0..m) (\i. abs(ell i)) + &2 * &m`;;

let NS_PF_SUM_LOSS_MONO = prove
 (`!(ell:num->real) m n. m <= n ==> &0 <= ns_pfs_loss ell m /\ ns_pfs_loss ell m <= ns_pfs_loss ell n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_pfs_loss] THEN
  MP_TAC(SPECL [`ell:num->real`; `m:num`; `n:num`] NS_PF_SUM_ELL_SUM_MONO) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `m:num <= n` THEN REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
  MP_TAC(SPEC `m:num` REAL_POS) THEN REAL_ARITH_TAC);;

let NS_PF_SUM_GEOM = prove
 (`!J n. sum(J + 1..n) (\j. inv(&2) pow j) <= inv(&2) pow J`,
  REPEAT GEN_TAC THEN ASM_CASES_TAC `n:num < J + 1` THENL
   [ASM_SIMP_TAC[SUM_TRIV_NUMSEG; GSYM NOT_LE] THEN
    MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `?d. (n:num) = J + d` (X_CHOOSE_THEN `d:num` SUBST1_TAC) THENL
   [EXISTS_TAC `n - J:num` THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!d. sum((J:num) + 1..J + d) (\j. inv(&2) pow j) = inv(&2) pow J - inv(&2) pow (J + d)`
   (fun th -> REWRITE_TAC[th]) THENL
   [INDUCT_TAC THENL
     [REWRITE_TAC[ADD_CLAUSES; REAL_SUB_REFL] THEN
      MATCH_MP_TAC SUM_TRIV_NUMSEG THEN ARITH_TAC;
      ASM_REWRITE_TAC[ADD_CLAUSES; SUM_CLAUSES_NUMSEG; ARITH_RULE `J + 1 <= SUC(J + d)`] THEN
      REWRITE_TAC[real_pow] THEN REAL_ARITH_TAC];
    MATCH_MP_TAC(REAL_ARITH `&0 <= y ==> x - y <= x`) THEN
    MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC]);;

(* Minimum of finitely many deltas over 0..n.                                *)
let NS_PF_SUM_DELTA_MIN0 = prove
 (`!(P:num->real->bool) n.
      (!m d d'. P m d /\ &0 < d' /\ d' <= d ==> P m d') /\
      (!m. m <= n ==> ?d. &0 < d /\ P m d)
      ==> ?d. &0 < d /\ !m. m <= n ==> P m d`,
  GEN_TAC THEN INDUCT_TAC THENL
   [REWRITE_TAC[LE] THEN MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "M") (LABEL_TAC "E")) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "E" MATCH_MP_TAC THEN ASM_ARITH_TAC;
    DISCH_THEN(X_CHOOSE_THEN `d1:real` STRIP_ASSUME_TAC)] THEN
  USE_THEN "E" (MP_TAC o SPEC `SUC n`) THEN REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `d2:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `min d1 d2` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
  X_GEN_TAC `m:num` THEN DISCH_TAC THEN USE_THEN "M" MATCH_MP_TAC THEN
  ASM_CASES_TAC `m = SUC n` THENL
   [EXISTS_TAC `d2:real` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN REAL_ARITH_TAC;
    EXISTS_TAC `d1:real` THEN ASM_REWRITE_TAC[REAL_LT_MIN] THEN
    CONJ_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; REAL_ARITH_TAC]]);;

(* Step 1: the jets of chi(a q) up to order m, uniformly in a > 0.            *)
let NS_PF_SUM_CHI_JET = prove
 (`!h q0 (chi:real->real).
     &0 < h /\ h < &1 / &2 /\ q0 <= &1 /\
     smooth_map_on (:real^1) (lift o chi o drop) /\ (!s. &1 <= s ==> chi s = &0)
     ==> !m. ?C. &0 <= C /\
                 !a z. &0 < a /\ z IN ns_local_domain h q0
                       ==> ns_jet_bound m {z} (\z. lift(chi(a * ns_qq h z)))
                                        (C * ns_qq h z rpow (--(&2 * &m)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `m:num` THEN
  SUBGOAL_THEN
   `!l. ALL (\i. 1 <= i /\ i <= 4) l
        ==> ?C. &0 <= C /\
                !a z. &0 < a /\ drop(sndcart z) < &1 /\ ns_qq h z <= &1
                      ==> norm(iterated_partial l (\z. lift((chi:real->real)(a * ns_qq h z))) z) <=
                          C * ns_qq h z rpow (--(&2 * &(LENGTH l)))`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`h:real`; `chi:real->real`; `l:num list`] NS_PF_SUM_CHI_DERIV) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS
     `C * ns_qq h z rpow (--((&1 / &2 - h) * &(LENGTH(FILTER (\i. i = 3) l)) +
                           &(LENGTH(FILTER (\i. i = 4) l))))` THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_SUM_RPOW_COUNT_LE THEN ASM_SIMP_TAC[NS_SIM_QQ_POS];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cf:(num)list->real` (LABEL_TAC "B")) THEN
  MP_TAC(ISPECL [`Cf:(num)list->real`; `4`; `m:num`] NS_PF_SUM_LISTS_MAX) THEN
  DISCH_THEN(X_CHOOSE_THEN `E:real` (LABEL_TAC "E")) THEN
  EXISTS_TAC `abs E` THEN REWRITE_TAC[REAL_ABS_POS] THEN
  MAP_EVERY X_GEN_TAC [`a:real`; `z:real^(3,1)finite_sum`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `q0:real`; `z:real^(3,1)finite_sum`] NS_PF_SUM_DOMAIN_QQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_jet_bound; IN_SING; NS_PF_SUM_DIM4] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `y:real^(3,1)finite_sum`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  USE_THEN "B" (MP_TAC o SPEC `l:num list`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPECL [`a:real`; `z:real^(3,1)finite_sum`])) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE] THEN
  CONJ_TAC THENL
   [USE_THEN "E" (MP_TAC o SPEC `l:num list`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
    MATCH_MP_TAC RPOW_MONO_INV THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `LENGTH(l:num list) <= m` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN REAL_ARITH_TAC]);;

(* The jets of the j-th cut term at a point, uniformly in a > 0.             *)
let NS_PF_SUM_TERM_JET = prove
 (`!h q0 (chi:real->real) (X:num->real^(3,1)finite_sum->real^N) g (ell:num->real) j.
     &0 < h /\ h < &1 / &2 /\ q0 <= &1 /\
     smooth_map_on (:real^1) (lift o chi o drop) /\ (!s. &1 <= s ==> chi s = &0) /\
     smooth_map_on (ns_local_domain h q0) (X j) /\
     (!l. ALL (\i. 1 <= i /\ i <= 4) l
          ==> ?C b. !z. z IN ns_local_domain h q0
                        ==> norm(iterated_partial l (X j) z) <=
                            C * (&1 + abs(log(ns_qq h z))) pow b *
                            ns_qq h z rpow (g - ell(LENGTH l)))
     ==> !m. ?K b. &0 <= K /\
                   !a z. &0 < a /\ z IN ns_local_domain h q0
                         ==> ns_jet_bound m {z} (\z. chi(a * ns_qq h z) % X j z)
                               (K * (&1 + abs(log(ns_qq h z))) pow b *
                                ns_qq h z rpow (g - ns_pfs_loss ell m))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `m:num` THEN
  MP_TAC(SPECL [`h:real`; `q0:real`; `chi:real->real`] NS_PF_SUM_CHI_JET) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cc:real` STRIP_ASSUME_TAC o SPEC `m:num`) THEN
  MP_TAC(ISPECL [`(X:num->real^(3,1)finite_sum->real^N) j`; `ns_qq h`;
                 `ns_local_domain h q0`; `g:real`; `ell:num->real`] NS_PF_SUM_WJET) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(SPECL [`h:real`; `q0:real`; `z:real^(3,1)finite_sum`] NS_PF_SUM_DOMAIN_QQ) THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ASM_REWRITE_TAC[NS_PF_SUM_DIM4]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `m:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`&2 pow m * Cc * C`; `b:num`] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN SIMP_TAC[REAL_POW_LE; REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:real`; `z:real^(3,1)finite_sum`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `q0:real`; `z:real^(3,1)finite_sum`] NS_PF_SUM_DOMAIN_QQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(\z. (chi:real->real)(a * ns_qq h z) % (X:num->real^(3,1)finite_sum->real^N) j z) =
    (\z. drop(lift(chi(a * ns_qq h z))) % X j z)`
  SUBST1_TAC THENL [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC NS_JET_BOUND_LE THEN
  EXISTS_TAC `&2 pow m * (Cc * ns_qq h z rpow (--(&2 * &m))) *
              (C * (&1 + abs(log(ns_qq h z))) pow b *
               ns_qq h z rpow (g - sum(0..m) (\i. abs((ell:num->real) i))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SUM_JET_MUL_SUB THEN EXISTS_TAC `ns_local_domain h q0` THEN
    ASM_SIMP_TAC[NS_PF_SUM_OPEN_DOMAIN; SING_SUBSET; ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
    ASM_SIMP_TAC[NS_PF_SUM_CHIQ_SMOOTH] THEN
    REWRITE_TAC[SUBSET; ns_local_domain; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_EQ_IMP_LE THEN
  REWRITE_TAC[ns_pfs_loss] THEN
  SUBGOAL_THEN
   `ns_qq h z rpow (g - (sum(0..m) (\i. abs((ell:num->real) i)) + &2 * &m)) =
    ns_qq h z rpow (--(&2 * &m)) * ns_qq h z rpow (g - sum(0..m) (\i. abs(ell i)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REAL_ARITH_TAC);;

(* Step 2, (5.37): thresholds Tl j such that every derivative of order       *)
(* <= j of the j-th cut term is at most 2^(-j) q^(g_j/2 - L) where cut.      *)
let NS_PF_SUM_THRESHOLD = prove
 (`!h q0 (chi:real->real) (X:num->real^(3,1)finite_sum->real^N) (g:num->real) (ell:num->real).
     &0 < h /\ h < &1 / &2 /\ q0 <= &1 /\
     smooth_map_on (:real^1) (lift o chi o drop) /\ (!s. &1 <= s ==> chi s = &0) /\
     (!j. 1 <= j ==> &0 < g j) /\
     (!j. 1 <= j ==> smooth_map_on (ns_local_domain h q0) (X j)) /\
     (!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 4) l
            ==> ?C b. !z. z IN ns_local_domain h q0
                          ==> norm(iterated_partial l (X j) z) <=
                              C * (&1 + abs(log(ns_qq h z))) pow b *
                              ns_qq h z rpow (g j - ell(LENGTH l)))
     ==> ?Tl. !j a z l. 1 <= j /\ Tl j <= a /\ &0 < a /\ z IN ns_local_domain h q0 /\
                        a * ns_qq h z <= &1 /\
                        ALL (\i. 1 <= i /\ i <= 4) l /\ LENGTH l <= j
                        ==> norm(iterated_partial l (\z. chi(a * ns_qq h z) % X j z) z) <=
                            inv(&2) pow j *
                            ns_qq h z rpow (g j / &2 - ns_pfs_loss ell (LENGTH l))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. 1 <= j
        ==> ?d. &0 < d /\
                !m. m <= j
                    ==> !a z. &0 < a /\ z IN ns_local_domain h q0 /\ ns_qq h z <= d
                              ==> ns_jet_bound m {z}
                                    (\z. (chi:real->real)(a * ns_qq h z) %
                                         (X:num->real^(3,1)finite_sum->real^N) j z)
                                    (inv(&2) pow j *
                                     ns_qq h z rpow (g j / &2 - ns_pfs_loss ell m))`
  MP_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MATCH_MP_TAC NS_PF_SUM_DELTA_MIN0 THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    X_GEN_TAC `m:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:real`; `q0:real`; `chi:real->real`; `X:num->real^(3,1)finite_sum->real^N`;
                   `(g:num->real) j`; `ell:num->real`; `j:num`] NS_PF_SUM_TERM_JET) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `K:real` (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC) o
               SPEC `m:num`) THEN
    MP_TAC(SPECL [`K:real`; `b:num`; `(g:num->real) j / &2`; `inv(&2) pow j`]
           NS_PF_SUM_SMALL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `d:real` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MAP_EVERY X_GEN_TAC [`a:real`; `z:real^(3,1)finite_sum`] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`h:real`; `q0:real`; `z:real^(3,1)finite_sum`] NS_PF_SUM_DOMAIN_QQ) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC NS_JET_BOUND_LE THEN
    EXISTS_TAC `K * (&1 + abs(log(ns_qq h z))) pow b *
                ns_qq h z rpow ((g:num->real) j - ns_pfs_loss ell m)` THEN
    ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN
     `ns_qq h z rpow ((g:num->real) j - ns_pfs_loss ell m) =
      ns_qq h z rpow (g j / &2) * ns_qq h z rpow (g j / &2 - ns_pfs_loss ell m)`
    SUBST1_TAC THENL
     [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `K * L * q * r = (K * L * q) * r`] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `dd:num->real` (LABEL_TAC "D")) THEN
  EXISTS_TAC `\j. inv((dd:num->real) j)` THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `a:real`; `z:real^(3,1)finite_sum`; `l:num list`] THEN
  REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "D" (MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `LENGTH(l:num list)`)) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPECL [`a:real`; `z:real^(3,1)finite_sum`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`h:real`; `q0:real`; `z:real^(3,1)finite_sum`] NS_PF_SUM_DOMAIN_QQ) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS `inv(a:real)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RCANCEL_IMP THEN EXISTS_TAC `a:real` THEN
      ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ] THEN ASM_REAL_ARITH_TAC;
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[REAL_LT_INV_EQ]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_jet_bound; IN_SING; NS_PF_SUM_DIM4] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[LE_REFL]);;

print_string "NS_PF_SUM_F6_LOADED\n";;

(* ========================================================================= *)
(* Fragment f7: the tail estimate (5.35): for a schedule above the          *)
(* thresholds, where q < 1/(2 a_J) the first J cutoffs equal one and every  *)
(* derivative of order <= J + 1 of the tail is at most                      *)
(*   2^(-J) q^(g_(J+1)/2 - L(m)).                                            *)
(* ========================================================================= *)

(* Where q < 1/(2 a_J), the cutoffs chi(a_j q), 1 <= j <= J, equal one.      *)
let NS_PF_SUM_CHI_ONE = prove
 (`!h (chi:real->real) (a:num->real) J j z.
     (!s. s <= &1 / &2 ==> chi s = &1) /\
     &0 < a 1 /\ (!j. &2 * a j <= a (SUC j)) /\ 1 <= j /\ j <= J /\
     &0 < ns_qq h z /\ ns_qq h z < inv(&2 * a J)
     ==> chi(a j * ns_qq h z) = &1`,
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  SUBGOAL_THEN `&0 < (a:num->real) J /\ &0 < a j /\ a j <= a J` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `a:num->real` NS_PF_SUM_SCHED_POS) THEN
    MP_TAC(SPEC `a:num->real` NS_PF_SUM_SCHED_MONO) THEN
    ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
    REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(a:num->real) J * ns_qq h z` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `(a:num->real) J * ns_qq h z <= a J * inv(&2 * a J)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `y = &1 / &2 ==> x <= y ==> x <= &1 / &2`) THEN
  UNDISCH_TAC `&0 < (a:num->real) J` THEN CONV_TAC REAL_FIELD);;

(* A cut term vanishes near points where a q > 1.                             *)
let NS_PF_SUM_TERM_VANISH = prove
 (`!h (chi:real->real) c (Y:real^(3,1)finite_sum->real^N) l z.
     &0 < h /\ h < &1 / &2 /\ (!s. &1 <= s ==> chi s = &0) /\ &0 < c /\
     drop(sndcart z) < &1 /\ &1 < c * ns_qq h z
     ==> iterated_partial l (\z. chi(c * ns_qq h z) % Y z) z = vec 0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC TEXT_ITERATED_PARTIAL_ZERO_OPEN THEN
  EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ inv c < ns_qq h z}` THEN
  ASM_SIMP_TAC[NS_PF_SUM_OPEN_QQ_GT; IN_ELIM_THM] THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_LDIV_EQ; GSYM real_div; REAL_ARITH `&1 / c = inv c`] THEN
    MATCH_MP_TAC REAL_LT_LCANCEL_IMP THEN EXISTS_TAC `c:real` THEN
    ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  X_GEN_TAC `y:real^(3,1)finite_sum` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(chi:real->real)(c * ns_qq h y) = &0` SUBST1_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    SUBGOAL_THEN `c * inv c <= c * ns_qq h y` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      ASM_SIMP_TAC[REAL_MUL_RINV; REAL_LT_IMP_NZ]];
    REWRITE_TAC[VECTOR_MUL_LZERO]]);;

(* On the band near a point, the tail is a finite sum over J+1..n.            *)
let NS_PF_SUM_TAIL_LOCAL = prove
 (`!h (chi:real->real) (a:num->real) (X:num->real^(3,1)finite_sum->real^N) J z0.
     &0 < h /\ h < &1 / &2 /\
     (!s. s <= &1 / &2 ==> chi s = &1) /\ (!s. &1 <= s ==> chi s = &0) /\
     &0 < a 1 /\ (!j. &2 * a j <= a (SUC j)) /\ 1 <= J /\
     drop(sndcart z0) < &1
     ==> ?n. J <= n /\
             !z. drop(sndcart z) < &1 /\ ns_qq h z0 / &2 < ns_qq h z /\
                 ns_qq h z < inv(&2 * a J)
                 ==> ns_pfs_cut h chi a X z - vsum(1..J) (\j. X j z) =
                     vsum(J + 1..n) (\j. chi(a j * ns_qq h z) % X j z)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `chi:real->real`; `a:num->real`;
                 `X:num->real^(3,1)finite_sum->real^N`; `z0:real^(3,1)finite_sum`; `J:num`]
         NS_PF_SUM_CUT_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN
  STRIP_TAC THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `&0 < ns_qq h z` ASSUME_TAC THENL [ASM_SIMP_TAC[NS_SIM_QQ_POS]; ALL_TAC] THEN
  SUBGOAL_THEN `(n:num) = J + (n - J)` SUBST1_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SIMP_TAC[VSUM_ADD_SPLIT; ARITH_RULE `1 <= J + 1`] THEN
  MATCH_MP_TAC(VECTOR_ARITH `x:real^N = y ==> (x + z) - y = z`) THEN
  MATCH_MP_TAC VSUM_EQ_NUMSEG THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  BETA_TAC THEN
  SUBGOAL_THEN `(chi:real->real)((a:num->real) j * ns_qq h z) = &1` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_SUM_CHI_ONE THEN EXISTS_TAC `J:num` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[VECTOR_MUL_LID]]);;

let NS_PF_SUM_GAIN_SUM = prove
 (`!(g:num->real) q L J n.
     (!i j. 1 <= i /\ i <= j ==> g i <= g j) /\ &0 < q /\ q <= &1
     ==> sum(J + 1..n) (\j. inv(&2) pow j * q rpow (g j / &2 - L)) <=
         inv(&2) pow J * q rpow (g(SUC J) / &2 - L)`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `sum(J + 1..n) (\j. inv(&2) pow j) * q rpow (g(SUC J) / &2 - L)` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM SUM_RMUL] THEN MATCH_MP_TAC SUM_LE_NUMSEG THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC RPOW_MONO_INV THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> a / &2 - L <= b / &2 - L`) THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NS_PF_SUM_GEOM] THEN
    ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE]]);;

(* (5.35).                                                                    *)
let NS_PF_SUM_TAIL = prove
 (`!h q0 (chi:real->real) (X:num->real^(3,1)finite_sum->real^N) (g:num->real)
    (ell:num->real) Tl (a:num->real).
     &0 < h /\ h < &1 / &2 /\ q0 <= &1 /\
     smooth_map_on (:real^1) (lift o chi o drop) /\
     (!s. s <= &1 / &2 ==> chi s = &1) /\ (!s. &1 <= s ==> chi s = &0) /\
     (!i j. 1 <= i /\ i <= j ==> g i <= g j) /\
     (!j. 1 <= j ==> smooth_map_on (ns_local_domain h q0) (X j)) /\
     (!j a z l. 1 <= j /\ Tl j <= a /\ &0 < a /\ z IN ns_local_domain h q0 /\
                a * ns_qq h z <= &1 /\ ALL (\i. 1 <= i /\ i <= 4) l /\ LENGTH l <= j
                ==> norm(iterated_partial l (\z. chi(a * ns_qq h z) % X j z) z) <=
                    inv(&2) pow j * ns_qq h z rpow (g j / &2 - ns_pfs_loss ell (LENGTH l))) /\
     (!j. 1 <= j ==> Tl j <= a j) /\ &0 < a 1 /\ (!j. &2 * a j <= a (SUC j))
     ==> !J l z. 1 <= J /\ ALL (\i. 1 <= i /\ i <= 4) l /\ LENGTH l <= J + 1 /\
                 z IN ns_local_domain h q0 /\ ns_qq h z < inv(&2 * a J)
                 ==> norm(iterated_partial l
                            (\z. ns_pfs_cut h chi a X z - vsum(1..J) (\j. X j z)) z) <=
                     inv(&2) pow J *
                     ns_qq h z rpow (g(SUC J) / &2 - ns_pfs_loss ell (LENGTH l))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "TH") STRIP_ASSUME_TAC) THEN
  MAP_EVERY X_GEN_TAC [`J:num`; `l:num list`; `z0:real^(3,1)finite_sum`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `q0:real`; `z0:real^(3,1)finite_sum`] NS_PF_SUM_DOMAIN_QQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `chi:real->real`; `a:num->real`;
                 `X:num->real^(3,1)finite_sum->real^N`; `J:num`; `z0:real^(3,1)finite_sum`]
         NS_PF_SUM_TAIL_LOCAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC
   `V = {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ns_qq h z0 / &2 < ns_qq h z /\
                                  ns_qq h z < min q0 (inv(&2 * (a:num->real) J))}` THEN
  SUBGOAL_THEN `open(V:real^(3,1)finite_sum->bool) /\ z0 IN V /\
                V SUBSET ns_local_domain h q0 /\
                V SUBSET {z:real^(3,1)finite_sum | drop(sndcart z) < &1}`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_SUM_OPEN_QQ_BAND THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_ELIM_THM; REAL_LT_MIN] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 < ns_qq h z0` THEN REAL_ARITH_TAC;
      REWRITE_TAC[SUBSET; IN_ELIM_THM; ns_local_domain; REAL_LT_MIN] THEN MESON_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `iterated_partial l (\z. ns_pfs_cut h chi a X z - vsum(1..J) (\j. (X:num->real^(3,1)finite_sum->real^N) j z)) z0 =
    iterated_partial l (\z. vsum(J + 1..n) (\j. chi((a:num->real) j * ns_qq h z) % X j z)) z0`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN
    EXISTS_TAC `V:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:real^(3,1)finite_sum` THEN EXPAND_TAC "V" THEN
    REWRITE_TAC[IN_ELIM_THM; REAL_LT_MIN] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_jet_bound (LENGTH(l:num list)) {z0}
      (\z. vsum(J + 1..n) (\j. (chi:real->real)((a:num->real) j * ns_qq h z) %
                               (X:num->real^(3,1)finite_sum->real^N) j z))
      (sum(J + 1..n) (\j. inv(&2) pow j *
                          ns_qq h z0 rpow (g j / &2 - ns_pfs_loss ell (LENGTH l))))`
  MP_TAC THENL
   [MATCH_MP_TAC NS_PF_SUM_JET_VSUM_SUB THEN EXISTS_TAC `V:real^(3,1)finite_sum->bool` THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; SING_SUBSET; IN_NUMSEG] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_SUM_CUT_TERM_SMOOTH THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_local_domain h q0` THEN
      ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[ns_jet_bound; IN_SING; NS_PF_SUM_DIM4] THEN
    MAP_EVERY X_GEN_TAC [`l':num list`; `y:real^(3,1)finite_sum`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    SUBGOAL_THEN `&0 < (a:num->real) j` ASSUME_TAC THENL
     [MP_TAC(SPEC `a:num->real` NS_PF_SUM_SCHED_POS) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `(a:num->real) j * ns_qq h z0 <= &1` THENL
     [TRANS_TAC REAL_LE_TRANS
       `inv(&2) pow j * ns_qq h z0 rpow (g j / &2 - ns_pfs_loss ell (LENGTH(l':num list)))` THEN
      CONJ_TAC THENL
       [USE_THEN "TH" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THENL
         [ASM_ARITH_TAC;
          FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC;
          ASM_ARITH_TAC];
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC RPOW_MONO_INV THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `a <= b ==> g - b <= g - a`) THEN
      MP_TAC(SPECL [`ell:num->real`; `LENGTH(l':num list)`; `LENGTH(l:num list)`]
             NS_PF_SUM_LOSS_MONO) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `iterated_partial l' (\z. (chi:real->real)((a:num->real) j * ns_qq h z) %
                               (X:num->real^(3,1)finite_sum->real^N) j z) z0 = vec 0`
    SUBST1_TAC THENL
     [MATCH_MP_TAC NS_PF_SUM_TERM_VANISH THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[NORM_0] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[ns_jet_bound; IN_SING; NS_PF_SUM_DIM4] THEN
  DISCH_THEN(MP_TAC o SPECL [`l:num list`; `z0:real^(3,1)finite_sum`]) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  MATCH_MP_TAC NS_PF_SUM_GAIN_SUM THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ns_qq h z0 < q0` THEN UNDISCH_TAC `q0 <= &1` THEN REAL_ARITH_TAC);;

print_string "NS_PF_SUM_F7_LOADED\n";;

(* ========================================================================= *)
(* Fragment f8: cut sums of azimuthal divergence-free fields stay azimuthal *)
(* and divergence-free (chi(a q) depends on (z, t) only and B_j$3 = 0), and  *)
(* jets bounded on compact q-ranges pass to the cut sums (only finitely many *)
(* cut terms there).                                                          *)
(* ========================================================================= *)

let NS_PF_SUM_CHIQ_PD12 = prove
 (`!h (chi:real->real) c (z:real^(3,1)finite_sum) i.
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (:real^1) (lift o chi o drop) /\
     drop(sndcart z) < &1 /\ (i = 1 \/ i = 2)
     ==> partial_derivative i (\z. lift(chi(c * ns_qq h z))) z = vec 0`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MP_TAC(SPEC `chi:real->real` NS_PF_SUM_DSEQ) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\z. lift((chi:real->real)(c * ns_qq h z))) =
                (\z:real^(3,1)finite_sum. lift(ns_pfs_mono h (ns_pfs_dseq chi) (&1) (&0) 0 0 0 c z))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_pfs_mono] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[RPOW_0; real_pow; REAL_MUL_LID; REAL_MUL_RID];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_SUM_MONO_PD12 THEN ASM_REWRITE_TAC[]);;

(* div of a cut term of an azimuthal divergence-free field.                   *)
let NS_PF_SUM_DIV_TERM = prove
 (`!h (chi:real->real) c s (B:real^(3,1)finite_sum->real^3) z.
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (:real^1) (lift o chi o drop) /\
     open s /\ s SUBSET {z:real^(3,1)finite_sum | drop(sndcart z) < &1} /\
     smooth_map_on s B /\ z IN s /\ B z$3 = &0 /\ ns_div B z = &0
     ==> ns_div (\z. chi(c * ns_qq h z) % B z) z = &0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `drop(sndcart(z:real^(3,1)finite_sum)) < &1` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on s (\z. lift((chi:real->real)(c * ns_qq h z)))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
    ASM_SIMP_TAC[NS_PF_SUM_CHIQ_SMOOTH];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\z. (chi:real->real)(c * ns_qq h z) % (B:real^(3,1)finite_sum->real^3) z) =
                (\z. drop(lift(chi(c * ns_qq h z))) % B z)`
  SUBST1_TAC THENL [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
  UNDISCH_TAC `ns_div (B:real^(3,1)finite_sum->real^3) z = &0` THEN
  REWRITE_TAC[ns_div; SUM_3] THEN
  MP_TAC(ISPECL [`s:real^(3,1)finite_sum->bool`; `\z. lift((chi:real->real)(c * ns_qq h z))`;
                 `B:real^(3,1)finite_sum->real^3`] NS_JET_PARTIAL_MUL_OPEN) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(K ALL_TAC) THEN
  ASM_SIMP_TAC[NS_PF_SUM_CHIQ_PD12; DROP_VEC; VECTOR_ADD_COMPONENT;
               VECTOR_MUL_COMPONENT; REAL_MUL_LZERO; REAL_ADD_RID; LIFT_DROP] THEN
  REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID] THEN
  REWRITE_TAC[GSYM REAL_ADD_LDISTRIB] THEN SIMP_TAC[REAL_MUL_RZERO]);;

let NS_PF_SUM_DIV_VSUM = prove
 (`!(FF:num->real^(3,1)finite_sum->real^3) n z.
     (!j. j IN 1..n ==> FF j differentiable at z)
     ==> ns_div (\z. vsum(1..n) (\j. FF j z)) z = sum(1..n) (\j. ns_div (FF j) z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_div] THEN
  SUBGOAL_THEN
   `!i. partial_derivative i (\z. vsum(1..n) (\j. (FF:num->real^(3,1)finite_sum->real^3) j z)) z =
        vsum(1..n) (\j. partial_derivative i (FF j) z)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MP_TAC(ISPECL [`i:num`; `FF:num->real^(3,1)finite_sum->real^3`;
                                `1..n`; `z:real^(3,1)finite_sum`] PARTIAL_DERIVATIVE_VSUM) THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG];
    ALL_TAC] THEN
  REWRITE_TAC[VSUM_COMPONENT] THEN GEN_REWRITE_TAC LAND_CONV [SUM_SWAP_NUMSEG] THEN
  REWRITE_TAC[]);;

(* The cut sum of azimuthal fields is azimuthal (pointwise, where q > 0).      *)
let NS_PF_SUM_CUT_AZI = prove
 (`!h (chi:real->real) (a:num->real) (B:num->real^(3,1)finite_sum->real^3) z.
     (!s. &1 <= s ==> chi s = &0) /\ &0 < a 1 /\ (!j. &2 * a j <= a (SUC j)) /\
     &0 < ns_qq h z /\
     (!j. 1 <= j ==> B j z$3 = &0 /\ fstcart z$1 * B j z$1 + fstcart z$2 * B j z$2 = &0)
     ==> ns_pfs_cut h chi a B z$3 = &0 /\
         fstcart z$1 * ns_pfs_cut h chi a B z$1 + fstcart z$2 * ns_pfs_cut h chi a B z$2 = &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "BJ"))))) THEN
  MP_TAC(SPEC `a:num->real` NS_PF_SUM_SCHED_EXCEEDS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `inv(ns_qq h z)`) THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`h:real`; `chi:real->real`; `a:num->real`;
                 `B:num->real^(3,1)finite_sum->real^3`; `n:num`; `z:real^(3,1)finite_sum`]
         NS_PF_SUM_CUT_FINITE) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `inv(ns_qq h z) < (a:num->real) n` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < inv(ns_qq h z)` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
    MP_TAC(SPECL [`inv(ns_qq h z)`; `(a:num->real) n`] REAL_LT_INV2) THEN
    ASM_REWRITE_TAC[REAL_INV_INV];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[VSUM_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REWRITE_TAC[GSYM SUM_LMUL; GSYM SUM_ADD_NUMSEG] THEN CONJ_TAC THEN
  MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN X_GEN_TAC `j:num` THEN
  STRIP_TAC THEN USE_THEN "BJ" (MP_TAC o SPEC `j:num`) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[REAL_MUL_RZERO] THEN
  UNDISCH_TAC `fstcart z$1 * (B:num->real^(3,1)finite_sum->real^3) j z$1 +
               fstcart z$2 * B j z$2 = &0` THEN CONV_TAC REAL_RING);;

(* The cut sum of azimuthal divergence-free fields is divergence-free.        *)
let NS_PF_SUM_CUT_DIV = prove
 (`!h q0 (chi:real->real) (a:num->real) (B:num->real^(3,1)finite_sum->real^3).
     &0 < h /\ h < &1 / &2 /\
     smooth_map_on (:real^1) (lift o chi o drop) /\ (!s. &1 <= s ==> chi s = &0) /\
     &0 < a 1 /\ (!j. &2 * a j <= a (SUC j)) /\
     (!j. 1 <= j ==> smooth_map_on (ns_local_domain h q0) (B j)) /\
     (!j z. 1 <= j /\ z IN ns_local_domain h q0 ==> B j z$3 = &0 /\ ns_div (B j) z = &0)
     ==> (!z. z IN ns_local_domain h q0 ==> ns_div (ns_pfs_cut h chi a B) z = &0) /\
         (inv(a 1) < q0
          ==> !z. drop(sndcart z) < &1 ==> ns_div (ns_pfs_cut h chi a B) z = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z. z IN ns_local_domain h q0 ==> ns_div (ns_pfs_cut h chi a B) z = &0`
  ASSUME_TAC THENL
   [X_GEN_TAC `z0:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`h:real`; `q0:real`; `z0:real^(3,1)finite_sum`] NS_PF_SUM_DOMAIN_QQ) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real`; `chi:real->real`; `a:num->real`;
                   `B:num->real^(3,1)finite_sum->real^3`; `z0:real^(3,1)finite_sum`; `0`]
           NS_PF_SUM_CUT_LOCAL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
    ABBREV_TAC `V = {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ns_qq h z0 / &2 < ns_qq h z /\
                                             ns_qq h z < q0}` THEN
    SUBGOAL_THEN `open(V:real^(3,1)finite_sum->bool) /\ z0 IN V /\
                  V SUBSET ns_local_domain h q0 /\
                  V SUBSET {z:real^(3,1)finite_sum | drop(sndcart z) < &1}`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "V" THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_SUM_OPEN_QQ_BAND THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `&0 < ns_qq h z0` THEN REAL_ARITH_TAC;
        REWRITE_TAC[SUBSET; IN_ELIM_THM; ns_local_domain] THEN MESON_TAC[];
        REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!j. 1 <= j ==> smooth_map_on V (\z. (chi:real->real)((a:num->real) j * ns_qq h z) %
                                         (B:num->real^(3,1)finite_sum->real^3) j z)`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_SUM_CUT_TERM_SMOOTH THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_local_domain h q0` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    TRANS_TAC EQ_TRANS
     `ns_div (\z. vsum(1..n) (\j. (chi:real->real)((a:num->real) j * ns_qq h z) %
                                 (B:num->real^(3,1)finite_sum->real^3) j z)) z0` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_DIV_LOCAL THEN EXISTS_TAC `V:real^(3,1)finite_sum->bool` THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real^(3,1)finite_sum` THEN EXPAND_TAC "V" THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\j:num z:real^(3,1)finite_sum. (chi:real->real)((a:num->real) j * ns_qq h z) %
                                 (B:num->real^(3,1)finite_sum->real^3) j z`; `n:num`;
                   `z0:real^(3,1)finite_sum`] NS_PF_SUM_DIV_VSUM) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `V:real^(3,1)finite_sum->bool` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC SUM_EQ_0_NUMSEG THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC NS_PF_SUM_DIV_TERM THEN EXISTS_TAC `V:real^(3,1)finite_sum->bool` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_local_domain h q0` THEN
      ASM_SIMP_TAC[];
      ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `z0:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  ASM_CASES_TAC `ns_qq h z0 < q0` THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ns_local_domain; IN_ELIM_THM]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS `ns_div (\z:real^(3,1)finite_sum. vec 0:real^3) z0` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_DIV_LOCAL THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ inv((a:num->real) 1) < ns_qq h z}` THEN
    ASM_SIMP_TAC[NS_PF_SUM_OPEN_QQ_GT; IN_ELIM_THM] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_SUM_CUT_ZERO THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ns_div; PARTIAL_DERIVATIVE_CONST; VEC_COMPONENT; SUM_0]]);;

(* Q^(-e) on a range q >= c1, for 0 <= e <= E.                                *)
let NS_PF_SUM_RPOW_RANGE = prove
 (`!c1 q e E. &0 < c1 /\ c1 <= q /\ &0 <= e /\ e <= E
              ==> q rpow (--e) <= &1 + c1 rpow (--E)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < q` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= c1 rpow (--E)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE]; ALL_TAC] THEN
  ASM_CASES_TAC `&1 <= q` THENL
   [MATCH_MP_TAC(REAL_ARITH `x <= &1 /\ &0 <= y ==> x <= &1 + y`) THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[RPOW_NEG] THEN MATCH_MP_TAC REAL_INV_LE_1 THEN
    MATCH_MP_TAC RPOW_LE_1 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `x <= y ==> x <= &1 + y`) THEN
  TRANS_TAC REAL_LE_TRANS `c1 rpow (--e)` THEN CONJ_TAC THENL
   [REWRITE_TAC[RPOW_NEG] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
    ASM_SIMP_TAC[RPOW_POS_LT] THEN MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC RPOW_MONO_INV THEN ASM_REAL_ARITH_TAC]);;

(* Jets of chi(a q) on q >= c1, uniformly in a > 0.                           *)
let NS_PF_SUM_CHI_JET_RANGE = prove
 (`!h (chi:real->real) c1.
     &0 < h /\ h < &1 / &2 /\ &0 < c1 /\
     smooth_map_on (:real^1) (lift o chi o drop) /\ (!s. &1 <= s ==> chi s = &0)
     ==> !m. ?A. &0 <= A /\
                 !a z. &0 < a /\ drop(sndcart z) < &1 /\ c1 <= ns_qq h z
                       ==> ns_jet_bound m {z} (\z. lift(chi(a * ns_qq h z))) A`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `m:num` THEN
  SUBGOAL_THEN
   `!l. ALL (\i. 1 <= i /\ i <= 4) l
        ==> ?C. &0 <= C /\
                !a z. &0 < a /\ drop(sndcart z) < &1 /\ c1 <= ns_qq h z /\ LENGTH l <= m
                      ==> norm(iterated_partial l (\z. lift((chi:real->real)(a * ns_qq h z))) z) <=
                          C * (&1 + c1 rpow (--(&2 * &m)))`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`h:real`; `chi:real->real`; `l:num list`] NS_PF_SUM_CHI_DERIV) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    TRANS_TAC REAL_LE_TRANS
     `C * ns_qq h z rpow (--((&1 / &2 - h) * &(LENGTH(FILTER (\i. i = 3) l)) +
                           &(LENGTH(FILTER (\i. i = 4) l))))` THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_SUM_RPOW_RANGE THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`\i:num. i = 3`; `l:num list`] LENGTH_FILTER) THEN
    MP_TAC(ISPECL [`\i:num. i = 4`; `l:num list`] LENGTH_FILTER) THEN
    UNDISCH_TAC `LENGTH(l:num list) <= m` THEN
    REWRITE_TAC[GSYM REAL_OF_NUM_LE] THEN
    MP_TAC(SPEC `LENGTH(FILTER (\i:num. i = 3) l)` REAL_POS) THEN
    MP_TAC(SPEC `LENGTH(FILTER (\i:num. i = 4) l)` REAL_POS) THEN
    SPEC_TAC(`&(LENGTH(FILTER (\i:num. i = 3) l))`,`u:real`) THEN
    SPEC_TAC(`&(LENGTH(FILTER (\i:num. i = 4) l))`,`v:real`) THEN
    SPEC_TAC(`&(LENGTH(l:num list))`,`w:real`) THEN
    REPEAT STRIP_TAC THEN
    (SUBGOAL_THEN `&0 <= (&1 / &2 - h) * u /\ &0 <= (&1 / &2 + h) * u` MP_TAC THENL
      [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cf:(num)list->real` (LABEL_TAC "B")) THEN
  MP_TAC(ISPECL [`Cf:(num)list->real`; `4`; `m:num`] NS_PF_SUM_LISTS_MAX) THEN
  DISCH_THEN(X_CHOOSE_THEN `E:real` (LABEL_TAC "E")) THEN
  EXISTS_TAC `abs E * (&1 + c1 rpow (--(&2 * &m)))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= &1 + x`) THEN
    ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:real`; `z:real^(3,1)finite_sum`] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_jet_bound; IN_SING; NS_PF_SUM_DIM4] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `y:real^(3,1)finite_sum`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM SUBST_ALL_TAC THEN
  USE_THEN "B" (MP_TAC o SPEC `l:num list`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPECL [`a:real`; `z:real^(3,1)finite_sum`])) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
   [USE_THEN "E" (MP_TAC o SPEC `l:num list`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REAL_ARITH_TAC];
    MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> &0 <= &1 + x`) THEN
    ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE]]);;

let NS_PF_SUM_JET_SUBSET = prove
 (`!m s t (f:real^M->real^N) A. ns_jet_bound m s f A /\ t SUBSET s ==> ns_jet_bound m t f A`,
  REWRITE_TAC[ns_jet_bound; SUBSET] THEN MESON_TAC[]);;

(* Jets bounded on {c1 <= q <= c2} (c2 < q0) pass to the cut sum: there only *)
(* the finitely many cut terms with a_j <= 2/c1 can be nonzero.             *)
let NS_PF_SUM_CUT_COMPACT = prove
 (`!h q0 (chi:real->real) (a:num->real) (X:num->real^(3,1)finite_sum->real^N)
    (P:real^(3,1)finite_sum->bool) c1 c2.
     &0 < h /\ h < &1 / &2 /\
     smooth_map_on (:real^1) (lift o chi o drop) /\ (!s. &1 <= s ==> chi s = &0) /\
     &0 < a 1 /\ (!j. &2 * a j <= a (SUC j)) /\
     (!j. 1 <= j ==> smooth_map_on (ns_local_domain h q0) (X j)) /\
     &0 < c1 /\ c1 <= c2 /\ c2 < q0 /\
     (!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 4) l
            ==> ?M. !z. z IN ns_local_domain h q0 /\ P z /\ c1 <= ns_qq h z /\ ns_qq h z <= c2
                        ==> norm(iterated_partial l (X j) z) <= M)
     ==> !l. ALL (\i. 1 <= i /\ i <= 4) l
             ==> ?M. !z. z IN ns_local_domain h q0 /\ P z /\ c1 <= ns_qq h z /\ ns_qq h z <= c2
                         ==> norm(iterated_partial l (ns_pfs_cut h chi a X) z) <= M`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REPLICATE_TAC 9 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "HX") THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  ABBREV_TAC `m = LENGTH(l:num list)` THEN
  ABBREV_TAC `R = {z:real^(3,1)finite_sum | z IN ns_local_domain h q0 /\ P z /\
                                           c1 <= ns_qq h z /\ ns_qq h z <= c2}` THEN
  MP_TAC(SPECL [`h:real`; `chi:real->real`; `c1:real`] NS_PF_SUM_CHI_JET_RANGE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `A:real` STRIP_ASSUME_TAC o SPEC `m:num`) THEN
  SUBGOAL_THEN
   `!j. 1 <= j ==> ?M. &0 <= M /\
                       ns_jet_bound m R ((X:num->real^(3,1)finite_sum->real^N) j) M`
  MP_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`(X:num->real^(3,1)finite_sum->real^N) j`; `R:real^(3,1)finite_sum->bool`]
           NS_PF_SUM_UJET) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[NS_PF_SUM_DIM4] THEN X_GEN_TAC `l':num list` THEN DISCH_TAC THEN
      USE_THEN "HX" (MP_TAC o SPECL [`j:num`; `l':num list`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `M:real` THEN DISCH_TAC THEN
      EXPAND_TAC "R" THEN REWRITE_TAC[IN_ELIM_THM] THEN ASM_MESON_TAC[];
      DISCH_THEN(MATCH_ACCEPT_TAC o SPEC `m:num`)];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `Mf:num->real` (LABEL_TAC "MJ")) THEN
  MP_TAC(SPEC `a:num->real` NS_PF_SUM_SCHED_EXCEEDS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC o SPEC `&2 / c1`) THEN
  EXISTS_TAC `sum(1..n) (\j. &2 pow m * A * (Mf:num->real) j)` THEN
  X_GEN_TAC `z0:real^(3,1)finite_sum` THEN STRIP_TAC THEN
  SUBGOAL_THEN `(z0:real^(3,1)finite_sum) IN R` ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN ASM_REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `q0:real`; `z0:real^(3,1)finite_sum`] NS_PF_SUM_DOMAIN_QQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `V = {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ c1 / &2 < ns_qq h z /\
                                           ns_qq h z < q0}` THEN
  SUBGOAL_THEN `open(V:real^(3,1)finite_sum->bool) /\ z0 IN V /\
                V SUBSET ns_local_domain h q0 /\
                V SUBSET {z:real^(3,1)finite_sum | drop(sndcart z) < &1}`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "V" THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_SUM_OPEN_QQ_BAND THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&0 < c1` THEN UNDISCH_TAC `c1 <= ns_qq h z0` THEN REAL_ARITH_TAC;
      REWRITE_TAC[SUBSET; IN_ELIM_THM; ns_local_domain] THEN MESON_TAC[];
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `inv((a:num->real) n) < c1 / &2` ASSUME_TAC THENL
   [SUBGOAL_THEN `&2 / c1 < (a:num->real) n` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`&2 / c1`; `(a:num->real) n`] REAL_LT_INV2) THEN
    ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < &2`; REAL_INV_DIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `iterated_partial l (ns_pfs_cut h chi a (X:num->real^(3,1)finite_sum->real^N)) z0 =
    iterated_partial l (\z. vsum(1..n) (\j. chi((a:num->real) j * ns_qq h z) % X j z)) z0`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN
    EXISTS_TAC `V:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:real^(3,1)finite_sum` THEN EXPAND_TAC "V" THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MATCH_MP_TAC NS_PF_SUM_CUT_FINITE THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_jet_bound m {z0}
      (\z. vsum(1..n) (\j. (chi:real->real)((a:num->real) j * ns_qq h z) %
                           (X:num->real^(3,1)finite_sum->real^N) j z))
      (sum(1..n) (\j. &2 pow m * A * (Mf:num->real) j))`
  MP_TAC THENL
   [MATCH_MP_TAC NS_PF_SUM_JET_VSUM_SUB THEN EXISTS_TAC `V:real^(3,1)finite_sum->bool` THEN
    ASM_REWRITE_TAC[FINITE_NUMSEG; SING_SUBSET; IN_NUMSEG] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `smooth_map_on V ((X:num->real^(3,1)finite_sum->real^N) j)` ASSUME_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_local_domain h q0` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_SUM_CUT_TERM_SMOOTH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(\z. (chi:real->real)((a:num->real) j * ns_qq h z) %
                       (X:num->real^(3,1)finite_sum->real^N) j z) =
                  (\z. drop(lift(chi(a j * ns_qq h z))) % X j z)`
    SUBST1_TAC THENL [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_SUM_JET_MUL_SUB THEN EXISTS_TAC `V:real^(3,1)finite_sum->bool` THEN
    ASM_REWRITE_TAC[SING_SUBSET; ETA_AX] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
      EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
      ASM_SIMP_TAC[NS_PF_SUM_CHIQ_SMOOTH];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `a:num->real` NS_PF_SUM_SCHED_POS) THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_PF_SUM_JET_SUBSET THEN EXISTS_TAC `R:real^(3,1)finite_sum->bool` THEN
      ASM_SIMP_TAC[SING_SUBSET]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_jet_bound; IN_SING; NS_PF_SUM_DIM4] THEN
  DISCH_THEN(MP_TAC o SPECL [`l:num list`; `z0:real^(3,1)finite_sum`]) THEN
  ASM_REWRITE_TAC[LE_REFL]);;

print_string "NS_PF_SUM_F8_LOADED\n";;

(* ========================================================================= *)
(* Fragment f9: the residual comparison (5.39) for the Navier-Stokes        *)
(* residual R(u, p) = d_t u + (u . grad) u - nu Lap u + grad p:              *)
(*   R(u + e, p + pi) - R(u, p)                                              *)
(*     = d_t e + (u . grad) e + (e . grad) u + (e . grad) e - nu Lap e + grad pi, *)
(* and its pointwise jet bound C (1 + |nu|) E (1 + U + E), where U bounds   *)
(* the jets of u up to order m + 1, E those of e (order m + 2) and pi        *)
(* (order m + 1).  Reusable for any residual comparison (e.g. Prop 5.5).     *)
(* ========================================================================= *)

let NS_PF_SUM_ITER_CONST = prove
 (`!l (c:real^N). iterated_partial l (\x:real^M. c) =
                  if l = [] then (\x. c) else (\x. vec 0)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial; NOT_CONS_NIL] THEN
  GEN_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; PARTIAL_DERIVATIVE_CONST]);;

let NS_PF_SUM_JET_CONST = prove
 (`!m t (c:real^N). ns_jet_bound m t (\x:real^M. c) (norm c)`,
  REWRITE_TAC[ns_jet_bound; NS_PF_SUM_ITER_CONST] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL; NORM_0; NORM_POS_LE]);;

let NS_PF_SUM_GRAD_VSUM = prove
 (`!(p:real^(3,1)finite_sum->real^1) z.
     ns_grad p z = vsum(1..3) (\k. drop(partial_derivative k p z) % basis k)`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[ns_grad; CART_EQ; DIMINDEX_3; FORALL_3; LAMBDA_BETA; VSUM_COMPONENT; SUM_3;
           VECTOR_MUL_COMPONENT; BASIS_COMPONENT; ARITH] THEN
  REAL_ARITH_TAC);;

(* (f . grad) g, with f of order m and g of order m + 1.                      *)
let NS_PF_SUM_JET_ADV = prove
 (`!m s t (f:real^(3,1)finite_sum->real^3) (g:real^(3,1)finite_sum->real^3) A B.
    open s /\ t SUBSET s /\ smooth_map_on s f /\ smooth_map_on s g /\
    ns_jet_bound m t f A /\ ns_jet_bound (SUC m) t g B
    ==> ns_jet_bound m t
          (\z. vsum(1..3) (\j. drop(lift(f z$j)) % partial_derivative j g z))
          (sum(1..3) (\j. &2 pow m * A * B))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_SUM_JET_VSUM_SUB THEN
  EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COMPONENT; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX];
    MATCH_MP_TAC NS_PF_SUM_JET_MUL_SUB THEN EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COMPONENT; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_SUM_JET_COMPONENT_SUB THEN
      EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_SUM_JET_PARTIAL THEN ASM_REWRITE_TAC[NS_PF_SUM_DIM4] THEN
      ASM_ARITH_TAC]]);;

let NS_PF_SUM_JET_LAP = prove
 (`!m s t (g:real^(3,1)finite_sum->real^3) B.
    open s /\ t SUBSET s /\ smooth_map_on s g /\ ns_jet_bound (SUC(SUC m)) t g B
    ==> ns_jet_bound m t
          (\z. vsum(1..3) (\j. partial_derivative j (partial_derivative j g) z))
          (sum(1..3) (\j. B))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_SUM_JET_VSUM_SUB THEN
  EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX] THEN
  REPEAT(MATCH_MP_TAC NS_PF_SUM_JET_PARTIAL THEN
         CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[NS_PF_SUM_DIM4] THEN ASM_ARITH_TAC]) THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_SUM_JET_GRAD = prove
 (`!m s t (p:real^(3,1)finite_sum->real^1) B.
    open s /\ t SUBSET s /\ smooth_map_on s p /\ ns_jet_bound (SUC m) t p B
    ==> ns_jet_bound m t (ns_grad p) (sum(1..3) (\k. &2 pow m * B * &1))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_grad (p:real^(3,1)finite_sum->real^1) =
                (\z. vsum(1..3) (\k. drop(partial_derivative k p z) % basis k))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; NS_PF_SUM_GRAD_VSUM]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_SUM_JET_VSUM_SUB THEN
  EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
  ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; SMOOTH_MAP_ON_CONST; ETA_AX];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_SUM_JET_MUL_SUB THEN EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; SMOOTH_MAP_ON_CONST; ETA_AX] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SUM_JET_PARTIAL THEN ASM_REWRITE_TAC[NS_PF_SUM_DIM4] THEN
    ASM_ARITH_TAC;
    SUBGOAL_THEN `&1 = norm(basis k:real^3)` SUBST1_TAC THENL
     [CONV_TAC SYM_CONV THEN MATCH_MP_TAC NORM_BASIS THEN
      ASM_REWRITE_TAC[DIMINDEX_3];
      REWRITE_TAC[NS_PF_SUM_JET_CONST]]]);;

(* The algebraic splitting of the residual difference.                        *)
let NS_PF_SUM_RESID_SPLIT = prove
 (`!nu s (u:real^(3,1)finite_sum->real^3) e (p:real^(3,1)finite_sum->real^1) pp z.
     open s /\ smooth_map_on s u /\ smooth_map_on s e /\
     smooth_map_on s p /\ smooth_map_on s pp /\ z IN s
     ==> ns_residual nu (\z. u z + e z) (\z. p z + pp z) z - ns_residual nu u p z =
         partial_derivative 4 e z +
         (vsum(1..3) (\j. drop(lift(u z$j)) % partial_derivative j e z) +
          vsum(1..3) (\j. drop(lift(e z$j)) % partial_derivative j u z) +
          vsum(1..3) (\j. drop(lift(e z$j)) % partial_derivative j e z)) -
         nu % vsum(1..3) (\j. partial_derivative j (partial_derivative j e) z) +
         ns_grad pp z`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!i y. y IN s
          ==> partial_derivative i (\z. (u:real^(3,1)finite_sum->real^3) z + e z) y =
              partial_derivative i u y + partial_derivative i e y`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_ADD THEN
    CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. partial_derivative i (\z. (p:real^(3,1)finite_sum->real^1) z + pp z) z =
        partial_derivative i p z + partial_derivative i pp z`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_ADD THEN
    CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. partial_derivative j (partial_derivative j (\z. (u:real^(3,1)finite_sum->real^3) z + e z)) z =
        partial_derivative j (partial_derivative j u) z +
        partial_derivative j (partial_derivative j e) z`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    TRANS_TAC EQ_TRANS
     `partial_derivative j
        (\y. partial_derivative j (u:real^(3,1)finite_sum->real^3) y + partial_derivative j e y) z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
      EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC PARTIAL_DERIVATIVE_ADD THEN
      CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ns_residual; ns_laplacian] THEN
  SUBGOAL_THEN
   `ns_grad (\z. (p:real^(3,1)finite_sum->real^1) z + pp z) z = ns_grad p z + ns_grad pp z`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[ns_grad; CART_EQ; LAMBDA_BETA; VECTOR_ADD_COMPONENT; DROP_ADD];
    ALL_TAC] THEN
  REWRITE_TAC[LIFT_DROP; VSUM_3; VECTOR_ADD_COMPONENT; VSUM_ADD_NUMSEG] THEN
  REWRITE_TAC[VECTOR_ADD_LDISTRIB; VECTOR_ADD_RDISTRIB] THEN VECTOR_ARITH_TAC);;

(* (5.39) for the Navier-Stokes residual, at one point.                       *)
let NS_PF_SUM_RESID_DIFF_JET = prove
 (`!m nu s (u:real^(3,1)finite_sum->real^3) e (p:real^(3,1)finite_sum->real^1) pp z U E.
     open s /\ z IN s /\ smooth_map_on s u /\ smooth_map_on s e /\
     smooth_map_on s p /\ smooth_map_on s pp /\ &0 <= U /\ &0 <= E /\
     ns_jet_bound (SUC m) {z} u U /\ ns_jet_bound (SUC(SUC m)) {z} e E /\
     ns_jet_bound (SUC m) {z} pp E
     ==> ns_jet_bound m {z}
           (\z. ns_residual nu (\z. u z + e z) (\z. p z + pp z) z - ns_residual nu u p z)
           (&10 * &2 pow m * (&1 + abs nu) * E * (&1 + U + E))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{z:real^(3,1)finite_sum} SUBSET s` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[SING_SUBSET]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_SUM_JET_EQ_OPEN_SUB THEN EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
  EXISTS_TAC
   `\z. partial_derivative 4 (e:real^(3,1)finite_sum->real^3) z +
        (vsum(1..3) (\j. drop(lift((u:real^(3,1)finite_sum->real^3) z$j)) % partial_derivative j e z) +
         vsum(1..3) (\j. drop(lift(e z$j)) % partial_derivative j u z) +
         vsum(1..3) (\j. drop(lift(e z$j)) % partial_derivative j e z)) -
        nu % vsum(1..3) (\j. partial_derivative j (partial_derivative j e) z) +
        ns_grad (pp:real^(3,1)finite_sum->real^1) z` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:real^(3,1)finite_sum` THEN DISCH_TAC THEN BETA_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_PF_SUM_RESID_SPLIT THEN
    EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_jet_bound m {z:real^(3,1)finite_sum} (u:real^(3,1)finite_sum->real^3) U /\
                ns_jet_bound (SUC m) {z} (e:real^(3,1)finite_sum->real^3) E /\
                ns_jet_bound m {z} e E /\ ns_jet_bound m {z} (pp:real^(3,1)finite_sum->real^1) E`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_JET_BOUND_SUC_IMP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on s (partial_derivative 4 (e:real^(3,1)finite_sum->real^3)) /\
    smooth_map_on s (\z. vsum(1..3) (\j. drop(lift((u:real^(3,1)finite_sum->real^3) z$j)) %
                                         partial_derivative j e z)) /\
    smooth_map_on s (\z. vsum(1..3) (\j. drop(lift(e z$j)) % partial_derivative j u z)) /\
    smooth_map_on s (\z. vsum(1..3) (\j. drop(lift(e z$j)) % partial_derivative j e z)) /\
    smooth_map_on s (\z. nu % vsum(1..3) (\j. partial_derivative j (partial_derivative j e) z)) /\
    smooth_map_on s (ns_grad (pp:real^(3,1)finite_sum->real^1))`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COMPONENT; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX];
      MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COMPONENT; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX];
      MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COMPONENT; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX];
      MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX];
      SUBGOAL_THEN `ns_grad (pp:real^(3,1)finite_sum->real^1) =
                    (\z. vsum(1..3) (\k. drop(partial_derivative k pp z) % basis k))`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; NS_PF_SUM_GRAD_VSUM]; ALL_TAC] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; SMOOTH_MAP_ON_CONST; ETA_AX]];
    ALL_TAC] THEN
  ABBREV_TAC `V1 = \z. vsum(1..3) (\j. drop(lift((u:real^(3,1)finite_sum->real^3) z$j)) %
                                         partial_derivative j (e:real^(3,1)finite_sum->real^3) z)` THEN
  ABBREV_TAC `V2 = \z. vsum(1..3) (\j. drop(lift((e:real^(3,1)finite_sum->real^3) z$j)) %
                                         partial_derivative j (u:real^(3,1)finite_sum->real^3) z)` THEN
  ABBREV_TAC `V3 = \z. vsum(1..3) (\j. drop(lift((e:real^(3,1)finite_sum->real^3) z$j)) %
                                         partial_derivative j e z)` THEN
  ABBREV_TAC `NL = \z. nu % vsum(1..3) (\j. partial_derivative j
                                         (partial_derivative j (e:real^(3,1)finite_sum->real^3)) z)` THEN
  SUBGOAL_THEN
   `ns_jet_bound m {z} (V1:real^(3,1)finite_sum->real^3) (sum(1..3) (\j. &2 pow m * U * E)) /\
    ns_jet_bound m {z} (V2:real^(3,1)finite_sum->real^3) (sum(1..3) (\j. &2 pow m * E * U)) /\
    ns_jet_bound m {z} (V3:real^(3,1)finite_sum->real^3) (sum(1..3) (\j. &2 pow m * E * E)) /\
    ns_jet_bound m {z} (NL:real^(3,1)finite_sum->real^3) (abs nu * sum(1..3) (\j. E)) /\
    ns_jet_bound m {z} (ns_grad (pp:real^(3,1)finite_sum->real^1))
                 (sum(1..3) (\k. &2 pow m * E * &1)) /\
    ns_jet_bound m {z} (partial_derivative 4 (e:real^(3,1)finite_sum->real^3)) E`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [EXPAND_TAC "V1" THEN MATCH_MP_TAC NS_PF_SUM_JET_ADV THEN
      EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "V2" THEN MATCH_MP_TAC NS_PF_SUM_JET_ADV THEN
      EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "V3" THEN MATCH_MP_TAC NS_PF_SUM_JET_ADV THEN
      EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[];
      EXPAND_TAC "NL" THEN MATCH_MP_TAC NS_PF_SUM_JET_CMUL_SUB THEN
      EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
        ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX];
        MATCH_MP_TAC NS_PF_SUM_JET_LAP THEN EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
        ASM_REWRITE_TAC[]];
      MATCH_MP_TAC NS_PF_SUM_JET_GRAD THEN EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_SUM_JET_PARTIAL THEN ASM_REWRITE_TAC[NS_PF_SUM_DIM4] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on s (V1:real^(3,1)finite_sum->real^3) /\ smooth_map_on s (V2:real^(3,1)finite_sum->real^3) /\
    smooth_map_on s (V3:real^(3,1)finite_sum->real^3) /\ smooth_map_on s (NL:real^(3,1)finite_sum->real^3)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["V1"; "V2"; "V3"; "NL"] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. partial_derivative 4 (e:real^(3,1)finite_sum->real^3) z +
         (vsum(1..3) (\j. drop(lift((u:real^(3,1)finite_sum->real^3) z$j)) % partial_derivative j e z) +
          vsum(1..3) (\j. drop(lift(e z$j)) % partial_derivative j u z) +
          vsum(1..3) (\j. drop(lift(e z$j)) % partial_derivative j e z)) -
         nu % vsum(1..3) (\j. partial_derivative j (partial_derivative j e) z) +
         ns_grad (pp:real^(3,1)finite_sum->real^1) z) =
    (\z. partial_derivative 4 e z +
         (((V1:real^(3,1)finite_sum->real^3) z + V2 z + V3 z) - NL z + ns_grad pp z))`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["V1"; "V2"; "V3"; "NL"] THEN REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC NS_JET_BOUND_LE THEN
  EXISTS_TAC
   `E + (((sum(1..3) (\j. &2 pow m * U * E) + sum(1..3) (\j. &2 pow m * E * U) +
           sum(1..3) (\j. &2 pow m * E * E)) + abs nu * sum(1..3) (\j. E)) +
         sum(1..3) (\k. &2 pow m * E * &1))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SUM_JET_ADD_SUB THEN EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    SUBGOAL_THEN `smooth_map_on s (\z. (V1:real^(3,1)finite_sum->real^3) z + V2 z + V3 z)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `smooth_map_on s (\z. ((V1:real^(3,1)finite_sum->real^3) z + V2 z + V3 z) - NL z)`
    ASSUME_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_SUM_JET_ADD_SUB THEN EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC NS_PF_SUM_JET_SUB_SUB THEN EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC NS_PF_SUM_JET_ADD_SUB THEN EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
    ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_SUM_JET_ADD_SUB THEN EXISTS_TAC `s:real^(3,1)finite_sum->bool` THEN
    ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_CONST_NUMSEG; ARITH_RULE `(3 + 1) - 1 = 3`] THEN
  MP_TAC(SPEC `m:num` (MATCH_MP REAL_POW_LE (REAL_ARITH `&0 <= &2`))) THEN
  MP_TAC(SPEC `m:num` (MATCH_MP REAL_POW_LE_1 (REAL_ARITH `&1 <= &2`))) THEN
  MP_TAC(SPEC `nu:real` REAL_ABS_POS) THEN
  SPEC_TAC(`abs nu`,`w:real`) THEN SPEC_TAC(`&2 pow m`,`c:real`) THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= U * E /\ &0 <= E * E /\ &0 <= w * E /\ &0 <= c * E /\
                &0 <= c * U * E /\ &0 <= c * E * E /\ &0 <= w * U * E /\ &0 <= w * E * E`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `E <= c * E /\ U * E <= c * U * E /\ E * E <= c * E * E` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    TRY(MATCH_MP_TAC REAL_LE_MUL) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `w * E <= c * w * E` ASSUME_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= c * w * U * E /\ &0 <= c * w * E * E` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

print_string "NS_PF_SUM_F9_LOADED\n";;

(* ========================================================================= *)
(* Fragment f10: Navier-Stokes specific pieces of Lemma 5.4 for the stage   *)
(* sums of Prop 9.9: the cutoff ns_pfs_chi, curl/div of sums, the exact      *)
(* splitting of the cut-sum velocity and pressure into the prefix (stages    *)
(* 0..J, uncut) and the tails, the tail jets on q < 1/(2 a_J), and the       *)
(* vanishing of the residual difference outside the shell Xin <= X <= Xext.  *)
(* ========================================================================= *)

let ns_pfs_chi = new_definition
 `ns_pfs_chi s = smooth_step(&2 - &2 * s)`;;

(* After NS_P55_CHI_SMOOTH / _1 / _0 of ns_p55_asm.ml.                        *)
let NS_PF_SUM_CHI_PROPS = prove
 (`smooth_map_on (:real^1) (lift o ns_pfs_chi o drop) /\
   (!s. s <= &1 / &2 ==> ns_pfs_chi s = &1) /\ (!s. &1 <= s ==> ns_pfs_chi s = &0)`,
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `(lift o ns_pfs_chi o drop) =
                  (lift o smooth_step o drop) o (\x:real^1. lift(&2) - &2 % x)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_pfs_chi; DROP_SUB; DROP_CMUL; LIFT_DROP];
      ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^1)` THEN
    REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV; SMOOTH_STEP_SMOOTH; IN_UNIV] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN
    REWRITE_TAC[OPEN_UNIV; SMOOTH_MAP_ON_CONST] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN
    REWRITE_TAC[OPEN_UNIV; SMOOTH_MAP_ON_ID];
    REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfs_chi] THEN MATCH_MP_TAC SMOOTH_STEP_1 THEN
    ASM_REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfs_chi] THEN MATCH_MP_TAC SMOOTH_STEP_0 THEN
    ASM_REAL_ARITH_TAC]);;

(* After NS_P55_OPEN_XX_LT / _GT of ns_p55_asm.ml.                            *)
let NS_PF_SUM_OPEN_XX_LT = prove
 (`!h c. &0 < h /\ h < &1 / &2
         ==> open {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ns_XX h z < c}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z:real^(3,1)finite_sum. lift(ns_XX h z)`; `{y:real^1 | y$1 < c}`]
         NS_PF_SUM_OPEN_PREIMAGE) THEN
  ASM_SIMP_TAC[NS_SIM_XX_SMOOTH; OPEN_HALFSPACE_COMPONENT_LT; IN_ELIM_THM] THEN
  REWRITE_TAC[GSYM drop; LIFT_DROP]);;

let NS_PF_SUM_OPEN_XX_GT = prove
 (`!h c. &0 < h /\ h < &1 / &2
         ==> open {z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ c < ns_XX h z}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z:real^(3,1)finite_sum. lift(ns_XX h z)`; `{y:real^1 | y$1 > c}`]
         NS_PF_SUM_OPEN_PREIMAGE) THEN
  ASM_SIMP_TAC[NS_SIM_XX_SMOOTH; OPEN_HALFSPACE_COMPONENT_GT; IN_ELIM_THM] THEN
  REWRITE_TAC[GSYM drop; LIFT_DROP; real_gt]);;

(* Curl and divergence of sums (after NS_P55_CURL_ADD / _VSUM / DIV_ADD).     *)
let NS_PF_SUM_CURL_ADD = prove
 (`!(f:real^(3,1)finite_sum->real^3) g z.
     f differentiable at z /\ g differentiable at z
     ==> ns_curl (\z. f z + g z) z = ns_curl f z + ns_curl g z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_curl] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_ADD; VECTOR_ADD_COMPONENT] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_PF_SUM_CURL_VSUM = prove
 (`!(FF:num->real^(3,1)finite_sum->real^3) m n z.
     (!j. j IN m..n ==> FF j differentiable at z)
     ==> ns_curl (\z. vsum(m..n) (\j. FF j z)) z = vsum(m..n) (\j. ns_curl (FF j) z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_curl] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_VSUM; FINITE_NUMSEG; ETA_AX] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VSUM_COMPONENT] THEN
  SIMP_TAC[SUM_SUB; FINITE_NUMSEG]);;

let NS_PF_SUM_DIV_ADD = prove
 (`!(f:real^(3,1)finite_sum->real^3) g z.
     f differentiable at z /\ g differentiable at z
     ==> ns_div (\z. f z + g z) z = ns_div f z + ns_div g z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_div] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_ADD; VECTOR_ADD_COMPONENT; SUM_ADD_NUMSEG]);;

(* The cut sum is the prefix 0..J plus the tail (all points).                 *)
let NS_PF_SUM_CUT_DECOMP = prove
 (`!h (chi:real->real) (a:num->real) (X:num->real^(3,1)finite_sum->real^N) J z.
     (!s. &1 <= s ==> chi s = &0)
     ==> ns_cutsum h chi a X z =
         vsum(0..J) (\j. X j z) + (ns_pfs_cut h chi a X z - vsum(1..J) (\j. X j z))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_PF_SUM_CUTSUM_EQ] THEN
  SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0; ADD_CLAUSES] THEN VECTOR_ARITH_TAC);;

(* The velocity and pressure of the cut sums: prefix plus tails, on the      *)
(* local domain.                                                              *)
let NS_PF_SUM_NS_SPLIT = prove
 (`!h qbig (chi:real->real) (a:num->real) (A:num->real^(3,1)finite_sum->real^3)
    (B:num->real^(3,1)finite_sum->real^3) (P:num->real^(3,1)finite_sum->real^1) J z.
     &0 < h /\ h < &1 / &2 /\
     smooth_map_on (:real^1) (lift o chi o drop) /\ (!s. &1 <= s ==> chi s = &0) /\
     &0 < a 1 /\ (!j. &2 * a j <= a (SUC j)) /\
     (!j. smooth_map_on (ns_local_domain h qbig) (A j)) /\ z IN ns_local_domain h qbig
     ==> ns_curl (ns_cutsum h chi a A) z + ns_cutsum h chi a B z =
         ns_prefix_vel A B J z +
         (ns_curl (\z. ns_pfs_cut h chi a A z - vsum(1..J) (\j. A j z)) z +
          (ns_pfs_cut h chi a B z - vsum(1..J) (\j. B j z))) /\
         ns_cutsum h chi a P z =
         ns_prefix_pr P J z + (ns_pfs_cut h chi a P z - vsum(1..J) (\j. P j z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [ALL_TAC; ASM_SIMP_TAC[NS_PF_SUM_CUT_DECOMP; ns_prefix_pr]] THEN
  SUBGOAL_THEN
   `ns_cutsum h chi a (A:num->real^(3,1)finite_sum->real^3) =
    (\z. vsum(0..J) (\j. A j z) + (ns_pfs_cut h chi a A z - vsum(1..J) (\j. A j z)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SIMP_TAC[NS_PF_SUM_CUT_DECOMP]; ALL_TAC] THEN
  SUBGOAL_THEN `open(ns_local_domain h qbig)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_SUM_OPEN_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (ns_local_domain h qbig)
      (\z. vsum(0..J) (\j. (A:num->real^(3,1)finite_sum->real^3) j z)) /\
    smooth_map_on (ns_local_domain h qbig)
      (\z. ns_pfs_cut h chi a A z - vsum(1..J) (\j. (A:num->real^(3,1)finite_sum->real^3) j z))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[FINITE_NUMSEG];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`h:real`; `qbig:real`; `chi:real->real`; `a:num->real`;
                       `A:num->real^(3,1)finite_sum->real^3`] NS_PF_SUM_CUT_SMOOTH) THEN
        ASM_SIMP_TAC[ETA_AX];
        MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[FINITE_NUMSEG]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\z. vsum(0..J) (\j. (A:num->real^(3,1)finite_sum->real^3) j z)`;
                 `\z. ns_pfs_cut h chi a (A:num->real^(3,1)finite_sum->real^3) z -
                      vsum(1..J) (\j. A j z)`; `z:real^(3,1)finite_sum`] NS_PF_SUM_CURL_ADD) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `ns_local_domain h qbig` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[NS_PF_SUM_CUT_DECOMP; ns_prefix_vel] THEN
  SPEC_TAC(`ns_curl (\w. vsum(0..J) (\j. (A:num->real^(3,1)finite_sum->real^3) j w)) z`,
           `c1:real^3`) THEN
  SPEC_TAC(`ns_curl (\z. ns_pfs_cut h chi a (A:num->real^(3,1)finite_sum->real^3) z -
                         vsum(1..J) (\j. A j z)) z`, `c2:real^3`) THEN
  REPEAT GEN_TAC THEN VECTOR_ARITH_TAC);;

(* Tail jets where q < 1/(2 a_J): velocity tail of order m + 2 and pressure *)
(* tail of order m + 1 are bounded by 4 q^(g_(J+1)/2 - L(m + 3)).          *)
let NS_PF_SUM_NS_TAIL_JETS = prove
 (`!h qbig (chi:real->real) (a:num->real) (A:num->real^(3,1)finite_sum->real^3)
    (B:num->real^(3,1)finite_sum->real^3) (P:num->real^(3,1)finite_sum->real^1)
    (gn:num->real) (ell:num->real) J m z.
     &0 < h /\ h < &1 / &2 /\ qbig <= &1 /\
     smooth_map_on (:real^1) (lift o chi o drop) /\ (!s. &1 <= s ==> chi s = &0) /\
     &0 < a 1 /\ (!j. &2 * a j <= a (SUC j)) /\
     (!j. smooth_map_on (ns_local_domain h qbig) (A j) /\
          smooth_map_on (ns_local_domain h qbig) (B j) /\
          smooth_map_on (ns_local_domain h qbig) (P j)) /\
     (!J l z. 1 <= J /\ ALL (\i. 1 <= i /\ i <= 4) l /\ LENGTH l <= J + 1 /\
              z IN ns_local_domain h qbig /\ ns_qq h z < inv(&2 * a J)
              ==> norm(iterated_partial l
                         (\z. ns_pfs_cut h chi a A z - vsum(1..J) (\j. A j z)) z) <=
                  inv(&2) pow J * ns_qq h z rpow (gn(SUC J) / &2 - ns_pfs_loss ell (LENGTH l)) /\
                  norm(iterated_partial l
                         (\z. ns_pfs_cut h chi a B z - vsum(1..J) (\j. B j z)) z) <=
                  inv(&2) pow J * ns_qq h z rpow (gn(SUC J) / &2 - ns_pfs_loss ell (LENGTH l)) /\
                  norm(iterated_partial l
                         (\z. ns_pfs_cut h chi a P z - vsum(1..J) (\j. P j z)) z) <=
                  inv(&2) pow J * ns_qq h z rpow (gn(SUC J) / &2 - ns_pfs_loss ell (LENGTH l))) /\
     1 <= J /\ m + 2 <= J /\ z IN ns_local_domain h qbig /\ ns_qq h z < inv(&2 * a J)
     ==> ns_jet_bound (SUC(SUC m)) {z}
           (\z. ns_curl (\z. ns_pfs_cut h chi a A z - vsum(1..J) (\j. A j z)) z +
                (ns_pfs_cut h chi a B z - vsum(1..J) (\j. B j z)))
           (&4 * ns_qq h z rpow (gn(SUC J) / &2 - ns_pfs_loss ell (m + 3))) /\
         ns_jet_bound (SUC m) {z}
           (\z. ns_pfs_cut h chi a P z - vsum(1..J) (\j. P j z))
           (&4 * ns_qq h z rpow (gn(SUC J) / &2 - ns_pfs_loss ell (m + 3)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REPLICATE_TAC 7 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "TL") STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`h:real`; `qbig:real`; `z:real^(3,1)finite_sum`] NS_PF_SUM_DOMAIN_QQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `G = ns_qq h z rpow (gn(SUC J) / &2 - ns_pfs_loss ell (m + 3))` THEN
  SUBGOAL_THEN `&0 <= G` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k l. k <= m + 3 /\ ALL (\i. 1 <= i /\ i <= 4) l /\ LENGTH l <= k
          ==> inv(&2) pow J * ns_qq h z rpow (gn(SUC J) / &2 - ns_pfs_loss ell (LENGTH l)) <= G`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "G" THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_1_LE THEN REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_MONO_INV THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC(REAL_ARITH `a <= b ==> g - b <= g - a`) THEN
      MP_TAC(SPECL [`ell:num->real`; `LENGTH(l:num list)`; `m + 3`] NS_PF_SUM_LOSS_MONO) THEN
      ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]]];
    ALL_TAC] THEN
  ABBREV_TAC `TA = \z. ns_pfs_cut h chi a (A:num->real^(3,1)finite_sum->real^3) z -
                       vsum(1..J) (\j. A j z)` THEN
  ABBREV_TAC `TB = \z. ns_pfs_cut h chi a (B:num->real^(3,1)finite_sum->real^3) z -
                       vsum(1..J) (\j. B j z)` THEN
  ABBREV_TAC `TP = \z. ns_pfs_cut h chi a (P:num->real^(3,1)finite_sum->real^1) z -
                       vsum(1..J) (\j. P j z)` THEN
  SUBGOAL_THEN `open(ns_local_domain h qbig)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_SUM_OPEN_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (ns_local_domain h qbig) (TA:real^(3,1)finite_sum->real^3) /\
    smooth_map_on (ns_local_domain h qbig) (TB:real^(3,1)finite_sum->real^3) /\
    smooth_map_on (ns_local_domain h qbig) (TP:real^(3,1)finite_sum->real^1)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN
     `smooth_map_on (ns_local_domain h qbig) (ns_pfs_cut h chi a (A:num->real^(3,1)finite_sum->real^3)) /\
      smooth_map_on (ns_local_domain h qbig) (ns_pfs_cut h chi a (B:num->real^(3,1)finite_sum->real^3)) /\
      smooth_map_on (ns_local_domain h qbig) (ns_pfs_cut h chi a (P:num->real^(3,1)finite_sum->real^1))`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MP_TAC(ISPECL [`h:real`; `qbig:real`; `chi:real->real`; `a:num->real`;
                       `A:num->real^(3,1)finite_sum->real^3`] NS_PF_SUM_CUT_SMOOTH);
        MP_TAC(ISPECL [`h:real`; `qbig:real`; `chi:real->real`; `a:num->real`;
                       `B:num->real^(3,1)finite_sum->real^3`] NS_PF_SUM_CUT_SMOOTH);
        MP_TAC(ISPECL [`h:real`; `qbig:real`; `chi:real->real`; `a:num->real`;
                       `P:num->real^(3,1)finite_sum->real^1`] NS_PF_SUM_CUT_SMOOTH)] THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      ALL_TAC] THEN
    MAP_EVERY EXPAND_TAC ["TA"; "TB"; "TP"] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[FINITE_NUMSEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_jet_bound (SUC(SUC(SUC m))) {z} (TA:real^(3,1)finite_sum->real^3) G /\
    ns_jet_bound (SUC(SUC m)) {z} (TB:real^(3,1)finite_sum->real^3) G /\
    ns_jet_bound (SUC m) {z} (TP:real^(3,1)finite_sum->real^1) G`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_jet_bound; IN_SING; NS_PF_SUM_DIM4] THEN REPEAT CONJ_TAC THEN
    MAP_EVERY X_GEN_TAC [`l:num list`; `y:real^(3,1)finite_sum`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM SUBST_ALL_TAC THEN
    USE_THEN "TL" (MP_TAC o SPECL [`J:num`; `l:num list`; `z:real^(3,1)finite_sum`]) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC]) THEN
    MAP_EVERY EXPAND_TAC ["TA"; "TB"; "TP"] THEN STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `inv(&2) pow J * ns_qq h z rpow (gn(SUC J) / &2 - ns_pfs_loss ell (LENGTH(l:num list)))` THEN
    ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    EXISTS_TAC `LENGTH(l:num list)` THEN ASM_REWRITE_TAC[LE_REFL] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    MATCH_MP_TAC NS_JET_BOUND_LE THEN EXISTS_TAC `G:real` THEN
    CONJ_TAC THENL [EXPAND_TAC "TP" THEN ASM_REWRITE_TAC[ETA_AX]; ASM_REAL_ARITH_TAC]] THEN
  MATCH_MP_TAC NS_JET_BOUND_LE THEN EXISTS_TAC `&3 * G + G` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
  SUBGOAL_THEN
   `(\z. ns_curl (\z. ns_pfs_cut h chi a (A:num->real^(3,1)finite_sum->real^3) z -
                      vsum(1..J) (\j. A j z)) z +
         (ns_pfs_cut h chi a (B:num->real^(3,1)finite_sum->real^3) z - vsum(1..J) (\j. B j z))) =
    (\z. ns_curl TA z + TB z)`
  SUBST1_TAC THENL [MAP_EVERY EXPAND_TAC ["TA"; "TB"] THEN REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_SUM_JET_ADD_SUB THEN EXISTS_TAC `ns_local_domain h qbig` THEN
  ASM_SIMP_TAC[SING_SUBSET; ETA_AX; SMOOTH_MAP_ON_NS_CURL] THEN
  MATCH_MP_TAC NS_PF_SUM_JET_CURL_SUB THEN EXISTS_TAC `ns_local_domain h qbig` THEN
  ASM_REWRITE_TAC[SING_SUBSET]);;

let NS_PF_SUM_RESID_LOCAL = prove
 (`!nu (u:real^(3,1)finite_sum->real^3) (p:real^(3,1)finite_sum->real^1) u' p' s z.
      open s /\ z IN s /\ (!y. y IN s ==> u y = u' y /\ p y = p' y)
      ==> ns_residual nu u p z = ns_residual nu u' p' z`,
  MESON_TAC[NS_RESIDUAL_LOCAL]);;

(* Tails vanish where all increments vanish.                                  *)
let NS_PF_SUM_TAIL_ZERO = prove
 (`!h (chi:real->real) (a:num->real) (X:num->real^(3,1)finite_sum->real^N) J z.
     (!j. 1 <= j ==> X j z = vec 0)
     ==> ns_pfs_cut h chi a X z - vsum(1..J) (\j. X j z) = vec 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfs_cut] THEN
  MATCH_MP_TAC(VECTOR_ARITH `x:real^N = vec 0 /\ y = vec 0 ==> x - y = vec 0`) THEN
  CONJ_TAC THEN MATCH_MP_TAC VSUM_EQ_0 THEN
  ASM_SIMP_TAC[IN_ELIM_THM; IN_NUMSEG; VECTOR_MUL_RZERO]);;

(* Outside the shell Xin <= X <= Xext the residual difference vanishes near  *)
(* the point (all increments vanish there).                                   *)
let NS_PF_SUM_NS_OUTSIDE = prove
 (`!h qbig Xin Xext (chi:real->real) (a:num->real) (A:num->real^(3,1)finite_sum->real^3)
    (B:num->real^(3,1)finite_sum->real^3) (P:num->real^(3,1)finite_sum->real^1) J l z0.
     &0 < h /\ h < &1 / &2 /\
     smooth_map_on (:real^1) (lift o chi o drop) /\ (!s. &1 <= s ==> chi s = &0) /\
     &0 < a 1 /\ (!j. &2 * a j <= a (SUC j)) /\
     (!j. smooth_map_on (ns_local_domain h qbig) (A j) /\
          smooth_map_on (ns_local_domain h qbig) (B j) /\
          smooth_map_on (ns_local_domain h qbig) (P j)) /\
     (!j z. 1 <= j /\ z IN ns_local_domain h qbig /\ (ns_XX h z <= Xin \/ Xext <= ns_XX h z)
            ==> A j z = vec 0 /\ B j z = vec 0 /\ P j z = vec 0) /\
     z0 IN ns_local_domain h qbig /\ (ns_XX h z0 < Xin \/ Xext < ns_XX h z0)
     ==> iterated_partial l
           (\z. ns_residual (&1)
                  (\z. ns_prefix_vel A B J z +
                       (ns_curl (\z. ns_pfs_cut h chi a A z - vsum(1..J) (\j. A j z)) z +
                        (ns_pfs_cut h chi a B z - vsum(1..J) (\j. B j z))))
                  (\z. ns_prefix_pr P J z + (ns_pfs_cut h chi a P z - vsum(1..J) (\j. P j z))) z -
                ns_residual (&1) (ns_prefix_vel A B J) (ns_prefix_pr P J) z) z0 = vec 0`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  MATCH_MP_TAC TEXT_ITERATED_PARTIAL_ZERO_OPEN THEN
  ABBREV_TAC
   `O = ns_local_domain h qbig INTER
        ({z:real^(3,1)finite_sum | drop(sndcart z) < &1 /\ ns_XX h z < Xin} UNION
         {z | drop(sndcart z) < &1 /\ Xext < ns_XX h z})` THEN
  EXISTS_TAC `O:real^(3,1)finite_sum->bool` THEN
  SUBGOAL_THEN `open(O:real^(3,1)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "O" THEN MATCH_MP_TAC OPEN_INTER THEN
    ASM_SIMP_TAC[NS_PF_SUM_OPEN_DOMAIN; OPEN_UNION; NS_PF_SUM_OPEN_XX_LT; NS_PF_SUM_OPEN_XX_GT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(z0:real^(3,1)finite_sum) IN O` ASSUME_TAC THENL
   [EXPAND_TAC "O" THEN REWRITE_TAC[IN_INTER; IN_UNION; IN_ELIM_THM] THEN
    UNDISCH_TAC `(z0:real^(3,1)finite_sum) IN ns_local_domain h qbig` THEN
    REWRITE_TAC[ns_local_domain; IN_ELIM_THM] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `!y. y IN O
        ==> y IN ns_local_domain h qbig /\
            !j. 1 <= j ==> (A:num->real^(3,1)finite_sum->real^3) j y = vec 0 /\
                           (B:num->real^(3,1)finite_sum->real^3) j y = vec 0 /\
                           (P:num->real^(3,1)finite_sum->real^1) j y = vec 0`
  ASSUME_TAC THENL
   [X_GEN_TAC `y:real^(3,1)finite_sum` THEN EXPAND_TAC "O" THEN
    REWRITE_TAC[IN_INTER; IN_UNION; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. y IN O
        ==> ns_pfs_cut h chi a (A:num->real^(3,1)finite_sum->real^3) y - vsum(1..J) (\j. A j y) = vec 0 /\
            ns_pfs_cut h chi a (B:num->real^(3,1)finite_sum->real^3) y - vsum(1..J) (\j. B j y) = vec 0 /\
            ns_pfs_cut h chi a (P:num->real^(3,1)finite_sum->real^1) y - vsum(1..J) (\j. P j y) = vec 0`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_SUM_TAIL_ZERO THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `y:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  MATCH_MP_TAC(VECTOR_ARITH `x:real^N = y ==> x - y = vec 0`) THEN
  MATCH_MP_TAC NS_PF_SUM_RESID_LOCAL THEN
  EXISTS_TAC `O:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `w:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[VECTOR_ADD_RID] THEN
  MATCH_MP_TAC(VECTOR_ARITH `c:real^3 = vec 0 ==> u + c = u`) THEN
  TRANS_TAC EQ_TRANS `ns_curl (\z:real^(3,1)finite_sum. vec 0:real^3) w` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_CURL_LOCAL THEN EXISTS_TAC `O:real^(3,1)finite_sum->bool` THEN
    ASM_SIMP_TAC[];
    REWRITE_TAC[ns_curl; PARTIAL_DERIVATIVE_CONST; VEC_COMPONENT; REAL_SUB_REFL] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VEC_COMPONENT]]);;

(* Pointwise jets with the log factor absorbed by one power of q.            *)
let NS_PF_SUM_WJET_ABS = prove
 (`!(X:real^M->real^N) (w:real^M->real) S g (ell:num->real).
     (!z. z IN S ==> &0 < w z /\ w z <= &1) /\
     (!l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l
          ==> ?C b. !z. z IN S
                        ==> norm(iterated_partial l X z) <=
                            C * (&1 + abs(log(w z))) pow b * w z rpow (g - ell(LENGTH l)))
     ==> !m. ?C. &0 <= C /\
                 !z. z IN S
                     ==> ns_jet_bound m {z} X
                           (C * w z rpow (g - sum(0..m) (\i. abs(ell i)) - &1))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `m:num` THEN
  FIRST_ASSUM(MP_TAC o SPEC `m:num` o MATCH_MP NS_PF_SUM_WJET) THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `b:num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`b:num`; `&1`] NS_PF_SUM_LOG_ABSORB) THEN REWRITE_TAC[REAL_LT_01] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cl:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `C * Cl:real` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `z:real^M` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < w(z:real^M) /\ w z <= &1` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC NS_JET_BOUND_LE THEN
  EXISTS_TAC `C * (&1 + abs(log(w(z:real^M)))) pow b *
              w z rpow (g - sum(0..m) (\i. abs((ell:num->real) i)))` THEN
  ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN
   `w(z:real^M) rpow (g - sum(0..m) (\i. abs((ell:num->real) i)) - &1) =
    w z rpow (--(&1)) * w z rpow (g - sum(0..m) (\i. abs(ell i)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE]);;

(* The prefix velocity sum_(0..J) is the stage-0 velocity plus the          *)
(* increment velocities (curl is linear).                                    *)
let NS_PF_SUM_PREFIX_VEL_EQ = prove
 (`!h qbig (A:num->real^(3,1)finite_sum->real^3) (B:num->real^(3,1)finite_sum->real^3) J z.
     &0 < h /\ h < &1 / &2 /\ (!j. smooth_map_on (ns_local_domain h qbig) (A j)) /\
     z IN ns_local_domain h qbig
     ==> ns_prefix_vel A B J z =
         (ns_curl (A 0) z + B 0 z) + vsum(1..J) (\j. ns_curl (A j) z + B j z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_prefix_vel] THEN
  MP_TAC(ISPECL [`A:num->real^(3,1)finite_sum->real^3`; `0`; `J:num`; `z:real^(3,1)finite_sum`]
         NS_PF_SUM_CURL_VSUM) THEN
  ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `ns_local_domain h qbig` THEN ASM_SIMP_TAC[NS_PF_SUM_OPEN_DOMAIN];
    ALL_TAC] THEN
  DISCH_THEN SUBST1_TAC THEN
  SIMP_TAC[VSUM_CLAUSES_LEFT; LE_0; ADD_CLAUSES; VSUM_ADD_NUMSEG] THEN VECTOR_ARITH_TAC);;

(* Jets of the prefix velocity on the shell Xin <= X <= Xext, with a power   *)
(* loss KU independent of J.                                                  *)
let NS_PF_SUM_NS_PREFIX_JET = prove
 (`!h qbig Xin Xext (A:num->real^(3,1)finite_sum->real^3) (B:num->real^(3,1)finite_sum->real^3)
    (gn:num->real) (ell:num->real) (K:num->real) J m.
     &0 < h /\ h < &1 / &2 /\ qbig <= &1 /\
     (!j. smooth_map_on (ns_local_domain h qbig) (A j) /\
          smooth_map_on (ns_local_domain h qbig) (B j)) /\
     (!j. 1 <= j ==> &0 < gn j) /\
     (!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 4) l
            ==> ?C b. !z. z IN ns_local_domain h qbig
                          ==> norm(iterated_partial l (A j) z) <=
                              C * (&1 + abs(log(ns_qq h z))) pow b *
                              ns_qq h z rpow (gn j - ell(LENGTH l)) /\
                              norm(iterated_partial l (B j) z) <=
                              C * (&1 + abs(log(ns_qq h z))) pow b *
                              ns_qq h z rpow (gn j - ell(LENGTH l))) /\
     (!l. ALL (\i. 1 <= i /\ i <= 4) l
          ==> ?C b. !z. z IN ns_local_domain h qbig /\ Xin <= ns_XX h z /\ ns_XX h z <= Xext
                        ==> norm(iterated_partial l (\z. ns_curl (A 0) z + B 0 z) z) <=
                            C * (&1 + abs(log(ns_qq h z))) pow b *
                            ns_qq h z rpow (--(K (LENGTH l))))
     ==> ?CU. &0 <= CU /\
              !z. z IN ns_local_domain h qbig /\ Xin <= ns_XX h z /\ ns_XX h z <= Xext
                  ==> ns_jet_bound (SUC m) {z} (ns_prefix_vel A B J)
                        (CU * ns_qq h z rpow
                              (--(sum(0..SUC m) (\i. abs(K i)) +
                                  sum(0..SUC(SUC m)) (\i. abs(ell i)) + &1)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REPLICATE_TAC 3 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "AB") (LABEL_TAC "W0")) THEN
  ABBREV_TAC `KU = sum(0..SUC m) (\i. abs((K:num->real) i)) +
                   sum(0..SUC(SUC m)) (\i. abs((ell:num->real) i)) + &1` THEN
  SUBGOAL_THEN `&0 <= sum(0..SUC m) (\i. abs((K:num->real) i)) /\
                &0 <= sum(0..SUC m) (\i. abs((ell:num->real) i)) /\
                sum(0..SUC m) (\i. abs((ell:num->real) i)) <= sum(0..SUC(SUC m)) (\i. abs(ell i))`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`K:num->real`; `SUC m`; `SUC m`] NS_PF_SUM_ELL_SUM_MONO) THEN
    MP_TAC(SPECL [`ell:num->real`; `SUC m`; `SUC(SUC m)`] NS_PF_SUM_ELL_SUM_MONO) THEN
    REWRITE_TAC[LE_REFL; ARITH_RULE `SUC m <= SUC(SUC m)`] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `open(ns_local_domain h qbig)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_SUM_OPEN_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN ns_local_domain h qbig ==> &0 < ns_qq h z /\ ns_qq h z <= &1`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPECL [`h:real`; `qbig:real`; `z:real^(3,1)finite_sum`] NS_PF_SUM_DOMAIN_QQ) THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* stage 0 *)
  MP_TAC(ISPECL [`\z. ns_curl ((A:num->real^(3,1)finite_sum->real^3) 0) z + (B:num->real^(3,1)finite_sum->real^3) 0 z`;
                 `ns_qq h`;
                 `{z:real^(3,1)finite_sum | z IN ns_local_domain h qbig /\ Xin <= ns_XX h z /\ ns_XX h z <= Xext}`;
                 `&0`; `K:num->real`] NS_PF_SUM_WJET_ABS) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; NS_PF_SUM_DIM4; REAL_ARITH `&0 - x = --x`] THEN
    CONJ_TAC THENL [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` STRIP_ASSUME_TAC o SPEC `SUC m`) THEN
  (* increments *)
  SUBGOAL_THEN
   `!j. 1 <= j
        ==> ?Cv. &0 <= Cv /\
                 !z. z IN ns_local_domain h qbig
                     ==> ns_jet_bound (SUC m) {z}
                           (\z. ns_curl ((A:num->real^(3,1)finite_sum->real^3) j) z +
                                (B:num->real^(3,1)finite_sum->real^3) j z)
                           (Cv * ns_qq h z rpow (--KU))`
  MP_TAC THENL
   [X_GEN_TAC `j:num` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`(A:num->real^(3,1)finite_sum->real^3) j`; `ns_qq h`;
                   `ns_local_domain h qbig`; `(gn:num->real) j`; `ell:num->real`]
           NS_PF_SUM_WJET_ABS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[NS_PF_SUM_DIM4] THEN REPEAT STRIP_TAC THEN
      USE_THEN "AB" (MP_TAC o SPECL [`j:num`; `l:num list`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `b:num` ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`C:real`; `b:num`] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `Ca:real` STRIP_ASSUME_TAC o SPEC `SUC(SUC m)`) THEN
    MP_TAC(ISPECL [`(B:num->real^(3,1)finite_sum->real^3) j`; `ns_qq h`;
                   `ns_local_domain h qbig`; `(gn:num->real) j`; `ell:num->real`]
           NS_PF_SUM_WJET_ABS) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[NS_PF_SUM_DIM4] THEN REPEAT STRIP_TAC THEN
      USE_THEN "AB" (MP_TAC o SPECL [`j:num`; `l:num list`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `b:num` ASSUME_TAC)) THEN
      MAP_EVERY EXISTS_TAC [`C:real`; `b:num`] THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `Cb:real` STRIP_ASSUME_TAC o SPEC `SUC m`) THEN
    EXISTS_TAC `&3 * Ca + Cb:real` THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < ns_qq h z /\ ns_qq h z <= &1` STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC NS_JET_BOUND_LE THEN
    EXISTS_TAC `&3 * (Ca * ns_qq h z rpow ((gn:num->real) j -
                                          sum(0..SUC(SUC m)) (\i. abs((ell:num->real) i)) - &1)) +
                Cb * ns_qq h z rpow (gn j - sum(0..SUC m) (\i. abs(ell i)) - &1)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_SUM_JET_ADD_SUB THEN EXISTS_TAC `ns_local_domain h qbig` THEN
      ASM_SIMP_TAC[SING_SUBSET; SMOOTH_MAP_ON_NS_CURL; ETA_AX] THEN
      MATCH_MP_TAC NS_PF_SUM_JET_CURL_SUB THEN EXISTS_TAC `ns_local_domain h qbig` THEN
      ASM_SIMP_TAC[SING_SUBSET];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < (gn:num->real) j` ASSUME_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN
     `Ca * ns_qq h z rpow ((gn:num->real) j - sum(0..SUC(SUC m)) (\i. abs((ell:num->real) i)) - &1) <=
      Ca * ns_qq h z rpow (--KU) /\
      Cb * ns_qq h z rpow (gn j - sum(0..SUC m) (\i. abs(ell i)) - &1) <=
      Cb * ns_qq h z rpow (--KU)`
    MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC RPOW_MONO_INV THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "KU" THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  GEN_REWRITE_TAC (LAND_CONV o BINDER_CONV) [RIGHT_IMP_EXISTS_THM] THEN
  REWRITE_TAC[SKOLEM_THM] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cv:num->real` (LABEL_TAC "CV")) THEN
  EXISTS_TAC `C0 + sum(1..J) (\j. (Cv:num->real) j)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_ADD THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SUM_POS_LE_NUMSEG THEN
    REPEAT STRIP_TAC THEN USE_THEN "CV" (MP_TAC o SPEC `p:num`) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_qq h z /\ ns_qq h z <= &1` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_SUM_JET_EQ_OPEN_SUB THEN EXISTS_TAC `ns_local_domain h qbig` THEN
  EXISTS_TAC `\z. (ns_curl ((A:num->real^(3,1)finite_sum->real^3) 0) z +
                   (B:num->real^(3,1)finite_sum->real^3) 0 z) +
                  vsum(1..J) (\j. ns_curl (A j) z + B j z)` THEN
  ASM_SIMP_TAC[SING_SUBSET] THEN CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_PF_SUM_PREFIX_VEL_EQ THEN
    MAP_EVERY EXISTS_TAC [`h:real`; `qbig:real`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_JET_BOUND_LE THEN
  EXISTS_TAC `C0 * ns_qq h z rpow (&0 - sum(0..SUC m) (\i. abs((K:num->real) i)) - &1) +
              sum(1..J) (\j. (Cv:num->real) j * ns_qq h z rpow (--KU))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SUM_JET_ADD_SUB THEN EXISTS_TAC `ns_local_domain h qbig` THEN
    ASM_SIMP_TAC[SING_SUBSET] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_NS_CURL; ETA_AX];
      MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[FINITE_NUMSEG] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_NS_CURL; ETA_AX];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[IN_ELIM_THM];
      MATCH_MP_TAC NS_PF_SUM_JET_VSUM_SUB THEN EXISTS_TAC `ns_local_domain h qbig` THEN
      REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      CONJ_TAC THENL [ASM_REWRITE_TAC[SING_SUBSET]; ALL_TAC] THEN
      X_GEN_TAC `j:num` THEN STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_NS_CURL; ETA_AX];
        USE_THEN "CV" (MP_TAC o SPEC `j:num`) THEN ASM_SIMP_TAC[]]];
    ALL_TAC] THEN
  REWRITE_TAC[SUM_RMUL; REAL_ADD_RDISTRIB; ETA_AX] THEN MATCH_MP_TAC REAL_LE_ADD2 THEN
  REWRITE_TAC[REAL_LE_REFL] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC RPOW_MONO_INV THEN ASM_REWRITE_TAC[] THEN EXPAND_TAC "KU" THEN
  ASM_REAL_ARITH_TAC);;

print_string "NS_PF_SUM_F10_LOADED\n";;

(* ========================================================================= *)
(* Fragment f11: Step 3 of Lemma 5.4 for the stage sums (5.36): the         *)
(* residual of the cut sums is flat at q = 0, uniformly on the domain.       *)
(* For (l, N): choose J with g_(J+1)/2 - L(m+3) >= N + 2 + KU and            *)
(* rho_J >= N + 1 + Kr(m); where q < 1/(2 a_J) the cut sums are the prefix   *)
(* 0..J plus tails of size q^(g_(J+1)/2 - L), and (5.39) bounds the change.  *)
(* ========================================================================= *)

let NS_PF_SUM_FLAT_ARITH = prove
 (`!q G KU N c CU.
     &0 < q /\ q <= &1 /\ &0 <= KU /\ &N + KU <= G /\ &0 <= c /\ &0 <= CU
     ==> c * (&4 * q rpow G) * (&1 + CU * q rpow (--KU) + &4 * q rpow G) <=
         c * &4 * (&5 + CU) * q pow N`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= q rpow (--KU)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SUM_RPOW_NEG_GE1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `q rpow G <= &1` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_1_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= q rpow G` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `q rpow G * q rpow (--KU) <= q pow N` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD; GSYM RPOW_POW] THEN MATCH_MP_TAC RPOW_MONO_INV THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(&4 * q rpow G) * (&1 + CU * q rpow (--KU) + &4 * q rpow G) <=
    &4 * (&5 + CU) * (q rpow G * q rpow (--KU))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= q rpow G * q rpow (--KU)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `q rpow G <= q rpow G * q rpow (--KU)` ASSUME_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `q rpow G * q rpow G <= q rpow G * q rpow (--KU)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= CU * q rpow G * q rpow (--KU)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  TRANS_TAC REAL_LE_TRANS `&4 * (&5 + CU) * (q rpow G * q rpow (--KU))` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_SUM_FLAT_ARITH2 = prove
 (`!q b Cr C' Clr x N.
     &0 < q /\ q <= &1 /\ &0 <= Clr /\ (&1 + abs(log q)) pow b <= Clr * q rpow (--(&1)) /\
     &N + &1 <= x
     ==> Cr * (&1 + abs(log q)) pow b * q rpow x + C' * q pow N <=
         (abs Cr * Clr + abs C') * q pow N`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= (&1 + abs(log q)) pow b` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= q rpow x /\ &0 <= q pow N` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LE; REAL_POW_LE; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `q rpow (--(&1)) * q rpow x <= q pow N` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_ADD; GSYM RPOW_POW] THEN MATCH_MP_TAC RPOW_MONO_INV THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&1 + abs(log q)) pow b * q rpow x <= Clr * q pow N` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `(Clr * q rpow (--(&1))) * q rpow x` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `Cr * (&1 + abs(log q)) pow b * q rpow x <= abs Cr * Clr * q pow N`
  ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `abs Cr * (&1 + abs(log q)) pow b * q rpow x` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]];
    ALL_TAC] THEN
  SUBGOAL_THEN `C' * q pow N <= abs C' * q pow N` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_LE]; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* Smoothness of the prefix and tail fields on the domain.                   *)
let NS_PF_SUM_NS_SMOOTH_PARTS = prove
 (`!h qbig (chi:real->real) (a:num->real) (A:num->real^(3,1)finite_sum->real^3)
    (B:num->real^(3,1)finite_sum->real^3) (P:num->real^(3,1)finite_sum->real^1) J.
     &0 < h /\ h < &1 / &2 /\
     smooth_map_on (:real^1) (lift o chi o drop) /\ (!s. &1 <= s ==> chi s = &0) /\
     &0 < a 1 /\ (!j. &2 * a j <= a (SUC j)) /\
     (!j. smooth_map_on (ns_local_domain h qbig) (A j) /\
          smooth_map_on (ns_local_domain h qbig) (B j) /\
          smooth_map_on (ns_local_domain h qbig) (P j))
     ==> smooth_map_on (ns_local_domain h qbig) (ns_prefix_vel A B J) /\
         smooth_map_on (ns_local_domain h qbig) (ns_prefix_pr P J) /\
         smooth_map_on (ns_local_domain h qbig)
           (\z. ns_curl (\z. ns_pfs_cut h chi a A z - vsum(1..J) (\j. A j z)) z +
                (ns_pfs_cut h chi a B z - vsum(1..J) (\j. B j z))) /\
         smooth_map_on (ns_local_domain h qbig)
           (\z. ns_pfs_cut h chi a P z - vsum(1..J) (\j. P j z))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_local_domain h qbig)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_SUM_OPEN_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (ns_local_domain h qbig) (ns_pfs_cut h chi a (A:num->real^(3,1)finite_sum->real^3)) /\
    smooth_map_on (ns_local_domain h qbig) (ns_pfs_cut h chi a (B:num->real^(3,1)finite_sum->real^3)) /\
    smooth_map_on (ns_local_domain h qbig) (ns_pfs_cut h chi a (P:num->real^(3,1)finite_sum->real^1))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`h:real`; `qbig:real`; `chi:real->real`; `a:num->real`;
                     `A:num->real^(3,1)finite_sum->real^3`] NS_PF_SUM_CUT_SMOOTH);
      MP_TAC(ISPECL [`h:real`; `qbig:real`; `chi:real->real`; `a:num->real`;
                     `B:num->real^(3,1)finite_sum->real^3`] NS_PF_SUM_CUT_SMOOTH);
      MP_TAC(ISPECL [`h:real`; `qbig:real`; `chi:real->real`; `a:num->real`;
                     `P:num->real^(3,1)finite_sum->real^1`] NS_PF_SUM_CUT_SMOOTH)] THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  REWRITE_TAC[ns_prefix_vel; ns_prefix_pr] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC SMOOTH_MAP_ON_NS_CURL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[FINITE_NUMSEG];
      MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[FINITE_NUMSEG]];
    MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[FINITE_NUMSEG];
    MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC SMOOTH_MAP_ON_NS_CURL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[FINITE_NUMSEG];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[FINITE_NUMSEG]] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[FINITE_NUMSEG]);;

print_string "NS_PF_SUM_F11_LOADED\n";;

(* ========================================================================= *)
(* Fragment f12: the flatness (5.36) of the residual of the cut stage sums. *)
(* ========================================================================= *)

let NS_PF_SUM_NS_FLAT = prove
 (`!h qbig Xin Xext (chi:real->real) (a:num->real) (A:num->real^(3,1)finite_sum->real^3)
    (B:num->real^(3,1)finite_sum->real^3) (P:num->real^(3,1)finite_sum->real^1)
    (gn:num->real) (ell:num->real) (K:num->real) (rho:num->real) (Kr:num->real).
     &0 < h /\ h < &1 / &2 /\ &0 < qbig /\ qbig <= &1 /\
     smooth_map_on (:real^1) (lift o chi o drop) /\ (!s. &1 <= s ==> chi s = &0) /\
     &0 < a 1 /\ (!j. &2 * a j <= a (SUC j)) /\
     (!j. smooth_map_on (ns_local_domain h qbig) (A j) /\
          smooth_map_on (ns_local_domain h qbig) (B j) /\
          smooth_map_on (ns_local_domain h qbig) (P j)) /\
     (!j. 1 <= j ==> &0 < gn j) /\ (!i j. 1 <= i /\ i <= j ==> gn i <= gn j) /\
     (!M. ?j. M <= gn j) /\
     (!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 4) l
            ==> ?C b. !z. z IN ns_local_domain h qbig
                          ==> norm(iterated_partial l (A j) z) <=
                              C * (&1 + abs(log(ns_qq h z))) pow b *
                              ns_qq h z rpow (gn j - ell(LENGTH l)) /\
                              norm(iterated_partial l (B j) z) <=
                              C * (&1 + abs(log(ns_qq h z))) pow b *
                              ns_qq h z rpow (gn j - ell(LENGTH l))) /\
     (!J l z. 1 <= J /\ ALL (\i. 1 <= i /\ i <= 4) l /\ LENGTH l <= J + 1 /\
              z IN ns_local_domain h qbig /\ ns_qq h z < inv(&2 * a J)
              ==> norm(iterated_partial l
                         (\z. ns_pfs_cut h chi a A z - vsum(1..J) (\j. A j z)) z) <=
                  inv(&2) pow J * ns_qq h z rpow (gn(SUC J) / &2 - ns_pfs_loss ell (LENGTH l)) /\
                  norm(iterated_partial l
                         (\z. ns_pfs_cut h chi a B z - vsum(1..J) (\j. B j z)) z) <=
                  inv(&2) pow J * ns_qq h z rpow (gn(SUC J) / &2 - ns_pfs_loss ell (LENGTH l)) /\
                  norm(iterated_partial l
                         (\z. ns_pfs_cut h chi a P z - vsum(1..J) (\j. P j z)) z) <=
                  inv(&2) pow J * ns_qq h z rpow (gn(SUC J) / &2 - ns_pfs_loss ell (LENGTH l))) /\
     (!l. ALL (\i. 1 <= i /\ i <= 4) l
          ==> ?C b. !z. z IN ns_local_domain h qbig /\ Xin <= ns_XX h z /\ ns_XX h z <= Xext
                        ==> norm(iterated_partial l (\z. ns_curl (A 0) z + B 0 z) z) <=
                            C * (&1 + abs(log(ns_qq h z))) pow b *
                            ns_qq h z rpow (--(K (LENGTH l)))) /\
     (!M. ?J. M <= rho J) /\
     (!J l. ALL (\i. 1 <= i /\ i <= 4) l
            ==> ?C b. !N. ?C'.
                  !z. z IN ns_local_domain h qbig
                      ==> norm(iterated_partial l
                                 (\z. ns_residual (&1) (ns_prefix_vel A B J)
                                                  (ns_prefix_pr P J) z) z)
                          <= C * ns_qlog h z pow b * ns_qq h z rpow (rho J - Kr (LENGTH l)) +
                             C' * ns_qq h z pow N) /\
     (!j z. 1 <= j /\ z IN ns_local_domain h qbig /\ (ns_XX h z <= Xin \/ Xext <= ns_XX h z)
            ==> A j z = vec 0 /\ B j z = vec 0 /\ P j z = vec 0)
     ==> !l N. ALL (\i. 1 <= i /\ i <= 4) l
               ==> ?C q1. &0 < q1 /\
                     !z. z IN ns_local_domain h qbig /\ ns_qq h z <= q1
                         ==> norm(iterated_partial l
                                (\z. ns_residual (&1)
                                       (\z. ns_curl (ns_cutsum h chi a A) z + ns_cutsum h chi a B z)
                                       (ns_cutsum h chi a P) z) z)
                             <= C * ns_qq h z pow N`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REPLICATE_TAC 11 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "AB") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "TL") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "W0") MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "RES") (LABEL_TAC "VAN")) THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `N:num`] THEN DISCH_TAC THEN
  ABBREV_TAC `m = LENGTH(l:num list)` THEN
  ABBREV_TAC `KU = sum(0..SUC m) (\i. abs((K:num->real) i)) +
                   sum(0..SUC(SUC m)) (\i. abs((ell:num->real) i)) + &1` THEN
  SUBGOAL_THEN `&0 <= KU` ASSUME_TAC THENL
   [EXPAND_TAC "KU" THEN
    MP_TAC(SPECL [`K:num->real`; `SUC m`; `SUC m`] NS_PF_SUM_ELL_SUM_MONO) THEN
    MP_TAC(SPECL [`ell:num->real`; `SUC(SUC m)`; `SUC(SUC m)`] NS_PF_SUM_ELL_SUM_MONO) THEN
    REWRITE_TAC[LE_REFL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `gn:num->real` NS_PF_SUM_GAIN_EVENTUALLY) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `J0:num` STRIP_ASSUME_TAC o
             SPEC `&2 * (&N + &2 + KU + ns_pfs_loss ell (m + 3))`) THEN
  MP_TAC(SPEC `rho:num->real` NS_PF_SUM_UNBOUNDED_TAIL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `J:num` STRIP_ASSUME_TAC o
             SPECL [`J0 + m + 2`; `&N + &1 + (Kr:num->real) m`]) THEN
  ABBREV_TAC `G = gn(SUC J) / &2 - ns_pfs_loss ell (m + 3)` THEN
  SUBGOAL_THEN `&N + KU <= G` ASSUME_TAC THENL
   [EXPAND_TAC "G" THEN
    SUBGOAL_THEN `&2 * (&N + &2 + KU + ns_pfs_loss ell (m + 3)) <= gn(SUC J)` MP_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* the prefix velocity jets on the shell *)
  MP_TAC(ISPECL [`h:real`; `qbig:real`; `Xin:real`; `Xext:real`;
                 `A:num->real^(3,1)finite_sum->real^3`; `B:num->real^(3,1)finite_sum->real^3`;
                 `gn:num->real`; `ell:num->real`; `K:num->real`; `J:num`; `m:num`]
         NS_PF_SUM_NS_PREFIX_JET) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `CU:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "UJ"))) THEN
  (* the residual of the prefix *)
  REMOVE_THEN "RES" (MP_TAC o SPECL [`J:num`; `l:num list`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cr:real` (X_CHOOSE_THEN `br:num` (MP_TAC o SPEC `N:num`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `C':real` (LABEL_TAC "RJ")) THEN
  MP_TAC(SPECL [`br:num`; `&1`] NS_PF_SUM_LOG_ABSORB) THEN REWRITE_TAC[REAL_LT_01] THEN
  DISCH_THEN(X_CHOOSE_THEN `Clr:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 < (a:num->real) J` ASSUME_TAC THENL
   [MP_TAC(SPEC `a:num->real` NS_PF_SUM_SCHED_POS) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `(abs Cr * Clr + abs C') + (&10 * &2 pow m * &2) * &4 * (&5 + CU)` THEN
  EXISTS_TAC `inv(&2 * (a:num->real) J) / &2` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN REWRITE_TAC[REAL_LT_INV_EQ] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `qbig:real`; `z:real^(3,1)finite_sum`] NS_PF_SUM_DOMAIN_QQ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_qq h z < inv(&2 * (a:num->real) J) /\ ns_qq h z <= &1` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `inv(&2 * (a:num->real) J) / &2` THEN
      ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(REAL_ARITH `&0 < x ==> x / &2 < x`) THEN
      REWRITE_TAC[REAL_LT_INV_EQ] THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `qbig:real`; `chi:real->real`; `a:num->real`;
                 `A:num->real^(3,1)finite_sum->real^3`; `B:num->real^(3,1)finite_sum->real^3`;
                 `P:num->real^(3,1)finite_sum->real^1`; `J:num`] NS_PF_SUM_NS_SMOOTH_PARTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_local_domain h qbig)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_SUM_OPEN_DOMAIN]; ALL_TAC] THEN
  (* the decomposition: residual = prefix residual + difference *)
  ABBREV_TAC
   `Ev = \z. ns_curl (\z. ns_pfs_cut h chi a (A:num->real^(3,1)finite_sum->real^3) z -
                          vsum(1..J) (\j. A j z)) z +
             (ns_pfs_cut h chi a (B:num->real^(3,1)finite_sum->real^3) z - vsum(1..J) (\j. B j z))` THEN
  ABBREV_TAC
   `Tp = \z. ns_pfs_cut h chi a (P:num->real^(3,1)finite_sum->real^1) z - vsum(1..J) (\j. P j z)` THEN
  SUBGOAL_THEN
   `iterated_partial l
      (\z. ns_residual (&1)
             (\z. ns_curl (ns_cutsum h chi a (A:num->real^(3,1)finite_sum->real^3)) z +
                  ns_cutsum h chi a (B:num->real^(3,1)finite_sum->real^3) z)
             (ns_cutsum h chi a (P:num->real^(3,1)finite_sum->real^1)) z) z =
    iterated_partial l (\z. ns_residual (&1) (ns_prefix_vel A B J) (ns_prefix_pr P J) z) z +
    iterated_partial l
      (\z. ns_residual (&1) (\z. ns_prefix_vel A B J z + (Ev:real^(3,1)finite_sum->real^3) z)
                            (\z. ns_prefix_pr P J z + (Tp:real^(3,1)finite_sum->real^1) z) z -
           ns_residual (&1) (ns_prefix_vel A B J) (ns_prefix_pr P J) z) z`
  SUBST1_TAC THENL
   [TRANS_TAC EQ_TRANS
     `iterated_partial l
        (\z. ns_residual (&1) (\z. ns_prefix_vel (A:num->real^(3,1)finite_sum->real^3)
                                    (B:num->real^(3,1)finite_sum->real^3) J z +
                                   (Ev:real^(3,1)finite_sum->real^3) z)
                              (\z. ns_prefix_pr (P:num->real^(3,1)finite_sum->real^1) J z +
                                   (Tp:real^(3,1)finite_sum->real^1) z) z) z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN
      EXISTS_TAC `ns_local_domain h qbig` THEN ASM_REWRITE_TAC[] THEN
      X_GEN_TAC `y:real^(3,1)finite_sum` THEN DISCH_TAC THEN
      MATCH_MP_TAC NS_PF_SUM_RESID_LOCAL THEN EXISTS_TAC `ns_local_domain h qbig` THEN
      ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:real^(3,1)finite_sum` THEN DISCH_TAC THEN
      MAP_EVERY EXPAND_TAC ["Ev"; "Tp"] THEN
      MATCH_MP_TAC NS_PF_SUM_NS_SPLIT THEN EXISTS_TAC `qbig:real` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `smooth_map_on (ns_local_domain h qbig)
        (\z. ns_residual (&1) (ns_prefix_vel (A:num->real^(3,1)finite_sum->real^3)
                                (B:num->real^(3,1)finite_sum->real^3) J)
                              (ns_prefix_pr (P:num->real^(3,1)finite_sum->real^1) J) z) /\
      smooth_map_on (ns_local_domain h qbig)
        (\z. ns_residual (&1) (\z. ns_prefix_vel A B J z + (Ev:real^(3,1)finite_sum->real^3) z)
                              (\z. ns_prefix_pr P J z + (Tp:real^(3,1)finite_sum->real^1) z) z)`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[ETA_AX] THEN CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_NS_RESIDUAL THEN
      ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MAP_EVERY EXPAND_TAC ["Ev"; "Tp"] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`l:num list`; `ns_local_domain h qbig`;
                   `\z. ns_residual (&1) (ns_prefix_vel (A:num->real^(3,1)finite_sum->real^3)
                                (B:num->real^(3,1)finite_sum->real^3) J)
                              (ns_prefix_pr (P:num->real^(3,1)finite_sum->real^1) J) z`;
                   `\z. ns_residual (&1) (\z. ns_prefix_vel (A:num->real^(3,1)finite_sum->real^3)
                                (B:num->real^(3,1)finite_sum->real^3) J z + (Ev:real^(3,1)finite_sum->real^3) z)
                              (\z. ns_prefix_pr (P:num->real^(3,1)finite_sum->real^1) J z +
                                   (Tp:real^(3,1)finite_sum->real^1) z) z -
                        ns_residual (&1) (ns_prefix_vel A B J) (ns_prefix_pr P J) z`]
           NS_JET_ITERATED_PARTIAL_ADD) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[REAL_ADD_RDISTRIB] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(x:real^3) <= a /\ norm(y:real^3) <= b ==> norm(x + y) <= a + b`) THEN
  CONJ_TAC THENL
   [(* the prefix residual *)
    REMOVE_THEN "RJ" (MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN REWRITE_TAC[ns_qlog] THEN
    MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
    MATCH_MP_TAC NS_PF_SUM_FLAT_ARITH2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the difference: inside or outside the shell *)
  ASM_CASES_TAC `Xin <= ns_XX h z /\ ns_XX h z <= Xext` THENL
   [ALL_TAC;
    SUBGOAL_THEN
     `iterated_partial l
        (\z. ns_residual (&1) (\z. ns_prefix_vel (A:num->real^(3,1)finite_sum->real^3)
                                    (B:num->real^(3,1)finite_sum->real^3) J z +
                                   (Ev:real^(3,1)finite_sum->real^3) z)
                              (\z. ns_prefix_pr (P:num->real^(3,1)finite_sum->real^1) J z +
                                   (Tp:real^(3,1)finite_sum->real^1) z) z -
             ns_residual (&1) (ns_prefix_vel A B J) (ns_prefix_pr P J) z) z = vec 0`
    SUBST1_TAC THENL
     [MAP_EVERY EXPAND_TAC ["Ev"; "Tp"] THEN MATCH_MP_TAC NS_PF_SUM_NS_OUTSIDE THEN
      MAP_EVERY EXISTS_TAC [`qbig:real`; `Xin:real`; `Xext:real`] THEN
      ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[NORM_0] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE] THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[REAL_POW_LE; REAL_POS] THEN ASM_REAL_ARITH_TAC]] THEN
  MP_TAC(ISPECL [`h:real`; `qbig:real`; `chi:real->real`; `a:num->real`;
                 `A:num->real^(3,1)finite_sum->real^3`; `B:num->real^(3,1)finite_sum->real^3`;
                 `P:num->real^(3,1)finite_sum->real^1`; `gn:num->real`; `ell:num->real`;
                 `J:num`; `m:num`; `z:real^(3,1)finite_sum`] NS_PF_SUM_NS_TAIL_JETS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`m:num`; `&1`; `ns_local_domain h qbig`;
                 `ns_prefix_vel (A:num->real^(3,1)finite_sum->real^3)
                                (B:num->real^(3,1)finite_sum->real^3) J`;
                 `Ev:real^(3,1)finite_sum->real^3`;
                 `ns_prefix_pr (P:num->real^(3,1)finite_sum->real^1) J`;
                 `Tp:real^(3,1)finite_sum->real^1`; `z:real^(3,1)finite_sum`;
                 `CU * ns_qq h z rpow (--KU)`; `&4 * ns_qq h z rpow G`]
         NS_PF_SUM_RESID_DIFF_JET) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC REAL_LE_MUL THEN
        ASM_SIMP_TAC[RPOW_POS_LE; REAL_LT_IMP_LE; REAL_POS] THEN NO_TAC) THEN
    REMOVE_THEN "UJ" (MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_jet_bound; IN_SING; NS_PF_SUM_DIM4] THEN
  DISCH_THEN(MP_TAC o SPECL [`l:num list`; `z:real^(3,1)finite_sum`]) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  MATCH_MP_TAC(REAL_ARITH `b <= c ==> a <= b ==> a <= c`) THEN
  MP_TAC(SPECL [`ns_qq h z`; `G:real`; `KU:real`; `N:num`; `&10 * &2 pow m * &2`; `CU:real`]
         NS_PF_SUM_FLAT_ARITH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN SIMP_TAC[REAL_POW_LE; REAL_POS];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_NUM] THEN REAL_ARITH_TAC);;

print_string "NS_PF_SUM_F12_LOADED\n";;

(* ========================================================================= *)
(* Fragment f13: the theorem NS_LEMMA_5_4_NS (Lemma 5.4 for the stage sums  *)
(* of Proposition 9.9), assembled from the generic summation (thresholds,   *)
(* schedule, smoothness, tails), the azimuthal and divergence properties of *)
(* cut sums and the flatness NS_PF_SUM_NS_FLAT.                             *)
(* ========================================================================= *)

let NS_PF_SUM_NORM3_LE = prove
 (`!(x:real^M) (y:real^N) (w:real^P) c.
     norm x + norm y + norm w <= c ==> norm x <= c /\ norm y <= c /\ norm w <= c`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPEC `x:real^M` NORM_POS_LE) THEN MP_TAC(ISPEC `y:real^N` NORM_POS_LE) THEN
  MP_TAC(ISPEC `w:real^P` NORM_POS_LE) THEN REAL_ARITH_TAC);;

(* The schedule above three threshold sequences, with 1/a_1 < qbig.          *)
let NS_PF_SUM_SCHED3 = prove
 (`!(T1:num->real) T2 T3 qbig.
     &0 < qbig
     ==> ?a. (!j. T1 j <= a j /\ T2 j <= a j /\ T3 j <= a j) /\
             (!j. &0 < a j) /\ (!j. &2 * a j <= a (SUC j)) /\ inv(a 1) < qbig`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `\j. max ((T1:num->real) j) (max ((T2:num->real) j)
                    (max ((T3:num->real) j) (&2 / qbig)))` NS_PF_SUM_SCHED_EXISTS) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `a:num->real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "M") STRIP_ASSUME_TAC) THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [GEN_TAC THEN USE_THEN "M" (MP_TAC o SPEC `j:num`) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&2 / qbig <= (a:num->real) 1` ASSUME_TAC THENL
   [USE_THEN "M" (MP_TAC o SPEC `1`) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  TRANS_TAC REAL_LET_TRANS `inv(&2 / qbig)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_INV2 THEN ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < &2`];
    REWRITE_TAC[REAL_INV_DIV] THEN ASM_REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* THE GENERIC CORE (Lemma 5.4, Steps 1-2, support-local form): for every    *)
(* family of increments X_j (j >= 1) on the local domain with the bounds    *)
(* (5.30) (log factors, arbitrary losses ell), there are thresholds Tl such *)
(* that for EVERY doubling schedule a above them the cut sum (5.34)          *)
(*   (G1) is smooth on the domain, and on t < 1 when 1/a_1 < q0 (the added   *)
(*        terms extend by zero across q = q0);                               *)
(*   (G2) satisfies the tail estimate (5.35) with the explicit loss          *)
(*        ns_pfs_loss ell m = sum(0..m)|ell| + 2m, for all orders <= J + 1;  *)
(*   (G3) keeps jet bounds on {c1 <= q <= c2}, c2 < q0 (locally finite sum). *)
(* The threshold form lets several families share one schedule and admits  *)
(* arbitrary lower bounds b_j (as the Prop 5.5 form NS_LEMMA_5_4 of         *)
(* ns_p55_l54.ml does).                                                      *)
(* ------------------------------------------------------------------------- *)

let NS_PF_SUM_GENERIC = prove
 (`!h q0 (chi:real->real) (X:num->real^(3,1)finite_sum->real^N) (g:num->real) (ell:num->real).
     &0 < h /\ h < &1 / &2 /\ &0 < q0 /\ q0 <= &1 /\
     smooth_map_on (:real^1) (lift o chi o drop) /\
     (!s. s <= &1 / &2 ==> chi s = &1) /\ (!s. &1 <= s ==> chi s = &0) /\
     (!j. 1 <= j ==> &0 < g j) /\ (!i j. 1 <= i /\ i <= j ==> g i <= g j) /\
     (!j. 1 <= j ==> smooth_map_on (ns_local_domain h q0) (X j)) /\
     (!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 4) l
            ==> ?C b. !z. z IN ns_local_domain h q0
                          ==> norm(iterated_partial l (X j) z) <=
                              C * (&1 + abs(log(ns_qq h z))) pow b *
                              ns_qq h z rpow (g j - ell(LENGTH l)))
     ==> ?Tl. !a. (!j. 1 <= j ==> Tl j <= a j) /\ &0 < a 1 /\ (!j. &2 * a j <= a (SUC j))
                  ==> smooth_map_on (ns_local_domain h q0) (ns_pfs_cut h chi a X) /\
                      (inv(a 1) < q0
                       ==> smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1}
                                         (ns_pfs_cut h chi a X)) /\
                      (!J l z. 1 <= J /\ ALL (\i. 1 <= i /\ i <= 4) l /\ LENGTH l <= J + 1 /\
                               z IN ns_local_domain h q0 /\ ns_qq h z < inv(&2 * a J)
                               ==> norm(iterated_partial l
                                          (\z. ns_pfs_cut h chi a X z - vsum(1..J) (\j. X j z)) z) <=
                                   inv(&2) pow J *
                                   ns_qq h z rpow (g(SUC J) / &2 - ns_pfs_loss ell (LENGTH l))) /\
                      (!(P:real^(3,1)finite_sum->bool) c1 c2.
                          &0 < c1 /\ c1 <= c2 /\ c2 < q0 /\
                          (!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 4) l
                                 ==> ?M. !z. z IN ns_local_domain h q0 /\ P z /\
                                             c1 <= ns_qq h z /\ ns_qq h z <= c2
                                             ==> norm(iterated_partial l (X j) z) <= M)
                          ==> !l. ALL (\i. 1 <= i /\ i <= 4) l
                                  ==> ?M. !z. z IN ns_local_domain h q0 /\ P z /\
                                              c1 <= ns_qq h z /\ ns_qq h z <= c2
                                              ==> norm(iterated_partial l (ns_pfs_cut h chi a X) z)
                                                  <= M)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `q0:real`; `chi:real->real`; `X:num->real^(3,1)finite_sum->real^N`;
                 `g:num->real`; `ell:num->real`] NS_PF_SUM_THRESHOLD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `Tl:num->real` THEN DISCH_TAC THEN
  X_GEN_TAC `a:num->real` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `q0:real`; `chi:real->real`; `a:num->real`;
                 `X:num->real^(3,1)finite_sum->real^N`] NS_PF_SUM_CUT_SMOOTH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN ASSUME_TAC) THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SUM_TAIL THEN
    EXISTS_TAC `Tl:num->real` THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real`; `q0:real`; `chi:real->real`; `a:num->real`;
                   `X:num->real^(3,1)finite_sum->real^N`; `P:real^(3,1)finite_sum->bool`;
                   `c1:real`; `c2:real`] NS_PF_SUM_CUT_COMPACT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

let NS_PF_SUM_CUTSUM_SMOOTH = prove
 (`!h qbig (chi:real->real) (a:num->real) (X:num->real^(3,1)finite_sum->real^N).
     &0 < h /\ h < &1 / &2 /\
     smooth_map_on (:real^1) (lift o chi o drop) /\ (!s. &1 <= s ==> chi s = &0) /\
     &0 < a 1 /\ (!j. &2 * a j <= a (SUC j)) /\
     (!j. smooth_map_on (ns_local_domain h qbig) (X j))
     ==> smooth_map_on (ns_local_domain h qbig) (ns_cutsum h chi a X)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_cutsum h chi a (X:num->real^(3,1)finite_sum->real^N) =
                (\z. X 0 z + ns_pfs_cut h chi a X z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SIMP_TAC[NS_PF_SUM_CUTSUM_EQ]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN
  ASM_SIMP_TAC[ETA_AX; NS_PF_SUM_OPEN_DOMAIN] THEN
  MP_TAC(ISPECL [`h:real`; `qbig:real`; `chi:real->real`; `a:num->real`;
                 `X:num->real^(3,1)finite_sum->real^N`] NS_PF_SUM_CUT_SMOOTH) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1));;

let NS_LEMMA_5_4_NS = prove
 (`!h qbig Xin Xext (A:num->real^(3,1)finite_sum->real^3) (B:num->real^(3,1)finite_sum->real^3)
    (P:num->real^(3,1)finite_sum->real^1).
    &0 < h /\ h < &1 / &2 /\ &0 < Xin /\
    ns_stage_estimates h qbig A B P /\ ns_stage_structure h qbig Xin Xext A B P
    ==> ?(chi:real->real) (a:num->real).
          smooth_map_on (:real^1) (lift o chi o drop) /\
          (!s. s <= &1 / &2 ==> chi s = &1) /\ (!s. &1 <= s ==> chi s = &0) /\
          &0 < a 1 /\ (!j. &2 * a j <= a (SUC j)) /\ inv(a 1) < qbig /\
          smooth_map_on (ns_local_domain h qbig) (ns_cutsum h chi a A) /\
          smooth_map_on (ns_local_domain h qbig) (ns_cutsum h chi a B) /\
          smooth_map_on (ns_local_domain h qbig) (ns_cutsum h chi a P) /\
          (!z. z IN ns_local_domain h qbig
               ==> ns_cutsum h chi a B z$3 = &0 /\
                   fstcart z$1 * ns_cutsum h chi a B z$1 + fstcart z$2 * ns_cutsum h chi a B z$2 = &0 /\
                   ns_div (ns_cutsum h chi a B) z = &0) /\
          (!l N. ALL (\i. 1 <= i /\ i <= 4) l
                 ==> ?C q1. &0 < q1 /\
                       !z. z IN ns_local_domain h qbig /\ ns_qq h z <= q1
                           ==> norm(iterated_partial l
                                      (\z. ns_residual (&1)
                                             (\z. ns_curl (ns_cutsum h chi a A) z + ns_cutsum h chi a B z)
                                             (ns_cutsum h chi a P) z) z)
                               <= C * ns_qq h z pow N)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_stage_estimates; ns_stage_structure] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (CONJUNCTS_THEN2 (LABEL_TAC "AZ") (LABEL_TAC "VAN"))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (X_CHOOSE_THEN `gn:num->real` (X_CHOOSE_THEN `ell:num->real`
      (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "EST"))))))
    (CONJUNCTS_THEN2 (LABEL_TAC "WIN")
      (X_CHOOSE_THEN `rho:num->real` (X_CHOOSE_THEN `Kr:num->real`
        (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "RES")))))) THEN
  MP_TAC NS_PF_SUM_CHI_PROPS THEN STRIP_TAC THEN
  (* per-field bounds *)
  SUBGOAL_THEN
   `(!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 4) l
           ==> ?C b. !z. z IN ns_local_domain h qbig
                         ==> norm(iterated_partial l ((A:num->real^(3,1)finite_sum->real^3) j) z) <=
                             C * (&1 + abs(log(ns_qq h z))) pow b *
                             ns_qq h z rpow (gn j - ell(LENGTH l)) /\
                             norm(iterated_partial l ((B:num->real^(3,1)finite_sum->real^3) j) z) <=
                             C * (&1 + abs(log(ns_qq h z))) pow b *
                             ns_qq h z rpow (gn j - ell(LENGTH l)) /\
                             norm(iterated_partial l ((P:num->real^(3,1)finite_sum->real^1) j) z) <=
                             C * (&1 + abs(log(ns_qq h z))) pow b *
                             ns_qq h z rpow (gn j - ell(LENGTH l)))`
  (LABEL_TAC "EST3") THENL
   [REPEAT STRIP_TAC THEN USE_THEN "EST" (MP_TAC o SPECL [`j:num`; `l:num list`]) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:num` THEN
    REWRITE_TAC[ns_qlog] THEN DISCH_TAC THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN
    DISCH_TAC THEN MATCH_MP_TAC NS_PF_SUM_NORM3_LE THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 4) l
           ==> ?C b. !z. z IN ns_local_domain h qbig
                         ==> norm(iterated_partial l ((A:num->real^(3,1)finite_sum->real^3) j) z) <=
                             C * (&1 + abs(log(ns_qq h z))) pow b *
                             ns_qq h z rpow (gn j - ell(LENGTH l))) /\
    (!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 4) l
           ==> ?C b. !z. z IN ns_local_domain h qbig
                         ==> norm(iterated_partial l ((B:num->real^(3,1)finite_sum->real^3) j) z) <=
                             C * (&1 + abs(log(ns_qq h z))) pow b *
                             ns_qq h z rpow (gn j - ell(LENGTH l))) /\
    (!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 4) l
           ==> ?C b. !z. z IN ns_local_domain h qbig
                         ==> norm(iterated_partial l ((P:num->real^(3,1)finite_sum->real^1) j) z) <=
                             C * (&1 + abs(log(ns_qq h z))) pow b *
                             ns_qq h z rpow (gn j - ell(LENGTH l))) /\
    (!j l. 1 <= j /\ ALL (\i. 1 <= i /\ i <= 4) l
           ==> ?C b. !z. z IN ns_local_domain h qbig
                         ==> norm(iterated_partial l ((A:num->real^(3,1)finite_sum->real^3) j) z) <=
                             C * (&1 + abs(log(ns_qq h z))) pow b *
                             ns_qq h z rpow (gn j - ell(LENGTH l)) /\
                             norm(iterated_partial l ((B:num->real^(3,1)finite_sum->real^3) j) z) <=
                             C * (&1 + abs(log(ns_qq h z))) pow b *
                             ns_qq h z rpow (gn j - ell(LENGTH l)))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT STRIP_TAC THEN
    USE_THEN "EST3" (MP_TAC o SPECL [`j:num`; `l:num list`]) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `b:num` THEN
    DISCH_TAC THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  (* thresholds from the generic core, one per field *)
  MP_TAC(ISPECL [`h:real`; `qbig:real`; `ns_pfs_chi`; `A:num->real^(3,1)finite_sum->real^3`;
                 `gn:num->real`; `ell:num->real`] NS_PF_SUM_GENERIC) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `TA:num->real` (LABEL_TAC "GA")) THEN
  MP_TAC(ISPECL [`h:real`; `qbig:real`; `ns_pfs_chi`; `B:num->real^(3,1)finite_sum->real^3`;
                 `gn:num->real`; `ell:num->real`] NS_PF_SUM_GENERIC) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `TB:num->real` (LABEL_TAC "GB")) THEN
  MP_TAC(ISPECL [`h:real`; `qbig:real`; `ns_pfs_chi`; `P:num->real^(3,1)finite_sum->real^1`;
                 `gn:num->real`; `ell:num->real`] NS_PF_SUM_GENERIC) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `TP:num->real` (LABEL_TAC "GP")) THEN
  (* the schedule *)
  MP_TAC(SPECL [`TA:num->real`; `TB:num->real`; `TP:num->real`; `qbig:real`] NS_PF_SUM_SCHED3) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`ns_pfs_chi`; `a:num->real`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `open(ns_local_domain h qbig)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_SUM_OPEN_DOMAIN]; ALL_TAC] THEN
  (* smoothness of the cut sums *)
  REPLICATE_TAC 3
   (CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_SUM_CUTSUM_SMOOTH THEN ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  CONJ_TAC THENL
   [(* azimuthal and divergence-free *)
    X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`h:real`; `qbig:real`; `z:real^(3,1)finite_sum`] NS_PF_SUM_DOMAIN_QQ) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`h:real`; `ns_pfs_chi`; `a:num->real`; `B:num->real^(3,1)finite_sum->real^3`;
                   `z:real^(3,1)finite_sum`] NS_PF_SUM_CUT_AZI) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
      USE_THEN "AZ" (MP_TAC o SPECL [`j:num`; `z:real^(3,1)finite_sum`]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    STRIP_TAC THEN
    USE_THEN "AZ" (MP_TAC o SPECL [`0`; `z:real^(3,1)finite_sum`]) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `ns_cutsum h ns_pfs_chi a (B:num->real^(3,1)finite_sum->real^3) z$3 = &0 /\
      fstcart z$1 * ns_cutsum h ns_pfs_chi a B z$1 + fstcart z$2 * ns_cutsum h ns_pfs_chi a B z$2 = &0`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[MATCH_MP NS_PF_SUM_CUTSUM_EQ (CONJUNCT2(CONJUNCT2 NS_PF_SUM_CHI_PROPS));
                  VECTOR_ADD_COMPONENT] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `fstcart z$1 * (B:num->real^(3,1)finite_sum->real^3) 0 z$1 +
                   fstcart z$2 * B 0 z$2 = &0` THEN
      UNDISCH_TAC `fstcart z$1 * ns_pfs_cut h ns_pfs_chi a (B:num->real^(3,1)finite_sum->real^3) z$1 +
                   fstcart z$2 * ns_pfs_cut h ns_pfs_chi a B z$2 = &0` THEN
      CONV_TAC REAL_RING;
      ALL_TAC] THEN
    SUBGOAL_THEN `ns_cutsum h ns_pfs_chi a (B:num->real^(3,1)finite_sum->real^3) =
                  (\z. B 0 z + ns_pfs_cut h ns_pfs_chi a B z)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SIMP_TAC[NS_PF_SUM_CUTSUM_EQ]; ALL_TAC] THEN
    MP_TAC(ISPECL [`(B:num->real^(3,1)finite_sum->real^3) 0`;
                   `ns_pfs_cut h ns_pfs_chi a (B:num->real^(3,1)finite_sum->real^3)`;
                   `z:real^(3,1)finite_sum`] NS_PF_SUM_DIV_ADD) THEN
    ANTS_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `ns_local_domain h qbig` THEN ASM_SIMP_TAC[] THEN
      MP_TAC(ISPECL [`h:real`; `qbig:real`; `ns_pfs_chi`; `a:num->real`;
                     `B:num->real^(3,1)finite_sum->real^3`] NS_PF_SUM_CUT_SMOOTH) THEN
      ASM_SIMP_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
      ALL_TAC] THEN
    REWRITE_TAC[ETA_AX] THEN DISCH_THEN SUBST1_TAC THEN
    MP_TAC(ISPECL [`h:real`; `qbig:real`; `ns_pfs_chi`; `a:num->real`;
                   `B:num->real^(3,1)finite_sum->real^3`] NS_PF_SUM_CUT_DIV) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[] THEN REPEAT STRIP_TAC THEN
      USE_THEN "AZ" (MP_TAC o SPECL [`j:num`; `z':real^(3,1)finite_sum`]) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `z:real^(3,1)finite_sum` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[REAL_ADD_RID];
    ALL_TAC] THEN
  (* the tails *)
  SUBGOAL_THEN
   `!J l z. 1 <= J /\ ALL (\i. 1 <= i /\ i <= 4) l /\ LENGTH l <= J + 1 /\
            z IN ns_local_domain h qbig /\ ns_qq h z < inv(&2 * a J)
            ==> norm(iterated_partial l
                       (\z. ns_pfs_cut h ns_pfs_chi a (A:num->real^(3,1)finite_sum->real^3) z -
                            vsum(1..J) (\j. A j z)) z) <=
                inv(&2) pow J * ns_qq h z rpow (gn(SUC J) / &2 - ns_pfs_loss ell (LENGTH l)) /\
                norm(iterated_partial l
                       (\z. ns_pfs_cut h ns_pfs_chi a (B:num->real^(3,1)finite_sum->real^3) z -
                            vsum(1..J) (\j. B j z)) z) <=
                inv(&2) pow J * ns_qq h z rpow (gn(SUC J) / &2 - ns_pfs_loss ell (LENGTH l)) /\
                norm(iterated_partial l
                       (\z. ns_pfs_cut h ns_pfs_chi a (P:num->real^(3,1)finite_sum->real^1) z -
                            vsum(1..J) (\j. P j z)) z) <=
                inv(&2) pow J * ns_qq h z rpow (gn(SUC J) / &2 - ns_pfs_loss ell (LENGTH l))`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT CONJ_TAC THENL
     [USE_THEN "GA" (MP_TAC o SPEC `a:num->real`);
      USE_THEN "GB" (MP_TAC o SPEC `a:num->real`);
      USE_THEN "GP" (MP_TAC o SPEC `a:num->real`)] THEN
    (ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC]) THEN
    DISCH_THEN(MP_TAC o CONJUNCT1 o CONJUNCT2 o CONJUNCT2) THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the residual flatness *)
  REMOVE_THEN "WIN" (MP_TAC o SPECL [`Xin:real`; `Xext:real`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:num->real` (LABEL_TAC "K")) THEN
  MATCH_MP_TAC NS_PF_SUM_NS_FLAT THEN
  MAP_EVERY EXISTS_TAC [`Xin:real`; `Xext:real`; `gn:num->real`; `ell:num->real`;
                        `K:num->real`; `rho:num->real`; `Kr:num->real`] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[GSYM ns_qlog] THEN ASM_REWRITE_TAC[]);;

(* The theorem NS_CUTSUM_ONESIDED: one-sided compact jet bounds of all stages *)
(* pass to the cut sum (only finitely many cut terms on c1 <= q <= c2).       *)
let NS_CUTSUM_ONESIDED = prove
 (`!h qbig (chi:real->real) (a:num->real) (X:num->real^(3,1)finite_sum->real^N).
    &0 < h /\ h < &1 / &2 /\ &0 < qbig /\
    smooth_map_on (:real^1) (lift o chi o drop) /\ (!s. &1 <= s ==> chi s = &0) /\
    &0 < a 1 /\ (!j. &2 * a j <= a (SUC j)) /\
    (!j. smooth_map_on (ns_local_domain h qbig) (X j)) /\
    (!j K0 c1 c2 l. compact K0 /\ &0 < c1 /\ c1 <= c2 /\ c2 < qbig /\ ALL (\i. 1 <= i /\ i <= 4) l
                    ==> ?M. !z. z IN ns_local_domain h qbig /\ fstcart z IN K0 /\
                                c1 <= ns_qq h z /\ ns_qq h z <= c2
                                ==> norm(iterated_partial l (X j) z) <= M)
    ==> !K0 c1 c2 l. compact K0 /\ &0 < c1 /\ c1 <= c2 /\ c2 < qbig /\ ALL (\i. 1 <= i /\ i <= 4) l
                     ==> ?M. !z. z IN ns_local_domain h qbig /\ fstcart z IN K0 /\
                                 c1 <= ns_qq h z /\ ns_qq h z <= c2
                                 ==> norm(iterated_partial l (ns_cutsum h chi a X) z) <= M`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  REPLICATE_TAC 7 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(LABEL_TAC "HX") THEN
  MAP_EVERY X_GEN_TAC [`K0:real^3->bool`; `c1:real`; `c2:real`; `l:num list`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_local_domain h qbig)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_SUM_OPEN_DOMAIN]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_local_domain h qbig)
                  (ns_pfs_cut h chi a (X:num->real^(3,1)finite_sum->real^N))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:real`; `qbig:real`; `chi:real->real`; `a:num->real`;
                   `X:num->real^(3,1)finite_sum->real^N`] NS_PF_SUM_CUT_SMOOTH) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(ACCEPT_TAC o CONJUNCT1);
    ALL_TAC] THEN
  USE_THEN "HX" (MP_TAC o SPECL [`0`; `K0:real^3->bool`; `c1:real`; `c2:real`; `l:num list`]) THEN
  (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN
  DISCH_THEN(X_CHOOSE_THEN `M0:real` (LABEL_TAC "M0")) THEN
  MP_TAC(ISPECL [`h:real`; `qbig:real`; `chi:real->real`; `a:num->real`;
                 `X:num->real^(3,1)finite_sum->real^N`;
                 `\z:real^(3,1)finite_sum. fstcart z IN (K0:real^3->bool)`; `c1:real`; `c2:real`]
         NS_PF_SUM_CUT_COMPACT) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    USE_THEN "HX" (MP_TAC o SPECL [`j:num`; `K0:real^3->bool`; `c1:real`; `c2:real`;
                                   `l':num list`]) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC]) THEN DISCH_THEN ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `M1:real` (LABEL_TAC "M1")) THEN
  EXISTS_TAC `M0 + M1:real` THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `iterated_partial l (ns_cutsum h chi a (X:num->real^(3,1)finite_sum->real^N)) z =
    iterated_partial l (X 0) z + iterated_partial l (ns_pfs_cut h chi a X) z`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `ns_cutsum h chi a (X:num->real^(3,1)finite_sum->real^N) =
                  (\z. X 0 z + ns_pfs_cut h chi a X z)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN ASM_SIMP_TAC[NS_PF_SUM_CUTSUM_EQ]; ALL_TAC] THEN
    MP_TAC(ISPECL [`l:num list`; `ns_local_domain h qbig`;
                   `(X:num->real^(3,1)finite_sum->real^N) 0`;
                   `ns_pfs_cut h chi a (X:num->real^(3,1)finite_sum->real^N)`]
           NS_JET_ITERATED_PARTIAL_ADD) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(NORM_ARITH
   `norm(x:real^N) <= a /\ norm(y:real^N) <= b ==> norm(x + y) <= a + b`) THEN
  CONJ_TAC THENL
   [REMOVE_THEN "M0" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REMOVE_THEN "M1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]);;

print_string "NS_PF_SUM_F13_LOADED\n";;

