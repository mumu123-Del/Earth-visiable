(* ========================================================================= *)
(* Unit ns_t46_a4tools2: the window-free generic tools of ns_t46_a4c         *)
(* (CONE_A), shared with the other parts of the proof of Prop A.4            *)
(* (CONE_B, CONE_C). The lemma names keep their NS_T46A4C_ prefix.           *)
(*   u1: comparison principle COMP (f' >= kap g' on [a,b]), LMUL3,          *)
(*       HALF_SPLIT, INT_LE0, SMOOTH1_AT, MMAP_PV, DETA_PETA, F_CHAIN, F0.   *)
(*   u2: L0_GLOBAL (l0 <= 3/5, and l0 <= 0 for y >= 1), L0_GE (l0 >= -1),   *)
(*       EXP65, TM_BOUND, A2_TAIL_PT (A(y)^2 <= e^(6/5) A(y0)^2 e^-(y-y0)), *)
(*       TM_TH_CONT, A_CONT, TAIL (integrability and the tail bound          *)
(*       8 W A(y0)^2 of (A Tm)^2 w on [y0, oo)), TH_SMOOTH, W_SPLIT,          *)
(*       TH_WEIGHTS, TB_ARITH, T_BOUNDS (T2, T1, T0 for 0 <= y0 <= yend).     *)
(*   u3: PI0_SMOOTH, PI0_DERIV, TWO_POWER_INTEGRAL, REF_SPEC, REF_MOMENTS     *)
(*       (x <= 1), CP_WIN, CA_REF, CA_SUBST and P_WIN (log x <= yend).        *)
(*   u4: GAMMA_DERIV and QCOMP_GEN (the MF_ODE comparison for Qs on any       *)
(*       [a,b] in (0, oo)).                                                  *)
(* ========================================================================= *)

needs "src/ns_t46_a4tools.ml";;

prioritize_real();;

type_invention_error := true;;

(* ns_t46_a4tools2 u1: generic real-analysis tools: the comparison       *)
(* principle, the half-line split, comparison of integrals off 0, the     *)
(* eta-partials of moment maps, the chain rule for f, f(0) = 1.           *)

(* Comparison principle: f' >= kap g' on [a,b] gives f - kap g increasing.    *)
let NS_T46A4C_COMP = prove
 (`!f g (S:real->real) (G:real->real) kap a b.
     a <= b /\
     (!x. a <= x /\ x <= b
          ==> (f has_real_derivative S x) (atreal x) /\
              (g has_real_derivative G x) (atreal x) /\ kap * G x <= S x)
     ==> f a - kap * g a <= f b - kap * g b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\x:real. f x - kap * g x`; `\x:real. S x - kap * G x`;
                 `real_interval[a,b]`; `a:real`; `b:real`]
                HAS_REAL_DERIVATIVE_INCREASING_IMP) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[IS_REALINTERVAL_INTERVAL; IN_REAL_INTERVAL] THEN
  ASM_REWRITE_TAC[REAL_LE_REFL] THEN CONJ_TAC THEN X_GEN_TAC `x:real` THEN STRIP_TAC THENL
   [MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_SUB THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_SIMP_TAC[]];
    FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

(* k X P Q <= X P S from k Q <= S and X P >= 0.                              *)
let NS_T46A4C_LMUL3 = prove
 (`!k X P Q S. &0 <= X * P /\ k * Q <= S ==> k * X * P * Q <= X * P * S`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`X * P:real`; `k * Q:real`; `S:real`] REAL_LE_LMUL) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* Splitting a half-line integral at b >= a.                                   *)
let NS_T46A4C_HALF_SPLIT = prove
 (`!f:real->real a b.
     a <= b /\ f real_integrable_on real_interval[a,b] /\ f real_integrable_on {x | b <= x}
     ==> f real_integrable_on {x | a <= x} /\
         real_integral {x | a <= x} f =
         real_integral (real_interval[a,b]) f + real_integral {x | b <= x} f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(f has_real_integral (real_integral (real_interval[a,b]) f +
                         real_integral {x | b <= x} f)) {x | a <= x}`
  MP_TAC THENL
   [SUBGOAL_THEN `{x | a <= x} = real_interval[a,b] UNION {x | b <= x}` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_UNION; IN_ELIM_THM; IN_REAL_INTERVAL] THEN
      UNDISCH_TAC `a <= b` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC HAS_REAL_INTEGRAL_UNION THEN
    ASM_REWRITE_TAC[GSYM HAS_REAL_INTEGRAL_INTEGRAL] THEN
    MATCH_MP_TAC REAL_NEGLIGIBLE_SUBSET THEN EXISTS_TAC `{b:real}` THEN
    REWRITE_TAC[REAL_NEGLIGIBLE_SING; SUBSET; IN_INTER; IN_SING; IN_ELIM_THM;
                IN_REAL_INTERVAL] THEN REAL_ARITH_TAC;
    MESON_TAC[real_integrable_on; REAL_INTEGRAL_UNIQUE]]);;

(* Comparison of integrals over [0,x] ignoring the point 0.                     *)
let NS_T46A4C_INT_LE0 = prove
 (`!f:real->real g:real->real x.
     f real_integrable_on real_interval[&0,x] /\ g real_integrable_on real_interval[&0,x] /\
     (!t. &0 < t /\ t <= x ==> f t <= g t)
     ==> real_integral (real_interval[&0,x]) f <= real_integral (real_interval[&0,x]) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!t. t IN real_interval[&0,x] DIFF {&0}
                    ==> (\t. if t = &0 then (g:real->real) t else (f:real->real) t) t = f t` ASSUME_TAC THENL
   [REWRITE_TAC[IN_DIFF; IN_SING] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `real_integral (real_interval[&0,x]) (f:real->real) =
                real_integral (real_interval[&0,x]) (\t. if t = &0 then (g:real->real) t else (f:real->real) t)`
  SUBST1_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `{&0}` THEN
    ASM_REWRITE_TAC[REAL_NEGLIGIBLE_SING];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_INTEGRAL_LE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REWRITE_RULE[IMP_IMP] REAL_INTEGRABLE_SPIKE) THEN
    MAP_EVERY EXISTS_TAC [`f:real->real`; `{&0}`] THEN
    ASM_REWRITE_TAC[REAL_NEGLIGIBLE_SING];
    REWRITE_TAC[IN_REAL_INTERVAL] THEN X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[REAL_LE_REFL] THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&0 <= t` THEN UNDISCH_TAC `~(t = &0)` THEN REAL_ARITH_TAC]);;

let NS_T46A4C_SMOOTH1_AT = prove
 (`!g:real->real x. smooth_map_on (:real^1) (lift o g o drop) ==> g real_continuous atreal x`,
  MESON_TAC[NS_T46A4A_SMOOTH1_CONT]);;

(* Moment maps: values and eta-partials.                                      *)
let NS_T46A4C_MMAP_PV = prove
 (`!(m:real->real->real) x s. ns_pv (ns_bp_mmap m) x s = m x s`,
  REWRITE_TAC[ns_pv; ns_bp_mmap; VECTOR_2; LIFT_DROP]);;

let NS_T46A4C_DETA_PETA = prove
 (`!(m:real->real->real) x eta. ns_bp_deta m x eta = ns_peta (ns_bp_mmap m) x eta`,
  REWRITE_TAC[ns_bp_deta; ns_peta]);;

let NS_T46A4C_F_CHAIN =
  CONJUNCTS(REWRITE_RULE[FORALL_AND_THM]
    (MATCH_MP HAS_REAL_DERIVATIVE_CHAIN_UNIV NS_T46A4T_F_DERIV));;

let NS_T46A4C_F0 = prove
 (`ns_l49r_f (&0) = &1`,
  REWRITE_TAC[ns_l49r_f] THEN CONV_TAC REAL_RAT_REDUCE_CONV);;

(* ns_t46_a4tools2 u2: the schedule l0 on all of R, the decay of A,        *)
(* continuity of the weights, the half-line tail bound of (A Tm)^2 w and  *)
(* the constants T2, T1, T0 of Pi0 against y0 in [0, yend].               *)

(* The schedule l0 everywhere: l0 <= 3/5, and l0 <= 0 from y = 1 on.          *)
let NS_T46A4C_L0_GLOBAL = prove
 (`!Md lam h.
     &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam
     ==> (!y. ns_l49r_l0 Md lam h y <= &3 / &5) /\
         (!y. &1 <= y ==> ns_l49r_l0 Md lam h y <= &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4A_STAGES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `!y. (&1 <= y ==> ns_l49r_l0 Md lam h y <= &0) /\ ns_l49r_l0 Md lam h y <= &3 / &5`
  (fun th -> REWRITE_TAC[th]) THEN
  X_GEN_TAC `y:real` THEN REWRITE_TAC[ns_l49r_l0] THEN
  MAP_EVERY (fun t -> MP_TAC(SPEC t NS_T46A4A_SIG_BASIC))
   [`y:real`; `y - (ns_l49r_Td Md + &1)`; `y - ns_l49r_yrel Md lam`;
    `y - (ns_l49r_yrel Md lam + &1 + ns_l49r_Tl h)`] THEN
  ABBREV_TAC `S1 = ns_l49_sig y` THEN
  ABBREV_TAC `S2 = ns_l49_sig (y - (ns_l49r_Td Md + &1))` THEN
  ABBREV_TAC `S3 = ns_l49_sig (y - ns_l49r_yrel Md lam)` THEN
  ABBREV_TAC `S4 = ns_l49_sig (y - (ns_l49r_yrel Md lam + &1 + ns_l49r_Tl h))` THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  ASM_CASES_TAC `y - (ns_l49r_yrel Md lam + &1 + ns_l49r_Tl h) <= &0` THENL
   [SUBGOAL_THEN `S4 = &0` SUBST_ALL_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `ns_l49r_Tl h`)) (concl th) && is_imp (concl th) &&
        rhs(snd(dest_imp(concl th))) = `&0`)) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [DISCH_TAC THEN
      SUBGOAL_THEN `S1 = &1` SUBST_ALL_TAC THENL
       [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> concl th = `&1 <= y ==> S1 = &1`)) THEN
        ASM_REWRITE_TAC[];
        ALL_TAC] THEN
      SUBGOAL_THEN `&0 <= lam * S2 /\ &0 <= (&1 - lam) * S3` MP_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `&0 < lam` THEN UNDISCH_TAC `lam < &1 / &1000` THEN REAL_ARITH_TAC;
        REAL_ARITH_TAC];
      SUBGOAL_THEN `&0 <= lam * S2 /\ &0 <= (&1 - lam) * S3 /\ &0 <= &3 / &5 * S1` MP_TAC THENL
       [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `&0 < lam` THEN UNDISCH_TAC `lam < &1 / &1000` THEN REAL_ARITH_TAC;
        REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `S1 = &1 /\ S2 = &1 /\ S3 = &1` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    MAP_EVERY UNDISCH_TAC
     [`~(y - (ns_l49r_yrel Md lam + &1 + ns_l49r_Tl h) <= &0)`; `&0 < ns_l49r_Tl h`;
      `&11 < ns_l49r_Td Md`;
      `ns_l49r_Td Md + &2 + ns_l49r_Tw lam = ns_l49r_yps Md lam`;
      `&60 <= ns_l49r_Tw lam`; `&13000 < &13 / lam`;
      `ns_l49r_yps Md lam + &13 / lam = ns_l49r_yend Md lam`; `&1 <= log (inv lam)`;
      `ns_l49r_yend Md lam + &200 + &30 * log (inv lam) = ns_l49r_yrel Md lam`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(&1 - h) * S4 <= &1 - h` MP_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `(&1 - h) * (&1 - s) >= &0 ==> (&1 - h) * s <= &1 - h`) THEN
    REWRITE_TAC[real_ge] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    UNDISCH_TAC `S4 <= &1` THEN UNDISCH_TAC `&2 * h < lam` THEN
    UNDISCH_TAC `lam < &1 / &1000` THEN REAL_ARITH_TAC;
    UNDISCH_TAC `&0 < h` THEN REAL_ARITH_TAC]);;

(* l0 >= -1 everywhere.                                                        *)
let NS_T46A4C_L0_GE = prove
 (`!Md lam h y.
     &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam
     ==> --(&1) <= ns_l49r_l0 Md lam h y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_l49r_l0] THEN
  MAP_EVERY (fun t -> MP_TAC(SPEC t NS_T46A4A_SIG_BASIC))
   [`y:real`; `y - (ns_l49r_Td Md + &1)`; `y - ns_l49r_yrel Md lam`;
    `y - (ns_l49r_yrel Md lam + &1 + ns_l49r_Tl h)`] THEN
  ABBREV_TAC `S1 = ns_l49_sig y` THEN
  ABBREV_TAC `S2 = ns_l49_sig (y - (ns_l49r_Td Md + &1))` THEN
  ABBREV_TAC `S3 = ns_l49_sig (y - ns_l49r_yrel Md lam)` THEN
  ABBREV_TAC `S4 = ns_l49_sig (y - (ns_l49r_yrel Md lam + &1 + ns_l49r_Tl h))` THEN
  REPEAT(DISCH_THEN STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `&0 <= &3 / &5 * (&1 - S1) /\ lam * S2 <= lam /\
                (&1 - lam) * S3 <= &1 - lam /\ &0 <= (&1 - h) * S4` MP_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN UNDISCH_TAC `S1 <= &1` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `&0 <= l * (&1 - s) ==> l * s <= l`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN UNDISCH_TAC `S2 <= &1` THEN UNDISCH_TAC `&0 < lam` THEN
      REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `&0 <= l * (&1 - s) ==> l * s <= l`) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN UNDISCH_TAC `S3 <= &1` THEN
      UNDISCH_TAC `lam < &1 / &1000` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&2 * h < lam` THEN UNDISCH_TAC `lam < &1 / &1000` THEN REAL_ARITH_TAC];
    REAL_ARITH_TAC]);;

(* exp(6/5) <= 4.                                                             *)
let NS_T46A4C_EXP65 = prove
 (`exp(&6 / &5) <= &4`,
  SUBGOAL_THEN `exp(&1) <= &272 / &100` ASSUME_TAC THENL
   [MP_TAC E_APPROX_32 THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&6 / &5 = &1 + &1 / &5` SUBST1_TAC THENL
   [CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_ADD] THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(&272 / &100) * (&7 / &5)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_EXP_POS_LE; NS_T46A4T_NUMS];
    CONV_TAC REAL_RAT_REDUCE_CONV]);;

(* Tm is in (0, sqrt 2].                                                       *)
let NS_T46A4C_TM_BOUND = prove
 (`!Md lam h y. &0 < h /\ h < &1 / &2
     ==> &0 < ns_l49r_Tm Md lam h y /\ ns_l49r_Tm Md lam h y pow 2 <= &2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `y:real`] NS_T46A4A_TM_VALUES) THEN
  ANTS_TAC THENL [UNDISCH_TAC `h < &1 / &2` THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
                  STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= ns_l49r_rho h /\ ns_l49r_rho h <= &1 / &4` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_l49r_rho] THEN UNDISCH_TAC `&0 < h` THEN UNDISCH_TAC `h < &1 / &2` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPEC `ns_l49r_rho h` NS_T46A4A_FO) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y - ns_l49r_ytail Md lam h`) THEN STRIP_TAC THEN
  REWRITE_TAC[ns_l49r_Tm] THEN
  ABBREV_TAC `u = ns_l49_fo (ns_l49r_rho h) (y - ns_l49r_ytail Md lam h)` THEN
  ABBREV_TAC `r = ns_l49r_rho h` THEN
  SUBGOAL_THEN `&0 < &1 - r` ASSUME_TAC THENL
   [UNDISCH_TAC `r <= &1 / &4` THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_DIV] THEN
  SUBGOAL_THEN `&0 < (&1 - r) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1` THEN CONJ_TAC THENL
   [ONCE_REWRITE_TAC[GSYM REAL_POW_ONE] THEN
    REWRITE_TAC[REAL_POW_ONE] THEN
    MATCH_MP_TAC(REAL_ARITH `u * u <= &1 * &1 ==> u pow 2 <= &1`) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&1 - r <= u` THEN UNDISCH_TAC `&0 < &1 - r` THEN REAL_ARITH_TAC;
    SUBGOAL_THEN `(&3 / &4) * (&3 / &4) <= (&1 - r) * (&1 - r)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN UNDISCH_TAC `r <= &1 / &4` THEN REAL_ARITH_TAC;
      REAL_ARITH_TAC]]);;

(* Pointwise decay of A^2 beyond any y0 >= 0.                                  *)
let NS_T46A4C_A2_TAIL_PT = prove
 (`!Md Pstar lam h y0 y.
     &0 < Md /\ &0 < Pstar /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\
     &0 <= y0 /\ y0 <= y
     ==> ns_l49r_A Md Pstar lam h y pow 2 <=
         exp(&6 / &5) * ns_l49r_A Md Pstar lam h y0 pow 2 * exp(--(y - y0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4C_L0_GLOBAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `!z. --(&1) <= ns_l49r_l0 Md lam h z` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_T46A4C_L0_GE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_l49r_LA Md lam h y - ns_l49r_LA Md lam h y0 <= &3 / &5 - (y - y0) / &2`
  ASSUME_TAC THENL
   [ASM_CASES_TAC `y <= &1` THENL
     [MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `y0:real`; `y:real`; `--(&1)`; `&3 / &5`]
                   NS_T46A4T_LA_MVT) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
                      ALL_TAC] THEN
      UNDISCH_TAC `y <= &1` THEN UNDISCH_TAC `&0 <= y0` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_CASES_TAC `&1 <= y0` THENL
     [MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `y0:real`; `y:real`; `--(&1)`; `&0`]
                   NS_T46A4T_LA_MVT) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN UNDISCH_TAC `&1 <= y0` THEN
        UNDISCH_TAC `y0 <= y'` THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `y0:real`; `&1`; `--(&1)`; `&3 / &5`]
                 NS_T46A4T_LA_MVT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `~(&1 <= y0)` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `&1`; `y:real`; `--(&1)`; `&0`]
                 NS_T46A4T_LA_MVT) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [UNDISCH_TAC `~(y <= &1)` THEN REAL_ARITH_TAC;
        GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      ALL_TAC] THEN
    UNDISCH_TAC `~(&1 <= y0)` THEN UNDISCH_TAC `~(y <= &1)` THEN UNDISCH_TAC `&0 <= y0` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_l49r_A; REAL_POW_MUL] THEN
  REWRITE_TAC[GSYM REAL_EXP_N; GSYM REAL_EXP_ADD] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `e * (p * a) * b = p * (e * a * b)`] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN
  REWRITE_TAC[GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
  UNDISCH_TAC `ns_l49r_LA Md lam h y - ns_l49r_LA Md lam h y0 <= &3 / &5 - (y - y0) / &2` THEN
  REAL_ARITH_TAC);;

(* Continuity of the weights Tm, th and of A.                                  *)
let NS_T46A4C_TM_TH_CONT = prove
 (`!Md lam h y. &0 < h /\ h < &1 / &2
     ==> ns_l49r_Tm Md lam h real_continuous atreal y /\
         ns_l49r_th Md lam real_continuous atreal y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC NS_T46A4C_SMOOTH1_AT THEN REWRITE_TAC[o_DEF] THENL
   [SUBGOAL_THEN `!y. ns_l49r_Tm Md lam h y =
                      ns_l49_fo (ns_l49r_rho h) (y - ns_l49r_ytail Md lam h) /
                      (&1 - ns_l49r_rho h)` (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[ns_l49r_Tm]; ALL_TAC] THEN
    NS_T46A4A_SL2_TAC NS_T46A4A_SHAPES_1D [] THEN
    REWRITE_TAC[OPEN_UNIV; IN_UNIV; ns_l49r_rho] THEN
    UNDISCH_TAC `&0 < h` THEN UNDISCH_TAC `h < &1 / &2` THEN REAL_ARITH_TAC;
    SUBGOAL_THEN `!y. ns_l49r_th Md lam y =
                      &1 - ns_l49_sig ((y - ns_l49r_yend Md lam) / &200)`
    (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[ns_l49r_th]; ALL_TAC] THEN
    NS_T46A4A_SL2_TAC NS_T46A4A_SHAPES_1D [] THEN
    REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN REAL_ARITH_TAC]);;

let NS_T46A4C_A_CONT = prove
 (`!Md Pstar lam h y.
     &0 < Md /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam
     ==> ns_l49r_A Md Pstar lam h real_continuous atreal y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_T46A4C_SMOOTH1_AT THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`] NS_T46A4A_LA_SMOOTH) THEN
  ASM_SIMP_TAC[]);;

(* Integrability and the tail bound for (A Tm)^2 w on a half-line [y0, oo).   *)
let NS_T46A4C_TAIL = prove
 (`!Md Pstar lam h (w:real->real) W y0.
     &0 < Md /\ &0 < Pstar /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\
     &0 <= y0 /\ (!y. w real_continuous atreal y) /\
     (!y. y0 <= y ==> &0 <= w y /\ w y <= W)
     ==> (\y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 * w y)
           real_integrable_on {y | y0 <= y} /\
         &0 <= real_integral {y | y0 <= y}
                 (\y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 * w y) /\
         real_integral {y | y0 <= y}
           (\y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 * w y) <=
         &8 * W * ns_l49r_A Md Pstar lam h y0 pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= W` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `y0:real` o check (fun th ->
      can (find_term ((=) `W:real`)) (concl th))) THEN
    REWRITE_TAC[REAL_LE_REFL] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `g = \y:real. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 * w y` THEN
  ABBREV_TAC `c = &8 * W * ns_l49r_A Md Pstar lam h y0 pow 2 * exp y0` THEN
  SUBGOAL_THEN `((\y. c * exp(--y)) has_real_integral &8 * W * ns_l49r_A Md Pstar lam h y0 pow 2)
                {y | y0 <= y}` ASSUME_TAC THENL
   [MP_TAC(SPECL [`&1`; `y0:real`] NS_EXP_HALFLINE) THEN
    REWRITE_TAC[REAL_MUL_LID; REAL_LT_01] THEN
    DISCH_THEN(MP_TAC o SPEC `c:real` o MATCH_MP HAS_REAL_INTEGRAL_LMUL) THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    EXPAND_TAC "c" THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC; REAL_EXP_NEG_MUL; REAL_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. y0 <= y ==> &0 <= g y /\ g y <= c * exp(--y)` ASSUME_TAC THENL
   [X_GEN_TAC `y:real` THEN DISCH_TAC THEN EXPAND_TAC "g" THEN EXPAND_TAC "c" THEN
    REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:real` o check (fun th ->
      can (find_term ((=) `W:real`)) (concl th) && is_forall (concl th))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `y0:real`; `y:real`]
                 NS_T46A4C_A2_TAIL_PT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
    MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `y:real`] NS_T46A4C_TM_BOUND) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `&2 * h < lam` THEN UNDISCH_TAC `lam < &1 / &1000` THEN
      UNDISCH_TAC `&0 < h` THEN REAL_ARITH_TAC;
      STRIP_TAC] THEN
    REWRITE_TAC[REAL_POW_MUL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2];
      ALL_TAC] THEN
    SUBGOAL_THEN `exp(--(y - y0)) = exp y0 * exp(--y)` ASSUME_TAC THENL
     [REWRITE_TAC[GSYM REAL_EXP_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `((&4 * ns_l49r_A Md Pstar lam h y0 pow 2 * exp(--(y - y0))) * &2) * W` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_LE_POW_2] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `exp(&6 / &5) * ns_l49r_A Md Pstar lam h y0 pow 2 * exp(--(y - y0))` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      REWRITE_TAC[NS_T46A4C_EXP65] THEN
      SIMP_TAC[REAL_LE_MUL; REAL_LE_POW_2; REAL_EXP_POS_LE];
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "c" THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. g real_continuous atreal y` ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "g" THEN MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_CONTINUOUS_POW THEN
    MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46A4C_A_CONT THEN ASM_REWRITE_TAC[];
      MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `y:real`] NS_T46A4C_TM_TH_CONT) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `&2 * h < lam` THEN UNDISCH_TAC `lam < &1 / &1000` THEN
        UNDISCH_TAC `&0 < h` THEN REAL_ARITH_TAC;
        SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `g real_integrable_on {y | y0 <= y}` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_MEASURABLE_BOUNDED_BY_INTEGRABLE_IMP_INTEGRABLE THEN
    EXISTS_TAC `\y. c * exp(--y)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_CONTINUOUS_IMP_REAL_MEASURABLE_ON_CLOSED_SUBSET THEN
      REWRITE_TAC[REWRITE_RULE[real_ge] REAL_CLOSED_HALFSPACE_GE] THEN
      REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_WITHINREAL THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[real_integrable_on] THEN
      EXISTS_TAC `&8 * W * ns_l49r_A Md Pstar lam h y0 pow 2` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN X_GEN_TAC `y:real` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:real` o check (fun th ->
      can (find_term ((=) `c:real`)) (concl th) && is_forall (concl th))) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_POS THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o check (fun th ->
      can (find_term ((=) `c:real`)) (concl th) && is_forall (concl th))) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `real_integral {y | y0 <= y} (\y. c * exp(--y))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_LE THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
     [REWRITE_TAC[real_integrable_on] THEN
      EXISTS_TAC `&8 * W * ns_l49r_A Md Pstar lam h y0 pow 2` THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:real` o check (fun th ->
        can (find_term ((=) `c:real`)) (concl th) && is_forall (concl th))) THEN
      ASM_SIMP_TAC[]];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
    ASM_REWRITE_TAC[]]);;

(* theta is smooth on R.                                                       *)
let NS_T46A4C_TH_SMOOTH = prove
 (`!Md lam. smooth_map_on (:real^1) (lift o ns_l49r_th Md lam o drop)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[o_DEF] THEN
  SUBGOAL_THEN `!y. ns_l49r_th Md lam y = &1 - ns_l49_sig ((y - ns_l49r_yend Md lam) / &200)`
  (fun th -> REWRITE_TAC[th]) THENL [REWRITE_TAC[ns_l49r_th]; ALL_TAC] THEN
  NS_T46A4A_SL2_TAC NS_T46A4A_SHAPES_1D [] THEN
  REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN REAL_ARITH_TAC);;

(* The Th integrals of a weight w in [0, W], split at y0 >= 0.                 *)
let NS_T46A4C_W_SPLIT = prove
 (`!Md Pstar lam h (w:real->real) W y0.
     &0 < Md /\ &0 < Pstar /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\
     &0 <= y0 /\ (!y. w real_continuous atreal y) /\
     (!y. &0 <= y ==> &0 <= w y /\ w y <= W)
     ==> ns_l49r_Th Md Pstar lam h w =
         real_integral (real_interval[&0,y0])
           (\y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 * w y) +
         real_integral {y | y0 <= y}
           (\y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 * w y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_l49r_Th] THEN
  MP_TAC(ISPECL [`\y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 * w y`;
                 `&0`; `y0:real`] NS_T46A4C_HALF_SPLIT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
      REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_WITHINREAL THEN
      MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_POW THEN
      MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_T46A4C_A_CONT THEN ASM_REWRITE_TAC[];
        MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `x:real`] NS_T46A4C_TM_TH_CONT) THEN
        ANTS_TAC THENL
         [UNDISCH_TAC `&2 * h < lam` THEN UNDISCH_TAC `lam < &1 / &1000` THEN
          UNDISCH_TAC `&0 < h` THEN REAL_ARITH_TAC;
          SIMP_TAC[]]];
      MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `w:real->real`; `W:real`;
                    `y0:real`] NS_T46A4C_TAIL) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
        FIRST_X_ASSUM MATCH_MP_TAC THEN UNDISCH_TAC `&0 <= y0` THEN
        UNDISCH_TAC `y0 <= y` THEN REAL_ARITH_TAC;
        SIMP_TAC[]]];
    SIMP_TAC[]]);;

(* The three theta weights of Pi0: continuity and ranges.                      *)
let NS_T46A4C_TH_WEIGHTS = prove
 (`!Md lam.
     (!y. (\y. ns_l49r_th Md lam y pow 2) real_continuous atreal y) /\
     (!y. (\y. ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)) real_continuous atreal y) /\
     (!y. (\y. (&1 - ns_l49r_th Md lam y) pow 2 / &4) real_continuous atreal y) /\
     (!y. &0 <= ns_l49r_th Md lam y pow 2 /\ ns_l49r_th Md lam y pow 2 <= &1) /\
     (!y. &0 <= ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y) /\
          ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y) <= &1 / &4) /\
     (!y. &0 <= (&1 - ns_l49r_th Md lam y) pow 2 / &4 /\
          (&1 - ns_l49r_th Md lam y) pow 2 / &4 <= &1 / &4)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `!y. &0 <= ns_l49r_th Md lam y /\ ns_l49r_th Md lam y <= &1` ASSUME_TAC THENL
   [MESON_TAC[NS_T46A4A_TH_VALUES]; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN TRY
   (GEN_TAC THEN MATCH_MP_TAC NS_T46A4C_SMOOTH1_AT THEN REWRITE_TAC[o_DEF] THEN
    NS_T46A4A_SL2_TAC (NS_T46A4C_TH_SMOOTH :: NS_T46A4A_SHAPES_1D) [] THEN
    REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN REAL_ARITH_TAC THEN NO_TAC) THEN
  X_GEN_TAC `y:real` THEN FIRST_X_ASSUM(MP_TAC o SPEC `y:real`) THEN
  ABBREV_TAC `t = ns_l49r_th Md lam y` THEN STRIP_TAC THENL
   [CONJ_TAC THENL [REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `t * t <= &1 * &1 ==> t pow 2 <= &1`) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[];
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN UNDISCH_TAC `&0 <= t` THEN UNDISCH_TAC `t <= &1` THEN
      REAL_ARITH_TAC;
      MP_TAC(SPEC `t - &1 / &2` REAL_LE_POW_2) THEN REAL_ARITH_TAC];
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN REWRITE_TAC[REAL_LE_POW_2] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `s <= &1 ==> s / &4 <= &1 / &4`) THEN
      MATCH_MP_TAC(REAL_ARITH `s * s <= &1 * &1 ==> s pow 2 <= &1`) THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN UNDISCH_TAC `&0 <= t` THEN UNDISCH_TAC `t <= &1` THEN
      REAL_ARITH_TAC]]);;

(* Arithmetic closing T_BOUNDS (keeps the integral atoms as matched).        *)
let NS_T46A4C_TB_ARITH = prove
 (`!I0 R R1 R0 B.
     &0 <= R /\ R <= &8 * &1 * B /\ R1 <= &8 * &1 / &4 * B /\ R0 <= &8 * &1 / &4 * B
     ==> &0 <= (I0 + R) - I0 /\ (I0 + R) - I0 <= &8 * B /\ R1 <= &2 * B /\ R0 <= &2 * B`,
  REAL_ARITH_TAC);;

(* The constants T2, T1, T0 of Pi0, measured against y0 in [0, yend].          *)
let NS_T46A4C_T_BOUNDS = prove
 (`!Md Pstar lam h e y0.
     ns_t46a4t_ctx Md Pstar lam h e /\ &0 <= y0 /\ y0 <= ns_l49r_yend Md lam
     ==> &0 <= ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y pow 2) -
                real_integral (real_interval[&0,y0]) (\y. ns_l49r_A Md Pstar lam h y pow 2) /\
         ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y pow 2) -
                real_integral (real_interval[&0,y0]) (\y. ns_l49r_A Md Pstar lam h y pow 2) <=
         &8 * ns_l49r_A Md Pstar lam h y0 pow 2 /\
         &0 <= ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)) /\
         ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)) <=
         &2 * ns_l49r_A Md Pstar lam h y0 pow 2 /\
         &0 <= ns_l49r_Th Md Pstar lam h (\y. (&1 - ns_l49r_th Md lam y) pow 2 / &4) /\
         ns_l49r_Th Md Pstar lam h (\y. (&1 - ns_l49r_th Md lam y) pow 2 / &4) <=
         &2 * ns_l49r_A Md Pstar lam h y0 pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Md /\ &0 < Pstar /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\
                &4 <= ns_l49r_T7 lam h`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_t46a4t_ctx Md Pstar lam h e` THEN SIMP_TAC[ns_t46a4t_ctx]; ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`] NS_T46A4A_STAGES) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `!y. y <= y0 ==> ns_l49r_th Md lam y = &1 /\ ns_l49r_Tm Md lam h y = &1`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`Md:real`; `lam:real`; `y:real`] NS_T46A4A_TH_VALUES) THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT1) THEN
      MAP_EVERY UNDISCH_TAC [`y <= y0`; `y0 <= ns_l49r_yend Md lam`] THEN REAL_ARITH_TAC;
      MP_TAC(SPECL [`Md:real`; `lam:real`; `h:real`; `y:real`] NS_T46A4A_TM_VALUES) THEN
      ANTS_TAC THENL
       [UNDISCH_TAC `&2 * h < lam` THEN UNDISCH_TAC `lam < &1 / &1000` THEN
        UNDISCH_TAC `&0 < h` THEN REAL_ARITH_TAC;
        DISCH_THEN(MATCH_MP_TAC o CONJUNCT1)] THEN
      REWRITE_TAC[ns_l49r_ytail] THEN
      MAP_EVERY UNDISCH_TAC [`y <= y0`; `y0 <= ns_l49r_yend Md lam`; `&1 <= log (inv lam)`;
        `ns_l49r_yend Md lam + &200 + &30 * log (inv lam) = ns_l49r_yrel Md lam`;
        `ns_l49r_yrel Md lam + &2 + ns_l49r_Tl h = ns_l49r_yre Md lam h`;
        `&0 < ns_l49r_Tl h`; `&4 <= ns_l49r_T7 lam h`] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `lam:real`] NS_T46A4C_TH_WEIGHTS) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`;
                `\y. ns_l49r_th Md lam y pow 2`; `&1`; `y0:real`] NS_T46A4C_W_SPLIT) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`;
                `\y. ns_l49r_th Md lam y pow 2`; `&1`; `y0:real`] NS_T46A4C_TAIL) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`;
                `\y. ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)`; `&1 / &4`; `y0:real`]
               NS_T46A4C_W_SPLIT) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`;
                `\y. ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)`; `&1 / &4`; `y0:real`]
               NS_T46A4C_TAIL) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`;
                `\y. (&1 - ns_l49r_th Md lam y) pow 2 / &4`; `&1 / &4`; `y0:real`]
               NS_T46A4C_W_SPLIT) THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`;
                `\y. (&1 - ns_l49r_th Md lam y) pow 2 / &4`; `&1 / &4`; `y0:real`]
               NS_T46A4C_TAIL) THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th))) THEN
  SUBGOAL_THEN
   `real_integral (real_interval[&0,y0])
      (\y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 * ns_l49r_th Md lam y pow 2) =
    real_integral (real_interval[&0,y0]) (\y. ns_l49r_A Md Pstar lam h y pow 2)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
    X_GEN_TAC `y:real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:real` o check (fun th ->
      can (find_term ((=) `ns_l49r_Tm Md lam h`)) (concl th) && is_forall (concl th) &&
      is_imp (snd(dest_forall(concl th))))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `real_integral (real_interval[&0,y0])
      (\y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 *
           ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)) = &0 /\
    real_integral (real_interval[&0,y0])
      (\y. (ns_l49r_A Md Pstar lam h y * ns_l49r_Tm Md lam h y) pow 2 *
           (&1 - ns_l49r_th Md lam y) pow 2 / &4) = &0`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    (MATCH_MP_TAC EQ_TRANS THEN
     EXISTS_TAC `real_integral (real_interval[&0,y0]) (\y:real. &0)` THEN
     CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[REAL_INTEGRAL_0]]) THEN
    MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
    X_GEN_TAC `y:real` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `y:real` o check (fun th ->
      can (find_term ((=) `ns_l49r_Tm Md lam h`)) (concl th) && is_forall (concl th) &&
      is_imp (snd(dest_forall(concl th))))) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_ADD_LID] THEN MATCH_MP_TAC NS_T46A4C_TB_ARITH THEN
  ASM_REWRITE_TAC[]);;

(* ns_t46_a4tools2 u3: Pi0 (smooth, its derivative), the reference         *)
(* moments for x <= 1, Cp(x, s) and the pressure P = Pi0 + Cp in closed    *)
(* form for log x <= yend.                                                  *)

(* Pi0 is a polynomial in f(eta) with constant coefficients: smooth, and its   *)
(* derivative is eta f^2 (2 (5 Pstar^2 + T2) f + T1).                          *)
let NS_T46A4C_PI0_SMOOTH = prove
 (`!Md Pstar lam h (V:real^2->bool).
     open V ==> smooth_map_on V (\w:real^2. lift(ns_l49r_Pi0 Md Pstar lam h (w$2)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_l49r_Pi0] THEN
  NS_T46A4A_SL2_TAC NS_T46A4A_SHAPES_1D [] THEN
  GEN_TAC THEN DISCH_TAC THEN REAL_ARITH_TAC);;

let NS_T46A4C_PI0_DERIV = prove
 (`!Md Pstar lam h eta.
     (ns_l49r_Pi0 Md Pstar lam h has_real_derivative
      eta * ns_l49r_f eta pow 2 *
      (&2 * (&5 * Pstar pow 2 + ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y pow 2)) *
       ns_l49r_f eta +
       ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y))))
     (atreal eta)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN
   `ns_l49r_Pi0 Md Pstar lam h =
    (\eta. --((&5 * Pstar pow 2 + ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y pow 2)) *
              ns_l49r_f eta pow 2 +
              ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)) *
              ns_l49r_f eta +
              ns_l49r_Th Md Pstar lam h (\y. (&1 - ns_l49r_th Md lam y) pow 2 / &4)) / &2)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_l49r_Pi0]; ALL_TAC] THEN
  NS_T46A4T_DIFF_TAC NS_T46A4C_F_CHAIN THEN CONV_TAC NUM_REDUCE_CONV THEN
  REWRITE_TAC[REAL_POW_1] THEN REAL_ARITH_TAC);;

(* Integrals of sums of two powers at the axis.                              *)
let NS_T46A4C_TWO_POWER_INTEGRAL = prove
 (`!q c1 c2 a1 a2 x.
     -- &1 < a1 /\ -- &1 < a2 /\ &0 < x /\
     (!t. &0 < t /\ t <= x ==> q t = c1 * t rpow a1 + c2 * t rpow a2)
     ==> real_integral (real_interval[&0,x]) q =
         c1 * x rpow (a1 + &1) / (a1 + &1) + c2 * x rpow (a2 + &1) / (a2 + &1)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_UNIQUE THEN
  MATCH_MP_TAC HAS_REAL_INTEGRAL_SPIKE_FINITE THEN
  MAP_EVERY EXISTS_TAC [`\t. c1 * t rpow a1 + c2 * t rpow a2`; `{&0}`] THEN
  REWRITE_TAC[FINITE_SING] THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_DIFF; IN_SING; IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
    REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC HAS_REAL_INTEGRAL_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC NS_T46A4A_POWER_INTEGRAL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]);;

(* The reference form of the specific profile for 0 < t <= 1, every eta.     *)
let NS_T46A4C_REF_SPEC = prove
 (`!Md Pstar lam h e t s.
     ns_t46a4t_ctx Md Pstar lam h e /\ &0 < t /\ t <= &1
     ==> ns_pv (ns_l49r_Un Md Pstar lam h) t s = &4 * s /\
         ns_profE (ns_l49r_Fn Md Pstar lam h) t s = Pstar * ns_l49r_f s * t rpow (&1 / &10)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_t46a4t_ctx] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_l49r_Fn; ns_l49r_Un; ns_l49r_U; ns_l49r_E] THEN
  REWRITE_TAC[GSYM ns_l49r_FT; GSYM ns_l49r_UT] THEN
  MATCH_MP_TAC NS_T46A4A_REF_FORM THEN ASM_REWRITE_TAC[]);;

(* The five cumulative integrals for 0 < x <= 1, every eta.                  *)
let NS_T46A4C_REF_MOMENTS = prove
 (`!Md Pstar lam h e x s.
     ns_t46a4t_ctx Md Pstar lam h e /\ &0 < x /\ x <= &1
     ==> ns_momM (ns_l49r_Un Md Pstar lam h) x s = &4 * s * x /\
         ns_momI (ns_l49r_Fn Md Pstar lam h) x s =
         &5 / &8 * sqrt(&2) * Pstar * ns_l49r_f s * x rpow (&8 / &5) /\
         ns_momJ (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x s =
         &5 / &2 * s * sqrt(&2) * Pstar * ns_l49r_f s * x rpow (&8 / &5) /\
         ns_momS (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x s =
         &16 * s pow 2 * x - &5 / &12 * (Pstar * ns_l49r_f s) pow 2 * x rpow (&6 / &5) /\
         ns_momCp (ns_l49r_Fn Md Pstar lam h) x s =
         &5 / &2 * (Pstar * ns_l49r_f s) pow 2 * x rpow (&1 / &5)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!t. &0 < t /\ t <= x
        ==> ns_pv (ns_l49r_Un Md Pstar lam h) t s = (&4 * s) * t rpow &0 + &0 * t rpow &0 /\
            ns_profH (ns_l49r_Fn Md Pstar lam h) t s =
              (sqrt(&2) * Pstar * ns_l49r_f s) * t rpow (&3 / &5) + &0 * t rpow (&3 / &5) /\
            ns_pv (ns_l49r_Un Md Pstar lam h) t s * ns_profH (ns_l49r_Fn Md Pstar lam h) t s =
              (&4 * s * sqrt(&2) * Pstar * ns_l49r_f s) * t rpow (&3 / &5) +
              &0 * t rpow (&3 / &5) /\
            ns_pv (ns_l49r_Un Md Pstar lam h) t s pow 2 -
            ns_profE (ns_l49r_Fn Md Pstar lam h) t s pow 2 / &2 =
              (&16 * s pow 2) * t rpow &0 +
              (--((Pstar * ns_l49r_f s) pow 2 / &2)) * t rpow (&1 / &5) /\
            ns_pv (ns_l49r_Fn Md Pstar lam h) t s pow 2 =
              ((Pstar * ns_l49r_f s) pow 2 / &2) * t rpow (--(&4 / &5)) +
              &0 * t rpow (--(&4 / &5))`
  (LABEL_TAC "pw") THENL
   [GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_T46A4A_REF_POWERS THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46A4C_REF_SPEC THEN EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_momM; ns_momI; ns_momJ; ns_momS; ns_momCp] THEN
  REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`\t. ns_pv (ns_l49r_Un Md Pstar lam h) t s`; `&4 * s`; `&0`; `&0`; `&0`;
                   `x:real`] NS_T46A4C_TWO_POWER_INTEGRAL);
    MP_TAC(ISPECL [`\t. ns_profH (ns_l49r_Fn Md Pstar lam h) t s`;
                   `sqrt(&2) * Pstar * ns_l49r_f s`; `&0`; `&3 / &5`; `&3 / &5`;
                   `x:real`] NS_T46A4C_TWO_POWER_INTEGRAL);
    MP_TAC(ISPECL [`\t. ns_pv (ns_l49r_Un Md Pstar lam h) t s *
                        ns_profH (ns_l49r_Fn Md Pstar lam h) t s`;
                   `&4 * s * sqrt(&2) * Pstar * ns_l49r_f s`; `&0`; `&3 / &5`; `&3 / &5`;
                   `x:real`] NS_T46A4C_TWO_POWER_INTEGRAL);
    MP_TAC(ISPECL [`\t. ns_pv (ns_l49r_Un Md Pstar lam h) t s pow 2 -
                        ns_profE (ns_l49r_Fn Md Pstar lam h) t s pow 2 / &2`;
                   `&16 * s pow 2`; `--((Pstar * ns_l49r_f s) pow 2 / &2)`; `&0`; `&1 / &5`;
                   `x:real`] NS_T46A4C_TWO_POWER_INTEGRAL);
    MP_TAC(ISPECL [`\t. ns_pv (ns_l49r_Fn Md Pstar lam h) t s pow 2`;
                   `(Pstar * ns_l49r_f s) pow 2 / &2`; `&0`; `--(&4 / &5)`; `--(&4 / &5)`;
                   `x:real`] NS_T46A4C_TWO_POWER_INTEGRAL)] THEN
  REWRITE_TAC[] THEN
  (ANTS_TAC THENL
    [REPEAT CONJ_TAC THENL
      [CONV_TAC REAL_RAT_REDUCE_CONV; CONV_TAC REAL_RAT_REDUCE_CONV; ASM_REWRITE_TAC[];
       GEN_TAC THEN STRIP_TAC THEN USE_THEN "pw" (MP_TAC o SPEC `t:real`) THEN
       ANTS_TAC THENL
        [ASM_REWRITE_TAC[]; DISCH_THEN(fun th -> FIRST (map ACCEPT_TAC (CONJUNCTS th)))]];
     ALL_TAC]) THEN
  DISCH_THEN SUBST1_TAC THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
  REWRITE_TAC[RPOW_POW; REAL_POW_1] THEN REAL_ARITH_TAC);;

(* Cp on the window: Cp(x, s) = f(s)^2 Cp(x, 0).                               *)
let NS_T46A4C_CP_WIN = prove
 (`!Md Pstar lam h e x s.
     ns_t46a4t_ctx Md Pstar lam h e /\ &0 < x /\ log x <= ns_l49r_yend Md lam
     ==> ns_momCp (ns_l49r_Fn Md Pstar lam h) x s = ns_l49r_f s pow 2 * ns_momCp (ns_l49r_Fn Md Pstar lam h) x (&0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Md /\ &0 < Pstar /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\
                &4 <= ns_l49r_T7 lam h`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_t46a4t_ctx Md Pstar lam h e` THEN SIMP_TAC[ns_t46a4t_ctx]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4T_CTX_SMOOTH) THEN
  SUBGOAL_THEN `(\t. ns_pv (ns_l49r_Fn Md Pstar lam h) t (&0) pow 2) real_integrable_on real_interval[&0,x]`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `&0`] o check (fun th ->
      can (find_term ((=) `ns_l49r_integ`)) (concl th))) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[REAL_ABS_NUM] THEN UNDISCH_TAC `&0 < x` THEN UNDISCH_TAC `&0 < e` THEN
      REAL_ARITH_TAC;
      SIMP_TAC[ns_l49r_integ]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_momCp] THEN
  MP_TAC(ISPECL [`\t. ns_pv (ns_l49r_Fn Md Pstar lam h) t (&0) pow 2`; `ns_l49r_f s pow 2`; `real_interval[&0,x]`]
                REAL_INTEGRAL_LMUL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `{&0}` THEN
  REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING; IN_REAL_INTERVAL] THEN
  X_GEN_TAC `t:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < t /\ log t <= ns_l49r_yend Md lam` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `&0 <= t` THEN UNDISCH_TAC `~(t = &0)` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `log x` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `&0 <= t` THEN UNDISCH_TAC `~(t = &0)` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `t:real`] NS_T46A4T_MAPS_WIN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[NS_T46A4C_F0] THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

(* Cp(x, 0) for x <= 1 and, by the substitution y = log t, for x >= 1.          *)
let NS_T46A4C_CA_REF = prove
 (`!Md Pstar lam h e x.
     ns_t46a4t_ctx Md Pstar lam h e /\ &0 < x /\ x <= &1
     ==> ns_momCp (ns_l49r_Fn Md Pstar lam h) x (&0) = &5 / &2 * Pstar pow 2 * x rpow (&1 / &5)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `x:real`; `&0`]
               NS_T46A4C_REF_MOMENTS) THEN
  ASM_REWRITE_TAC[NS_T46A4C_F0; REAL_MUL_RID] THEN SIMP_TAC[]);;

let NS_T46A4C_CA_SUBST = prove
 (`!Md Pstar lam h e x.
     ns_t46a4t_ctx Md Pstar lam h e /\ &1 <= x /\ log x <= ns_l49r_yend Md lam
     ==> &2 * ns_momCp (ns_l49r_Fn Md Pstar lam h) x (&0) =
         &5 * Pstar pow 2 +
         real_integral (real_interval[&0,log x]) (\y. ns_l49r_A Md Pstar lam h y pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Md /\ &0 < Pstar /\ &0 < lam /\ lam < &1 / &1000 /\ &0 < h /\ &2 * h < lam /\
                &4 <= ns_l49r_T7 lam h`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_t46a4t_ctx Md Pstar lam h e` THEN SIMP_TAC[ns_t46a4t_ctx]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4T_CTX_SMOOTH) THEN
  SUBGOAL_THEN `&0 < x /\ &0 <= log x` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `&1 <= x` THEN REAL_ARITH_TAC; MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\t. ns_pv (ns_l49r_Fn Md Pstar lam h) t (&0) pow 2) real_integrable_on real_interval[&0,x]`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`x:real`; `&0`] o check (fun th ->
      can (find_term ((=) `ns_l49r_integ`)) (concl th))) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[REAL_ABS_NUM] THEN UNDISCH_TAC `&0 < x` THEN UNDISCH_TAC `&0 < e` THEN
      REAL_ARITH_TAC;
      SIMP_TAC[ns_l49r_integ]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_momCp] THEN
  MP_TAC(ISPECL [`\t. ns_pv (ns_l49r_Fn Md Pstar lam h) t (&0) pow 2`; `&0`; `x:real`; `&1`] REAL_INTEGRAL_COMBINE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_POS]; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN `real_integral (real_interval[&0,&1]) (\t. ns_pv (ns_l49r_Fn Md Pstar lam h) t (&0) pow 2) =
                &5 / &2 * Pstar pow 2` SUBST1_TAC THENL
   [MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `e:real`; `&1`]
                 NS_T46A4C_CA_REF) THEN
    ASM_REWRITE_TAC[REAL_LT_01; REAL_LE_REFL; ns_momCp; RPOW_ONE; REAL_MUL_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN `real_integral (real_interval[&1,x]) (\t. ns_pv (ns_l49r_Fn Md Pstar lam h) t (&0) pow 2) =
                real_integral (real_interval[&1,x])
                  (\t. ns_l49r_A Md Pstar lam h (log t) pow 2 * inv t) / &2`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `(\t. ns_l49r_A Md Pstar lam h (log t) pow 2 * inv t) real_integrable_on
                  real_interval[&1,x]` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
      REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN; IN_REAL_INTERVAL] THEN
      REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_WITHINREAL THEN
      SUBGOAL_THEN `&0 < x'` ASSUME_TAC THENL
       [UNDISCH_TAC `&1 <= x'` THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_CONTINUOUS_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_CONTINUOUS_POW THEN
        SUBGOAL_THEN `(\t. ns_l49r_A Md Pstar lam h (log t)) = ns_l49r_A Md Pstar lam h o log`
        SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
        MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_COMPOSE THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_DIFFERENTIABLE_IMP_CONTINUOUS_ATREAL THEN
          REWRITE_TAC[real_differentiable] THEN EXISTS_TAC `inv x'` THEN
          MATCH_MP_TAC HAS_REAL_DERIVATIVE_LOG THEN ASM_REWRITE_TAC[];
          MATCH_MP_TAC NS_T46A4C_A_CONT THEN ASM_REWRITE_TAC[]];
        MATCH_MP_TAC REAL_DIFFERENTIABLE_IMP_CONTINUOUS_ATREAL THEN
        REWRITE_TAC[real_differentiable] THEN EXISTS_TAC `--inv(x' pow 2)` THEN
        MATCH_MP_TAC HAS_REAL_DERIVATIVE_INV_BASIC THEN
        UNDISCH_TAC `&0 < x'` THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_EQ_RDIV_EQ; REAL_ARITH `&0 < &2`] THEN
    MP_TAC(ISPECL [`\t. ns_pv (ns_l49r_Fn Md Pstar lam h) t (&0) pow 2`; `&2`; `real_interval[&1,x]`]
                  REAL_INTEGRAL_RMUL) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_SUBINTERVAL THEN
      MAP_EVERY EXISTS_TAC [`&0`; `x:real`] THEN ASM_REWRITE_TAC[SUBSET_REAL_INTERVAL] THEN
      UNDISCH_TAC `&1 <= x` THEN REAL_ARITH_TAC;
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC REAL_INTEGRAL_EQ THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
    X_GEN_TAC `t:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < t /\ log t <= ns_l49r_yend Md lam` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL [UNDISCH_TAC `&1 <= t` THEN REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `log x` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `&1 <= t` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `t:real`] NS_T46A4T_MAPS_WIN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[NS_T46A4C_F0] THEN
    REWRITE_TAC[REAL_POW_MUL; REAL_POW_DIV; REAL_POW_ONE] THEN
    SUBGOAL_THEN `sqrt(&2 * t) pow 2 = &2 * t` SUBST1_TAC THENL
     [MATCH_MP_TAC SQRT_POW_2 THEN UNDISCH_TAC `&0 < t` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `&0 < t` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\y. ns_l49r_A Md Pstar lam h y pow 2`; `log`; `inv:real->real`;
                 `&1`; `x:real`; `&0`; `log x`; `{}:real->bool`] REAL_INTEGRAL_SUBSTITUTION) THEN
  REWRITE_TAC[LOG_1; COUNTABLE_EMPTY; DIFF_EMPTY] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[REAL_LE_REFL] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_CONTINUOUS_ON_EQ_CONTINUOUS_WITHIN] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC REAL_CONTINUOUS_ATREAL_WITHINREAL THEN
      MATCH_MP_TAC REAL_CONTINUOUS_POW THEN REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC NS_T46A4C_A_CONT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_CONTINUOUS_ON_LOG THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
      REAL_ARITH_TAC;
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_REAL_INTERVAL] THEN
      X_GEN_TAC `t:real` THEN STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC LOG_POS THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[] THEN
        UNDISCH_TAC `&1 <= t` THEN REAL_ARITH_TAC];
      REWRITE_TAC[IN_REAL_INTERVAL] THEN REPEAT STRIP_TAC THEN
      MATCH_MP_TAC HAS_REAL_DERIVATIVE_LOG THEN UNDISCH_TAC `&1 <= x'` THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC);;

(* The pressure P = Pi0 + Cp on the window, explicitly:                         *)
(*   pv P = -(rho2 f^2 + T1 f + T0) / 2 and peta P = eta f^2 (2 f rho2 + T1),     *)
(* rho2 = 5 Pstar^2 + T2 - 2 Cp(x, 0).                                           *)
let NS_T46A4C_P_WIN = prove
 (`!Md Pstar lam h e x eta.
     ns_t46a4t_ctx Md Pstar lam h e /\ &0 < x /\ log x <= ns_l49r_yend Md lam /\ abs eta <= &1
     ==> ns_pv (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h)) x eta =
         --((&5 * Pstar pow 2 + ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y pow 2) -
             &2 * ns_momCp (ns_l49r_Fn Md Pstar lam h) x (&0)) * ns_l49r_f eta pow 2 +
            ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)) *
            ns_l49r_f eta +
            ns_l49r_Th Md Pstar lam h (\y. (&1 - ns_l49r_th Md lam y) pow 2 / &4)) / &2 /\
         ns_peta (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h)) x eta =
         eta * ns_l49r_f eta pow 2 *
         (&2 * ns_l49r_f eta *
          (&5 * Pstar pow 2 + ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y pow 2) -
           &2 * ns_momCp (ns_l49r_Fn Md Pstar lam h) x (&0)) +
          ns_l49r_Th Md Pstar lam h (\y. ns_l49r_th Md lam y * (&1 - ns_l49r_th Md lam y)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4T_CTX_SMOOTH) THEN
  SUBGOAL_THEN `!s. ns_pv (ns_bp_press (ns_l49r_Pi0 Md Pstar lam h) (ns_l49r_Fn Md Pstar lam h)) x s =
                    ns_l49r_Pi0 Md Pstar lam h s + ns_l49r_f s pow 2 * ns_momCp (ns_l49r_Fn Md Pstar lam h) x (&0)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ns_pv; ns_bp_press; LIFT_DROP; VECTOR_2] THEN
    AP_TERM_TAC THEN MATCH_MP_TAC NS_T46A4C_CP_WIN THEN EXISTS_TAC `e:real` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [ASM_REWRITE_TAC[ns_l49r_Pi0] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `vector[x;eta]:real^2 IN {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `abs eta <= &1` THEN UNDISCH_TAC `&0 < e` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`{w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}`; `(ns_l49r_Fn Md Pstar lam h)`; `(ns_l49r_Un Md Pstar lam h)`;
                 `ns_l49r_Pi0 Md Pstar lam h`; `x:real`; `eta:real`] NS_T46MF_PRESS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
      REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `ns_l49r_integ`)) (concl th))) THEN
      ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < x'` THEN REAL_ARITH_TAC;
      MATCH_MP_TAC NS_T46A4C_PI0_SMOOTH THEN ASM_REWRITE_TAC[]];
    STRIP_TAC] THEN
  MATCH_MP_TAC NS_T46A4T_PETA_FROM THEN
  MAP_EVERY EXISTS_TAC [`{w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}`;
    `\s. ns_l49r_Pi0 Md Pstar lam h s + ns_l49r_f s pow 2 * ns_momCp (ns_l49r_Fn Md Pstar lam h) x (&0)`] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `((\s. ns_l49r_f s pow 2 * ns_momCp (ns_l49r_Fn Md Pstar lam h) x (&0)) has_real_derivative
                 (&2 * ns_l49r_f eta * (--(&2 * eta) * ns_l49r_f eta pow 2)) *
                 ns_momCp (ns_l49r_Fn Md Pstar lam h) x (&0)) (atreal eta)` ASSUME_TAC THENL
   [NS_T46A4T_DIFF_TAC NS_T46A4C_F_CHAIN THEN CONV_TAC NUM_REDUCE_CONV THEN
    REWRITE_TAC[REAL_POW_1] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(MATCH_MP HAS_REAL_DERIVATIVE_ADD
          (CONJ (SPECL [`Md:real`; `Pstar:real`; `lam:real`; `h:real`; `eta:real`]
                       NS_T46A4C_PI0_DERIV)
                (ASSUME `((\s. ns_l49r_f s pow 2 * ns_momCp (ns_l49r_Fn Md Pstar lam h) x (&0)) has_real_derivative
                         (&2 * ns_l49r_f eta * (--(&2 * eta) * ns_l49r_f eta pow 2)) *
                         ns_momCp (ns_l49r_Fn Md Pstar lam h) x (&0)) (atreal eta)`))) THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REAL_ARITH_TAC);;

(* ns_t46_a4tools2 u4: the MF_ODE comparison for Qs: the derivative of     *)
(* Gamma = x^2 F and the general comparison NS_T46A4C_QCOMP_GEN.           *)

(* Gamma = x^2 F: its x-derivative is x F (1 + l).                           *)
let NS_T46A4C_GAMMA_DERIV = prove
 (`!Md Pstar lam h e x eta.
     ns_t46a4t_ctx Md Pstar lam h e /\ &0 < x /\ abs eta <= &1
     ==> ((\t. t pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) t eta) has_real_derivative
          x * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta * (&1 + ns_profl (ns_l49r_Fn Md Pstar lam h) x eta)) (atreal x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4T_CTX_SMOOTH) THEN
  SUBGOAL_THEN `vector[x;eta] IN {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}` ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `abs eta <= &1` THEN UNDISCH_TAC `&0 < e` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `((\t. ns_pv (ns_l49r_Fn Md Pstar lam h) t eta) has_real_derivative ns_pX (ns_l49r_Fn Md Pstar lam h) x eta) (atreal x)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NSMF_PV_DERIV_X THEN
    EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}` THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ns_bp_msmooth {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e} (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h)` THEN
    SIMP_TAC[ns_bp_msmooth];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_pv (ns_l49r_Fn Md Pstar lam h) x eta` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
      can (find_term ((=) `(<):real->real->bool`)) (concl th) && is_forall (concl th))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\t:real. t pow 2) has_real_derivative &2 * x) (atreal x)` ASSUME_TAC THENL
   [REAL_DIFF_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_POW_1] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\t:real. t pow 2`; `&2 * x`; `\t. ns_pv (ns_l49r_Fn Md Pstar lam h) t eta`;
                 `ns_pX (ns_l49r_Fn Md Pstar lam h) x eta`; `x:real`] HAS_REAL_DERIVATIVE_MUL_ATREAL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[ns_profl] THEN
  UNDISCH_TAC `&0 < ns_pv (ns_l49r_Fn Md Pstar lam h) x eta` THEN CONV_TAC REAL_FIELD);;

(* The MF_ODE comparison for Qs in general: if kap (1 + l) <= Sq on [a,b],     *)
(* with Sq the source of (x^2 F Qs)' = x F Sq, then Gamma (Qs - kap) increases. *)
let NS_T46A4C_QCOMP_GEN = prove
 (`!Md Pstar lam h e a b eta kap.
     ns_t46a4t_ctx Md Pstar lam h e /\ &0 < a /\ a <= b /\ abs eta <= &1 /\
     (!x. a <= x /\ x <= b
          ==> kap * (&1 + ns_profl (ns_l49r_Fn Md Pstar lam h) x eta) <=
              --(ns_bp_Wm h (ns_l49r_Un Md Pstar lam h) x eta * ns_profl (ns_l49r_Fn Md Pstar lam h) x eta) -
              h * (&1 - &2 * eta * ns_pv (ns_l49r_Un Md Pstar lam h) x eta) -
              ns_profHc h (ns_l49r_Un Md Pstar lam h) x eta * ns_peta (ns_l49r_Fn Md Pstar lam h) x eta / ns_pv (ns_l49r_Fn Md Pstar lam h) x eta)
     ==> a pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) a eta * (ns_bp_Qm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) a eta - kap) <=
         b pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) b eta * (ns_bp_Qm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) b eta - kap)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46A4T_CTX_SMOOTH) THEN
  MP_TAC(ISPECL [`\x. x pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta * ns_bp_Qm h (ns_l49r_Fn Md Pstar lam h) (ns_l49r_Un Md Pstar lam h) x eta`;
                 `\x. x pow 2 * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta`;
                 `\x. x * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta *
                      (--(ns_bp_Wm h (ns_l49r_Un Md Pstar lam h) x eta * ns_profl (ns_l49r_Fn Md Pstar lam h) x eta) -
                       h * (&1 - &2 * eta * ns_pv (ns_l49r_Un Md Pstar lam h) x eta) -
                       ns_profHc h (ns_l49r_Un Md Pstar lam h) x eta * ns_peta (ns_l49r_Fn Md Pstar lam h) x eta / ns_pv (ns_l49r_Fn Md Pstar lam h) x eta)`;
                 `\x. x * ns_pv (ns_l49r_Fn Md Pstar lam h) x eta * (&1 + ns_profl (ns_l49r_Fn Md Pstar lam h) x eta)`;
                 `kap:real`; `a:real`; `b:real`] NS_T46A4C_COMP) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real` THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 < x` ASSUME_TAC THENL
     [UNDISCH_TAC `&0 < a` THEN UNDISCH_TAC `a <= x` THEN REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `vector[x;eta] IN {w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}` ASSUME_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `abs eta <= &1` THEN UNDISCH_TAC `&0 < e` THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < ns_pv (ns_l49r_Fn Md Pstar lam h) x eta` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `(<):real->real->bool`)) (concl th) && is_forall (concl th))) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MP_TAC(ISPECL [`{w:real^2 | &0 < w$1 /\ abs(w$2) < &1 + e}`; `h:real`; `(ns_l49r_Fn Md Pstar lam h)`; `(ns_l49r_Un Md Pstar lam h)`;
                     `\s:real. &0`; `x:real`; `eta:real`] NS_T46L49R_MF_ODE) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN REPEAT CONJ_TAC THENL
         [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
          REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
          FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
            can (find_term ((=) `ns_l49r_integ`)) (concl th))) THEN
          ASM_REWRITE_TAC[] THEN UNDISCH_TAC `&0 < x'` THEN REAL_ARITH_TAC;
          UNDISCH_TAC `&0 < ns_pv (ns_l49r_Fn Md Pstar lam h) x eta` THEN REAL_ARITH_TAC];
        SIMP_TAC[]];
      MATCH_MP_TAC NS_T46A4C_GAMMA_DERIV THEN EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_T46A4C_LMUL3 THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN
      UNDISCH_TAC `&0 < x` THEN UNDISCH_TAC `&0 < ns_pv (ns_l49r_Fn Md Pstar lam h) x eta` THEN REAL_ARITH_TAC;
      FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th ->
        can (find_term ((=) `kap:real`)) (concl th) && is_forall (concl th))) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REAL_ARITH_TAC);;

