(* ========================================================================= *)
(* File ns_pf_wavecurl_flat.ml: tail flatness for Proposition 9.1.  Waves    *)
(* whose amplitudes lie in the cut class of the decayed envelope             *)
(*   ptail = min(P, exp(-lambda0 delta L_s / 10))                           *)
(* are flat: every physical jet is O(q^N) for every N on the local domain.  *)
(*                                                                           *)
(* Route: the cut-class jets (NS_PF_SB_WCUT_JETS_GEN, made uniform over the *)
(* finitely many harmonics and components) are bounded by                  *)
(* C eps^alpha S^b exp(-lambda0 delta L_s / 10).  The physical label-sum    *)
(* bound NS_PF_SB_WAVE_PHYS turns them into C log^b q^(-a-10M) times a sum  *)
(* over the labels whose physical support contains the point.  These are    *)
(* boundedly many (NS_PF_LABELS_POINT_COUNT), their bands satisfy           *)
(* Q/2 <= q <= 2Q, and eventually in n0 the damping is bounded below        *)
(* (NS_PF_PHASE_LEMMA_7_1_STRONG) while L_s >= 2 r0 S (NS_PF_PHASE_LS), so   *)
(* exp(-c n^2) absorbs every power of Q = 2^(-n) and of n.                  *)
(*                                                                           *)
(* Fragment f0: header and the definition of the tail envelope.              *)
(* ========================================================================= *)

needs "src/ns_sec69_base.ml";;
needs "src/ns_pf_wavecurl_p91a.ml";;
needs "src/ns_pf_stagebounds_wave.ml";;
needs "src/ns_pf_labels.ml";;
needs "src/ns_pf_phase.ml";;

prioritize_real();;

type_invention_error := true;;

let ns_pf_wcf_ptail = new_definition
 `ns_pf_wcf_ptail (c:ns69ctx) (g:ns69geo) us lab v =
    min (ns_lenv c g us lab v) (exp(--(ns_llam0 c g lab * ns_pf_wc_delta us * ns_Ls c g lab / &10)))`;;

print_string "NS_PF_WCF_F0_LOADED\n";;

(* ========================================================================= *)
(* Fragment f1: scalar estimates.  A Gaussian factor exp(-kappa x^2)        *)
(* absorbs exp(A x) (x + 2)^B; in band form Q^s (n + 2)^B exp(-kappa n^2)   *)
(* is bounded for Q = 2^(-n); log q is at most n + 1 in size when           *)
(* Q/2 <= q <= 2Q; monotonicity and rearrangement of the label term.        *)
(* ========================================================================= *)

let NS_PF_WCF_GAUSS = prove
 (`!A B kappa x.
     &0 < kappa /\ &0 <= x
     ==> exp(A * x) * (x + &2) pow B * exp(--(kappa * x pow 2)) <=
         exp(&B + (A + &B) pow 2 / (&4 * kappa))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `exp(A * x) * exp(x + &1) pow B * exp(--(kappa * x pow 2))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      MP_TAC(SPEC `x + &1` REAL_EXP_LE_X) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL_EXP_N; GSYM REAL_EXP_ADD; REAL_EXP_MONO_LE] THEN
  SUBGOAL_THEN `(A + &B) * x - kappa * x pow 2 <= (A + &B) pow 2 / (&4 * kappa)` MP_TAC THENL
   [SUBGOAL_THEN `&0 < &4 * kappa` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    MP_TAC(SPEC `A + &B - &2 * kappa * x` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

let NS_PF_WCF_GAUSS_BQ = prove
 (`!s B kappa.
     &0 < kappa
     ==> ?C. &0 < C /\
             !n. ns_bQ n rpow s * (&n + &2) pow B * exp(--(kappa * &n pow 2)) <= C`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `exp(&B + (--(s * log(&2)) + &B) pow 2 / (&4 * kappa))` THEN
  REWRITE_TAC[REAL_EXP_POS_LT] THEN X_GEN_TAC `n:num` THEN
  SUBGOAL_THEN `ns_bQ n rpow s = exp(--(s * log(&2)) * &n)` SUBST1_TAC THENL
   [MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[rpow] THEN AP_TERM_TAC THEN
    SUBGOAL_THEN `log(ns_bQ n) = --(&n * log(&2))` SUBST1_TAC THENL
     [REWRITE_TAC[ns_bQ] THEN
      SIMP_TAC[LOG_INV; REAL_POW_LT; REAL_OF_NUM_LT; ARITH; LOG_POW];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_WCF_GAUSS THEN ASM_REWRITE_TAC[REAL_POS]);;

let NS_PF_WCF_QLOG_LE = prove
 (`!n q. ns_bQ n / &2 <= q /\ q <= &2 * ns_bQ n ==> &1 + abs(log q) <= &n + &2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < q` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `log(ns_bQ n) = --(&n * log(&2))` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bQ] THEN SIMP_TAC[LOG_INV; REAL_POW_LT; REAL_OF_NUM_LT; ARITH; LOG_POW];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= log(&2) /\ log(&2) <= &1` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC LOG_POS THEN REAL_ARITH_TAC;
      MP_TAC(SPEC `&1` LOG_LE) THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `log q <= log(&2) + log(ns_bQ n)` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `log(&2 * ns_bQ n)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN MATCH_MP_TAC LOG_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `log(ns_bQ n) - log(&2) <= log q` ASSUME_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `log(ns_bQ n / &2)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_EQ_IMP_LE THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC LOG_DIV THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC LOG_MONO_LE_IMP THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &n * log(&2) /\ &n * log(&2) <= &n` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[REAL_POS];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[REAL_POS]];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

(* Monotonicity of the label term L q (Cu E S P) in L, q, S and P.           *)
let NS_PF_WCF_MONO = prove
 (`!L L' q q' Cu E S S' P P'.
     &0 <= L /\ L <= L' /\ &0 <= q /\ q <= q' /\ &0 <= Cu /\ &0 <= E /\
     &0 <= S /\ S <= S' /\ &0 <= P /\ P <= P'
     ==> L * q * (Cu * E * S * P) <= L' * q' * (Cu * E * S' * P')`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= Cu * E * S * P` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `Cu * E * S * P <= Cu * E * S' * P'` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]]);;

let NS_PF_WCF_REARR = prove
 (`!A Cu Qe Qh Qs QN P2 P3 P4 X.
     Qe * Qh = Qs * QN /\ P2 * P3 = P4
     ==> P2 * (A * Qe) * (Cu * Qh * P3 * X) = (A * Cu) * (Qs * P4 * X) * QN`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `P2 * (A * Qe) * (Cu * Qh * P3 * X) = (A * Cu * X) * (Qe * Qh) * (P2 * P3)`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ASM_REWRITE_TAC[]] THEN
  REAL_ARITH_TAC);;

let NS_PF_WCF_ABS_TRANS = prove
 (`!n C1 X C2 Y. (&0 <= X /\ X <= C2 * Y) /\ n <= C1 * X ==> n <= (abs C1 * C2) * Y`,
  REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `abs C1 * X` THEN CONJ_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `C1 * X` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_ABS_LE];
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[REAL_ABS_POS]]);;

(* The label term against q^N, all data scalar.                              *)
let NS_PF_WCF_SCALAR = prove
 (`!Q q L n e h alpha b1 bu Cu P kap G N.
     &0 < Q /\ Q / &2 <= q /\ q <= &2 * Q /\ &0 <= L /\ L <= &n + &2 /\ &0 <= Cu /\
     &0 <= P /\ P <= exp(--(kap * &n pow 2)) /\
     Q rpow (e + h * alpha - &N) * (&n + &2) pow (b1 + 2 * bu) * exp(--(kap * &n pow 2)) <= G /\
     &0 <= G
     ==> L pow b1 * q rpow e * (Cu * (Q rpow h) rpow alpha * (&n pow 2) pow bu * P)
         <= (&4 rpow abs e * Cu * G * &4 pow N) * q pow N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < q` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `q rpow e <= &4 rpow abs e * Q rpow e` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_BQ_VS_Q4 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `Q pow N <= &4 pow N * q pow N` ASSUME_TAC THENL
   [MP_TAC(SPECL [`Q:real`; `q:real`; `&N`] NS_PF_SB_BQ_VS_Q4) THEN
    REWRITE_TAC[RPOW_POW; REAL_ABS_NUM] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(Q rpow h) rpow alpha = Q rpow (h * alpha)` SUBST1_TAC THENL
   [MATCH_MP_TAC RPOW_RPOW THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&n pow 2) pow bu <= (&n + &2) pow (2 * bu)` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_POW_POW] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    REWRITE_TAC[REAL_LE_POW_2] THEN MATCH_MP_TAC REAL_POW_LE2 THEN
    REWRITE_TAC[REAL_POS] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `L pow b1 <= (&n + &2) pow b1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `(&n + &2) pow b1 * (&4 rpow abs e * Q rpow e) *
    (Cu * Q rpow (h * alpha) * (&n + &2) pow (2 * bu) * exp(--(kap * &n pow 2)))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_WCF_MONO THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[REAL_POW_LE; RPOW_POS_LE; REAL_LT_IMP_LE; REAL_LE_POW_2];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`&4 rpow abs e`; `Cu:real`; `Q rpow e`; `Q rpow (h * alpha)`;
                 `Q rpow (e + h * alpha - &N)`; `Q pow N`; `(&n + &2) pow b1`;
                 `(&n + &2) pow (2 * bu)`; `(&n + &2) pow (b1 + 2 * bu)`;
                 `exp(--(kap * &n pow 2))`] NS_PF_WCF_REARR) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [ASM_SIMP_TAC[GSYM RPOW_ADD; GSYM RPOW_POW] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
      REWRITE_TAC[REAL_POW_ADD]];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `(&4 rpow abs e * Cu) * G * Q pow N` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[RPOW_POS_LE; REAL_POS];
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&4 rpow abs e * Cu * G * &4 pow N) * q pow N =
                (&4 rpow abs e * Cu) * G * (&4 pow N * q pow N)` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[RPOW_POS_LE; REAL_POS]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]);;

print_string "NS_PF_WCF_F1_LOADED\n";;

(* ========================================================================= *)
(* Fragment f2: the label data.  The tail envelope lies in (0, Psup] with   *)
(* Psup = exp(-lambda0 delta L_s / 10); labels at a physical point have     *)
(* Q/2 <= q <= 2Q; Psup <= exp(-kappa n^2) once lambda0 >= c1; uniform cut  *)
(* jets over the harmonics and components; the support data that            *)
(* NS_PF_SB_WAVE_PHYS needs.                                                 *)
(* ========================================================================= *)

let NS_PF_WCF_PTAIL_BOUNDS = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab v.
     &0 < ns_pf_wcf_ptail c g us lab v /\
     ns_pf_wcf_ptail c g us lab v <=
     exp(--(ns_llam0 c g lab * ns_pf_wc_delta us * ns_Ls c g lab / &10))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_pf_wcf_ptail; REAL_LT_MIN; REAL_MIN_LE; REAL_LE_REFL; REAL_EXP_POS_LT] THEN
  REWRITE_TAC[ns_lenv] THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_EXP_POS_LT]);;

let NS_PF_WCF_POS_FACTS = prove
 (`!h (z:real^(3,1)finite_sum) n. &0 <= ns_qlog h z /\ &0 <= ns_beps h n /\ &0 <= ns_bS n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_qlog; ns_beps; ns_bS; REAL_LE_POW_2] THEN CONJ_TAC THENL
   [REAL_ARITH_TAC;
    MATCH_MP_TAC RPOW_POS_LE THEN SIMP_TAC[NS_PF_LABELS_BQ_POS; REAL_LT_IMP_LE]]);;

let NS_PF_WCF_LBAND_GE4 = prove
 (`!(c:ns69ctx) (g:ns69geo) lab. ns_geo_base c g /\ lab IN ns_labels c g ==> 4 <= ns_lband lab`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_labels; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `4 <= ns69g_n0 g` MP_TAC THENL
   [UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base];
    UNDISCH_TAC `ns69g_n0 g <= ns_lband lab` THEN ARITH_TAC]);;

(* q ~ Q at a physical point of a label support (the route of                *)
(* NS_PF_SB_KPHYS_Q in ns_pf_stagebounds.ml, which this file does not load). *)
let NS_PF_WCF_KPHYS_Q = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (z:real^(3,1)finite_sum).
     ns69_fixed c /\ ns_geo_base c g /\ drop(sndcart z) < &1 /\ ns_mer z IN ns_Kphys c g lab
     ==> ns_bQ (ns_lband lab) / &2 <= ns_qq (ns69_h c) z /\
         ns_qq (ns69_h c) z <= &2 * ns_bQ (ns_lband lab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MP_TAC(SPEC `ns_lband lab` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o CONJUNCT1 o MATCH_MP NS_PF_LABELS_KPHYS) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                `ns_chart (ns69_h c) (ns_lband lab) (ns_mer z)`] NS_PF_SB_KSTAR_QS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NS_PF_SB_CHART_MER; VECTOR_3] THEN MATCH_MP_TAC REAL_LT_DIV THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_qs (ns69_h c) (ns_chart (ns69_h c) (ns_lband lab) (ns_mer z)) =
                ns_qq (ns69_h c) z / ns_bQ (ns_lband lab)` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_QS_CHART THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ] THEN REAL_ARITH_TAC);;

(* The envelope cap against a Gaussian in the band index.                    *)
let NS_PF_WCF_PSUP_GAUSS = prove
 (`!(c:ns69ctx) (g:ns69geo) us c1 lab.
     ns69_setup c g us /\ lab IN ns_labels c g /\ &0 < c1 /\ c1 <= ns_llam0 c g lab
     ==> exp(--(ns_llam0 c g lab * ns_pf_wc_delta us * ns_Ls c g lab / &10)) <=
         exp(--((c1 * ns_pf_wc_delta us * ns69g_r0 g / &5) * &(ns_lband lab) pow 2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns69_setup c g us`) THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  SUBGOAL_THEN `4 <= ns_lband lab` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_WCF_LBAND_GE4 THEN
    MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `g:ns69geo`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PHASE_LS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPEC `us:real` NS_PF_WC_DELTA) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[REAL_EXP_MONO_LE; REAL_LE_NEG2] THEN
  SUBGOAL_THEN `(c1 * ns_pf_wc_delta us) * (&2 * ns69g_r0 g * ns_bS (ns_lband lab)) <=
                (ns_llam0 c g lab * ns_pf_wc_delta us) * ns_Ls c g lab`
  MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 <= ns_bS (ns_lband lab)` ASSUME_TAC THENL
     [REWRITE_TAC[NS_PF_WCF_POS_FACTS]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    REWRITE_TAC[ns_bS] THEN REAL_ARITH_TAC]);;

(* The statement and proof of NS_PF_SB_FINITE_UNIFORM2 of                    *)
(* ns_pf_stagebounds.ml, which this file does not load.                      *)
let NS_PF_WCF_FINITE_UNIFORM2 = prove
 (`!(P:A->real->num->bool) s.
     FINITE s /\ (!a C C' b b'. P a C b /\ C <= C' /\ b <= b' ==> P a C' b') /\
     (!a. a IN s ==> ?C b. P a C b)
     ==> ?C b. !a. a IN s ==> P a C b`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `Cf:A->real`) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `bf:A->num`) THEN
  MP_TAC(SPEC `IMAGE (bf:A->num) s` num_FINITE) THEN ASM_SIMP_TAC[FINITE_IMAGE] THEN
  REWRITE_TAC[FORALL_IN_IMAGE] THEN DISCH_THEN(X_CHOOSE_TAC `B:num`) THEN
  MP_TAC(ISPECL [`\a C. (P:A->real->num->bool) a C B`; `s:A->bool`] NS_PF_SB_PH_FINITE_UNIFORM) THEN
  BETA_TAC THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`C:real`; `B:num`] THEN ASM_REWRITE_TAC[LE_REFL];
      X_GEN_TAC `a:A` THEN DISCH_TAC THEN EXISTS_TAC `(Cf:A->real) a` THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN
      MAP_EVERY EXISTS_TAC [`(Cf:A->real) a`; `(bf:A->num) a`] THEN ASM_SIMP_TAC[REAL_LE_REFL]];
    DISCH_THEN(X_CHOOSE_TAC `C:real`) THEN MAP_EVERY EXISTS_TAC [`C:real`; `B:num`] THEN
    ASM_REWRITE_TAC[]]);;

(* The support data of a cut amplitude, in the form NS_PF_SB_WAVE_PHYS uses. *)
let NS_PF_WCF_CUT_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab.
     ns_wcls_cut c g P alpha a /\ lab IN ns_labels c g
     ==> smooth_map_on (ns_ldom (ns69_h c)) (a lab) /\
         (!p. ~(a lab p = vec 0)
              ==> p IN ns_ldom (ns69_h c) /\ sndcart p IN ns_rect c g (ns69g_r0 g) lab /\
                  fstcart p IN ns_Kstar c g lab /\
                  ns69_Xa c <= ns_Xc (ns69_h c) (fstcart p) /\
                  ns_Xc (ns69_h c) (fstcart p) <= ns69_Xb c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                   `a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                   `lab:num#(int#int#int)#bool`] NS_PF_SB_SUPPORT_OF_CUT) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                   `a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                   `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_CUT_SUPPORT) THEN
    ASM_SIMP_TAC[]]);;

(* Uniform cut-class jets over the harmonics and components, with the cap.  *)
let NS_PF_WCF_UNIFORM = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) alpha
    (Tm:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) M.
     ns69_setup c g us /\ FINITE Hs /\
     (!k i. k IN Hs /\ 1 <= i /\ i <= 3
            ==> ns_wcls_cut c g (ns_pf_wcf_ptail c g us) alpha (\lab. Tm lab k i))
     ==> ?C b. &0 <= C /\
               !lab k i. lab IN ns_labels c g /\ k IN Hs /\ 1 <= i /\ i <= 3
                         ==> ns_jet_bound M (ns_ldom (ns69_h c)) (Tm lab k i)
                               (C * ns_beps (ns69_h c) (ns_lband lab) rpow alpha *
                                ns_bS (ns_lband lab) pow b *
                                exp(--(ns_llam0 c g lab * ns_pf_wc_delta us * ns_Ls c g lab / &10)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns69_setup c g us`) THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 <= ns69g_n0 g` ASSUME_TAC THENL
   [SUBGOAL_THEN `4 <= ns69g_n0 g` MP_TAC THENL
     [UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base]; ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`\(ki:int#num) (C:real) (b:num). &0 <= C /\
       !lab. lab IN ns_labels c g
             ==> ns_jet_bound M (ns_ldom (ns69_h c))
                   ((Tm:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab (FST ki) (SND ki))
                   (C * ns_beps (ns69_h c) (ns_lband lab) rpow alpha * ns_bS (ns_lband lab) pow b *
                    exp(--(ns_llam0 c g lab * ns_pf_wc_delta us * ns_Ls c g lab / &10)))`;
    `(Hs:int->bool) CROSS (1..3)`] NS_PF_WCF_FINITE_UNIFORM2) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG] THEN BETA_TAC THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN MAP_EVERY X_GEN_TAC
       [`k:int`; `i:num`; `C:real`; `C':real`; `b:num`; `b':num`] THEN
      REWRITE_TAC[FST; SND] THEN STRIP_TAC THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
      MATCH_MP_TAC NS_JET_BOUND_LE THEN
      EXISTS_TAC `C * ns_beps (ns69_h c) (ns_lband lab) rpow alpha * ns_bS (ns_lband lab) pow b *
                  exp(--(ns_llam0 c g lab * ns_pf_wc_delta us * ns_Ls c g lab / &10))` THEN
      ASM_SIMP_TAC[] THEN
      SUBGOAL_THEN `&0 <= ns_beps (ns69_h c) (ns_lband lab) rpow alpha /\
                    &1 <= ns_bS (ns_lband lab)` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL
         [MATCH_MP_TAC RPOW_POS_LE THEN REWRITE_TAC[NS_PF_WCF_POS_FACTS];
          REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LE_1 THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN
          MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_WCF_LBAND_GE4) THEN
          ASM_REWRITE_TAC[] THEN ARITH_TAC];
        ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
        ASM_SIMP_TAC[REAL_POW_LE; REAL_EXP_POS_LE; REAL_ARITH `&1 <= x ==> &0 <= x`];
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_EXP_POS_LE] THEN
        MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[]];
      GEN_REWRITE_TAC I [FORALL_PAIR_THM] THEN REWRITE_TAC[IN_CROSS; IN_NUMSEG; FST; SND] THEN
      MAP_EVERY X_GEN_TAC [`k:int`; `i:num`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_pf_wcf_ptail c g us`; `alpha:real`;
                     `\lab. (Tm:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab k i`;
                     `\lab. exp(--(ns_llam0 c g lab * ns_pf_wc_delta us * ns_Ls c g lab / &10))`]
                    NS_PF_SB_WCUT_JETS_GEN) THEN
      ANTS_TAC THENL
       [ASM_SIMP_TAC[REAL_EXP_POS_LT; NS_PF_WCF_PTAIL_BOUNDS];
        DISCH_THEN(MP_TAC o SPEC `M:num`) THEN REWRITE_TAC[]]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `b:num` (LABEL_TAC "u"))) THEN
  MAP_EVERY EXISTS_TAC [`abs C`; `b:num`] THEN REWRITE_TAC[REAL_ABS_POS] THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `k:int`; `i:num`] THEN STRIP_TAC THEN
  USE_THEN "u" (MP_TAC o SPEC `(k:int,i:num)`) THEN
  REWRITE_TAC[IN_CROSS; IN_NUMSEG; FST; SND] THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs C = C` SUBST1_TAC THENL [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[]]);;

print_string "NS_PF_WCF_F2_LOADED\n";;

(* ========================================================================= *)
(* Fragment f3: the label term and the label sum against q^N, the bound for *)
(* one geometry with damping bounded below (NS_PF_WCF_CORE), and the theorem *)
(* NS_PF_WCF_TAIL_FLAT (eventually in n0, by NS_PF_PHASE_LEMMA_7_1_STRONG).  *)
(* ========================================================================= *)

let NS_PF_WCF_TERM = prove
 (`!(c:ns69ctx) (g:ns69geo) us c1 b1 e Cu alpha bu N.
     ns69_setup c g us /\ &0 < c1 /\ (!lab. lab IN ns_labels c g ==> c1 <= ns_llam0 c g lab) /\
     &0 <= Cu
     ==> ?C. &0 <= C /\
             !lab z. lab IN ns_labels c g /\ z IN ns69_dom c g /\ ns_mer z IN ns_Kphys c g lab
                     ==> ns_qlog (ns69_h c) z pow b1 * ns_qq (ns69_h c) z rpow e *
                         (Cu * ns_beps (ns69_h c) (ns_lband lab) rpow alpha *
                          ns_bS (ns_lband lab) pow bu *
                          exp(--(ns_llam0 c g lab * ns_pf_wc_delta us * ns_Ls c g lab / &10)))
                         <= C * ns_qq (ns69_h c) z pow N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns69_setup c g us`) THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  MP_TAC(SPEC `us:real` NS_PF_WC_DELTA) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < c1 * ns_pf_wc_delta us * ns69g_r0 g / &5` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`e + ns69_h c * alpha - &N`; `b1 + 2 * bu`;
                `c1 * ns_pf_wc_delta us * ns69g_r0 g / &5`] NS_PF_WCF_GAUSS_BQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `G:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `&4 rpow abs e * Cu * G * &4 pow N` THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[RPOW_POS_LE; REAL_POW_LE; REAL_POS; REAL_LT_IMP_LE];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `z:real^(3,1)finite_sum`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `drop(sndcart(z:real^(3,1)finite_sum)) < &1` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_PF_SB_DOM]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `z:real^(3,1)finite_sum`]
         NS_PF_WCF_KPHYS_Q) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= ns_qlog (ns69_h c) z /\ ns_qlog (ns69_h c) z <= &(ns_lband lab) + &2`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_PF_WCF_POS_FACTS] THEN REWRITE_TAC[ns_qlog] THEN
    MATCH_MP_TAC NS_PF_WCF_QLOG_LE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `exp(--(ns_llam0 c g lab * ns_pf_wc_delta us * ns_Ls c g lab / &10)) <=
                exp(--((c1 * ns_pf_wc_delta us * ns69g_r0 g / &5) * &(ns_lband lab) pow 2))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_WCF_PSUP_GAUSS THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ns_beps; ns_bS] THEN MATCH_MP_TAC NS_PF_WCF_SCALAR THEN
  EXISTS_TAC `c1 * ns_pf_wc_delta us * ns69g_r0 g / &5` THEN
  ASM_REWRITE_TAC[NS_PF_LABELS_BQ_POS; REAL_EXP_POS_LE] THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]);;

let NS_PF_WCF_SUM = prove
 (`!(c:ns69ctx) (g:ns69geo) us c1 b1 e Cu alpha bu N.
     ns69_setup c g us /\ &0 < c1 /\ (!lab. lab IN ns_labels c g ==> c1 <= ns_llam0 c g lab) /\
     &0 <= Cu
     ==> ?C. !z. z IN ns69_dom c g
                 ==> &0 <= ns_qlog (ns69_h c) z pow b1 * ns_qq (ns69_h c) z rpow e *
                           sum {lab | lab IN ns_labels c g /\ ns_mer z IN ns_Kphys c g lab}
                               (\lab. Cu * ns_beps (ns69_h c) (ns_lband lab) rpow alpha *
                                      ns_bS (ns_lband lab) pow bu *
                                      exp(--(ns_llam0 c g lab * ns_pf_wc_delta us * ns_Ls c g lab / &10))) /\
                     ns_qlog (ns69_h c) z pow b1 * ns_qq (ns69_h c) z rpow e *
                           sum {lab | lab IN ns_labels c g /\ ns_mer z IN ns_Kphys c g lab}
                               (\lab. Cu * ns_beps (ns69_h c) (ns_lband lab) rpow alpha *
                                      ns_bS (ns_lband lab) pow bu *
                                      exp(--(ns_llam0 c g lab * ns_pf_wc_delta us * ns_Ls c g lab / &10)))
                     <= C * ns_qq (ns69_h c) z pow N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c1:real`; `b1:num`; `e:real`; `Cu:real`;
                `alpha:real`; `bu:num`; `N:num`] NS_PF_WCF_TERM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C5:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "term"))) THEN
  MP_TAC(ASSUME `ns69_setup c g us`) THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`] NS_PF_LABELS_POINT_COUNT) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cc:real` (LABEL_TAC "cnt")) THEN
  EXISTS_TAC `abs Cc * C5` THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  SUBGOAL_THEN `drop(sndcart(z:real^(3,1)finite_sum)) < &1` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_PF_SB_DOM]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_qq (ns69_h c) z` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_QQ_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REMOVE_THEN "cnt" (MP_TAC o SPEC `ns_mer (z:real^(3,1)finite_sum)`) THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM SUM_LMUL] THEN CONJ_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN STRIP_TAC THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    ASM_SIMP_TAC[REAL_POW_LE; RPOW_POS_LE; REAL_LT_IMP_LE; REAL_EXP_POS_LE; NS_PF_WCF_POS_FACTS];
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `&(CARD {lab | lab IN ns_labels c g /\ ns_mer (z:real^(3,1)finite_sum) IN ns_Kphys c g lab}) *
    (C5 * ns_qq (ns69_h c) z pow N)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_BOUND THEN ASM_REWRITE_TAC[IN_ELIM_THM] THEN
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN STRIP_TAC THEN
    USE_THEN "term" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `!x c:real. x <= c ==> x <= abs c`) THEN ASM_REWRITE_TAC[]);;

let NS_PF_WCF_CORE = prove
 (`!(c:ns69ctx) (g:ns69geo) us c1.
     ns69_setup c g us /\ &0 < c1 /\ (!lab. lab IN ns_labels c g ==> c1 <= ns_llam0 c g lab)
     ==> !(Hs:int->bool) a alpha (Tm:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex).
           FINITE Hs /\
           (!k i. k IN Hs /\ 1 <= i /\ i <= 3
                  ==> ns_wcls_cut c g (ns_pf_wcf_ptail c g us) alpha (\lab. Tm lab k i))
           ==> !l N. ALL (\i. 1 <= i /\ i <= 4) l
                     ==> ?C. !z. z IN ns69_dom c g
                                 ==> norm(iterated_partial l
                                            (ns_phys (ns69_h c) (ns_wave_field c g us Hs a Tm)) z)
                                     <= C * ns_qq (ns69_h c) z pow N`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`Hs:int->bool`; `a:real`; `alpha:real`;
                       `Tm:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`] THEN
  STRIP_TAC THEN MAP_EVERY X_GEN_TAC [`l:num list`; `N:num`] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `alpha:real`;
                `Tm:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `LENGTH(l:num list)`] NS_PF_WCF_UNIFORM) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Cu:real` (X_CHOOSE_THEN `bu:num` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `a:real`;
                 `Tm:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `\lab. Cu * ns_beps (ns69_h c) (ns_lband lab) rpow alpha * ns_bS (ns_lband lab) pow bu *
                        exp(--(ns_llam0 c g lab * ns_pf_wc_delta us * ns_Ls c g lab / &10))`;
                 `LENGTH(l:num list)`] NS_PF_SB_WAVE_PHYS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN BETA_TAC THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `k:int`; `i:num`] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_pf_wcf_ptail c g us`; `alpha:real`;
                     `\lab. (Tm:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab k i`;
                     `lab:num#(int#int#int)#bool`] NS_PF_WCF_CUT_FACTS) THEN
      ASM_SIMP_TAC[];
      GEN_TAC THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
      ASM_SIMP_TAC[RPOW_POS_LE; REAL_POW_LE; REAL_EXP_POS_LE; NS_PF_WCF_POS_FACTS]];
    DISCH_THEN(X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `b1:num` (LABEL_TAC "wp")))] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c1:real`; `b1:num`;
                `--a - &10 * &(LENGTH(l:num list))`; `Cu:real`; `alpha:real`; `bu:num`; `N:num`]
         NS_PF_WCF_SUM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `C2:real` (LABEL_TAC "sum")) THEN
  EXISTS_TAC `abs C1 * C2` THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  REMOVE_THEN "sum" (MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_TAC THEN
  REMOVE_THEN "wp" (MP_TAC o SPECL [`l:num list`; `z:real^(3,1)finite_sum`]) THEN
  ASM_REWRITE_TAC[LE_REFL] THEN
  DISCH_THEN(fun th2 -> FIRST_X_ASSUM(fun th1 ->
    MATCH_ACCEPT_TAC(MATCH_MP NS_PF_WCF_ABS_TRANS (CONJ th1 th2)))));;

let NS_PF_WCF_TAIL_FLAT = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
    ns69_setup c g us
    ==> ns_eventually_g g
          (\g'. !(Hs:int->bool) a alpha (Tm:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex).
                  FINITE Hs /\
                  (!k i. k IN Hs /\ 1 <= i /\ i <= 3
                         ==> ns_wcls_cut c g' (ns_pf_wcf_ptail c g' us) alpha (\lab. Tm lab k i))
                  ==> !l N. ALL (\i. 1 <= i /\ i <= 4) l
                            ==> ?C. !z. z IN ns69_dom c g'
                                        ==> norm(iterated_partial l
                                                   (ns_phys (ns69_h c) (ns_wave_field c g' us Hs a Tm)) z)
                                            <= C * ns_qq (ns69_h c) z pow N)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_PHASE_LEMMA_7_1_STRONG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (X_CHOOSE_THEN `c1:real` (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))) THEN
  REWRITE_TAC[ns_eventually_g] THEN DISCH_THEN(X_CHOOSE_THEN `N1:num` (LABEL_TAC "ev")) THEN
  EXISTS_TAC `N1 + ns69g_n0 g` THEN X_GEN_TAC `n1:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!lab. lab IN ns_labels c (ns69g_with_n0 g n1)
                      ==> c1 <= ns_llam0 c (ns69g_with_n0 g n1) lab` ASSUME_TAC THENL
   [REMOVE_THEN "ev" (MP_TAC o SPEC `n1:num`) THEN
    ANTS_TAC THENL [UNDISCH_TAC `N1 + ns69g_n0 g <= n1` THEN ARITH_TAC; ALL_TAC] THEN
    BETA_TAC THEN
    DISCH_THEN(CHOOSE_THEN (CHOOSE_THEN (CHOOSE_THEN (MP_TAC o CONJUNCT1)))) THEN
    DISCH_THEN(fun th -> X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
                         MP_TAC(SPEC `lab:num#(int#int#int)#bool` th)) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns69_setup c (ns69g_with_n0 g n1) us` ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_setup c g us` THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_LABELS_GEO_BASE_MONO; MATCH_MP_TAC NS_PF_LABELS_SLOT_MONO] THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `N1 + ns69g_n0 g <= n1` THEN ARITH_TAC;
    ALL_TAC] THEN
  BETA_TAC THEN MATCH_MP_TAC NS_PF_WCF_CORE THEN EXISTS_TAC `c1:real` THEN ASM_REWRITE_TAC[]);;

print_string "NS_PF_WCF_F3_LOADED\n";;

