(* ========================================================================= *)
(* Unit ns_thm31_heat: Theorem 3.1 of the paper including the radial heat    *)
(* equation  -K_tau = K_rr + K_r / r - K / r^2  for the exterior swirl       *)
(* K(r, tau) = r^(-1-2h) Hext(tau / r^2), i.e. the similarity ODE            *)
(*   y^2 Hext'' + (1/4 + 2 (1 + h) y) Hext' + h (1 + h) Hext = 0, y >= 0,    *)
(* for the same witnesses as the construction:                               *)
(*   NS_HEXT_DERIVS_ODE         the exterior profile satisfies the ODE;      *)
(*   NS_SEC69_THEOREM_3_1_HEAT  the construction gives the full statement;   *)
(*   NS_THEOREM_3_1_HEAT        |- NS_THEOREM_3_1_HEAT_STATEMENT;            *)
(*   NS_HEAT_SWIRL_PDE          the ODE gives the PDE in the classical       *)
(*                              sense, for r > 0 and tau > 0.                *)
(* The statement is in ns_thm31_heat_statement.ml.                           *)
(* ========================================================================= *)

needs "src/ns_grand_final.ml";;

needs "src/ns_thm31_heat_statement.ml";;

prioritize_real();;

type_invention_error := true;;

(* Part 1.  The witness of NS_HEXT_DERIVS, Hd n s = c 4^n H_n(4 s) with      *)
(* c = 2^(1/2+h) cinf, also satisfies the ODE: with s = 4 y, the ODE of H    *)
(* (NS_HEAT_H_DERIVATIVES) at s, times c.  Same Hd 0, same hypotheses.      *)
let NS_HEXT_DERIVS_ODE = prove
 (`!h cinf. &0 < h /\ h < &1 / &2
    ==> ?Hd:num->real->real.
          Hd 0 = (\s. &2 rpow (&1 / &2 + h) * cinf * ns_heat_H h (&4 * s)) /\
          (!n x. &0 <= x
                 ==> (Hd n has_real_derivative Hd (SUC n) x) (atreal x within {s | &0 <= s})) /\
          (!n. ?M. !x. &0 <= x ==> abs(Hd n x) <= M) /\
          (!x. &0 <= x ==> x pow 2 * Hd 2 x + (&1 / &4 + &2 * (&1 + h) * x) * Hd 1 x + h * (&1 + h) * Hd 0 x = &0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `h:real` NS_HEAT_H_DERIVATIVES) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `H0:num->real->real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\n s. (&2 rpow (&1 / &2 + h) * cinf * &4 pow n) * (H0:num->real->real) n (&4 * s)` THEN
  REPEAT CONJ_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; real_pow; REAL_MUL_RID] THEN REAL_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`n:num`; `x:real`] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `((\s. (H0:num->real->real) n (&4 * s)) has_real_derivative H0 (SUC n) (&4 * x) * &4)
      (atreal x within {s | &0 <= s})`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`\s:real. &4 * s`; `(H0:num->real->real) n`; `&4`; `(H0:num->real->real) (SUC n) (&4 * x)`;
                     `x:real`; `{s:real | &0 <= s}`] REAL_DIFF_CHAIN_WITHIN) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`\s:real. s`; `&1`; `&4`; `x:real`; `{s:real | &0 <= s}`]
          HAS_REAL_DERIVATIVE_LMUL_WITHIN) THEN
        REWRITE_TAC[HAS_REAL_DERIVATIVE_ID; REAL_MUL_RID];
        MATCH_MP_TAC HAS_REAL_DERIVATIVE_WITHIN_SUBSET THEN EXISTS_TAC `{s:real | &0 <= s}` THEN
        CONJ_TAC THENL
         [FIRST_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
          REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN REAL_ARITH_TAC]];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `&2 rpow (&1 / &2 + h) * cinf * &4 pow n` o
                  MATCH_MP HAS_REAL_DERIVATIVE_LMUL_WITHIN) THEN
    REWRITE_TAC[real_pow] THEN
    MATCH_MP_TAC(MESON[] `a = b ==> (f has_real_derivative a) net ==> (f has_real_derivative b) net`) THEN
    REAL_ARITH_TAC;
    X_GEN_TAC `n:num` THEN
    EXISTS_TAC `abs(&2 rpow (&1 / &2 + h) * cinf * &4 pow n) *
                (product {k | k < n} (\k. h + &k) * product {k | k < n} (\k. &1 + h + &k))` THEN
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN REWRITE_TAC[REAL_ABS_MUL] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS; GSYM REAL_ABS_MUL] THEN
    FIRST_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    X_GEN_TAC `x:real` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `&4 * x` o check (is_imp o snd o dest_forall o concl)) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; CONV_TAC REAL_RING]]);;

(* Part 2.  The construction gives Theorem 3.1 with the heat equation.  The  *)
(* proof is that of NS_SEC69_THEOREM_3_1 (ns_sec69_asm.ml) with two          *)
(* changes: NS_HEXT_DERIVS_ODE in place of NS_HEXT_DERIVS (the same witness  *)
(* Hd, with the ODE as an extra assumption) and the statement with the heat  *)
(* clause; the final ASM_REWRITE_TAC discharges the extra conjunct by that   *)
(* assumption.                                                               *)
let NS_SEC69_THEOREM_3_1_HEAT = prove
 (`(?c:ns69ctx. ns69_fixed c /\ ns_base_ext_gauge c) ==> NS_THEOREM_3_1_HEAT_STATEMENT`,
  DISCH_THEN(X_CHOOSE_THEN `cx:ns69ctx` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS69_FIXED_BASICS) THEN
  SUBGOAL_THEN `&0 < ns69_cinf cx /\
                (!X eta. &0 <= X /\ abs eta < &1 ==> &0 < ns_pv (ns69_Fp cx) X eta)`
  STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(MP_TAC o MATCH_MP NS69_FIXED_FACTS) THEN SIMP_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `ns_base_ext_gauge cx` THEN REWRITE_TAC[ns_base_ext_gauge] THEN
  DISCH_THEN(X_CHOOSE_THEN `Xe:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPEC `cx:ns69ctx` NS_PROP_9_9) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `qbig:real` (X_CHOOSE_THEN `Xin:real` (X_CHOOSE_THEN `Xext:real`
    (X_CHOOSE_THEN `A:num->real^(3,1)finite_sum->real^3`
    (X_CHOOSE_THEN `B:num->real^(3,1)finite_sum->real^3`
    (X_CHOOSE_THEN `P:num->real^(3,1)finite_sum->real^1` STRIP_ASSUME_TAC)))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_STAGE_ESTIMATES_BASIC) THEN
  MP_TAC(ISPECL [`ns69_h cx`; `qbig:real`; `Xin:real`; `Xext:real`;
                 `A:num->real^(3,1)finite_sum->real^3`; `B:num->real^(3,1)finite_sum->real^3`;
                 `P:num->real^(3,1)finite_sum->real^1`] NS_LEMMA_5_4_NS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `chi:real->real` (X_CHOOSE_THEN `a:num->real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPECL [`ns69_h cx`; `ns69_cinf cx`] NS_HEXT_DERIVS_ODE) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Hd:num->real->real` STRIP_ASSUME_TAC) THEN
  (* clause (ii) *)
  MP_TAC(ISPECL [`ns69_h cx`; `qbig:real`; `A:num->real^(3,1)finite_sum->real^3`;
                 `B:num->real^(3,1)finite_sum->real^3`; `P:num->real^(3,1)finite_sum->real^1`;
                 `chi:real->real`; `a:num->real`] NS_T31_ONESIDED) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  (* clause (iv) *)
  MP_TAC(ISPECL [`cx:ns69ctx`; `qbig:real`; `Xin:real`; `Xext:real`;
                 `A:num->real^(3,1)finite_sum->real^3`; `B:num->real^(3,1)finite_sum->real^3`;
                 `P:num->real^(3,1)finite_sum->real^1`; `chi:real->real`; `a:num->real`] NS_T31_INNER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* clause (iii), exterior *)
  SUBGOAL_THEN
   `!z. z IN ns_local_domain (ns69_h cx) qbig /\ max Xext Xe + &1 <= ns_XX (ns69_h cx) z
        ==> ns_residual (&1)
              (\z. ns_curl (ns_cutsum (ns69_h cx) chi a (A:num->real^(3,1)finite_sum->real^3)) z +
                   ns_cutsum (ns69_h cx) chi a (B:num->real^(3,1)finite_sum->real^3) z)
              (ns_cutsum (ns69_h cx) chi a (P:num->real^(3,1)finite_sum->real^1)) z = vec 0 /\
            ns_cutsum (ns69_h cx) chi a A z = vec 0 /\
            ns_cutsum (ns69_h cx) chi a B z =
            ns_swirl (ns_heat_swirl (ns69_h cx) (Hd 0) (sqrt(ns_rr2 z)) (&1 - drop(sndcart z)))
                     (fstcart z) /\
            (\rho. ns_heat_swirl (ns69_h cx) (Hd 0) rho (&1 - drop(sndcart z)) pow 2 / rho)
              real_integrable_on {rho | sqrt(ns_rr2 z) <= rho} /\
            ns_cutsum (ns69_h cx) chi a P z =
            lift(--(real_integral {rho | sqrt(ns_rr2 z) <= rho}
                      (\rho. ns_heat_swirl (ns69_h cx) (Hd 0) rho (&1 - drop(sndcart z)) pow 2 / rho)))`
  ASSUME_TAC THENL
   [X_GEN_TAC `z:real^(3,1)finite_sum` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T31_EXTERIOR THEN
    MAP_EVERY EXISTS_TAC [`qbig:real`; `Xin:real`; `Xext:real`; `Xe:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the positivity of e0 *)
  SUBGOAL_THEN `&0 < ns_profE (ns69_Fp cx) (Xin / &2) (&0)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_profE] THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC;
      FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[REAL_ABS_0] THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[NS_THEOREM_3_1_HEAT_STATEMENT] THEN
  MAP_EVERY EXISTS_TAC
   [`ns69_h cx`; `qbig:real`; `ns69_Xa cx`; `max Xext Xe + &1`; `Xin / &2`;
    `ns_profE (ns69_Fp cx) (Xin / &2) (&0)`; `Hd:num->real->real`;
    `ns_cutsum (ns69_h cx) chi a (A:num->real^(3,1)finite_sum->real^3)`;
    `ns_cutsum (ns69_h cx) chi a (B:num->real^(3,1)finite_sum->real^3)`;
    `ns_cutsum (ns69_h cx) chi a (P:num->real^(3,1)finite_sum->real^1)`] THEN
  ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:num list`; `N:num`] o
    check (fun th -> can (find_term ((=) `ns_residual`)) (concl th) &&
                     not (can (find_term ((=) `real_integral`)) (concl th)))) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q1:real` THEN SIMP_TAC[]);;

(* Part 3, as for NS_THEOREM_3_1 in ns_grand_final.ml: Theorem 4.6 in the    *)
(* extended form NS_THEOREM_4_6X_STATEMENT gives the fixed data              *)
(* (NS_FIXED_FROM_THEOREM_4_6X), and it holds (NS_BP46_THEOREM_4_6X).        *)
let NS_T31H_FROM_THEOREM_4_6X = prove
 (`NS_THEOREM_4_6X_STATEMENT ==> NS_THEOREM_3_1_HEAT_STATEMENT`,
  DISCH_THEN(MP_TAC o MATCH_MP NS_FIXED_FROM_THEOREM_4_6X) THEN
  MATCH_ACCEPT_TAC NS_SEC69_THEOREM_3_1_HEAT);;

let NS_THEOREM_3_1_HEAT = prove
 (`NS_THEOREM_3_1_HEAT_STATEMENT`,
  MATCH_MP_TAC NS_T31H_FROM_THEOREM_4_6X THEN ACCEPT_TAC NS_BP46_THEOREM_4_6X);;

(* Part 4.  The ODE of Part 1 gives the radial heat equation of the          *)
(* paper in the classical sense: for r > 0 and tau > 0 the function         *)
(* K(r, tau) = ns_heat_swirl h (Hd 0) r tau = r^a Hext(tau / r^2), with     *)
(* a = -(1 + 2 h), has the real derivatives K_tau, K_r (near r) and K_rr,   *)
(* and -K_tau = K_rr + K_r / r - K / r^2.  With y = tau / r^2 and P the     *)
(* power r^(a - 2), both sides differ by -4 P times the ODE at y.           *)

(* One-sided derivatives on [0,oo) are two-sided at interior points.       *)
let NS_T31H_INTERIOR = prove
 (`!Hd:num->real->real.
     (!n x. &0 <= x ==> (Hd n has_real_derivative Hd (SUC n) x) (atreal x within {s | &0 <= s}))
     ==> !y. &0 < y
             ==> (Hd 0 has_real_derivative Hd 1 y) (atreal y) /\
                 (Hd 1 has_real_derivative Hd 2 y) (atreal y)`,
  GEN_TAC THEN DISCH_TAC THEN X_GEN_TAC `y:real` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!n. ((Hd:num->real->real) n has_real_derivative Hd (SUC n) y) (atreal y)` MP_TAC THENL
   [X_GEN_TAC `n:num` THEN
    MP_TAC(ISPECL [`(Hd:num->real->real) n`; `(Hd:num->real->real) (SUC n) y`; `y:real`;
                   `{s:real | &0 < s}`] HAS_REAL_DERIVATIVE_WITHIN_REAL_OPEN) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[IN_ELIM_THM] THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[GSYM real_gt; REAL_OPEN_HALFSPACE_GT]];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_WITHIN_SUBSET THEN
    EXISTS_TAC `{s:real | &0 <= s}` THEN CONJ_TAC THENL
     [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN REAL_ARITH_TAC];
    DISCH_THEN(fun th -> REWRITE_TAC[CONV_RULE NUM_REDUCE_CONV (SPEC `0` th);
                                     CONV_RULE NUM_REDUCE_CONV (SPEC `1` th)])]);;

(* d/dt [c G(t / r^2)] = c G'(t / r^2) / r^2.                               *)
let NS_T31H_TIME_DERIV = prove
 (`!c r tau (G:real->real) G1.
     &0 < r /\ (G has_real_derivative G1) (atreal (tau / r pow 2))
     ==> ((\t. c * G(t / r pow 2)) has_real_derivative c * G1 / r pow 2) (atreal tau)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `((\t. (G:real->real)(t / r pow 2)) has_real_derivative G1 * inv(r pow 2)) (atreal tau)`
  MP_TAC THENL
   [MP_TAC(ISPECL [`\t:real. t / r pow 2`; `G:real->real`; `inv(r pow 2)`; `G1:real`; `tau:real`]
      REAL_DIFF_CHAIN_ATREAL) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`\t:real. t`; `&1`; `r pow 2`; `tau:real`] HAS_REAL_DERIVATIVE_CDIV_ATREAL) THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_ID; real_div; REAL_MUL_LID];
    DISCH_THEN(MP_TAC o SPEC `c:real` o MATCH_MP HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN
    REWRITE_TAC[real_div; REAL_MUL_ASSOC]]);;

(* d/ds [s^b G(tau / s^2)] at rho > 0 is rho^(b-1) (b G(y) - 2 y G'(y)),    *)
(* y = tau / rho^2: used for K_r (G = Hext) and for K_rr (G from K_r).      *)
let NS_T31H_RADIAL_DERIV = prove
 (`!b tau rho (G:real->real) G1.
     &0 < rho /\ (G has_real_derivative G1) (atreal (tau / rho pow 2))
     ==> ((\s. s rpow b * G(tau / s pow 2)) has_real_derivative
          rho rpow (b - &1) * (b * G(tau / rho pow 2) - &2 * (tau / rho pow 2) * G1))
         (atreal rho)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(rho = &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `((\s. tau / s pow 2) has_real_derivative --(&2 * tau / rho pow 3)) (atreal rho)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\s:real. (tau:real)`; `&0`; `\s:real. s pow 2`; `&2 * rho`; `rho:real`]
      HAS_REAL_DERIVATIVE_DIV_ATREAL) THEN
    REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST] THEN ANTS_TAC THENL
     [CONJ_TAC THENL
       [MP_TAC(ISPECL [`\s:real. s`; `&1`; `rho:real`; `2`] HAS_REAL_DERIVATIVE_POW_ATREAL) THEN
        REWRITE_TAC[HAS_REAL_DERIVATIVE_ID] THEN CONV_TAC NUM_REDUCE_CONV THEN
        REWRITE_TAC[REAL_POW_1; REAL_MUL_RID];
        ASM_REWRITE_TAC[REAL_POW_EQ_0] THEN ARITH_TAC];
      MATCH_MP_TAC(MESON[] `a = b ==> (f has_real_derivative a) net ==> (f has_real_derivative b) net`) THEN
      UNDISCH_TAC `~(rho = &0)` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `((\s. (G:real->real)(tau / s pow 2)) has_real_derivative G1 * --(&2 * tau / rho pow 3))
                (atreal rho)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\s:real. tau / s pow 2`; `G:real->real`; `--(&2 * tau / rho pow 3)`; `G1:real`;
                   `rho:real`] REAL_DIFF_CHAIN_ATREAL) THEN
    REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\s:real. s rpow b`; `b * rho rpow (b - &1)`; `\s. (G:real->real)(tau / s pow 2)`;
                 `G1 * --(&2 * tau / rho pow 3)`; `rho:real`] HAS_REAL_DERIVATIVE_MUL_ATREAL) THEN
  ASM_SIMP_TAC[HAS_REAL_DERIVATIVE_RPOW] THEN
  MATCH_MP_TAC(MESON[] `a = b ==> (f has_real_derivative a) net ==> (f has_real_derivative b) net`) THEN
  SUBGOAL_THEN `rho rpow b = rho rpow (b - &1) * rho` SUBST1_TAC THENL
   [GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM REAL_POW_1] THEN
    ASM_SIMP_TAC[GSYM RPOW_POW; GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `~(rho = &0)` THEN CONV_TAC REAL_FIELD);;

(* The function G(u) = a Hext(u) - 2 u Hext'(u) of K_r and its derivative. *)
let NS_T31H_G_DERIV = prove
 (`!a (Hd:num->real->real) y.
     (Hd 0 has_real_derivative Hd 1 y) (atreal y) /\ (Hd 1 has_real_derivative Hd 2 y) (atreal y)
     ==> ((\u. a * Hd 0 u - &2 * u * Hd 1 u) has_real_derivative
          a * Hd 1 y - &2 * (y * Hd 2 y + &1 * Hd 1 y)) (atreal y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `((\x. x * (Hd:num->real->real) 1 x) has_real_derivative y * Hd 2 y + &1 * Hd 1 y)
                (atreal y)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\x:real. x`; `&1`; `(Hd:num->real->real) 1`; `(Hd:num->real->real) 2 y`; `y:real`]
      HAS_REAL_DERIVATIVE_MUL_ATREAL) THEN
    ASM_REWRITE_TAC[HAS_REAL_DERIVATIVE_ID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\u:real. a * (Hd:num->real->real) 0 u`; `a * (Hd:num->real->real) 1 y`;
                 `\u:real. &2 * u * (Hd:num->real->real) 1 u`;
                 `&2 * (y * (Hd:num->real->real) 2 y + &1 * Hd 1 y)`; `atreal y`]
    HAS_REAL_DERIVATIVE_SUB) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`(Hd:num->real->real) 0`; `(Hd:num->real->real) 1 y`; `a:real`; `y:real`]
      HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`\x:real. x * (Hd:num->real->real) 1 x`; `y * (Hd:num->real->real) 2 y + &1 * Hd 1 y`;
                   `&2`; `y:real`] HAS_REAL_DERIVATIVE_LMUL_ATREAL) THEN ASM_REWRITE_TAC[]]);;

let NS_T31H_RPOW_SHIFT = prove
 (`!r b. &0 < r ==> r rpow b = r rpow (b - &1) * r`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM REAL_POW_1] THEN
  ASM_SIMP_TAC[GSYM RPOW_POW; GSYM RPOW_ADD] THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

(* The heat equation at (r, tau) is -4 P times the ODE at y = tau / r^2.    *)
let NS_T31H_PDE_ALG = prove
 (`!h r y P H0 H1 H2.
     ~(r = &0) /\
     y pow 2 * H2 + (&1 / &4 + &2 * (&1 + h) * y) * H1 + h * (&1 + h) * H0 = &0
     ==> --(((P * r) * r) * H1 / r pow 2) =
         P * ((--(&1 + &2 * h) - &1) * (--(&1 + &2 * h) * H0 - &2 * y * H1) -
              &2 * y * (--(&1 + &2 * h) * H1 - &2 * (y * H2 + &1 * H1))) +
         ((P * r) * (--(&1 + &2 * h) * H0 - &2 * y * H1)) / r -
         (((P * r) * r) * H0) / r pow 2`,
  CONV_TAC REAL_FIELD);;

let NS_HEAT_SWIRL_PDE = prove
 (`!h (Hd:num->real->real).
     (!n x. &0 <= x ==> (Hd n has_real_derivative Hd (SUC n) x) (atreal x within {s | &0 <= s})) /\
     (!x. &0 <= x ==> x pow 2 * Hd 2 x + (&1 / &4 + &2 * (&1 + h) * x) * Hd 1 x + h * (&1 + h) * Hd 0 x = &0)
     ==> !r tau. &0 < r /\ &0 < tau
           ==> ?Kt Kr Krr.
                 ((\t. ns_heat_swirl h (Hd 0) r t) has_real_derivative Kt) (atreal tau) /\
                 (!rho. &0 < rho
                        ==> ((\s. ns_heat_swirl h (Hd 0) s tau) has_real_derivative Kr rho) (atreal rho)) /\
                 (Kr has_real_derivative Krr) (atreal r) /\
                 --Kt = Krr + Kr r / r - ns_heat_swirl h (Hd 0) r tau / r pow 2`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ode")) THEN
  MAP_EVERY X_GEN_TAC [`r:real`; `tau:real`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(LABEL_TAC "int" o MATCH_MP NS_T31H_INTERIOR) THEN
  SUBGOAL_THEN `!rho. &0 < rho ==> &0 < tau / rho pow 2` (LABEL_TAC "ypos") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  REWRITE_TAC[ns_heat_swirl] THEN
  MAP_EVERY EXISTS_TAC
   [`r rpow --(&1 + &2 * h) * (Hd:num->real->real) 1 (tau / r pow 2) / r pow 2`;
    `\rho. rho rpow (--(&1 + &2 * h) - &1) *
           (--(&1 + &2 * h) * (Hd:num->real->real) 0 (tau / rho pow 2) -
            &2 * (tau / rho pow 2) * Hd 1 (tau / rho pow 2))`;
    `r rpow ((--(&1 + &2 * h) - &1) - &1) *
     ((--(&1 + &2 * h) - &1) *
      (--(&1 + &2 * h) * (Hd:num->real->real) 0 (tau / r pow 2) - &2 * (tau / r pow 2) * Hd 1 (tau / r pow 2)) -
      &2 * (tau / r pow 2) *
      (--(&1 + &2 * h) * Hd 1 (tau / r pow 2) -
       &2 * (tau / r pow 2 * Hd 2 (tau / r pow 2) + &1 * Hd 1 (tau / r pow 2))))`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_T31H_TIME_DERIV THEN REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[];
    X_GEN_TAC `rho:real` THEN DISCH_TAC THEN BETA_TAC THEN
    MATCH_MP_TAC NS_T31H_RADIAL_DERIV THEN REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`--(&1 + &2 * h) - &1`; `tau:real`; `r:real`;
                   `\u. --(&1 + &2 * h) * (Hd:num->real->real) 0 u - &2 * u * Hd 1 u`;
                   `--(&1 + &2 * h) * (Hd:num->real->real) 1 (tau / r pow 2) -
                    &2 * (tau / r pow 2 * Hd 2 (tau / r pow 2) + &1 * Hd 1 (tau / r pow 2))`]
          NS_T31H_RADIAL_DERIV) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_T31H_G_DERIV THEN ASM_SIMP_TAC[];
      DISCH_THEN ACCEPT_TAC];
    REWRITE_TAC[] THEN
    SUBST1_TAC(SPEC `--(&1 + &2 * h)` (MATCH_MP NS_T31H_RPOW_SHIFT (ASSUME `&0 < r`))) THEN
    SUBST1_TAC(SPEC `--(&1 + &2 * h) - &1` (MATCH_MP NS_T31H_RPOW_SHIFT (ASSUME `&0 < r`))) THEN
    MATCH_MP_TAC NS_T31H_PDE_ALG THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC;
      USE_THEN "ode" MATCH_MP_TAC THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN ASM_SIMP_TAC[]]]);;

