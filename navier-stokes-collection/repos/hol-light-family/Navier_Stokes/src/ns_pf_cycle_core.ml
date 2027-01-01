(* ========================================================================= *)
(* Unit ns_pf_cycle_core: the core of the correction cycle of Section 9      *)
(* (Proposition 9.5, state part, and Proposition 9.6) for the explicit       *)
(* primary data, on top of ns_pf_cycle.ml: the step statements and           *)
(* NS_PF_CORE_FROM_FIVE, from which ns_pf_cycle_run.ml derives               *)
(* NS_PF_CYCLE_CORE and NS_PROP_9_5_RUN = MP NS_PF_CYCLE_RUN_FROM_CORE       *)
(* NS_PF_CYCLE_CORE.                                                         *)
(*                                                                           *)
(* Fragment f0: the exponent ledger of a cycle, the 2x2 Cramer identity and  *)
(* the exact signed covariance identity B(W0, L Sigma) = Sigma of (7.34) for *)
(* the explicit primary amplitudes of ns_pf_cov_defs.ml.                     *)
(* ========================================================================= *)

needs "src/ns_pf_cycle.ml";;
needs "src/ns_pf_classes.ml";;
needs "src/ns_pf_graph.ml";;
needs "src/ns_pf_stagebounds_l97.ml";;
(* The strong Lemma 7.1 (lambda0 bounds, eventually).                        *)
needs "src/ns_pf_phase.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The exponent ledger (9.8), (9.9) and the closing inequalities of the      *)
(* cycle (paper, end of the proof of Proposition 9.6).                       *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CORE_LEDGER = prove
 (`!j. ns_kap = &1 / &100000 /\
       ns_Bexp (SUC j) = ns_Bexp j + &1 / &10 /\
       ns_Cexp (SUC j) = ns_Cexp j + &1 / &10 /\
       ns_Cexp j = ns_Bexp j + &1 / &2 /\
       ns_Hexp j = ns_Cexp j - &2 * ns_kap /\
       &7 / &10 <= ns_Bexp j /\ &6 / &5 <= ns_Cexp j /\ &9 / &10 <= ns_Hexp j /\
       &1 <= ns_Bexp j + &1 / &2 - ns_kap /\ &17 / &25 < ns_Bexp j - ns_kap /\
       ns_Bexp (SUC j) <= ns_Bexp j + &2 / &5 - ns_kap /\
       ns_Cexp (SUC j) <= ns_Cexp j + &17 / &100 /\
       ns_Cexp (SUC j) <= ns_Hexp j + &9 / &10 - &2 * ns_kap /\
       &9 / &10 <= ns_Hexp j - ns_kap /\ &19 / &10 <= ns_Hexp j + &1`,
  GEN_TAC THEN REWRITE_TAC[ns_Bexp; ns_Cexp; ns_Hexp; ns_sig; ns_kap; GSYM REAL_OF_NUM_SUC] THEN
  MP_TAC(SPEC `j:num` REAL_POS) THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The Cramer identity (copy of NS_PROP_7_6_CRAMER of the assembly           *)
(* ns_sec69_asm.ml, which this unit cannot load).                            *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CORE_CRAMER = prove
 (`!(H:real^2^2) (Tv:real^2) (S:real^2).
    ns_strict_cone H Tv
    ==> H ** vector[&2 * ns_ampl H Tv$1 * ns_incr H Tv S$1; &2 * ns_ampl H Tv$2 * ns_incr H Tv S$2] = S`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_strict_cone; ns_ampl; ns_incr; VECTOR_2] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ns_det2 (H:real^2^2) = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `&0 < ns_cramer (H:real^2^2) Tv$1` THEN
    ASM_REWRITE_TAC[ns_cramer; VECTOR_2; real_div; REAL_INV_0; REAL_MUL_RZERO; REAL_LT_REFL];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(ns_cramer (H:real^2^2) Tv$1) /\ &0 < sqrt(ns_cramer H Tv$2)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `!x y. &0 < y ==> &2 * y * x / (&2 * y) = x` (fun th -> ASM_SIMP_TAC[th]) THENL
   [CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; matrix_vector_mul; LAMBDA_BETA; ARITH; SUM_2;
              ns_cramer; VECTOR_2] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH; SUM_2] THEN
  UNDISCH_TAC `~(ns_det2 (H:real^2^2) = &0)` THEN REWRITE_TAC[ns_det2] THEN CONV_TAC REAL_FIELD);;

(* ------------------------------------------------------------------------- *)
(* The signed increment amplitudes (7.31) for the explicit primary data:     *)
(* L Sigma = sqrt(eps) / 2 eta delta_s bhat_s, delta = incr(H, T0*, Sigma/eps),*)
(* harmonics +-1, on the open shell.                                          *)
(* ------------------------------------------------------------------------- *)

let ns_pf_core_lsig = new_definition
 `ns_pf_core_lsig (c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
                  (Sg:num->real^(3,2)finite_sum->real^2) (lab:num#(int#int#int)#bool) (m:int) i
                  (p:real^(3,2)finite_sum) =
    if (m = &1 \/ m = --(&1)) /\ p IN ns_cshell c
    then Cx(sqrt(ns_beps (ns69_h c) (ns_lband lab)) / &2 *
            ns_lcut c g (ns_lband lab,ns_lbox lab,T) (fstcart p) *
            ns_incr (ns_pf_cov_H c g th (ns_lband lab) (ns_lbox lab) p) (ns_T0star c (fstcart p))
                    (inv(ns_beps (ns69_h c) (ns_lband lab)) % Sg (ns_lband lab) p)$(if SND(SND lab) then 1 else 2) *
            ns_pf_cov_bhat c g th lab p$i)
    else Cx(&0)`;;

let NS_PF_CORE_RTCOV_SCALE = prove
 (`!(A:real^3) l. ns_rtcov (l % A) (vec 0) = (l pow 2) % ns_rtcov A (vec 0)`,
  REWRITE_TAC[ns_rtcov; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_MUL_COMPONENT;
              VEC_COMPONENT] THEN REAL_ARITH_TAC);;

let NS_PF_CORE_RTCOV_POLAR = prove
 (`!(A:real^3) a b.
     ns_rtcov ((&2 * (a + b)) % A) (vec 0) - ns_rtcov ((&2 * a) % A) (vec 0) -
     ns_rtcov ((&2 * b) % A) (vec 0) = (&8 * a * b) % ns_rtcov A (vec 0)`,
  REWRITE_TAC[NS_PF_CORE_RTCOV_SCALE; GSYM VECTOR_SUB_RDISTRIB] THEN
  REPEAT GEN_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

let NS_PF_CORE_REVEC_CX = prove
 (`!(a:num->real^(3,2)finite_sum->complex) r (B:real^3) p.
     (!i. a i p = Cx(r * B$i)) ==> ns_revec a p = r % B /\ ns_imvec a p = vec 0`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_revec; ns_imvec; RE_CX; IM_CX; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3;
                  VECTOR_MUL_COMPONENT; VEC_COMPONENT]);;

let NS_PF_CORE_SHELL_PASTE = prove
 (`!(c:ns69ctx) (x:real^3) (y:real^2).
     x IN ns_cdom (ns69_h c) /\ ns69_Xa c < ns_Xc (ns69_h c) x /\ ns_Xc (ns69_h c) x < ns69_Xb c
     ==> pastecart x y IN ns_cshell c`,
  REWRITE_TAC[ns_cshell; ns_shell; IN_ELIM_THM; FSTCART_PASTECART]);;

let NS_PF_CORE_H_FST = prove
 (`!(c:ns69ctx) (g:ns69geo) th n (a:int#int#int) (x:real^3) y.
     ns_pf_cov_H c g th n a (pastecart x y) = ns_pf_cov_H c g th n a (pastecart x (vec 0))`,
  REWRITE_TAC[ns_pf_cov_H; FSTCART_PASTECART]);;

let NS_PF_CORE_H_COLS = prove
 (`!(c:ns69ctx) (g:ns69geo) th n (a:int#int#int) (p:real^(3,2)finite_sum) k.
     (n,a,T) IN ns_labels c g /\ (k = 1 \/ k = 2)
     ==> ns_pf_cov_H c g th n a p$k$1 = ns_pf_cov_col c g th (n,a,T) (fstcart p)$k /\
         ns_pf_cov_H c g th n a p$k$2 = ns_pf_cov_col c g th (n,a,F) (fstcart p)$k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ns_pf_cov_H] THEN
  ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH]);;

(* Pointwise form: on the open shell the polarized covariance of the conjugate *)
(* pair of W0 + L Sigma is 8 a delta (scalars) times the covariance of bhat.   *)
let NS_PF_CORE_SIGNED_POINT = prove
 (`!(c:ns69ctx) (g:ns69geo) th (Sg:num->real^(3,2)finite_sum->real^2) n (a:int#int#int) s
    (x:real^3) (y:real^2).
     x IN ns_cdom (ns69_h c) /\ ns69_Xa c < ns_Xc (ns69_h c) x /\ ns_Xc (ns69_h c) x < ns69_Xb c /\
     (!p q. fstcart p = fstcart q ==> Sg n p = Sg n q)
     ==> ns_rtcov (&2 % ns_revec (\i p. ns_pf_cov_w0 c g th (n,a,s) (&1) i p +
                                         ns_pf_core_lsig c g th Sg (n,a,s) (&1) i p) (pastecart x y))
                  (&2 % ns_imvec (\i p. ns_pf_cov_w0 c g th (n,a,s) (&1) i p +
                                         ns_pf_core_lsig c g th Sg (n,a,s) (&1) i p) (pastecart x y)) -
         ns_rtcov (&2 % ns_revec (ns_pf_cov_w0 c g th (n,a,s) (&1)) (pastecart x y))
                  (&2 % ns_imvec (ns_pf_cov_w0 c g th (n,a,s) (&1)) (pastecart x y)) -
         ns_rtcov (&2 % ns_revec (ns_pf_core_lsig c g th Sg (n,a,s) (&1)) (pastecart x y))
                  (&2 % ns_imvec (ns_pf_core_lsig c g th Sg (n,a,s) (&1)) (pastecart x y)) =
         (&8 * (sqrt(ns_beps (ns69_h c) n) / &2 * ns_lcut c g (n,a,T) x *
                sqrt(ns_cramer (ns_pf_cov_H c g th n a (pastecart x (vec 0))) (ns_T0star c x)$
                     (if s then 1 else 2))) *
               (sqrt(ns_beps (ns69_h c) n) / &2 * ns_lcut c g (n,a,T) x *
                ns_incr (ns_pf_cov_H c g th n a (pastecart x (vec 0))) (ns_T0star c x)
                        (inv(ns_beps (ns69_h c) n) % Sg n (pastecart x (vec 0)))$(if s then 1 else 2))) %
         ns_rtcov (ns_pf_cov_bhat c g th (n,a,s) (pastecart x y)) (vec 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `A = sqrt(ns_beps (ns69_h c) n) / &2 * ns_lcut c g (n,a,T) x *
                  sqrt(ns_cramer (ns_pf_cov_H c g th n a (pastecart x (vec 0))) (ns_T0star c x)$
                       (if s then 1 else 2))` THEN
  ABBREV_TAC `B = sqrt(ns_beps (ns69_h c) n) / &2 * ns_lcut c g (n,a,T) x *
                  ns_incr (ns_pf_cov_H c g th n a (pastecart x (vec 0))) (ns_T0star c x)
                          (inv(ns_beps (ns69_h c) n) %
                           (Sg:num->real^(3,2)finite_sum->real^2) n (pastecart x (vec 0:real^2)))$
                          (if s then 1 else 2)` THEN
  ABBREV_TAC `bv = ns_pf_cov_bhat c g th (n,a,s) (pastecart x y)` THEN
  SUBGOAL_THEN `pastecart (x:real^3) (y:real^2) IN ns_cshell c` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CORE_SHELL_PASTE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `(Sg:num->real^(3,2)finite_sum->real^2) n (pastecart (x:real^3) (y:real^2)) =
                Sg n (pastecart x (vec 0))`
  ASSUME_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN REWRITE_TAC[FSTCART_PASTECART]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. ns_pf_cov_w0 c g th (n,a,s) (&1) i (pastecart (x:real^3) (y:real^2)) =
                    Cx(A * (bv:real^3)$i)` ASSUME_TAC THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[ns_pf_cov_w0; ns_lband; ns_lbox; FSTCART_PASTECART] THEN
    ONCE_REWRITE_TAC[NS_PF_CORE_H_FST] THEN MAP_EVERY EXPAND_TAC ["A"; "bv"] THEN
    REWRITE_TAC[REAL_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. ns_pf_core_lsig c g th Sg (n,a,s) (&1) i (pastecart (x:real^3) (y:real^2)) =
                    Cx(B * (bv:real^3)$i)` ASSUME_TAC THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[ns_pf_core_lsig; ns_lband; ns_lbox; FSTCART_PASTECART] THEN
    ONCE_REWRITE_TAC[NS_PF_CORE_H_FST] THEN MAP_EVERY EXPAND_TAC ["B"; "bv"] THEN
    REWRITE_TAC[REAL_MUL_ASSOC];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\i p. ns_pf_cov_w0 c g th (n,a,s) (&1) i p + ns_pf_core_lsig c g th Sg (n,a,s) (&1) i p`;
                 `A + B`; `bv:real^3`; `pastecart (x:real^3) (y:real^2)`] NS_PF_CORE_REVEC_CX) THEN
  MP_TAC(ISPECL [`ns_pf_cov_w0 c g th (n,a,s) (&1)`; `A:real`; `bv:real^3`;
                 `pastecart (x:real^3) (y:real^2)`] NS_PF_CORE_REVEC_CX) THEN
  MP_TAC(ISPECL [`ns_pf_core_lsig c g th Sg (n,a,s) (&1)`; `B:real`; `bv:real^3`;
                 `pastecart (x:real^3) (y:real^2)`] NS_PF_CORE_REVEC_CX) THEN
  ASM_REWRITE_TAC[CX_ADD; REAL_ADD_RDISTRIB] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_MUL_RZERO; VECTOR_MUL_ASSOC; NS_PF_CORE_RTCOV_POLAR]);;

let NS_PF_CORE_MV2 = prove
 (`!(H:real^2^2) u1 u2 k. (k = 1 \/ k = 2)
     ==> (H ** vector[u1; u2]:real^2)$k = H$k$1 * u1 + H$k$2 * u2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[matrix_vector_mul; LAMBDA_BETA; DIMINDEX_2; ARITH; SUM_2; VECTOR_2]);;

let NS_PF_CORE_SUM_TF = prove
 (`!f:bool->real. sum {T, F} f = f T + f F`,
  GEN_TAC THEN
  SUBGOAL_THEN `~((T:bool) IN {F})` ASSUME_TAC THENL [REWRITE_TAC[IN_SING]; ALL_TAC] THEN
  MP_TAC(ISPECL [`T`; `f:bool->real`; `{F}`] (CONJUNCT2 SUM_CLAUSES)) THEN
  ASM_REWRITE_TAC[FINITE_SING; SUM_SING]);;

let NS_PF_CORE_INTEGRAL_LIN2 = prove
 (`!(f:real^2->real^1) g s a b.
     f integrable_on s /\ g integrable_on s
     ==> drop(integral s (\y. a % f y + b % g y)) = a * drop(integral s f) + b * drop(integral s g)`,
  REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[INTEGRAL_ADD; INTEGRABLE_CMUL; INTEGRAL_CMUL; DROP_ADD; DROP_CMUL]);;

(* (7.34): the exact bilinear identity B(W0, L Sigma) = Sigma per slow box,  *)
(* for the explicit primary amplitudes and the signed increments.           *)
let NS_PF_CORE_SIGNED_COV = prove
 (`!(c:ns69ctx) (g:ns69geo) th (Sg:num->real^(3,2)finite_sum->real^2) n (a:int#int#int)
    (x:real^3) k.
     &0 < ns69_h c /\ (n,a,T) IN ns_labels c g /\
     x IN ns_cdom (ns69_h c) /\ ns69_Xa c < ns_Xc (ns69_h c) x /\ ns_Xc (ns69_h c) x < ns69_Xb c /\
     ns_strict_cone (ns_pf_cov_H c g th n a (pastecart x (vec 0))) (ns_T0star c x) /\
     (!p q. fstcart p = fstcart q ==> Sg n p = Sg n q) /\
     (!s. (\y. ns_rtcov (ns_pf_cov_bhat c g th (n,a,s) (pastecart x y)) (vec 0))
          integrable_on interval[vec 0,vec 1]) /\
     (k = 1 \/ k = 2)
     ==> drop(ns_ymean
           (\p. lift(sum {T, F}
                  (\s. (ns_rtcov (&2 % ns_revec (\i p. ns_pf_cov_w0 c g th (n,a,s) (&1) i p +
                                                        ns_pf_core_lsig c g th Sg (n,a,s) (&1) i p) p)
                                 (&2 % ns_imvec (\i p. ns_pf_cov_w0 c g th (n,a,s) (&1) i p +
                                                        ns_pf_core_lsig c g th Sg (n,a,s) (&1) i p) p) -
                        ns_rtcov (&2 % ns_revec (ns_pf_cov_w0 c g th (n,a,s) (&1)) p)
                                 (&2 % ns_imvec (ns_pf_cov_w0 c g th (n,a,s) (&1)) p) -
                        ns_rtcov (&2 % ns_revec (ns_pf_core_lsig c g th Sg (n,a,s) (&1)) p)
                                 (&2 % ns_imvec (ns_pf_core_lsig c g th Sg (n,a,s) (&1)) p))$k))) x) =
         ns_lcut c g (n,a,T) x pow 2 * Sg n (pastecart x (vec 0))$k`,  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> MAP_EVERY ASSUME_TAC (CONJUNCTS th)) THEN
  ABBREV_TAC `Hx = ns_pf_cov_H c g th n a (pastecart (x:real^3) (vec 0:real^2))` THEN
  ABBREV_TAC `Tx = ns_T0star c (x:real^3)` THEN
  ABBREV_TAC `ep = ns_beps (ns69_h c) n` THEN
  ABBREV_TAC `Sx = (Sg:num->real^(3,2)finite_sum->real^2) n (pastecart (x:real^3) (vec 0:real^2))` THEN
  ABBREV_TAC `l = ns_lcut c g (n,a,T) (x:real^3)` THEN
  SUBGOAL_THEN `&0 < ep` ASSUME_TAC THENL
   [EXPAND_TAC "ep" THEN ASM_SIMP_TAC[NS_PF_CLASSES_BEPS]; ALL_TAC] THEN
  ABBREV_TAC `f = \s y. lift(ns_rtcov (ns_pf_cov_bhat c g th (n,a,s) (pastecart (x:real^3) y)) (vec 0)$k)` THEN
  SUBGOAL_THEN `!s. ((f:bool->real^2->real^1) s) integrable_on interval[vec 0,vec 1] /\
                    drop(integral (interval[vec 0,vec 1]) (f s)) =
                    ns_pf_cov_col c g th (n,a,s) x$k`
  ASSUME_TAC THENL
   [GEN_TAC THEN EXPAND_TAC "f" THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `s:bool` o check (is_forall o concl)) THEN
    DISCH_TAC THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o SPEC `k:num` o GEN_REWRITE_RULE I [INTEGRABLE_COMPONENTWISE]) THEN
      REWRITE_TAC[DIMINDEX_2] THEN ANTS_TAC THENL [ASM_ARITH_TAC; REWRITE_TAC[]];
      REWRITE_TAC[ns_pf_cov_col; ns_ymean] THEN
      MATCH_MP_TAC EQ_SYM THEN MATCH_MP_TAC INTEGRAL_COMPONENT THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt ep pow 2 = ep` ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!y. (\p. lift(sum {T, F}
                  (\s. (ns_rtcov (&2 % ns_revec (\i p. ns_pf_cov_w0 c g th (n,a,s) (&1) i p +
                                                        ns_pf_core_lsig c g th Sg (n,a,s) (&1) i p) p)
                                 (&2 % ns_imvec (\i p. ns_pf_cov_w0 c g th (n,a,s) (&1) i p +
                                                        ns_pf_core_lsig c g th Sg (n,a,s) (&1) i p) p) -
                        ns_rtcov (&2 % ns_revec (ns_pf_cov_w0 c g th (n,a,s) (&1)) p)
                                 (&2 % ns_imvec (ns_pf_cov_w0 c g th (n,a,s) (&1)) p) -
                        ns_rtcov (&2 % ns_revec (ns_pf_core_lsig c g th Sg (n,a,s) (&1)) p)
                                 (&2 % ns_imvec (ns_pf_core_lsig c g th Sg (n,a,s) (&1)) p))$k)))
          (pastecart x y) =
        (&2 * ep * l pow 2 * sqrt(ns_cramer Hx Tx$1) * ns_incr Hx Tx (inv ep % Sx)$1) %
          (f:bool->real^2->real^1) T y +
        (&2 * ep * l pow 2 * sqrt(ns_cramer Hx Tx$2) * ns_incr Hx Tx (inv ep % Sx)$2) % f F y`
  (fun th -> REWRITE_TAC[ns_ymean; th]) THENL
   [X_GEN_TAC `y:real^2` THEN REWRITE_TAC[NS_PF_CORE_SUM_TF] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                   `Sg:num->real^(3,2)finite_sum->real^2`; `n:num`; `a:int#int#int`; `T`;
                   `x:real^3`; `y:real^2`] NS_PF_CORE_SIGNED_POINT) THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                   `Sg:num->real^(3,2)finite_sum->real^2`; `n:num`; `a:int#int#int`; `F`;
                   `x:real^3`; `y:real^2`] NS_PF_CORE_SIGNED_POINT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN DISCH_THEN SUBST1_TAC THEN
    EXPAND_TAC "f" THEN REWRITE_TAC[VECTOR_MUL_COMPONENT; LIFT_ADD; LIFT_CMUL] THEN
    BINOP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    UNDISCH_TAC `sqrt ep pow 2 = ep` THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`(f:bool->real^2->real^1) T`; `(f:bool->real^2->real^1) F`;
                 `interval[vec 0:real^2,vec 1]`] NS_PF_CORE_INTEGRAL_LIN2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                 `n:num`; `a:int#int#int`; `pastecart (x:real^3) (vec 0:real^2)`; `k:num`] NS_PF_CORE_H_COLS) THEN
  ASM_REWRITE_TAC[FSTCART_PASTECART] THEN
  DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  MP_TAC(ISPECL [`Hx:real^2^2`; `Tx:real^2`; `inv ep % (Sx:real^2)`] NS_PF_CORE_CRAMER) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o AP_TERM `\v:real^2. v$k`) THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[NS_PF_CORE_MV2; VECTOR_MUL_COMPONENT; ns_ampl; VECTOR_2] THEN
  UNDISCH_TAC `&0 < ep` THEN CONV_TAC REAL_FIELD);;


(* ========================================================================= *)
(* Fragment f1: class glue for the cycle.  Weighted bounds only see the      *)
(* weight on their domain; the wave classes only see the envelope P on       *)
(* [0, L_s]; the envelope is positive and, when lambda0 > 0, at most 1 on    *)
(* [0, L_s] (its net rate vanishes at the centre, where |slope| = u);        *)
(* hence the classes unit's W-rules apply to ns_lenv through a truncation.   *)
(* Sums and exponent monotonicity of the W classes (plain and cut).          *)
(* ========================================================================= *)

let NS_PF_CORE_WBOUND_WEIGHT = prove
 (`!(s:A->real^M->bool) E S lg w w' alpha (f:A->real^M->real^N).
     (!j x. x IN s j ==> w j x = w' j x) /\ ns_wbound s E S lg w alpha f
     ==> ns_wbound s E S lg w' alpha f`,
  REWRITE_TAC[ns_wbound] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_TAC `b:num`)) THEN
  MAP_EVERY EXISTS_TAC [`C:real`; `b:num`] THEN
  MAP_EVERY X_GEN_TAC [`j:A`; `x:real^M`] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(w':A->real^M->real) j x = w j x` SUBST1_TAC THENL
   [ASM_MESON_TAC[]; ASM_SIMP_TAC[]]);;

let NS_PF_CORE_WCLS_P_LOCAL = prove
 (`!(c:ns69ctx) (g:ns69geo) P P' alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab ==> P' lab v = P lab v) /\
     ns_wcls c g P alpha a
     ==> ns_wcls c g P' alpha a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wcls] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_CORE_WBOUND_WEIGHT THEN
  EXISTS_TAC `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                sqrt(ns_shellw c p) * P lab (ns_vcoord c g lab (sndcart p))` THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  BETA_TAC THEN AP_TERM_TAC THEN CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_CORE_WCLS_CUT_P_LOCAL = prove
 (`!(c:ns69ctx) (g:ns69geo) P P' alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab ==> P' lab v = P lab v) /\
     ns_wcls_cut c g P alpha a
     ==> ns_wcls_cut c g P' alpha a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wcls_cut] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_CORE_WCLS_P_LOCAL THEN EXISTS_TAC `P:num#(int#int#int)#bool->real->real` THEN
  ASM_REWRITE_TAC[]);;

(* The truncated envelope: P on the pulse window of a label, 1 elsewhere.   *)
let ns_pf_core_ptr = new_definition
 `ns_pf_core_ptr (c:ns69ctx) (g:ns69geo) (P:num#(int#int#int)#bool->real->real) lab v =
    if lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab then P lab v else &1`;;

let NS_PF_CORE_PTR = prove
 (`!(c:ns69ctx) (g:ns69geo) P.
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab ==> &0 < P lab v /\ P lab v <= &1)
     ==> (!lab v. &0 < ns_pf_core_ptr c g P lab v /\ ns_pf_core_ptr c g P lab v <= &1) /\
         (!alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
            ns_wcls c g (ns_pf_core_ptr c g P) alpha a <=> ns_wcls c g P alpha a) /\
         (!alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
            ns_wcls_cut c g (ns_pf_core_ptr c g P) alpha a <=> ns_wcls_cut c g P alpha a)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_core_ptr] THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    REPEAT GEN_TAC THEN EQ_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NS_PF_CORE_WCLS_P_LOCAL THENL
     [EXISTS_TAC `ns_pf_core_ptr c g P`; EXISTS_TAC `P:num#(int#int#int)#bool->real->real`] THEN
    ASM_SIMP_TAC[ns_pf_core_ptr];
    REPEAT GEN_TAC THEN EQ_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NS_PF_CORE_WCLS_CUT_P_LOCAL THENL
     [EXISTS_TAC `ns_pf_core_ptr c g P`; EXISTS_TAC `P:num#(int#int#int)#bool->real->real`] THEN
    ASM_SIMP_TAC[ns_pf_core_ptr]]);;

(* ------------------------------------------------------------------------- *)
(* The envelope (7.12): positive, and at most 1 on the pulse window when     *)
(* lambda0 > 0 (the net rate is >= 0 before the centre, <= 0 after it).      *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CORE_SM_SQRT = prove
 (`!s f. open s /\ smooth_map_on s (\x:real^M. lift(f x)) /\ (!x. x IN s ==> &0 < f x)
         ==> smooth_map_on s (\x. lift(sqrt(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_SQRT) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NS_PF_CORE_SM_DIV = prove
 (`!s f g. open s /\ smooth_map_on s (\x:real^M. lift(f x)) /\ smooth_map_on s (\x. lift(g x)) /\
           (!x. x IN s ==> ~(g x = &0))
           ==> smooth_map_on s (\x. lift(f x / g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
    SMOOTH_MAP_ON_LIFT_DIV) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NS_PF_CORE_LENV_POS = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab v. &0 < ns_lenv c g us lab v`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_lenv] THEN COND_CASES_TAC THEN REWRITE_TAC[REAL_EXP_POS_LT]);;

(* The net rate in closed form.                                              *)
let NS_PF_CORE_LRATE_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab v.
     &0 < ns69_h c /\ &0 < ns_llam0 c g lab
     ==> ns_lrate c g us lab v =
         ns_llam0 c g lab *
         (inv(sqrt(&1 + ns_lslope c g us lab v pow 2)) -
          (&1 + ns_lslope c g us lab v pow 2) /
          ((&1 + us pow 2) * sqrt(&1 + us pow 2)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_lrate; ns_lBs] THEN
  ABBREV_TAC `ep = ns_beps (ns69_h c) (ns_lband lab)` THEN
  ABBREV_TAC `kk = ns_kfreq (ns69_h c) (ns_lband lab)` THEN
  ABBREV_TAC `L = ns_llam0 c g lab` THEN
  SUBGOAL_THEN `&0 < ep` ASSUME_TAC THENL
   [EXPAND_TAC "ep" THEN ASM_SIMP_TAC[NS_PF_CLASSES_BEPS]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < kk` ASSUME_TAC THENL
   [EXPAND_TAC "kk" THEN REWRITE_TAC[ns_kfreq] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `--(ep rpow --(&1 / &2))` FLOOR) THEN
    SUBGOAL_THEN `&0 < ep rpow --(&1 / &2)` MP_TAC THENL
     [ASM_SIMP_TAC[RPOW_POS_LT]; ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&1 + us pow 2) rpow (&3 / &2) = (&1 + us pow 2) * sqrt(&1 + us pow 2)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `&0 < &1 + us pow 2` ASSUME_TAC THENL
     [MP_TAC(SPEC `us:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `&3 / &2 = &1 + &1 / &2`] THEN
    ASM_SIMP_TAC[RPOW_ADD; RPOW_SQRT; REAL_LT_IMP_LE] THEN
    REWRITE_TAC[REAL_ARITH `&1 = &(1:num)`; RPOW_POW; REAL_POW_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (&1 + us pow 2) * sqrt(&1 + us pow 2)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN
    SUBGOAL_THEN `&0 < &1 + us pow 2` ASSUME_TAC THENL
     [MP_TAC(SPEC `us:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[SQRT_POS_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(L / (ep * kk pow 2 * (&1 + us pow 2) * sqrt(&1 + us pow 2))) pow 2 =
                L / (ep * kk pow 2 * (&1 + us pow 2) * sqrt(&1 + us pow 2))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC SQRT_POW_2 THEN MATCH_MP_TAC REAL_LE_DIV THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_POW_LE] THEN
    UNDISCH_TAC `&0 < (&1 + us pow 2) * sqrt(&1 + us pow 2)` THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(&1 + ns_lslope c g us lab v pow 2)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN MP_TAC(SPEC `ns_lslope c g us lab v` REAL_LE_POW_2) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(&1 + us pow 2) /\ &0 < &1 + us pow 2` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < &1 + us pow 2` ASSUME_TAC THENL
     [MP_TAC(SPEC `us:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[SQRT_POS_LT];
    ALL_TAC] THEN
  REWRITE_TAC[real_div] THEN
  MAP_EVERY UNDISCH_TAC [`&0 < ep`; `&0 < kk`; `&0 < sqrt(&1 + ns_lslope c g us lab v pow 2)`;
                         `&0 < sqrt(&1 + us pow 2)`; `&0 < &1 + us pow 2`] THEN
  CONV_TAC REAL_FIELD);;

let NS_PF_CORE_RATE_ARITH = prove
 (`!a b. &1 <= a /\ &1 <= b
         ==> (a <= b ==> a / (b * sqrt b) <= inv(sqrt a)) /\
             (b <= a ==> inv(sqrt a) <= a / (b * sqrt b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sqrt a /\ &0 < sqrt b` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < b * sqrt b * sqrt a` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `a / (b * sqrt b) = (a * sqrt a) * inv(b * sqrt b * sqrt a) /\
                inv(sqrt a) = (b * sqrt b) * inv(b * sqrt b * sqrt a)`
    (CONJUNCTS_THEN SUBST1_TAC) THENL
   [CONJ_TAC THEN UNDISCH_TAC `&0 < b * sqrt b * sqrt a` THEN
    UNDISCH_TAC `&0 < sqrt a` THEN UNDISCH_TAC `&0 < sqrt b` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < inv(b * sqrt b * sqrt a)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
  CONJ_TAC THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_SIMP_TAC[SQRT_MONO_LE; REAL_LT_IMP_LE] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_CORE_LSLOPE_SQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab v.
     ns_lslope c g us lab v pow 2 = (us / &2 + us * v / ns_Ls c g lab) pow 2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_lslope; ns_lsign] THEN COND_CASES_TAC THEN REAL_ARITH_TAC);;

let NS_PF_CORE_LRATE_SIGN = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab v.
     &0 < ns69_h c /\ &0 < ns_llam0 c g lab /\ &0 < us /\ &0 < ns_Ls c g lab
     ==> (&0 <= v /\ v <= ns_Ls c g lab / &2 ==> &0 <= ns_lrate c g us lab v) /\
         (ns_Ls c g lab / &2 <= v /\ v <= ns_Ls c g lab ==> ns_lrate c g us lab v <= &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[NS_PF_CORE_LRATE_EQ; NS_PF_CORE_LSLOPE_SQ] THEN
  ABBREV_TAC `L = ns_Ls c g lab` THEN
  ABBREV_TAC `w = us / &2 + us * v / L` THEN
  MP_TAC(SPECL [`&1 + w pow 2`; `&1 + us pow 2`] NS_PF_CORE_RATE_ARITH) THEN
  ANTS_TAC THENL
   [MP_TAC(SPEC `w:real` REAL_LE_POW_2) THEN MP_TAC(SPEC `us:real` REAL_LE_POW_2) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "le") (LABEL_TAC "ge")) THEN
  CONJ_TAC THEN STRIP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
    REWRITE_TAC[REAL_SUB_LE] THEN
    USE_THEN "le" MATCH_MP_TAC THEN
    SUBGOAL_THEN `&0 <= w /\ w <= us` MP_TAC THENL
     [EXPAND_TAC "w" THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THENL
         [ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LE_DIV; REAL_LT_IMP_LE]];
        MATCH_MP_TAC(REAL_ARITH `x <= u / &2 ==> u / &2 + x <= u`) THEN
        MATCH_MP_TAC(REAL_ARITH `u * t <= u * (&1 / &2) ==> u * t <= u / &2`) THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
         [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC]];
      ALL_TAC] THEN
    STRIP_TAC THEN MATCH_MP_TAC(REAL_ARITH `w2 <= u2 ==> &1 + w2 <= &1 + u2`) THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[REAL_ARITH `x * y <= &0 <=> &0 <= x * --y`] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `a <= b ==> &0 <= --(a - b)`) THEN
    USE_THEN "ge" MATCH_MP_TAC THEN
    SUBGOAL_THEN `us <= w` MP_TAC THENL
     [EXPAND_TAC "w" THEN
      MATCH_MP_TAC(REAL_ARITH `u / &2 <= x ==> u <= u / &2 + x`) THEN
      MATCH_MP_TAC(REAL_ARITH `u * (&1 / &2) <= u * t ==> u / &2 <= u * t`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    DISCH_TAC THEN MATCH_MP_TAC(REAL_ARITH `u2 <= w2 ==> &1 + u2 <= &1 + w2`) THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]]);;

let NS_PF_CORE_SM_INV = prove
 (`!s f. open s /\ smooth_map_on s (\x:real^M. lift(f x)) /\ (!x. x IN s ==> ~(f x = &0))
         ==> smooth_map_on s (\x. lift(inv(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_INV) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NS_PF_CORE_LRATE_CONT = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab s.
     &0 < ns69_h c /\ &0 < ns_llam0 c g lab ==> ns_lrate c g us lab real_continuous_on s`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `L = ns_Ls c g lab` THEN ABBREV_TAC `K = (&1 + us pow 2) * sqrt(&1 + us pow 2)` THEN
  ABBREV_TAC `lam = ns_llam0 c g lab` THEN
  SUBGOAL_THEN `ns_lrate c g us lab =
                (\v. lam * (inv(sqrt(&1 + (us / &2 + us * v / L) pow 2)) -
                            (&1 + (us / &2 + us * v / L) pow 2) * inv K))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `v:real` THEN
    ASM_SIMP_TAC[NS_PF_CORE_LRATE_EQ; NS_PF_CORE_LSLOPE_SQ] THEN
    MAP_EVERY EXPAND_TAC ["L"; "K"; "lam"] THEN REWRITE_TAC[real_div];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CYCLE_SMOOTH_REAL_CONTINUOUS THEN REWRITE_TAC[o_DEF] THEN
  SUBGOAL_THEN `smooth_map_on (:real^1) (\x. lift(&1 + (us / &2 + us * drop x / L) pow 2))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CYCLE_SM_ADD THEN REWRITE_TAC[OPEN_UNIV; NS_PF_CYCLE_SM_CONST] THEN
    MATCH_MP_TAC NS_PF_CYCLE_SM_POW THEN REWRITE_TAC[OPEN_UNIV] THEN
    MATCH_MP_TAC NS_PF_CYCLE_SM_ADD THEN REWRITE_TAC[OPEN_UNIV; NS_PF_CYCLE_SM_CONST] THEN
    MATCH_MP_TAC NS_PF_CYCLE_SM_CMUL THEN REWRITE_TAC[OPEN_UNIV; real_div] THEN
    MATCH_MP_TAC NS_PF_CYCLE_SM_MUL THEN REWRITE_TAC[OPEN_UNIV; NS_PF_CYCLE_SM_CONST; NS_PF_CYCLE_SM_DROP];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CYCLE_SM_CMUL THEN REWRITE_TAC[OPEN_UNIV] THEN
  MATCH_MP_TAC NS_PF_CYCLE_SM_SUB THEN REWRITE_TAC[OPEN_UNIV] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_CORE_SM_INV THEN REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_CORE_SM_SQRT THEN ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN
      GEN_TAC THEN MP_TAC(SPEC `us / &2 + us * drop x / L` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
      GEN_TAC THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC SQRT_POS_LT THEN
      MP_TAC(SPEC `us / &2 + us * drop x / L` REAL_LE_POW_2) THEN REAL_ARITH_TAC];
    MATCH_MP_TAC NS_PF_CYCLE_SM_MUL THEN ASM_REWRITE_TAC[OPEN_UNIV; NS_PF_CYCLE_SM_CONST]]);;

(* The envelope is at most 1 on the pulse window.                            *)
let NS_PF_CORE_LENV_LE1 = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab v.
     &0 < ns69_h c /\ &0 < ns_llam0 c g lab /\ &0 < us /\ &0 < ns_Ls c g lab /\
     &0 <= v /\ v <= ns_Ls c g lab
     ==> ns_lenv c g us lab v <= &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`]
    NS_PF_CORE_LRATE_SIGN) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[ns_lenv] THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN
  COND_CASES_TAC THEN REWRITE_TAC[REAL_EXP_MONO_LE] THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `real_integral (real_interval[ns_Ls c g lab / &2,v]) (\x. &0)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRAL_LE THEN REWRITE_TAC[REAL_INTEGRABLE_CONST; IN_REAL_INTERVAL] THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN ASM_SIMP_TAC[NS_PF_CORE_LRATE_CONT];
        REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN
        ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC];
      ASM_SIMP_TAC[REAL_INTEGRAL_CONST; REAL_MUL_LZERO; REAL_LE_REFL]];
    REWRITE_TAC[REAL_ARITH `--x <= &0 <=> &0 <= x`] THEN
    MATCH_MP_TAC REAL_INTEGRAL_POS THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN ASM_SIMP_TAC[NS_PF_CORE_LRATE_CONT];
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `x:real`) THEN
      ASM_SIMP_TAC[] THEN ASM_REAL_ARITH_TAC]]);;

(* ------------------------------------------------------------------------- *)
(* Wave classes: exponent monotonicity and sums (envelopes in (0, 1]).       *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CORE_WDOM_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) P.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ (!lab v. &0 < P lab v /\ P lab v <= &1)
     ==> (!lab p. p IN {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                            &0 <= ns_vcoord c g lab (sndcart p) /\
                            ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}
                  ==> &1 <= ns_bS (ns_lband lab) * ns_shelld c p /\
                      &0 <= sqrt(ns_shellw c p) * P lab (ns_vcoord c g lab (sndcart p))) /\
         (!lab. &0 < ns_beps (ns69_h c) (ns_lband lab) /\ ns_beps (ns69_h c) (ns_lband lab) <= &1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`;
                   `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_WDOM) THEN
    ASM_SIMP_TAC[];
    GEN_TAC THEN MATCH_MP_TAC NS_PF_CLASSES_BEPS THEN
    FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN ASM_REWRITE_TAC[]]);;

let NS_PF_CORE_WCLS_ALPHA = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha beta (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ (!lab v. &0 < P lab v /\ P lab v <= &1) /\
     beta <= alpha /\ ns_wcls c g P alpha a
     ==> ns_wcls c g P beta a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wcls] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`]
    NS_PF_CORE_WDOM_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_ALPHA THEN EXISTS_TAC `alpha:real` THEN
  ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]);;

let NS_PF_CORE_WCLS_ADD = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) b.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\ (!lab v. &0 < P lab v /\ P lab v <= &1) /\
     ns_wcls c g P alpha a /\ ns_wcls c g P alpha b
     ==> ns_wcls c g P alpha (\lab p. a lab p + b lab p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wcls] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "a") (LABEL_TAC "wa"))
     (CONJUNCTS_THEN2 (LABEL_TAC "b") (LABEL_TAC "wb"))))))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    USE_THEN "a" (MP_TAC o C MP (ASSUME `lab IN ns_labels c g`) o SPEC `lab:num#(int#int#int)#bool`) THEN
    USE_THEN "b" (MP_TAC o C MP (ASSUME `lab IN ns_labels c g`) o SPEC `lab:num#(int#int#int)#bool`) THEN
    REPEAT STRIP_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM; ETA_AX];
      ASM_SIMP_TAC[VECTOR_ADD_LID]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`]
    NS_PF_CORE_WDOM_FACTS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_ADD THEN
  EXISTS_TAC `\lab:num#(int#int#int)#bool. if lab IN ns_labels c g then ns_Edom c g lab else {}` THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN BETA_TAC THEN COND_CASES_TAC THENL
     [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM] THEN REPEAT CONJ_TAC THEN
      FIRST [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
             ASM_MESON_TAC[NS_PF_CLASSES_ECL_EDOM; SUBSET];
             ASM_MESON_TAC[]];
      REWRITE_TAC[OPEN_EMPTY; NS_PF_CLASSES_SMOOTH_EMPTY] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM; NOT_IN_EMPTY] THEN ASM_MESON_TAC[]];
    REPEAT GEN_TAC THEN BETA_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM(MATCH_MP_TAC o
      check (fun th -> is_forall(concl th) && length(fst(strip_forall(concl th))) = 2 &&
                        is_imp(snd(strip_forall(concl th))))) THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

let NS_PF_CORE_WCLS_CUT_ALPHA = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha beta (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ (!lab v. &0 < P lab v /\ P lab v <= &1) /\
     beta <= alpha /\ ns_wcls_cut c g P alpha a
     ==> ns_wcls_cut c g P beta a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wcls_cut] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_CORE_WCLS_ALPHA THEN EXISTS_TAC `alpha:real` THEN ASM_REWRITE_TAC[]);;

(* Chart-local descent holds for 0 and is closed under                       *)
(* sums.                                                                     *)
let NS_PF_CORE_CDESC_ADD = prove
 (`!(c:ns69ctx) lab (a:real^(3,2)finite_sum->real^N) b.
     ns_cdesc c lab a /\ ns_cdesc c lab b ==> ns_cdesc c lab (\p. a p + b p)`,
  REWRITE_TAC[ns_cdesc] THEN SIMP_TAC[]);;

let NS_PF_CORE_CDESC_ZERO = prove
 (`!(c:ns69ctx) lab. ns_cdesc c lab (\p:real^(3,2)finite_sum. vec 0:real^N)`,
  REWRITE_TAC[ns_cdesc]);;

let NS_PF_CORE_WCLS_CUT_ADD = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) b.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\ (!lab v. &0 < P lab v /\ P lab v <= &1) /\
     ns_wcls_cut c g P alpha a /\ ns_wcls_cut c g P alpha b
     ==> ns_wcls_cut c g P alpha (\lab p. a lab p + b lab p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wcls_cut] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_CORE_WCLS_ADD THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [ALL_TAC;
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    MATCH_MP_TAC NS_PF_CORE_CDESC_ADD THEN ASM_SIMP_TAC[ETA_AX]] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o C MP (ASSUME `lab IN ns_labels c g`) o
         SPEC `lab:num#(int#int#int)#bool` o check (fun th -> is_forall(concl th) &&
           is_imp(snd(dest_forall(concl th))) &&
           lhand(snd(dest_forall(concl th))) = `lab IN ns_labels c g`))) THEN
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[ETA_AX];
    MP_TAC(ISPECL [`(a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab`;
                   `(b:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) lab`] NS_PF_CLASSES_ZPER_ADD) THEN
    ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[VECTOR_ADD_LID]]);;

print_string "NS_PF_CORE_F1_LOADED\n";;

(* ========================================================================= *)
(* Fragment f2: class glue for mean fields (views of one global field,       *)
(* Definition 6.4) and for moment families (6.25): sums and exponent         *)
(* monotonicity; the (Z,T) moment domain is open.                            *)
(* ========================================================================= *)

let NS_PF_CORE_VIEW_ADD = prove
 (`!h n a (G1:real^(3,2)finite_sum->real^N) G2.
     ns_view h n a (\p. G1 p + G2 p) = (\p. ns_view h n a G1 p + ns_view h n a G2 p)`,
  REWRITE_TAC[ns_view; FUN_EQ_THM; VECTOR_ADD_LDISTRIB]);;

let NS_PF_CORE_MCLS_VIEW_ADD = prove
 (`!(c:ns69ctx) n0 a alpha (G1:real^(3,2)finite_sum->real^N) G2.
     ns69_fixed c /\ 1 <= n0 /\ ns_Mcls c n0 a alpha G1 /\ ns_Mcls c n0 a alpha G2
     ==> ns_Mcls c n0 a alpha (\p. G1 p + G2 p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_Mcls; NS_PF_CORE_VIEW_ADD] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n0:num`; `alpha:real`;
                 `\n. ns_view (ns69_h c) n a (G1:real^(3,2)finite_sum->real^N)`;
                 `\n. ns_view (ns69_h c) n a (G2:real^(3,2)finite_sum->real^N)`] NS_PF_CLASSES_MCLS_ADD) THEN
  ASM_REWRITE_TAC[ETA_AX]);;

let NS_PF_CORE_MCLS_VIEW_ALPHA = prove
 (`!(c:ns69ctx) n0 a alpha beta (G:real^(3,2)finite_sum->real^N).
     ns69_fixed c /\ 1 <= n0 /\ ns_Mcls c n0 a alpha G /\ beta <= alpha
     ==> ns_Mcls c n0 a beta G`,
  REWRITE_TAC[ns_Mcls] THEN MESON_TAC[NS_PF_CLASSES_MCLS_ALPHA]);;

(* The (Z,T) moment domain is open.                                          *)
let NS_PF_CORE_OPEN_ZTDOM = prove
 (`!h. &0 < h /\ h < &1 / &2 ==> open(ns_ztdom h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_ztdom h =
    {y:real^2 | y IN {y:real^2 | y$2 > &0} /\
                ((lift o (\x. ns_qs h x)) o (\y:real^2. vector[&0; y$1; y$2]:real^3)) y IN
                ({z:real^1 | z$1 > inv(&4)} INTER {z:real^1 | z$1 < &4})}`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_ztdom; ns_qs; EXTENSION; IN_INTER; IN_ELIM_THM; o_THM; GSYM drop; LIFT_DROP;
                real_gt; VECTOR_3];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
  REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; ETA_AX] THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
      REWRITE_TAC[linear; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
                  VECTOR_MUL_COMPONENT] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `{x:real^3 | &0 < x$3}` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS THEN
        MATCH_MP_TAC NS_PF_CLASSES_QS_SMOOTH THEN ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; VECTOR_3; real_gt]]];
    MATCH_MP_TAC OPEN_INTER THEN
    REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT]]);;

let NS_PF_CORE_SDOM_FACTS = prove
 (`!h n0 n (y:real^2). &0 < h /\ 1 <= n0 /\ y IN (if n0 <= n then ns_ztdom h else {})
     ==> &1 <= ns_bS n * &1 /\ &0 <= &1 /\ &0 < ns_beps h n /\ ns_beps h n <= &1`,
  REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[NOT_IN_EMPTY] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_BEPS; REAL_POS; REAL_MUL_RID; ns_bS] THEN
  MATCH_MP_TAC REAL_POW_LE_1 THEN REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC);;

let NS_PF_CORE_SCLS_ALPHA = prove
 (`!h n0 alpha beta (G:num->real^2->real^N).
     &0 < h /\ 1 <= n0 /\ beta <= alpha /\ ns_scls h n0 alpha G ==> ns_scls h n0 beta G`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_scls] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_ALPHA THEN EXISTS_TAC `alpha:real` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`n:num`; `y:real^2`] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:real`; `n0:num`; `n:num`; `y:real^2`] NS_PF_CORE_SDOM_FACTS) THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[NS_PF_CLASSES_BEPS]]);;

let NS_PF_CORE_SCLS_ADD = prove
 (`!h n0 alpha (G1:num->real^2->real^N) G2.
     &0 < h /\ h < &1 / &2 /\ 1 <= n0 /\ ns_scls h n0 alpha G1 /\ ns_scls h n0 alpha G2
     ==> ns_scls h n0 alpha (\n y. G1 n y + G2 n y)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_scls] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_ztdom h)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CORE_OPEN_ZTDOM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_ADD THEN
  EXISTS_TAC `\n:num. if n0 <= n then ns_ztdom h else {}` THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `n:num` THEN BETA_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[SUBSET_REFL; OPEN_EMPTY; NS_PF_CLASSES_SMOOTH_EMPTY];
    MAP_EVERY X_GEN_TAC [`n:num`; `y:real^2`] THEN BETA_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:real`; `n0:num`; `n:num`; `y:real^2`] NS_PF_CORE_SDOM_FACTS) THEN
    ASM_SIMP_TAC[];
    ASM_SIMP_TAC[NS_PF_CLASSES_BEPS];
    ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

print_string "NS_PF_CORE_F2_LOADED\n";;

(* ========================================================================= *)
(* Fragment f3: the skeleton of the cycle core.  The intermediate states of  *)
(* the four ordered corrections of Proposition 9.6 (paper Steps 1-4) are     *)
(* generalized correction states ns_pf_core_gstate with exponents            *)
(*   bw (wave residual), cE (tangential mean residuals), cEa (their         *)
(*   auxiliary averages), cD (defects);                                       *)
(* all other clauses are those of ns_cstate (whose w0 clause covers all      *)
(* harmonics m).  Increments                                                 *)
(* are recorded by ns_pf_core_gstep; ns_cstep is the case of the exponents   *)
(* B + 1/2 - kappa and H.  The four steps and the initialization are the     *)
(* propositions ns_pf_core_init and ns_pf_core_step1 ... step4, proved in    *)
(* ns_pf_step_init.ml and ns_pf_step1.ml ... ns_pf_step4.ml; their           *)
(* composition (NS_PF_CORE_FROM_STEPS) is proved here.                       *)
(* ========================================================================= *)

let ns_pf_core_gstate = new_definition
 `ns_pf_core_gstate (c:ns69ctx) (g:ns69geo) us
            (w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
            (bw:real) (cE:real) (cEa:real) (cD:real)
            (Hs:int->bool) (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
            (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
            (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1)
            (pm:real^(3,2)finite_sum->real^1) <=>
   let h = ns69_h c and n0 = ns69g_n0 g and P = ns_lenv c g us in
   FINITE Hs /\ ~(&0 IN Hs) /\ (!m. m IN Hs ==> --m IN Hs) /\
   (!p. (fstcart p)$1 = &0 ==> Psi p = vec 0 /\ vth p = vec 0 /\ pm p = vec 0) /\
   (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g P (&1) (\lab. wpot lab m i)) /\
   (!m. m IN Hs ==> ns_wcls_cut c g P (&1) (\lab. wpr lab m)) /\
   (!lab m i p. wpot lab (--m) i p = cnj(wpot lab m i p) /\ wpr lab (--m) p = cnj(wpr lab m p)) /\
   (!m. ~(m IN Hs) ==> !lab i. wpot lab m i = (\p. Cx(&0)) /\ wpr lab m = (\p. Cx(&0))) /\
   (!m i. 1 <= i /\ i <= 3
          ==> ns_wcls c g P (&1 / &2) (\lab. ns_vamp c g us wpot lab m i) /\
              ns_wcls c g P (&17 / &25) (\lab p. ns_vamp c g us wpot lab m i p - w0 lab m i p)) /\
   ns_Mcls c n0 (ns_aexp h - &1 / &2) (&9 / &10) Psi /\
   ns_Mcls c n0 (ns_aexp h) (&9 / &10) vth /\
   ns_Mcls c n0 (&2 * ns_aexp h) (&9 / &10) pm /\
   ns_mcls c n0 (&19 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$1)) /\
   ns_mcls c n0 (&9 / &10) (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3)) /\
   (?mu. ns_mcls c n0 mu (ns_st_gr c g us Hs wpot wpr Psi vth)) /\
   (?f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex.
      (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g P bw (\lab. f lab m i)) /\
      (!lab m i p. f lab (--m) i p = cnj(f lab m i p)) /\
      (!l N. ALL (\i. 1 <= i /\ i <= 4) l
             ==> ?C. !z. z IN ns_local_domain h (ns_bQ n0 / &2)
                         ==> norm(iterated_partial l
                                    (ns_phys h (\z y. ns_st_res c g us Hs wpot wpr Psi vth pm z y -
                                                      ns_amean (ns_st_res c g us Hs wpot wpr Psi vth pm) z y -
                                                      ns_wave_field c g us Hs (&2 * ns_aexp h + &1 / &2) f z y))
                                    z)
                             <= C * ns_qq h z pow N)) /\
   ns_mcls c n0 cE (\n p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$2)) /\
   ns_mcls c n0 cE (\n p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$3)) /\
   ns_mcls c n0 cEa (\n p. ns_ymean (\q. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n q$2)) (fstcart p)) /\
   ns_mcls c n0 cEa (\n p. ns_ymean (\q. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n q$3)) (fstcart p)) /\
   ns_scls h n0 cD (ns_st_defects c g us Hs wpot wpr Psi vth) /\
   (!n y. n0 <= n /\ y IN ns_ztdom h
          ==> ns_rmom 2 (\p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$2)) y = &0 /\
              ns_rmom 1 (\p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3)) y = &0) /\
   (!n p. n0 <= n /\ p IN ns_ldom h
          ==> ns_view h n (&2 * ns_aexp h) pm p =
              ns_pmean c g n (ns_st_gr c g us Hs wpot wpr Psi vth n) p)`;;

let ns_pf_core_gstep = new_definition
 `ns_pf_core_gstep (c:ns69ctx) (g:ns69geo) us (aw:real) (am:real) (ap:real)
           (Hs:int->bool) (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
           (wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
           (Psi:real^(3,2)finite_sum->real^1) (vth:real^(3,2)finite_sum->real^1)
           (pm:real^(3,2)finite_sum->real^1)
           (Hs':int->bool) (wpot':num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
           (wpr':num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex)
           (Psi':real^(3,2)finite_sum->real^1) (vth':real^(3,2)finite_sum->real^1)
           (pm':real^(3,2)finite_sum->real^1) <=>
    Hs SUBSET Hs' /\
    (!m i. m IN Hs' /\ 1 <= i /\ i <= 3
           ==> ns_wcls_cut c g (ns_lenv c g us) aw (\lab p. wpot' lab m i p - wpot lab m i p)) /\
    (!m. m IN Hs'
         ==> ns_wcls_cut c g (ns_lenv c g us) aw (\lab p. wpr' lab m p - wpr lab m p)) /\
    ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) am (\p. Psi' p - Psi p) /\
    ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) am (\p. vth' p - vth p) /\
    ns_Mcls c (ns69g_n0 g) (&2 * ns_aexp (ns69_h c)) ap (\p. pm' p - pm p)`;;

let NS_PF_CORE_CSTEP_GSTEP = prove
 (`!(c:ns69ctx) (g:ns69geo) us j Hs wpot wpr Psi vth pm Hs' wpot' wpr' Psi' vth' pm'.
     ns_cstep c g us j Hs wpot wpr Psi vth pm Hs' wpot' wpr' Psi' vth' pm' <=>
     ns_pf_core_gstep c g us (ns_Bexp j + &1 / &2 - ns_kap) (ns_Hexp j) (ns_Hexp j)
                      Hs wpot wpr Psi vth pm Hs' wpot' wpr' Psi' vth' pm'`,
  REWRITE_TAC[ns_cstep; ns_pf_core_gstep]);;

(* ------------------------------------------------------------------------- *)
(* The zero family is in every class; sums for the actual envelope.          *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CORE_WBOUND_ZERO = prove
 (`!(s:A->real^M->bool) E S lg w alpha. ns_wbound s E S lg w alpha (\j x. vec 0:real^N)`,
  REWRITE_TAC[ns_wbound; NS_PF_CYCLE_ITERATED_PARTIAL_ZERO; NORM_0] THEN
  REPEAT STRIP_TAC THEN MAP_EVERY EXISTS_TAC [`&0`; `0`] THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_LE_REFL]);;

let NS_PF_CORE_WCLS_CUT_ZERO = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha. ns_wcls_cut c g P alpha (\lab p. vec 0:real^N)`,
  REWRITE_TAC[ns_wcls_cut; ns_wcls; NS_PF_CORE_WBOUND_ZERO; SMOOTH_MAP_ON_CONST; ns_zper;
              NS_PF_CORE_CDESC_ZERO]);;

let NS_PF_CORE_MCLS_ZERO = prove
 (`!(c:ns69ctx) n0 alpha. ns_mcls c n0 alpha (\n p. vec 0:real^N)`,
  REWRITE_TAC[ns_mcls; NS_PF_CORE_WBOUND_ZERO; SMOOTH_MAP_ON_CONST; ns_zper]);;

let NS_PF_CORE_MCLS_VIEW_ZERO = prove
 (`!(c:ns69ctx) n0 a alpha. ns_Mcls c n0 a alpha (\p. vec 0:real^N)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_Mcls] THEN
  SUBGOAL_THEN `(\n. ns_view (ns69_h c) n a (\p:real^(3,2)finite_sum. vec 0:real^N)) = (\n p. vec 0)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_view; VECTOR_MUL_RZERO]; REWRITE_TAC[NS_PF_CORE_MCLS_ZERO]]);;

let NS_PF_CORE_WCUT_ADD_LENV = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N) b.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     ns_wcls_cut c g (ns_lenv c g us) alpha a /\ ns_wcls_cut c g (ns_lenv c g us) alpha b
     ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab p. a lab p + b lab p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`] NS_PF_CORE_PTR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "cut"))) THEN
  USE_THEN "cut" (fun th -> REWRITE_TAC[GSYM th]) THEN
  MATCH_MP_TAC NS_PF_CORE_WCLS_CUT_ADD THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "cut" (fun th -> ASM_REWRITE_TAC[th]));;

let NS_PF_CORE_GSTEP_TRANS = prove
 (`!(c:ns69ctx) (g:ns69geo) us aw am ap Hs wpot wpr Psi vth pm Hs1 wpot1 wpr1 Psi1 vth1 pm1
    Hs2 wpot2 wpr2 Psi2 vth2 pm2.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     (!m. ~(m IN Hs) ==> !lab i. wpot lab m i = (\p. Cx(&0)) /\ wpr lab m = (\p. Cx(&0))) /\
     (!m. ~(m IN Hs1) ==> !lab i. wpot1 lab m i = (\p. Cx(&0)) /\ wpr1 lab m = (\p. Cx(&0))) /\
     ns_pf_core_gstep c g us aw am ap Hs wpot wpr Psi vth pm Hs1 wpot1 wpr1 Psi1 vth1 pm1 /\
     ns_pf_core_gstep c g us aw am ap Hs1 wpot1 wpr1 Psi1 vth1 pm1 Hs2 wpot2 wpr2 Psi2 vth2 pm2
     ==> ns_pf_core_gstep c g us aw am ap Hs wpot wpr Psi vth pm Hs2 wpot2 wpr2 Psi2 vth2 pm2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_core_gstep] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "z0") (CONJUNCTS_THEN2 (LABEL_TAC "z1")
   (CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[GSYM CONJ_ASSOC])
                    (STRIP_ASSUME_TAC o REWRITE_RULE[GSYM CONJ_ASSOC])))))))) THEN
  REPEAT CONJ_TAC THENL
   [ASM_MESON_TAC[SUBSET_TRANS];
    MAP_EVERY X_GEN_TAC [`m:int`; `i:num`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(\lab p. (wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i p -
                           wpot lab m i p) =
                  (\lab p. (wpot2 lab m i p - wpot1 lab m i p) + (wpot1 lab m i p - wpot lab m i p))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_CORE_WCUT_ADD_LENV THEN ASM_SIMP_TAC[] THEN
    ASM_CASES_TAC `(m:int) IN Hs1` THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `~((m:int) IN Hs)` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    USE_THEN "z0" (MP_TAC o C MP (ASSUME `~((m:int) IN Hs)`) o SPEC `m:int`) THEN
    USE_THEN "z1" (MP_TAC o C MP (ASSUME `~((m:int) IN Hs1)`) o SPEC `m:int`) THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[COMPLEX_SUB_REFL; GSYM COMPLEX_VEC_0] THEN
    REWRITE_TAC[NS_PF_CORE_WCLS_CUT_ZERO];
    X_GEN_TAC `m:int` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(\lab p. (wpr2:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex) lab m p -
                           wpr lab m p) =
                  (\lab p. (wpr2 lab m p - wpr1 lab m p) + (wpr1 lab m p - wpr lab m p))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_CORE_WCUT_ADD_LENV THEN ASM_SIMP_TAC[] THEN
    ASM_CASES_TAC `(m:int) IN Hs1` THEN ASM_SIMP_TAC[] THEN
    SUBGOAL_THEN `~((m:int) IN Hs)` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    USE_THEN "z0" (MP_TAC o C MP (ASSUME `~((m:int) IN Hs)`) o SPEC `m:int`) THEN
    USE_THEN "z1" (MP_TAC o C MP (ASSUME `~((m:int) IN Hs1)`) o SPEC `m:int`) THEN
    REPEAT DISCH_TAC THEN ASM_REWRITE_TAC[COMPLEX_SUB_REFL; GSYM COMPLEX_VEC_0] THEN
    REWRITE_TAC[NS_PF_CORE_WCLS_CUT_ZERO];
    SUBGOAL_THEN `(\p. (Psi2:real^(3,2)finite_sum->real^1) p - Psi p) =
                  (\p. (Psi2 p - Psi1 p) + (Psi1 p - Psi p))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_CORE_MCLS_VIEW_ADD THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `(\p. (vth2:real^(3,2)finite_sum->real^1) p - vth p) =
                  (\p. (vth2 p - vth1 p) + (vth1 p - vth p))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_CORE_MCLS_VIEW_ADD THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `(\p. (pm2:real^(3,2)finite_sum->real^1) p - pm p) =
                  (\p. (pm2 p - pm1 p) + (pm1 p - pm p))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_CORE_MCLS_VIEW_ADD THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The open steps (paper Proposition 9.5, state part, and Proposition 9.6,   *)
(* Steps 1-4 with the exponents of the paper: B = B_j, C = C_j, H = C - 2k). *)
(* ------------------------------------------------------------------------- *)

let ns_pf_core_init = new_definition
 `ns_pf_core_init (c:ns69ctx) (g:ns69geo) us <=>
    !w0. ns_pf_cycle_good c g us w0
         ==> ?Hs wpot wpr Psi vth pm. ns_cstate c g us w0 0 Hs wpot wpr Psi vth pm`;;

(* Step 1: particular waves (Prop 7.2 for each supported harmonic, curls by  *)
(* Lemma 7.7, linear error by Prop 9.1, cross terms by Lemma 9.2 / Prop 6.6). *)
let ns_pf_core_step1 = new_definition
 `ns_pf_core_step1 (c:ns69ctx) (g:ns69geo) us <=>
    !w0 j Hs wpot wpr Psi vth pm.
      ns_pf_cycle_good c g us w0 /\ ns_cstate c g us w0 j Hs wpot wpr Psi vth pm
      ==> ?Hs' wpot' wpr' Psi' vth' pm'.
            ns_pf_core_gstate c g us w0 (ns_Bexp j + &2 / &5) (ns_Cexp j - ns_kap)
                              (ns_Cexp j - ns_kap) (ns_Cexp j - ns_kap) Hs' wpot' wpr' Psi' vth' pm' /\
            ns_pf_core_gstep c g us (ns_Bexp j + &1 / &2 - ns_kap) (ns_Hexp j) (ns_Hexp j)
                             Hs wpot wpr Psi vth pm Hs' wpot' wpr' Psi' vth' pm'`;;

(* Step 2: signed correction of the auxiliary-averaged residual (Cor 8.5     *)
(* targets, Prop 7.6 increments, (7.34) = NS_PF_CORE_SIGNED_COV, Cor 7.8).   *)
let ns_pf_core_step2 = new_definition
 `ns_pf_core_step2 (c:ns69ctx) (g:ns69geo) us <=>
    !w0 j Hs wpot wpr Psi vth pm.
      ns_pf_cycle_good c g us w0 /\
      ns_pf_core_gstate c g us w0 (ns_Bexp j + &2 / &5) (ns_Cexp j - ns_kap)
                        (ns_Cexp j - ns_kap) (ns_Cexp j - ns_kap) Hs wpot wpr Psi vth pm
      ==> ?Hs' wpot' wpr' Psi' vth' pm'.
            ns_pf_core_gstate c g us w0 (ns_Bexp j + &2 / &5 - ns_kap) (ns_Hexp j)
                              (ns_Cexp j + &17 / &100) (ns_Hexp j) Hs' wpot' wpr' Psi' vth' pm' /\
            ns_pf_core_gstep c g us (ns_Bexp j + &1 / &2 - ns_kap) (ns_Hexp j) (ns_Hexp j)
                             Hs wpot wpr Psi vth pm Hs' wpot' wpr' Psi' vth' pm'`;;

(* Step 3: temporal mean inverse of the zero-average part (Lemma 8.6,       *)
(* stream potential and pressure by Prop 8.3).                               *)
let ns_pf_core_step3 = new_definition
 `ns_pf_core_step3 (c:ns69ctx) (g:ns69geo) us <=>
    !w0 j Hs wpot wpr Psi vth pm.
      ns_pf_cycle_good c g us w0 /\
      ns_pf_core_gstate c g us w0 (ns_Bexp j + &2 / &5 - ns_kap) (ns_Hexp j)
                        (ns_Cexp j + &17 / &100) (ns_Hexp j) Hs wpot wpr Psi vth pm
      ==> ?Hs' wpot' wpr' Psi' vth' pm'.
            ns_pf_core_gstate c g us w0 (ns_Bexp j + &2 / &5 - ns_kap) (ns_Cexp j + &17 / &100)
                              (ns_Cexp j + &17 / &100) (ns_Hexp j) Hs' wpot' wpr' Psi' vth' pm' /\
            ns_pf_core_gstep c g us (ns_Bexp j + &1 / &2 - ns_kap) (ns_Hexp j) (ns_Hexp j)
                             Hs wpot wpr Psi vth pm Hs' wpot' wpr' Psi' vth' pm'`;;

(* Step 4: five-row correction of the three defects (Lemma 8.8).            *)
let ns_pf_core_step4 = new_definition
 `ns_pf_core_step4 (c:ns69ctx) (g:ns69geo) us <=>
    !w0 j Hs wpot wpr Psi vth pm.
      ns_pf_cycle_good c g us w0 /\
      ns_pf_core_gstate c g us w0 (ns_Bexp j + &2 / &5 - ns_kap) (ns_Cexp j + &17 / &100)
                        (ns_Cexp j + &17 / &100) (ns_Hexp j) Hs wpot wpr Psi vth pm
      ==> ?Hs' wpot' wpr' Psi' vth' pm'.
            ns_cstate c g us w0 (SUC j) Hs' wpot' wpr' Psi' vth' pm' /\
            ns_pf_core_gstep c g us (ns_Bexp j + &1 / &2 - ns_kap) (ns_Hexp j) (ns_Hexp j)
                             Hs wpot wpr Psi vth pm Hs' wpot' wpr' Psi' vth' pm'`;;

(* ------------------------------------------------------------------------- *)
(* Composition of the four steps.                                            *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CORE_CSTATE_VANISH = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 j Hs wpot wpr Psi vth pm.
     ns_cstate c g us w0 j Hs wpot wpr Psi vth pm
     ==> !m. ~(m IN Hs) ==> !lab i. wpot lab m i = (\p. Cx(&0)) /\ wpr lab m = (\p. Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_cstate] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SIMP_TAC[]);;

let NS_PF_CORE_GSTATE_VANISH = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 bw cE cEa cD Hs wpot wpr Psi vth pm.
     ns_pf_core_gstate c g us w0 bw cE cEa cD Hs wpot wpr Psi vth pm
     ==> !m. ~(m IN Hs) ==> !lab i. wpot lab m i = (\p. Cx(&0)) /\ wpr lab m = (\p. Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_core_gstate] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SIMP_TAC[]);;

(* Choose the six components of a state with a suffix.                       *)
let ns_pf_core_choose6 sfx =
  let v n ty = mk_var(n ^ sfx, ty) in
  DISCH_THEN(X_CHOOSE_THEN (v "Hs" `:int->bool`)
   (X_CHOOSE_THEN (v "wpot" `:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`)
   (X_CHOOSE_THEN (v "wpr" `:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`)
   (X_CHOOSE_THEN (v "Psi" `:real^(3,2)finite_sum->real^1`)
   (X_CHOOSE_THEN (v "vth" `:real^(3,2)finite_sum->real^1`)
   (X_CHOOSE_THEN (v "pm" `:real^(3,2)finite_sum->real^1`) STRIP_ASSUME_TAC))))));;

let ns_pf_core_st6 sfx =
  let v n ty = mk_var(n ^ sfx, ty) in
  [v "Hs" `:int->bool`; v "wpot" `:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
   v "wpr" `:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
   v "Psi" `:real^(3,2)finite_sum->real^1`; v "vth" `:real^(3,2)finite_sum->real^1`;
   v "pm" `:real^(3,2)finite_sum->real^1`];;

let NS_PF_CORE_FROM_STEPS = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     ns_pf_core_init c g us /\ ns_pf_core_step1 c g us /\ ns_pf_core_step2 c g us /\
     ns_pf_core_step3 c g us /\ ns_pf_core_step4 c g us
     ==> ns_pf_cycle_core c g us`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_cycle_core] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "init")
   (CONJUNCTS_THEN2 (LABEL_TAC "s1") (CONJUNCTS_THEN2 (LABEL_TAC "s2")
   (CONJUNCTS_THEN2 (LABEL_TAC "s3") (LABEL_TAC "s4"))))))))) THEN
  X_GEN_TAC `w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex` THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [USE_THEN "init" (MATCH_MP_TAC o REWRITE_RULE[ns_pf_core_init]) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC (`j:num` :: ns_pf_core_st6 "") THEN DISCH_TAC THEN
  REWRITE_TAC[NS_PF_CORE_CSTEP_GSTEP] THEN
  USE_THEN "s1" (MP_TAC o SPECL (`w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex` ::
                                 `j:num` :: ns_pf_core_st6 "") o REWRITE_RULE[ns_pf_core_step1]) THEN
  ASM_REWRITE_TAC[] THEN ns_pf_core_choose6 "1" THEN
  USE_THEN "s2" (MP_TAC o SPECL (`w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex` ::
                                 `j:num` :: ns_pf_core_st6 "1") o REWRITE_RULE[ns_pf_core_step2]) THEN
  ASM_REWRITE_TAC[] THEN ns_pf_core_choose6 "2" THEN
  USE_THEN "s3" (MP_TAC o SPECL (`w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex` ::
                                 `j:num` :: ns_pf_core_st6 "2") o REWRITE_RULE[ns_pf_core_step3]) THEN
  ASM_REWRITE_TAC[] THEN ns_pf_core_choose6 "3" THEN
  USE_THEN "s4" (MP_TAC o SPECL (`w0:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex` ::
                                 `j:num` :: ns_pf_core_st6 "3") o REWRITE_RULE[ns_pf_core_step4]) THEN
  ASM_REWRITE_TAC[] THEN ns_pf_core_choose6 "4" THEN
  MAP_EVERY EXISTS_TAC (ns_pf_core_st6 "4") THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_CORE_GSTEP_TRANS THEN MAP_EVERY EXISTS_TAC (ns_pf_core_st6 "3") THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[NS_PF_CORE_CSTATE_VANISH]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[NS_PF_CORE_GSTATE_VANISH]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CORE_GSTEP_TRANS THEN MAP_EVERY EXISTS_TAC (ns_pf_core_st6 "2") THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[NS_PF_CORE_CSTATE_VANISH]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_MESON_TAC[NS_PF_CORE_GSTATE_VANISH]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CORE_GSTEP_TRANS THEN MAP_EVERY EXISTS_TAC (ns_pf_core_st6 "1") THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [ASM_MESON_TAC[NS_PF_CORE_CSTATE_VANISH]; ASM_MESON_TAC[NS_PF_CORE_GSTATE_VANISH]]);;

(* ------------------------------------------------------------------------- *)
(* The eventual form: the core follows from the five eventual steps.         *)
(* ------------------------------------------------------------------------- *)

let NS_PF_CORE_LS_POS = prove
 (`!(c:ns69ctx) (g:ns69geo) lab. &0 < ns69g_r0 g ==> &0 < ns_Ls c g lab`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_Ls; ns_cband; ns_bQ] THEN
  MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[ns_Tg] THEN
    MP_TAC(SPEC `&2` SQRT_POS_LE) THEN REAL_ARITH_TAC;
    MATCH_MP_TAC RPOW_POS_LT THEN REWRITE_TAC[REAL_LT_INV_EQ] THEN
    MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC]);;

let NS_PF_CORE_ENVELOPE_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_fixed c /\ &0 < us /\ &0 < ns69g_r0 g /\
     (!lab. lab IN ns_labels c g ==> &0 < ns_llam0 c g lab)
     ==> !lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
                 ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_CORE_LENV_POS] THEN
  MATCH_MP_TAC NS_PF_CORE_LENV_LE1 THEN ASM_SIMP_TAC[NS_PF_CORE_LS_POS] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN ASM_REWRITE_TAC[]);;

let NS_PF_CORE_LLAM0_EVENTUALLY = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_setup c g us
     ==> ns_eventually_g g (\g'. !lab. lab IN ns_labels c g' ==> &0 < ns_llam0 c g' lab)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_PHASE_LEMMA_7_1_STRONG) THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `c1:real` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term (fun t -> t = `ns_eventually_g`)) (concl th))) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] NS_PF_CYCLE_EVENTUALLY_MONO) THEN
  X_GEN_TAC `g':ns69geo` THEN REWRITE_TAC[] THEN
  UNDISCH_TAC `&0 < c1` THEN MESON_TAC[REAL_LTE_TRANS]);;

(* k p is a nonzero integer for every label, eventually (Lemma 7.1 (a)).     *)
let NS_PF_CORE_KP_EVENTUALLY = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_setup c g us
     ==> ns_eventually_g g
           (\g'. !lab. lab IN ns_labels c g'
                       ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g' us lab) /\
                           ~(ns_lp c g' us lab = &0))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_PHASE_LEMMA_7_1_STRONG) THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `c1:real` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term (fun t -> t = `ns_eventually_g`)) (concl th))) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] NS_PF_CYCLE_EVENTUALLY_MONO) THEN
  X_GEN_TAC `g':ns69geo` THEN REWRITE_TAC[] THEN MESON_TAC[]);;

let NS_PF_CORE_FROM_EVENTUAL_STEPS = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_fixed c /\ ns69_setup c g us /\
     ns_eventually_g g (\g'. ns_pf_core_init c g' us) /\
     ns_eventually_g g (\g'. ns_pf_core_step1 c g' us) /\
     ns_eventually_g g (\g'. ns_pf_core_step2 c g' us) /\
     ns_eventually_g g (\g'. ns_pf_core_step3 c g' us) /\
     ns_eventually_g g (\g'. ns_pf_core_step4 c g' us)
     ==> ns_eventually_g g (\g'. ns_pf_cycle_core c g' us)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CORE_LLAM0_EVENTUALLY) THEN
  REPEAT(POP_ASSUM MP_TAC) THEN REWRITE_TAC[ns_eventually_g] THEN
  DISCH_TAC THEN DISCH_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `N0:num` (LABEL_TAC "i")) THEN
  DISCH_THEN(X_CHOOSE_THEN `N1:num` (LABEL_TAC "s1")) THEN
  DISCH_THEN(X_CHOOSE_THEN `N2:num` (LABEL_TAC "s2")) THEN
  DISCH_THEN(X_CHOOSE_THEN `N3:num` (LABEL_TAC "s3")) THEN
  DISCH_THEN(X_CHOOSE_THEN `N4:num` (LABEL_TAC "s4")) THEN
  DISCH_THEN(X_CHOOSE_THEN `N5:num` (LABEL_TAC "lam")) THEN
  EXISTS_TAC `MAX (ns69g_n0 g) (MAX N0 (MAX N1 (MAX N2 (MAX N3 (MAX N4 N5)))))` THEN
  REWRITE_TAC[NS_PF_CYCLE_MAX_LE] THEN X_GEN_TAC `n1:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_setup c (ns69g_with_n0 g n1) us` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CYCLE_SETUP_MONO THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CORE_FROM_STEPS THEN ASM_SIMP_TAC[] THEN
  SUBGOAL_THEN `4 <= ns69g_n0 (ns69g_with_n0 g n1) /\ &0 < ns69g_r0 (ns69g_with_n0 g n1) /\ &0 < us`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_setup c (ns69g_with_n0 g n1) us` THEN
    REWRITE_TAC[ns69_setup; ns_geo_base; ns_slot_system] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_CORE_ENVELOPE_FACTS THEN ASM_SIMP_TAC[]]);;

print_string "NS_PF_CORE_F3_LOADED\n";;

(* ========================================================================= *)
(* Fragment f4: bilinearity of the linearized graph                          *)
(* residual.  For jointly smooth lifted fields on an open set off the axis,  *)
(* the graph partials are additive (first and second order), hence           *)
(*   glin(U1 + U2; W, Q) = glin(U1; W, Q) + (W.grad)U2 + (U2.grad)W.          *)
(* ========================================================================= *)

let NS_PF_CORE_JOINT_ADD = prove
 (`!(U:real^(3,1)finite_sum->real^2->real^N) V.
     (\w. (\z y. U z y + V z y) (fstcart w) (sndcart w)) =
     (\w. (\w. U (fstcart w) (sndcart w)) w + (\w. V (fstcart w) (sndcart w)) w)`,
  REWRITE_TAC[FUN_EQ_THM]);;

(* First order: additivity of a graph partial at a point.                   *)
let NS_PF_CORE_GP_ADD = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^N) V i z y.
     (\w. U (fstcart w) (sndcart w)) differentiable (at (pastecart z y)) /\
     (\w. V (fstcart w) (sndcart w)) differentiable (at (pastecart z y))
     ==> ns_gpartial h i (\z y. U z y + V z y) z y = ns_gpartial h i U z y + ns_gpartial h i V z y`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `Uj = \w. (U:real^(3,1)finite_sum->real^2->real^N) (fstcart w) (sndcart w)` THEN
  ABBREV_TAC `Vj = \w. (V:real^(3,1)finite_sum->real^2->real^N) (fstcart w) (sndcart w)` THEN
  SUBGOAL_THEN `(\w. (\z y. (U:real^(3,1)finite_sum->real^2->real^N) z y + V z y) (fstcart w) (sndcart w)) =
                (\w. Uj w + Vj w)` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Uj"; "Vj"] THEN REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `(\w. (Uj:real^((3,1)finite_sum,2)finite_sum->real^N) w + Vj w) differentiable
                (at (pastecart z y))` ASSUME_TAC THENL
   [MATCH_MP_TAC DIFFERENTIABLE_ADD THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `\z y. (U:real^(3,1)finite_sum->real^2->real^N) z y + V z y`; `i:num`;
                 `pastecart (z:real^(3,1)finite_sum) (y:real^2)`] NS_PF_GRAPH_GPARTIAL_EQ) THEN
  MP_TAC(ISPECL [`h:real`; `U:real^(3,1)finite_sum->real^2->real^N`; `i:num`;
                 `pastecart (z:real^(3,1)finite_sum) (y:real^2)`] NS_PF_GRAPH_GPARTIAL_EQ) THEN
  MP_TAC(ISPECL [`h:real`; `V:real^(3,1)finite_sum->real^2->real^N`; `i:num`;
                 `pastecart (z:real^(3,1)finite_sum) (y:real^2)`] NS_PF_GRAPH_GPARTIAL_EQ) THEN
  ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  MP_TAC(ISPECL [`Uj:real^((3,1)finite_sum,2)finite_sum->real^N`;
                 `frechet_derivative (Uj:real^((3,1)finite_sum,2)finite_sum->real^N) (at (pastecart z y))`;
                 `Vj:real^((3,1)finite_sum,2)finite_sum->real^N`;
                 `frechet_derivative (Vj:real^((3,1)finite_sum,2)finite_sum->real^N) (at (pastecart z y))`;
                 `at (pastecart (z:real^(3,1)finite_sum) (y:real^2))`] HAS_DERIVATIVE_ADD) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS]; ALL_TAC] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP HAS_FRECHET_DERIVATIVE_UNIQUE_AT th]));;

(* Locality: a graph partial only depends on the field near the point.       *)
let NS_PF_CORE_GP_LOCAL = prove
 (`!h (F1:real^(3,1)finite_sum->real^2->real^N) F2 i (S:real^((3,1)finite_sum,2)finite_sum->bool) z y.
     open S /\ pastecart z y IN S /\
     (!w. w IN S ==> F1 (fstcart w) (sndcart w) = F2 (fstcart w) (sndcart w)) /\
     (\w. F1 (fstcart w) (sndcart w)) differentiable (at (pastecart z y))
     ==> ns_gpartial h i F1 z y = ns_gpartial h i F2 z y`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `pastecart (z:real^(3,1)finite_sum) (y:real^2)` o
    GEN_REWRITE_RULE I [OPEN_CONTAINS_BALL]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `((\w. (F2:real^(3,1)finite_sum->real^2->real^N) (fstcart w) (sndcart w)) has_derivative
     frechet_derivative (\w. (F1:real^(3,1)finite_sum->real^2->real^N) (fstcart w) (sndcart w))
                        (at (pastecart z y))) (at (pastecart z y))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_AT THEN
    EXISTS_TAC `\w. (F1:real^(3,1)finite_sum->real^2->real^N) (fstcart w) (sndcart w)` THEN
    EXISTS_TAC `d:real` THEN ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS] THEN
    REPEAT STRIP_TAC THEN BETA_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `ball(pastecart (z:real^(3,1)finite_sum) (y:real^2),d) SUBSET S` THEN
    REWRITE_TAC[SUBSET; IN_BALL] THEN DISCH_THEN MATCH_MP_TAC THEN
    ONCE_REWRITE_TAC[DIST_SYM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\w. (F2:real^(3,1)finite_sum->real^2->real^N) (fstcart w) (sndcart w))
                differentiable (at (pastecart z y))` ASSUME_TAC THENL
   [REWRITE_TAC[differentiable] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `F1:real^(3,1)finite_sum->real^2->real^N`; `i:num`;
                 `pastecart (z:real^(3,1)finite_sum) (y:real^2)`] NS_PF_GRAPH_GPARTIAL_EQ) THEN
  MP_TAC(ISPECL [`h:real`; `F2:real^(3,1)finite_sum->real^2->real^N`; `i:num`;
                 `pastecart (z:real^(3,1)finite_sum) (y:real^2)`] NS_PF_GRAPH_GPARTIAL_EQ) THEN
  ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  FIRST_X_ASSUM(fun th -> REWRITE_TAC[MATCH_MP HAS_FRECHET_DERIVATIVE_UNIQUE_AT th]));;

(* Second order: additivity of iterated graph partials on an open set off   *)
(* the axis where both fields are jointly smooth.                            *)
let NS_PF_CORE_GP2_ADD = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^N) V i j (S:real^((3,1)finite_sum,2)finite_sum->bool) z y.
     open S /\ pastecart z y IN S /\ (!w. w IN S ==> &0 < ns_rr2 (fstcart w)) /\
     smooth_map_on S (\w. U (fstcart w) (sndcart w)) /\ smooth_map_on S (\w. V (fstcart w) (sndcart w))
     ==> ns_gpartial h j (ns_gpartial h i (\z y. U z y + V z y)) z y =
         ns_gpartial h j (ns_gpartial h i U) z y + ns_gpartial h j (ns_gpartial h i V) z y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `S INTER {w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w)} = S`
  ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on S (\w. ns_gpartial h i (U:real^(3,1)finite_sum->real^2->real^N) (fstcart w) (sndcart w)) /\
    smooth_map_on S (\w. ns_gpartial h i (V:real^(3,1)finite_sum->real^2->real^N) (fstcart w) (sndcart w))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM th]) THEN
    MATCH_MP_TAC NS_PF_GRAPH_GPARTIAL_SMOOTH_ON THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w. w IN S ==> (\w. (U:real^(3,1)finite_sum->real^2->real^N) (fstcart w) (sndcart w))
                                 differentiable (at w) /\
                               (\w. (V:real^(3,1)finite_sum->real^2->real^N) (fstcart w) (sndcart w))
                                 differentiable (at w)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `ns_gpartial h j (\z y. ns_gpartial h i (U:real^(3,1)finite_sum->real^2->real^N) z y +
                                     ns_gpartial h i V z y) z y` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_CORE_GP_LOCAL THEN EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `w:real^((3,1)finite_sum,2)finite_sum` THEN DISCH_TAC THEN
      MATCH_MP_TAC NS_PF_CORE_GP_ADD THEN ASM_SIMP_TAC[PASTECART_FST_SND];
      ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN
    FIRST_ASSUM(fun th -> GEN_REWRITE_TAC (RATOR_CONV o RAND_CONV) [GSYM th]) THEN
    MATCH_MP_TAC NS_PF_GRAPH_GPARTIAL_SMOOTH_ON THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[NS_PF_CORE_JOINT_ADD] THEN MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN
    ASM_REWRITE_TAC[ETA_AX];
    MATCH_MP_TAC NS_PF_CORE_GP_ADD THEN CONJ_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_REWRITE_TAC[]]);;

(* The same with the open set quantified first (for conditional rewriting).  *)
let NS_PF_CORE_GP2_ADD_S = prove
 (`!(S:real^((3,1)finite_sum,2)finite_sum->bool) h (U:real^(3,1)finite_sum->real^2->real^N) V i j z y.
     open S /\ pastecart z y IN S /\ (!w. w IN S ==> &0 < ns_rr2 (fstcart w)) /\
     smooth_map_on S (\w. U (fstcart w) (sndcart w)) /\ smooth_map_on S (\w. V (fstcart w) (sndcart w))
     ==> ns_gpartial h j (ns_gpartial h i (\z y. U z y + V z y)) z y =
         ns_gpartial h j (ns_gpartial h i U) z y + ns_gpartial h j (ns_gpartial h i V) z y`,
  MESON_TAC[NS_PF_CORE_GP2_ADD]);;

(* Splitting of the linearized graph residual in the background field.       *)
let NS_PF_CORE_GLIN_SPLIT = prove
 (`!h (U1:real^(3,1)finite_sum->real^2->real^3) U2 (P:real^(3,1)finite_sum->real^2->real^1) W Q
    (S:real^((3,1)finite_sum,2)finite_sum->bool) z y.
    open S /\ pastecart z y IN S /\
    smooth_map_on S (\w. U1 (fstcart w) (sndcart w)) /\ smooth_map_on S (\w. U2 (fstcart w) (sndcart w)) /\
    smooth_map_on S (\w. W (fstcart w) (sndcart w)) /\
    smooth_map_on S (\w. P (fstcart w) (sndcart w)) /\ smooth_map_on S (\w. Q (fstcart w) (sndcart w)) /\
    (!w. w IN S ==> &0 < ns_rr2 (fstcart w))
    ==> ns_glin h (\z y. U1 z y + U2 z y) P W Q z y =
        ns_glin h U1 P W Q z y +
        vsum(1..3) (\j. W z y$j % ns_gpartial h j U2 z y) +
        vsum(1..3) (\j. U2 z y$j % ns_gpartial h j W z y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `smooth_map_on (S:real^((3,1)finite_sum,2)finite_sum->bool)
      (\w. (U1:real^(3,1)finite_sum->real^2->real^3) (fstcart w) (sndcart w) +
           (U2:real^(3,1)finite_sum->real^2->real^3) (fstcart w) (sndcart w)) /\
    smooth_map_on S (\w. U1 (fstcart w) (sndcart w) +
                         (W:real^(3,1)finite_sum->real^2->real^3) (fstcart w) (sndcart w)) /\
    smooth_map_on S (\w. (P:real^(3,1)finite_sum->real^2->real^1) (fstcart w) (sndcart w) +
                         (Q:real^(3,1)finite_sum->real^2->real^1) (fstcart w) (sndcart w))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\w. (U1:real^(3,1)finite_sum->real^2->real^3) (fstcart w) (sndcart w))
      differentiable (at (pastecart (z:real^(3,1)finite_sum) (y:real^2))) /\
    (\w. (U2:real^(3,1)finite_sum->real^2->real^3) (fstcart w) (sndcart w)) differentiable (at (pastecart z y)) /\
    (\w. (W:real^(3,1)finite_sum->real^2->real^3) (fstcart w) (sndcart w)) differentiable (at (pastecart z y)) /\
    (\w. (P:real^(3,1)finite_sum->real^2->real^1) (fstcart w) (sndcart w)) differentiable (at (pastecart z y)) /\
    (\w. (Q:real^(3,1)finite_sum->real^2->real^1) (fstcart w) (sndcart w)) differentiable (at (pastecart z y)) /\
    (\w. U1 (fstcart w) (sndcart w) + U2 (fstcart w) (sndcart w)) differentiable (at (pastecart z y)) /\
    (\w. U1 (fstcart w) (sndcart w) + W (fstcart w) (sndcart w)) differentiable (at (pastecart z y)) /\
    (\w. P (fstcart w) (sndcart w) + Q (fstcart w) (sndcart w)) differentiable (at (pastecart z y))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. ns_gpartial h k (ns_gpartial h k (\z y. ((U1:real^(3,1)finite_sum->real^2->real^3) z y +
                                                  (U2:real^(3,1)finite_sum->real^2->real^3) z y) +
                                                 (W:real^(3,1)finite_sum->real^2->real^3) z y)) z y =
        (ns_gpartial h k (ns_gpartial h k U1) z y + ns_gpartial h k (ns_gpartial h k U2) z y) +
        ns_gpartial h k (ns_gpartial h k W) z y /\
        ns_gpartial h k (ns_gpartial h k (\z y. U1 z y + U2 z y)) z y =
        ns_gpartial h k (ns_gpartial h k U1) z y + ns_gpartial h k (ns_gpartial h k U2) z y /\
        ns_gpartial h k (ns_gpartial h k (\z y. U1 z y + W z y)) z y =
        ns_gpartial h k (ns_gpartial h k U1) z y + ns_gpartial h k (ns_gpartial h k W) z y`
  (fun th -> REWRITE_TAC[ns_glin; ns_gresidual; th]) THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`h:real`; `\z y. (U1:real^(3,1)finite_sum->real^2->real^3) z y + U2 z y`;
                   `W:real^(3,1)finite_sum->real^2->real^3`; `k:num`; `k:num`;
                   `S:real^((3,1)finite_sum,2)finite_sum->bool`; `z:real^(3,1)finite_sum`; `y:real^2`]
      NS_PF_CORE_GP2_ADD) THEN
    MP_TAC(ISPECL [`h:real`; `U1:real^(3,1)finite_sum->real^2->real^3`;
                   `U2:real^(3,1)finite_sum->real^2->real^3`; `k:num`; `k:num`;
                   `S:real^((3,1)finite_sum,2)finite_sum->bool`; `z:real^(3,1)finite_sum`; `y:real^2`]
      NS_PF_CORE_GP2_ADD) THEN
    MP_TAC(ISPECL [`h:real`; `U1:real^(3,1)finite_sum->real^2->real^3`;
                   `W:real^(3,1)finite_sum->real^2->real^3`; `k:num`; `k:num`;
                   `S:real^((3,1)finite_sum,2)finite_sum->bool`; `z:real^(3,1)finite_sum`; `y:real^2`]
      NS_PF_CORE_GP2_ADD) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_CORE_GP_ADD; ETA_AX] THEN
  REWRITE_TAC[VSUM_3; VECTOR_ADD_COMPONENT] THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_3; FORALL_3; VECTOR_ADD_COMPONENT; VECTOR_SUB_COMPONENT;
           VECTOR_MUL_COMPONENT; DROP_ADD] THEN
  CONV_TAC REAL_RING);;

print_string "NS_PF_CORE_F4_LOADED\n";;

(* ========================================================================= *)
(* Fragment f5: the angular mean of a wave field with                        *)
(* nonzero harmonics vanishes.  Rotation about the axis fixes the chart      *)
(* point, the label set and the amplitudes, and shifts the phase k m Phi by  *)
(* k m p s with k p an integer (Lemma 7.1 (a)); integer modes average to 0.  *)
(* ========================================================================= *)

(* Angular selection, has_integral form (after NS_PROP_6_6_ANGULAR of        *)
(* ns_sec69_asm.ml).                                                         *)
let NS_PF_CORE_ANGULAR_HAS = prove
 (`!N. integer N /\ ~(N = &0)
       ==> ((\s:real^1. cexp(ii * Cx(N * drop s))) has_integral Cx(&0))
           (interval[lift(&0),lift(&2 * pi)])`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(ii * Cx N = Cx(&0))` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[COMPLEX_ENTIRE; II_NZ; CX_INJ]; ALL_TAC] THEN
  SUBGOAL_THEN
   `Cx(&0) = (\s:real^1. cexp(ii * Cx(N * drop s)) / (ii * Cx N)) (lift(&2 * pi)) -
             (\s:real^1. cexp(ii * Cx(N * drop s)) / (ii * Cx N)) (lift(&0))`
  SUBST1_TAC THENL
   [REWRITE_TAC[LIFT_DROP; REAL_MUL_RZERO; COMPLEX_MUL_RZERO; CEXP_0] THEN
    SUBGOAL_THEN `ii * Cx(N * &2 * pi) = Cx(&2 * N * pi) * ii` SUBST1_TAC THENL
     [REWRITE_TAC[CX_MUL] THEN CONV_TAC COMPLEX_RING; ALL_TAC] THEN
    ASM_SIMP_TAC[CEXP_INTEGER_2PI] THEN CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC FUNDAMENTAL_THEOREM_OF_CALCULUS THEN
  REWRITE_TAC[LIFT_DROP] THEN CONJ_TAC THENL [MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `x:real^1` THEN DISCH_TAC THEN MATCH_MP_TAC HAS_VECTOR_DERIVATIVE_AT_WITHIN THEN
  MP_TAC(INST [`\w. cexp(ii * Cx N * w) / (ii * Cx N)`,`f:complex->complex`;
               `cexp(ii * Cx N * Cx(drop x))`,`f':complex`; `x:real^1`,`a:real^1`]
         HAS_VECTOR_DERIVATIVE_REAL_COMPLEX) THEN
  REWRITE_TAC[CX_MUL; COMPLEX_MUL_ASSOC] THEN ANTS_TAC THENL
   [COMPLEX_DIFF_TAC THEN UNDISCH_TAC `~(ii * Cx N = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    REWRITE_TAC[]]);;

let NS_PF_CORE_RE_ANGULAR_HAS = prove
 (`!B N. integer N /\ ~(N = &0)
         ==> ((\s:real^1. lift(Re(B * cexp(ii * Cx(N * drop s))))) has_integral vec 0)
             (interval[lift(&0),lift(&2 * pi)])`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `N:real` NS_PF_CORE_ANGULAR_HAS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `B:complex` o MATCH_MP HAS_INTEGRAL_COMPLEX_LMUL) THEN
  REWRITE_TAC[COMPLEX_MUL_RZERO] THEN
  DISCH_THEN(MP_TAC o C CONJ (prove(`linear (\x:complex. lift(x$1))`, REWRITE_TAC[LINEAR_LIFT_COMPONENT]))) THEN
  DISCH_THEN(MP_TAC o MATCH_MP HAS_INTEGRAL_LINEAR) THEN
  REWRITE_TAC[o_DEF; GSYM RE_DEF; RE_CX; LIFT_NUM]);;

(* Rotation about the axis.                                                  *)
let NS_PF_CORE_RR2_ROT = prove
 (`!c s (z:real^(3,1)finite_sum). c pow 2 + s pow 2 = &1 ==> ns_rr2 (ns_rot c s z) = ns_rr2 z`,
  REWRITE_TAC[ns_rr2; ns_rot; FSTCART_PASTECART; VECTOR_3] THEN CONV_TAC REAL_RING);;

let NS_PF_CORE_MER_ROT = prove
 (`!c s (z:real^(3,1)finite_sum). c pow 2 + s pow 2 = &1 ==> ns_mer (ns_rot c s z) = ns_mer z`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ns_mer; NS_PF_CORE_RR2_ROT] THEN
  REWRITE_TAC[ns_rot; FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_3]);;

let NS_PF_CORE_LPT2_ROT = prove
 (`!h n c s (z:real^(3,1)finite_sum) y.
     c pow 2 + s pow 2 = &1 ==> ns_lpt2 h n (ns_rot c s z) y = ns_lpt2 h n z y`,
  SIMP_TAC[ns_lpt2; NS_PF_CORE_MER_ROT]);;

let NS_PF_CORE_LABS_AT_ROT = prove
 (`!(c:ns69ctx) (g:ns69geo) cc ss (z:real^(3,1)finite_sum) y.
     cc pow 2 + ss pow 2 = &1 ==> ns_labs_at c g (ns_rot cc ss z) y = ns_labs_at c g z y`,
  SIMP_TAC[ns_labs_at; NS_PF_CORE_LPT2_ROT]);;

(* The cylindrical frame off the axis.                                       *)
let NS_PF_CORE_CYLC_CYL2CART = prove
 (`!(x:real^3) (v:real^3). &0 < x$1 pow 2 + x$2 pow 2 ==> ns_cylc x (ns_cyl2cart x v) = v`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `inv(sqrt((x:real^3)$1 pow 2 + x$2 pow 2)) pow 2 * (x$1 pow 2 + x$2 pow 2) = &1` MP_TAC THENL
   [REWRITE_TAC[REAL_POW_INV] THEN ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_MUL_LINV THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  REWRITE_TAC[ns_cylc; ns_cyl2cart; ns_er; ns_eth; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3;
              DOT_3; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; BASIS_COMPONENT; ARITH] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN CONV_TAC REAL_RING);;

let NS_PF_CORE_CYLC_LINEAR = prove
 (`!x:real^3. linear (ns_cylc x)`,
  GEN_TAC THEN REWRITE_TAC[linear; ns_cylc; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3;
                           VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; DOT_LADD; DOT_LMUL] THEN
  REAL_ARITH_TAC);;

(* The angle of the rotated point, up to a multiple of 2 pi.                *)
let NS_PF_CORE_ROT_COMPLEX = prove
 (`!(z:real^(3,1)finite_sum) t.
     complex(fstcart (ns_rot (cos t) (sin t) z)$1, fstcart (ns_rot (cos t) (sin t) z)$2) =
     cexp(ii * Cx t) * complex(fstcart z$1, fstcart z$2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_rot; FSTCART_PASTECART; VECTOR_3] THEN
  REWRITE_TAC[COMPLEX_TRAD; CEXP_EULER; GSYM CX_COS; GSYM CX_SIN; CX_SUB; CX_ADD; CX_MUL] THEN
  MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING);;

let NS_PF_CORE_ANGLE_ROT = prove
 (`!(z:real^(3,1)finite_sum) t N.
     &0 < ns_rr2 z /\ integer N
     ==> cexp(ii * Cx(N * ns_angle (ns_rot (cos t) (sin t) z))) =
         cexp(ii * Cx(N * (ns_angle z + t)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_angle; NS_PF_CORE_ROT_COMPLEX] THEN
  ABBREV_TAC `w = complex(fstcart (z:real^(3,1)finite_sum)$1, fstcart z$2)` THEN
  SUBGOAL_THEN `~(w = Cx(&0))` ASSUME_TAC THENL
   [EXPAND_TAC "w" THEN REWRITE_TAC[COMPLEX_EQ; RE; IM; RE_CX; IM_CX] THEN
    DISCH_TAC THEN UNDISCH_TAC `&0 < ns_rr2 (z:real^(3,1)finite_sum)` THEN
    ASM_REWRITE_TAC[ns_rr2] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `u = cexp(ii * Cx t) * w` THEN
  SUBGOAL_THEN `norm(u:complex) = norm(w:complex)` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[COMPLEX_NORM_MUL; NORM_CEXP_II; REAL_MUL_LID]; ALL_TAC] THEN
  SUBGOAL_THEN `cexp(ii * Cx(Arg u)) = cexp(ii * Cx(Arg w + t))` ASSUME_TAC THENL
   [MP_TAC(SPEC `u:complex` ARG) THEN MP_TAC(SPEC `w:complex` ARG) THEN
    DISCH_THEN(fun th -> DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN
                         MP_TAC(last(CONJUNCTS th))) THEN
    SUBGOAL_THEN `~(Cx(norm(w:complex)) = Cx(&0))` ASSUME_TAC THENL
     [ASM_REWRITE_TAC[CX_INJ; NORM_EQ_0; COMPLEX_VEC_0]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CX_ADD; COMPLEX_ADD_LDISTRIB; CEXP_ADD] THEN
    UNDISCH_TAC `cexp(ii * Cx t) * w = (u:complex)` THEN
    UNDISCH_TAC `~(Cx(norm(w:complex)) = Cx(&0))` THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `?n. integer n /\ Arg u = (Arg w + t) + &2 * n * pi` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `ii * Cx(Arg u - (Arg w + t))` CEXP_EQ_1) THEN
    SUBGOAL_THEN `cexp(ii * Cx(Arg u - (Arg w + t))) = Cx(&1)` SUBST1_TAC THENL
     [REWRITE_TAC[CX_SUB; COMPLEX_SUB_LDISTRIB; CEXP_SUB] THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC COMPLEX_DIV_REFL THEN REWRITE_TAC[CEXP_NZ];
      ALL_TAC] THEN
    REWRITE_TAC[RE_MUL_II; IM_MUL_II; RE_CX; IM_CX] THEN STRIP_TAC THEN
    EXISTS_TAC `n:real` THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[REAL_ARITH `N * ((a + t) + &2 * n * pi) = N * (a + t) + &2 * (N * n) * pi`] THEN
  REWRITE_TAC[CX_ADD; COMPLEX_ADD_LDISTRIB; CEXP_ADD] THEN
  SUBGOAL_THEN `ii * Cx(&2 * (N * n) * pi) = Cx(&2 * (N * n) * pi) * ii` SUBST1_TAC THENL
   [REWRITE_TAC[COMPLEX_MUL_SYM]; ALL_TAC] THEN
  ASM_SIMP_TAC[CEXP_INTEGER_2PI; INTEGER_CLOSED; COMPLEX_MUL_RID]);;

(* Labels at a lifted point: none on the axis, finitely many in general.    *)
let NS_PF_CORE_LABS_AT_AXIS = prove
 (`!(c:ns69ctx) (g:ns69geo) (z:real^(3,1)finite_sum) (y:real^2).
     ns_rr2 z = &0 ==> ns_labs_at c g z y = {}`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; NOT_IN_EMPTY; ns_labs_at; IN_ELIM_THM; ns_Edom; ns_ldom; ns_cdom;
              ns_lpt2; FSTCART_PASTECART; ns_chart; ns_mer; VECTOR_3] THEN
  ASM_REWRITE_TAC[SQRT_0; real_div; REAL_MUL_LZERO; REAL_LT_REFL]);;

let NS_PF_CORE_LABS_AT_FINITE = prove
 (`!(c:ns69ctx) (g:ns69geo) (z:real^(3,1)finite_sum) (y:real^2).
     ns69_fixed c /\ 1 <= ns69g_n0 g ==> FINITE (ns_labs_at c g z y)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  ASM_CASES_TAC `drop(sndcart (z:real^(3,1)finite_sum)) < &1` THENL
   [ASM_CASES_TAC `&0 < ns_qq (ns69_h c) z` THENL
     [MATCH_MP_TAC FINITE_SUBSET THEN
      EXISTS_TAC `{lab | lab IN ns_labels c g /\ ns_qq (ns69_h c) z / &8 < ns_bQ (ns_lband lab)}` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_SB_LABELS_NEAR_FINITE THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC NS_PF_SB_LABS_AT_NEAR THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{}:num#(int#int#int)#bool->bool` THEN
    REWRITE_TAC[FINITE_EMPTY; SUBSET; NOT_IN_EMPTY; ns_labs_at; IN_ELIM_THM; ns_Edom] THEN
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN ASM_SIMP_TAC[NS_PF_SB_LPT2_LDOM] THEN
    MP_TAC(SPEC `ns_lband lab` NS_PF_LABELS_BQ_POS) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{}:num#(int#int#int)#bool->bool` THEN
  REWRITE_TAC[FINITE_EMPTY; SUBSET; NOT_IN_EMPTY; ns_labs_at; IN_ELIM_THM; ns_Edom] THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
  REWRITE_TAC[ns_ldom; IN_ELIM_THM; ns_cdom; ns_lpt2; FSTCART_PASTECART; ns_chart; ns_mer; VECTOR_3] THEN
  STRIP_TAC THEN
  UNDISCH_TAC `&0 < (&1 - drop(sndcart (z:real^(3,1)finite_sum))) / ns_bQ (ns_lband lab)` THEN
  SIMP_TAC[REAL_LT_RDIV_EQ; NS_PF_LABELS_BQ_POS] THEN ASM_REAL_ARITH_TAC);;

(* The label phase is affine in the angle with slope p (7.3).               *)
let NS_PF_CORE_LPHASE_ANGLE = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (p:real^(3,2)finite_sum) th.
     ns_lphase c g us lab p th = ns_lp c g us lab * th + ns_lphase c g us lab p (&0)`,
  REWRITE_TAC[ns_lphase; ns_phase] THEN REAL_ARITH_TAC);;

(* Rotating the point by t multiplies e^(i k m Phi) by e^(i (k m p) t).     *)
let NS_PF_CORE_KMPHASE_ROT = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int) (z:real^(3,1)finite_sum) (y:real^2) t.
     &0 < ns_rr2 z /\ integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab)
     ==> cexp(ii * Cx(ns_kmphase c g us lab m (ns_rot (cos t) (sin t) z) y)) =
         cexp(ii * Cx(ns_kmphase c g us lab m z y)) *
         cexp(ii * Cx((ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m * ns_lp c g us lab) * t))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `cos t pow 2 + sin t pow 2 = &1` ASSUME_TAC THENL
   [MESON_TAC[SIN_CIRCLE; REAL_ADD_SYM]; ALL_TAC] THEN
  MP_TAC(SPECL [`z:real^(3,1)finite_sum`; `t:real`;
                `ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m * ns_lp c g us lab`]
         NS_PF_CORE_ANGLE_ROT) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m * ns_lp c g us lab =
                  real_of_int m * (ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab)`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(el 3 (CONJUNCTS INTEGER_CLOSED)) THEN ASM_REWRITE_TAC[INTEGER_REAL_OF_INT];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ns_kmphase; NS_PF_CORE_LPT2_ROT] THEN
  ONCE_REWRITE_TAC[NS_PF_CORE_LPHASE_ANGLE] THEN
  REWRITE_TAC[REAL_ARITH `kf * m * (lp * a + k:real) = (kf * m * lp) * a + kf * m * k`] THEN
  REWRITE_TAC[REAL_ADD_LDISTRIB; CX_ADD; COMPLEX_ADD_LDISTRIB; CEXP_ADD] THEN
  DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[COMPLEX_MUL_AC]);;

(* Integer modes average to zero, three real components at once.             *)
let NS_PF_CORE_VEC3_ANGULAR_HAS = prove
 (`!(bb:num->complex) N.
     integer N /\ ~(N = &0)
     ==> ((\s:real^1. vector[Re(bb 1 * cexp(ii * Cx(N * drop s)));
                             Re(bb 2 * cexp(ii * Cx(N * drop s)));
                             Re(bb 3 * cexp(ii * Cx(N * drop s)))]:real^3)
          has_integral vec 0) (interval[lift(&0),lift(&2 * pi)])`,
  REPEAT STRIP_TAC THEN
  GEN_REWRITE_TAC I [HAS_INTEGRAL_COMPONENTWISE] THEN
  REWRITE_TAC[DIMINDEX_3; FORALL_3; VECTOR_3; VEC_COMPONENT; LIFT_NUM] THEN
  ASM_SIMP_TAC[REWRITE_RULE[LIFT_NUM] NS_PF_CORE_RE_ANGULAR_HAS]);;

let NS_PF_CORE_HAS_INTEGRAL_VSUM_0 = prove
 (`!(f:A->real^1->real^3) (s:real^1->bool) (t:A->bool).
     FINITE t /\ (!a. a IN t ==> (f a has_integral vec 0) s)
     ==> ((\x. vsum t (\a. f a x)) has_integral vec 0) s`,
  REPEAT STRIP_TAC THEN
  MP_TAC(INST [`\a:A. vec 0:real^3`,`i:A->real^3`]
          (ISPECL [`f:A->real^1->real^3`; `s:real^1->bool`; `t:A->bool`] HAS_INTEGRAL_VSUM)) THEN
  ASM_REWRITE_TAC[VSUM_0]);;

let NS_PF_CORE_HAS_INTEGRAL_CMUL_0 = prove
 (`!(f:real^1->real^3) (s:real^1->bool) r.
     (f has_integral vec 0) s ==> ((\x. r % f x) has_integral vec 0) s`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o SPEC `r:real` o MATCH_MP HAS_INTEGRAL_CMUL) THEN
  REWRITE_TAC[VECTOR_MUL_RZERO]);;

(* The rotated wave field, cylindrical components: a finite double sum of   *)
(* integer modes.                                                            *)
let NS_PF_CORE_MODES_HAS = prove
 (`!(L:num#(int#int#int)#bool->bool) (Hs:int->bool) (q:num#(int#int#int)#bool->real)
    (bb:num#(int#int#int)#bool->int->num->complex) (N:num#(int#int#int)#bool->int->real).
     FINITE L /\ FINITE Hs /\
     (!l m. l IN L /\ m IN Hs ==> integer(N l m) /\ ~(N l m = &0))
     ==> ((\s:real^1. vsum L (\l. q l % vsum Hs (\m.
                 vector[Re(bb l m 1 * cexp(ii * Cx(N l m * drop s)));
                        Re(bb l m 2 * cexp(ii * Cx(N l m * drop s)));
                        Re(bb l m 3 * cexp(ii * Cx(N l m * drop s)))]:real^3)))
          has_integral vec 0) (interval[lift(&0),lift(&2 * pi)])`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CORE_HAS_INTEGRAL_VSUM_0 THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `l:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_PF_CORE_HAS_INTEGRAL_CMUL_0 THEN
  MATCH_MP_TAC NS_PF_CORE_HAS_INTEGRAL_VSUM_0 THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `m:int` THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_PF_CORE_VEC3_ANGULAR_HAS THEN ASM_SIMP_TAC[]);;

let NS_PF_CORE_WAVE_TERM_CYLC = prove
 (`!Phi (A:num->complex) (x:real^3).
     &0 < x$1 pow 2 + x$2 pow 2
     ==> ns_cylc x (ns_wave_term Phi A x) =
         vector[Re(A 1 * cexp(ii * Cx Phi)); Re(A 2 * cexp(ii * Cx Phi));
                Re(A 3 * cexp(ii * Cx Phi))]`,
  SIMP_TAC[ns_wave_term; NS_PF_CORE_CYLC_CYL2CART]);;

let NS_PF_CORE_AMEAN_ZERO = prove
 (`!(V:real^(3,1)finite_sum->real^2->real^3) (z:real^(3,1)finite_sum) (y:real^2).
     ((\s:real^1. ns_cylc (fstcart (ns_rot (cos(drop s)) (sin(drop s)) z))
                          (V (ns_rot (cos(drop s)) (sin(drop s)) z) y))
      has_integral vec 0) (interval[lift(&0),lift(&2 * pi)])
     ==> ns_amean V z y = vec 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_amean] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
  REWRITE_TAC[VECTOR_MUL_RZERO; ns_cyl2cart; VEC_COMPONENT; VECTOR_MUL_LZERO; VECTOR_ADD_LID]);;

(* The integer-phase hypothesis supplies nonzero integer modes.             *)
let NS_PF_CORE_MODE_INTEGER = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int).
     integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab) /\
     ~(ns_lp c g us lab = &0) /\ ~(m = &0)
     ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m * ns_lp c g us lab) /\
         ~(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m * ns_lp c g us lab = &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [SUBGOAL_THEN `ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m * ns_lp c g us lab =
                  real_of_int m * (ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab)`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC(el 3 (CONJUNCTS INTEGER_CLOSED)) THEN ASM_REWRITE_TAC[INTEGER_REAL_OF_INT];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ns_kfreq (ns69_h c) (ns_lband lab) = &0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ns_lp c g us lab = &0)` THEN
    ASM_REWRITE_TAC[ns_lp; real_div; REAL_INV_0; REAL_MUL_RZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(real_of_int m = &0)` ASSUME_TAC THENL
   [UNDISCH_TAC `~(m:int = &0)` THEN REWRITE_TAC[int_eq; int_of_num_th]; ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_ENTIRE]);;

let NS_PF_CORE_CYLC_0 = prove
 (`!x:real^3. ns_cylc x (vec 0) = vec 0`,
  GEN_TAC THEN MP_TAC(SPEC `x:real^3` NS_PF_CORE_CYLC_LINEAR) THEN
  DISCH_THEN(ACCEPT_TAC o MATCH_MP LINEAR_0));;

(* Pointwise: under the integer-phase property of Lemma 7.1 (a), the         *)
(* angular mean of a wave field with nonzero harmonics vanishes.             *)
let NS_PF_CORE_AMEAN_WAVE_AT = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) a
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (z:real^(3,1)finite_sum) (y:real^2).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\
     (!lab. lab IN ns_labels c g
            ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab) /\ ~(ns_lp c g us lab = &0)) /\
     FINITE Hs /\ ~(&0 IN Hs)
     ==> ns_amean (ns_wave_field c g us Hs a f) z y = vec 0`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CORE_AMEAN_ZERO THEN
  ASM_CASES_TAC `ns_rr2 (z:real^(3,1)finite_sum) = &0` THENL
   [MATCH_MP_TAC HAS_INTEGRAL_EQ THEN EXISTS_TAC `(\s:real^1. vec 0:real^3)` THEN
    REWRITE_TAC[HAS_INTEGRAL_0] THEN X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN
    REWRITE_TAC[ns_wave_field] THEN
    SUBGOAL_THEN `ns_labs_at c g (ns_rot (cos(drop s)) (sin(drop s)) z) y = {}` SUBST1_TAC THENL
     [MATCH_MP_TAC NS_PF_CORE_LABS_AT_AXIS THEN
      SUBGOAL_THEN `cos(drop s) pow 2 + sin(drop s) pow 2 = &1` ASSUME_TAC THENL
       [MESON_TAC[SIN_CIRCLE; REAL_ADD_SYM]; ALL_TAC] THEN
      ASM_SIMP_TAC[NS_PF_CORE_RR2_ROT];
      REWRITE_TAC[VSUM_CLAUSES; NS_PF_CORE_CYLC_0]];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_rr2 (z:real^(3,1)finite_sum)` ASSUME_TAC THENL
   [MP_TAC(SPEC `z:real^(3,1)finite_sum` NS_PF_SB_RR2_POS) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_labs_at c g z y`; `Hs:int->bool`;
                 `\lab:num#(int#int#int)#bool. ns_bQ (ns_lband lab) rpow (--a)`;
                 `\(lab:num#(int#int#int)#bool) (m:int) (i:num).
                     f lab m i (ns_lpt2 (ns69_h c) (ns_lband lab) z y) * cexp(ii * Cx(ns_kmphase c g us lab m z y))`;
                 `\(lab:num#(int#int#int)#bool) (m:int).
                     ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m * ns_lp c g us lab`]
                NS_PF_CORE_MODES_HAS) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CORE_LABS_AT_FINITE] THEN
    MAP_EVERY X_GEN_TAC [`l:num#(int#int#int)#bool`; `m:int`] THEN STRIP_TAC THEN
    MATCH_MP_TAC NS_PF_CORE_MODE_INTEGER THEN
    SUBGOAL_THEN `(l:num#(int#int#int)#bool) IN ns_labels c g` (fun th -> ASM_SIMP_TAC[th]) THENL
     [UNDISCH_TAC `(l:num#(int#int#int)#bool) IN ns_labs_at c g z y` THEN SIMP_TAC[ns_labs_at; IN_ELIM_THM];
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ_ALT] HAS_INTEGRAL_EQ)) THEN
  X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `cos(drop s) pow 2 + sin(drop s) pow 2 = &1` ASSUME_TAC THENL
   [MESON_TAC[SIN_CIRCLE; REAL_ADD_SYM]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < fstcart (ns_rot (cos(drop s)) (sin(drop s)) z)$1 pow 2 +
                    fstcart (ns_rot (cos(drop s)) (sin(drop s)) z)$2 pow 2` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM ns_rr2] THEN ASM_SIMP_TAC[NS_PF_CORE_RR2_ROT]; ALL_TAC] THEN
  REWRITE_TAC[ns_wave_field] THEN ASM_SIMP_TAC[NS_PF_CORE_LABS_AT_ROT; NS_PF_CORE_LPT2_ROT] THEN
  ASM_SIMP_TAC[LINEAR_VSUM; LINEAR_CMUL; NS_PF_CORE_CYLC_LINEAR; NS_PF_CORE_LABS_AT_FINITE; o_DEF;
               NS_PF_CORE_WAVE_TERM_CYLC] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `m:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab)` ASSUME_TAC THENL
   [SUBGOAL_THEN `(lab:num#(int#int#int)#bool) IN ns_labels c g` (fun th -> ASM_SIMP_TAC[th]) THEN
    UNDISCH_TAC `(lab:num#(int#int#int)#bool) IN ns_labs_at c g z y` THEN SIMP_TAC[ns_labs_at; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_CORE_KMPHASE_ROT; COMPLEX_MUL_ASSOC]);;

(* The angular mean of a wave field with nonzero harmonics vanishes, for     *)
(* large first band.                                                         *)
let NS_PF_CORE_AMEAN_WAVE = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
    ns69_setup c g us
    ==> ns_eventually_g g
         (\g'. !(Hs:int->bool) a (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) z y.
                 FINITE Hs /\ ~(&0 IN Hs)
                 ==> ns_amean (ns_wave_field c g' us Hs a f) z y = vec 0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_eventually_g g (\g'. 1 <= ns69g_n0 g')` MP_TAC THENL
   [REWRITE_TAC[ns_eventually_g; NS_PF_LABELS_WITH_N0] THEN EXISTS_TAC `1` THEN REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CORE_KP_EVENTUALLY) THEN
  REWRITE_TAC[IMP_IMP] THEN DISCH_THEN(MP_TAC o MATCH_MP NS_PF_CYCLE_EVENTUALLY_AND) THEN
  MATCH_MP_TAC(REWRITE_RULE[IMP_CONJ] NS_PF_CYCLE_EVENTUALLY_MONO) THEN
  X_GEN_TAC `g':ns69geo` THEN REWRITE_TAC[] THEN STRIP_TAC THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_CORE_AMEAN_WAVE_AT THEN ASM_REWRITE_TAC[]);;

print_string "NS_PF_CORE_F5_LOADED\n";;

(* ========================================================================= *)
(* Fragment f6: chart transfer.  A mean class of the                         *)
(* band views (n >= n0) of one global lifted field makes the field smooth   *)
(* and Z^2-periodic in the torus slot on the chart region union ns_creg:    *)
(* this is the mean-field clause of ns_st_regular, so the regularity of an  *)
(* intermediate state follows from its class clauses.                        *)
(* ========================================================================= *)

(* Linear maps are smooth on open sets.                                      *)
let NS_PF_CORE_SM_LINEAR = prove
 (`!s (f:real^M->real^N). open s /\ linear f ==> smooth_map_on s f`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. x`; `f:real^M->real^N`] SMOOTH_MAP_ON_LINEAR_O) THEN
  ASM_REWRITE_TAC[SMOOTH_MAP_ON_ID; o_DEF; ETA_AX]);;

(* The band-n chart map of the lifted global space, inverse to the view.    *)
let NS_PF_CORE_CHARTMAP_SMOOTH = prove
 (`!h n k (s:real^(3,2)finite_sum->bool).
     open s
     ==> smooth_map_on s (\P. pastecart (ns_chart h n (fstcart P)) (ns_Jpow k (sndcart P)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\P:real^(3,2)finite_sum. pastecart (ns_chart h n (fstcart P)) (ns_Jpow k (sndcart P))) =
    (\P. (\P. pastecart (vector[(fstcart P)$1 * inv(sqrt(ns_bQ n));
                                (fstcart P)$2 * inv(ns_bQ n rpow ns_dexp h);
                                --((fstcart P)$3) * inv(ns_bQ n)]:real^3)
                        (ns_Jpow k (sndcart P))) P +
         pastecart (vector[&0; &0; inv(ns_bQ n)]:real^3) (vec 0:real^2))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; PASTECART_ADD; VECTOR_ADD_RID] THEN GEN_TAC THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[ns_chart; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT; real_div] THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
  MATCH_MP_TAC NS_PF_CORE_SM_LINEAR THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC LINEAR_PASTECART THEN CONJ_TAC THENL
   [REWRITE_TAC[linear; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT; FSTCART_ADD; FSTCART_CMUL] THEN
    REPEAT STRIP_TAC THEN CONV_TAC REAL_RING;
    SUBGOAL_THEN `(\P:real^(3,2)finite_sum. ns_Jpow k (sndcart P)) = ns_Jpow k o sndcart`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC LINEAR_COMPOSE THEN REWRITE_TAC[LINEAR_SNDCART; NS_PF_CLASSES_JPOW_LINEAR]]);;

let NS_PF_CORE_VIEW_CHARTMAP = prove
 (`!h n a (G:real^(3,2)finite_sum->real^N) P.
     ns_view h n a G (pastecart (ns_chart h n (fstcart P)) (ns_Jpow (ns_clev h n) (sndcart P))) =
     ns_bQ n rpow a % G P`,
  REWRITE_TAC[ns_view; FSTCART_PASTECART; SNDCART_PASTECART; NS_PF_LABELS_UNCHART;
              NS_PF_SB_JIPOW_JPOW; PASTECART_FST_SND]);;

let NS_PF_CORE_FROM_VIEW = prove
 (`!h n a (G:real^(3,2)finite_sum->real^N) P.
     G P = inv(ns_bQ n rpow a) %
           ns_view h n a G (pastecart (ns_chart h n (fstcart P)) (ns_Jpow (ns_clev h n) (sndcart P)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NS_PF_CORE_VIEW_CHARTMAP; VECTOR_MUL_ASSOC] THEN
  SUBGOAL_THEN `inv(ns_bQ n rpow a) * ns_bQ n rpow a = &1` (fun th -> REWRITE_TAC[th; VECTOR_MUL_LID]) THEN
  MATCH_MP_TAC REAL_MUL_LINV THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN
  SIMP_TAC[RPOW_POS_LT; NS_PF_LABELS_BQ_POS]);;

(* Every point of the chart region union lies in some band chart, n >= n0. *)
let NS_PF_CORE_CREG_COVER = prove
 (`!(c:ns69ctx) (g:ns69geo) (P:real^(3,2)finite_sum).
     ns69_fixed c /\ P IN ns_creg c g
     ==> ?n. ns69g_n0 g <= n /\ ns_chart (ns69_h c) n (fstcart P) IN ns_cdom (ns69_h c)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_creg; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  ABBREV_TAC `x = fstcart (P:real^(3,2)finite_sum)` THEN
  ABBREV_TAC `z0 = pastecart (vector[(x:real^3)$1; &0; x$2]:real^3) (lift(x$3)):real^(3,1)finite_sum` THEN
  SUBGOAL_THEN `ns_rr2 (z0:real^(3,1)finite_sum) = (x:real^3)$1 pow 2` ASSUME_TAC THENL
   [EXPAND_TAC "z0" THEN REWRITE_TAC[ns_rr2; FSTCART_PASTECART; VECTOR_3] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_mer (z0:real^(3,1)finite_sum) = x` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_mer] THEN ASM_SIMP_TAC[POW_2_SQRT; REAL_LT_IMP_LE] THEN
    EXPAND_TAC "z0" THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_3; LIFT_DROP; CART_EQ; DIMINDEX_3; FORALL_3];
    ALL_TAC] THEN
  SUBGOAL_THEN `drop(sndcart (z0:real^(3,1)finite_sum)) = (x:real^3)$3 /\
                ns_qq (ns69_h c) z0 = ns_q (ns69_h c) (x$2) (&1 - x$3)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "z0" THEN REWRITE_TAC[ns_qq; FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_3; LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_qq (ns69_h c) z0` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_QQ_POS THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?n. ns69g_n0 g <= n /\ ns_bQ n / &4 < ns_qq (ns69_h c) z0 /\ ns_qq (ns69_h c) z0 < &4 * ns_bQ n`
  STRIP_ASSUME_TAC THENL
   [ASM_CASES_TAC `ns_qq (ns69_h c) z0 < ns_bQ (ns69g_n0 g) / &2` THENL
     [MP_TAC(SPECL [`ns69_h c`; `ns69g_n0 g`; `z0:real^(3,1)finite_sum`] NS_PF_SB_COVER) THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN ASM_REAL_ARITH_TAC;
      EXISTS_TAC `ns69g_n0 g` THEN REWRITE_TAC[LE_REFL] THEN
      MP_TAC(SPEC `ns69g_n0 g` NS_PF_LABELS_BQ_POS) THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ns_chart (ns69_h c) n x = ns_chart (ns69_h c) n (ns_mer (z0:real^(3,1)finite_sum))`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_SB_CDOM_CHART] THEN ASM_SIMP_TAC[REAL_POW_LT]);;

let NS_PF_CORE_CHARTMAP_OPEN = prove
 (`!h n k (S:real^(3,2)finite_sum->bool).
     open S ==> open {P:real^(3,2)finite_sum | pastecart (ns_chart h n (fstcart P)) (ns_Jpow k (sndcart P)) IN S}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `P:real^(3,2)finite_sum` THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `k:num`; `(:real^(3,2)finite_sum)`] NS_PF_CORE_CHARTMAP_SMOOTH) THEN
  REWRITE_TAC[OPEN_UNIV] THEN DISCH_THEN(MP_TAC o MATCH_MP SMOOTH_MAP_ON_CONTINUOUS) THEN
  SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV]);;

(* The band-n chart region of the lifted global space.                      *)
let ns_pf_core_U = new_definition
 `ns_pf_core_U (c:ns69ctx) n =
    {P:real^(3,2)finite_sum | pastecart (ns_chart (ns69_h c) n (fstcart P))
                                        (ns_Jpow (ns_clev (ns69_h c) n) (sndcart P)) IN ns_ldom (ns69_h c)}`;;

let NS_PF_CORE_U_OPEN = prove
 (`!(c:ns69ctx) n. ns69_fixed c ==> open(ns_pf_core_U c n)`,
  REPEAT STRIP_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  REWRITE_TAC[ns_pf_core_U] THEN MATCH_MP_TAC NS_PF_CORE_CHARTMAP_OPEN THEN
  MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REWRITE_TAC[]);;

(* Chart transfer: a mean class of views of one global                       *)
(* field makes the field smooth and torus-periodic on the chart region.      *)
let NS_PF_CORE_MCLS_CREG = prove
 (`!(c:ns69ctx) (g:ns69geo) a alpha (G:real^(3,2)finite_sum->real^N).
     ns69_fixed c /\ ns_Mcls c (ns69g_n0 g) a alpha G
     ==> smooth_map_on (ns_creg c g) G /\
         (!p k. p IN ns_creg c g /\ ns_zvec k ==> G (ns_tshift k p) = G p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_Mcls; ns_mcls] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "views") (K ALL_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_creg c g SUBSET UNIONS {ns_pf_core_U c n | ns69g_n0 g <= n}` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_GSPEC] THEN X_GEN_TAC `P:real^(3,2)finite_sum` THEN
    DISCH_TAC THEN MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `P:real^(3,2)finite_sum`] NS_PF_CORE_CREG_COVER) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `n:num` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ns_pf_core_U; IN_ELIM_THM; ns_ldom; FSTCART_PASTECART];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `UNIONS {ns_pf_core_U c n | ns69g_n0 g <= n}` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LOCAL_EQ THEN CONJ_TAC THENL
     [MATCH_MP_TAC OPEN_UNIONS THEN REWRITE_TAC[FORALL_IN_GSPEC] THEN ASM_SIMP_TAC[NS_PF_CORE_U_OPEN];
      ALL_TAC] THEN
    X_GEN_TAC `P:real^(3,2)finite_sum` THEN REWRITE_TAC[IN_UNIONS; EXISTS_IN_GSPEC] THEN
    DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `ns_pf_core_U c n` THEN
    EXISTS_TAC `\P:real^(3,2)finite_sum. inv(ns_bQ n rpow a) %
                  ns_view (ns69_h c) n a (G:real^(3,2)finite_sum->real^N)
                          (pastecart (ns_chart (ns69_h c) n (fstcart P))
                                     (ns_Jpow (ns_clev (ns69_h c) n) (sndcart P)))` THEN
    ASM_SIMP_TAC[NS_PF_CORE_U_OPEN] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; IN_UNIONS; EXISTS_IN_GSPEC] THEN X_GEN_TAC `Q:real^(3,2)finite_sum` THEN
      DISCH_TAC THEN EXISTS_TAC `n:num` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_SIMP_TAC[NS_PF_CORE_U_OPEN] THEN
      MP_TAC(ISPECL [`ns_pf_core_U c n`; `ns_ldom (ns69_h c)`;
                     `\P:real^(3,2)finite_sum. pastecart (ns_chart (ns69_h c) n (fstcart P))
                                                         (ns_Jpow (ns_clev (ns69_h c) n) (sndcart P))`;
                     `ns_view (ns69_h c) n a (G:real^(3,2)finite_sum->real^N)`] SMOOTH_MAP_ON_COMPOSE_OPEN) THEN
      REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[NS_PF_CORE_U_OPEN] THEN
      ASM_SIMP_TAC[NS_PF_CORE_CHARTMAP_SMOOTH; NS_PF_CORE_U_OPEN] THEN
      REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ns_pf_core_U; IN_ELIM_THM] THEN SIMP_TAC[];
      REWRITE_TAC[GSYM NS_PF_CORE_FROM_VIEW]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`P:real^(3,2)finite_sum`; `k:real^2`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `P:real^(3,2)finite_sum`] NS_PF_CORE_CREG_COVER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `n:num` STRIP_ASSUME_TAC) THEN
  ONCE_REWRITE_TAC[SPECL [`ns69_h c`; `n:num`; `a:real`] NS_PF_CORE_FROM_VIEW] THEN AP_TERM_TAC THEN
  REWRITE_TAC[ns_tshift; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  MP_TAC(ISPEC `ns_clev (ns69_h c) n` NS_PF_CLASSES_JPOW_LINEAR) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP LINEAR_ADD th]) THEN
  USE_THEN "views" (MP_TAC o CONJUNCT1 o CONJUNCT2 o C MP (ASSUME `ns69g_n0 g <= n`) o SPEC `n:num`) THEN
  DISCH_THEN(MP_TAC o SPECL [`pastecart (ns_chart (ns69_h c) n (fstcart (P:real^(3,2)finite_sum)))
                                        (ns_Jpow (ns_clev (ns69_h c) n) (sndcart P))`;
                             `ns_Jpow (ns_clev (ns69_h c) n) k`]) THEN
  REWRITE_TAC[ns_tshift; FSTCART_PASTECART; SNDCART_PASTECART] THEN ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_ZVEC_JPOW; ns_ldom; IN_ELIM_THM; FSTCART_PASTECART]; SIMP_TAC[]]);;

(* Lowering the wave exponent for the actual envelope (truncation trick).   *)
let NS_PF_CORE_WCUT_ALPHA_LENV = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha beta (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     beta <= alpha /\ ns_wcls_cut c g (ns_lenv c g us) alpha a
     ==> ns_wcls_cut c g (ns_lenv c g us) beta a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`] NS_PF_CORE_PTR) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (K ALL_TAC) (LABEL_TAC "cut"))) THEN
  USE_THEN "cut" (fun th -> REWRITE_TAC[GSYM th]) THEN
  MATCH_MP_TAC NS_PF_CORE_WCLS_CUT_ALPHA THEN EXISTS_TAC `alpha:real` THEN ASM_REWRITE_TAC[] THEN
  USE_THEN "cut" (fun th -> ASM_REWRITE_TAC[th]));;

(* The regularity of an intermediate state (in the sense of ns_st_regular).  *)
let NS_PF_CORE_GSTATE_REGULAR = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 bw cE cEa cD Hs wpot wpr Psi vth pm.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     ns_pf_core_gstate c g us w0 bw cE cEa cD Hs wpot wpr Psi vth pm
     ==> ns_st_regular c g us Hs wpot wpr Psi vth pm`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_core_gstate] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  STRIP_TAC THEN REWRITE_TAC[ns_st_regular] THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CORE_WCUT_ALPHA_LENV THEN EXISTS_TAC `&1` THEN
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CORE_WCUT_ALPHA_LENV THEN EXISTS_TAC `&1` THEN
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_CORE_MCLS_CREG THEN ASM_MESON_TAC[]]);;

(* The same for a correction state of stage j.                              *)
let NS_PF_CORE_CSTATE_REGULAR = prove
 (`!(c:ns69ctx) (g:ns69geo) us w0 j Hs wpot wpr Psi vth pm.
     ns69_fixed c /\ 1 <= ns69g_n0 g /\
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
              ==> &0 < ns_lenv c g us lab v /\ ns_lenv c g us lab v <= &1) /\
     ns_cstate c g us w0 j Hs wpot wpr Psi vth pm
     ==> ns_st_regular c g us Hs wpot wpr Psi vth pm`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_cstate] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  STRIP_TAC THEN REWRITE_TAC[ns_st_regular] THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CORE_WCUT_ALPHA_LENV THEN EXISTS_TAC `&1` THEN
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CORE_WCUT_ALPHA_LENV THEN EXISTS_TAC `&1` THEN
    ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_CORE_MCLS_CREG THEN ASM_MESON_TAC[]]);;

(* The five step statements give NS_PF_CYCLE_CORE (assembled in              *)
(* ns_pf_cycle_run.ml).                                                      *)
let NS_PF_CORE_FROM_FIVE = prove
 (`(!(c:ns69ctx) (g:ns69geo) us.
      ns69_fixed c /\ ns69_setup c g us /\ ns_geo_mean c g
      ==> ns_eventually_g g (\g'. ns_pf_core_init c g' us)) /\
   (!(c:ns69ctx) (g:ns69geo) us.
      ns69_fixed c /\ ns69_setup c g us /\ ns_geo_mean c g
      ==> ns_eventually_g g (\g'. ns_pf_core_step1 c g' us)) /\
   (!(c:ns69ctx) (g:ns69geo) us.
      ns69_fixed c /\ ns69_setup c g us /\ ns_geo_mean c g
      ==> ns_eventually_g g (\g'. ns_pf_core_step2 c g' us)) /\
   (!(c:ns69ctx) (g:ns69geo) us.
      ns69_fixed c /\ ns69_setup c g us /\ ns_geo_mean c g
      ==> ns_eventually_g g (\g'. ns_pf_core_step3 c g' us)) /\
   (!(c:ns69ctx) (g:ns69geo) us.
      ns69_fixed c /\ ns69_setup c g us /\ ns_geo_mean c g
      ==> ns_eventually_g g (\g'. ns_pf_core_step4 c g' us))
   ==> !(c:ns69ctx) (g:ns69geo) us.
         ns69_fixed c /\ ns69_setup c g us /\ ns_geo_mean c g
         ==> ns_eventually_g g (\g'. ns_pf_cycle_core c g' us)`,
  STRIP_TAC THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CORE_FROM_EVENTUAL_STEPS THEN
  ASM_SIMP_TAC[]);;

print_string "NS_PF_CORE_F6_LOADED\n";;

