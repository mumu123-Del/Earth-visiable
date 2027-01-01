(* ========================================================================= *)
(* File ns_pf_wave_int.ml: the field-level Lemma 9.2 forms.                  *)
(* F1 = NS_PF_WAVE_MEANINT is in ns_pf_wave_int_f1.ml; the F2 definitions    *)
(* and the polar layer of F2 are in ns_pf_wave_int_f2a.ml (loaded below      *)
(* through ns_pf_wave_int_f2c.ml; it loads the F1 file).  This file proves   *)
(* F2 = NS_PF_WAVE_WWINT (two wave fields): the interaction minus its        *)
(* angular mean is EXACTLY the wave field of the pair transport              *)
(* coefficients summed over m1 + m2 = m (exactness chain below); the class   *)
(* and conjugate symmetry of these amplitudes are NS_PFWI_F2_CUTCLS and      *)
(* NS_PFWI_F2_CONJ of ns_pf_wave_int_f2c.ml.                                 *)
(* ========================================================================= *)

(* Clauses 1-2 of F2 (NS_PFWI_F2_CUTCLS, NS_PFWI_F2_CONJ) are in             *)
(* ns_pf_wave_int_f2c.ml (it loads ns_pf_wave_int_f2a.ml).                   *)
needs "src/ns_pf_wave_int_f2c.ml";;

prioritize_real();;

type_invention_error := true;;

(* ========================================================================= *)
(* Fragment f17: the angular mean of the interaction field off the axis     *)
(* (NS_PFWI_AMEAN_X): along the rotation orbit the cylindrical components   *)
(* of X are a trigonometric sum with integer frequencies                    *)
(* aint m1 + aint m2 (NS_PFWI_X_TRIG), whose mean keeps the zero-frequency  *)
(* pairs (NS_PFWI_TRIG_INT3).                                                *)
(* ========================================================================= *)

let NS_PFWI_AINT_INTEGER = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m1:int) (m2:int).
     integer(ns_pf_sb_aint c g us lab m1 + ns_pf_sb_aint c g us lab m2)`,
  SIMP_TAC[NS_PF_STATE_AINT_KAP; INTEGER_CLOSED; INTEGER_REAL_OF_INT]);;

let NS_PFWI_HAS_INTEGRAL_EQ_IMP = prove
 (`!(f:real^1->real^1) (g:real^1->real^1) (s:real^1->bool) (k:real^1).
     (!x. x IN s ==> f x = g x) ==> (f has_integral k) s ==> (g has_integral k) s`,
  MESON_TAC[HAS_INTEGRAL_EQ]);;

let NS_PFWI_AMEAN_X = prove
 (`!(c:ns69ctx) (g:ns69geo) us a1 a2 (Hs1:int->bool) (Hs2:int->bool)
    (wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (z:real^(3,1)finite_sum).
     ns69_setup c g us /\ 6 <= ns69g_n0 g /\ ns_pfwi_f2hyp c g us a1 a2 Hs1 Hs2 wpot1 wpot2 /\
     &0 < ns_rr2 z /\ z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)
     ==> !i. 1 <= i /\ i <= 3
             ==> ns_cylc (fstcart z)
                   (ns_amean (ns_pfwi_X c g us Hs1 Hs2 wpot1 wpot2) z (ns_yph (ns69_h c) (ns_mer z)))$i =
                 Re(vsum (ns_labs_at c g z (ns_yph (ns69_h c) (ns_mer z)))
                      (\lab. vsum Hs1 (\m1. vsum Hs2 (\m2.
                        if ns_pf_sb_aint c g us lab m1 + ns_pf_sb_aint c g us lab m2 = &0
                        then Cx(ns_bQ (ns_lband lab) rpow (--(&2 * ns_aexp (ns69_h c) + &1 / &2))) *
                             ns_pfwi_tt c g us lab m1 (ns_vamp c g us wpot1 lab m1) m2 (ns_vamp c g us wpot2 lab m2) i
                               (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))) *
                             (cexp(ii * Cx(ns_kmphase c g us lab m1 z (ns_yph (ns69_h c) (ns_mer z)))) *
                              cexp(ii * Cx(ns_kmphase c g us lab m2 z (ns_yph (ns69_h c) (ns_mer z)))))
                        else Cx(&0)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns_pfwi_f2hyp c g us a1 a2 Hs1 Hs2 wpot1 wpot2`) THEN
  REWRITE_TAC[ns_pfwi_f2hyp] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (ns_labs_at c g z (ns_yph (ns69_h c) (ns_mer z)))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_STATE_LABS_AT_FINITE THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 * pi` ASSUME_TAC THENL [MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
  (* the componentwise integrals *)
  SUBGOAL_THEN
   `!k. 1 <= k /\ k <= 3
        ==> ((\s:real^1. lift(ns_cylc (fstcart (ns_rot (cos(drop s)) (sin(drop s)) z))
                                (ns_pfwi_X c g us Hs1 Hs2 wpot1 wpot2 (ns_rot (cos(drop s)) (sin(drop s)) z)
                                   (ns_yph (ns69_h c) (ns_mer z)))$k))
             has_integral
             lift(&2 * pi *
                  Re(vsum (ns_labs_at c g z (ns_yph (ns69_h c) (ns_mer z)))
                      (\lab. vsum Hs1 (\m1. vsum Hs2 (\m2.
                        if ns_pf_sb_aint c g us lab m1 + ns_pf_sb_aint c g us lab m2 = &0
                        then Cx(ns_bQ (ns_lband lab) rpow (--(&2 * ns_aexp (ns69_h c) + &1 / &2))) *
                             ns_pfwi_tt c g us lab m1 (ns_vamp c g us wpot1 lab m1) m2 (ns_vamp c g us wpot2 lab m2) k
                               (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))) *
                             (cexp(ii * Cx(ns_kmphase c g us lab m1 z (ns_yph (ns69_h c) (ns_mer z)))) *
                              cexp(ii * Cx(ns_kmphase c g us lab m2 z (ns_yph (ns69_h c) (ns_mer z)))))
                        else Cx(&0)))))))
            (interval[lift(&0),lift(&2 * pi)])`
  ASSUME_TAC THENL
   [X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL
     [`ns_labs_at c g z (ns_yph (ns69_h c) (ns_mer z))`; `Hs1:int->bool`; `Hs2:int->bool`;
      `\lab (m1:int) (m2:int).
         Cx(ns_bQ (ns_lband lab) rpow (--(&2 * ns_aexp (ns69_h c) + &1 / &2))) *
         ns_pfwi_tt c g us lab m1 (ns_vamp c g us wpot1 lab m1) m2 (ns_vamp c g us wpot2 lab m2) k
           (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))) *
         (cexp(ii * Cx(ns_kmphase c g us lab m1 z (ns_yph (ns69_h c) (ns_mer z)))) *
          cexp(ii * Cx(ns_kmphase c g us lab m2 z (ns_yph (ns69_h c) (ns_mer z)))))`;
      `\lab (m1:int) (m2:int). ns_pf_sb_aint c g us lab m1 + ns_pf_sb_aint c g us lab m2`]
     NS_PFWI_TRIG_INT3) THEN
    ASM_REWRITE_TAC[NS_PFWI_AINT_INTEGER] THEN
    MATCH_MP_TAC NS_PFWI_HAS_INTEGRAL_EQ_IMP THEN
    X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM RE_CX] THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `a1:real`; `a2:real`; `Hs1:int->bool`; `Hs2:int->bool`;
                   `wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                   `wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                   `z:real^(3,1)finite_sum`; `drop(s:real^1)`] NS_PFWI_X_TRIG) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN SUBST1_TAC THEN REFL_TAC;
    ALL_TAC] THEN
  (* the vector integral *)
  ABBREV_TAC
   `VV = (lambda k. &2 * pi *
                  Re(vsum (ns_labs_at c g z (ns_yph (ns69_h c) (ns_mer z)))
                      (\lab. vsum Hs1 (\m1. vsum Hs2 (\m2.
                        if ns_pf_sb_aint c g us lab m1 + ns_pf_sb_aint c g us lab m2 = &0
                        then Cx(ns_bQ (ns_lband lab) rpow (--(&2 * ns_aexp (ns69_h c) + &1 / &2))) *
                             ns_pfwi_tt c g us lab m1 (ns_vamp c g us wpot1 lab m1) m2 (ns_vamp c g us wpot2 lab m2) k
                               (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))) *
                             (cexp(ii * Cx(ns_kmphase c g us lab m1 z (ns_yph (ns69_h c) (ns_mer z)))) *
                              cexp(ii * Cx(ns_kmphase c g us lab m2 z (ns_yph (ns69_h c) (ns_mer z)))))
                        else Cx(&0)))))):real^3` THEN
  SUBGOAL_THEN
   `integral (interval[lift(&0),lift(&2 * pi)])
      (\s:real^1. ns_cylc (fstcart (ns_rot (cos(drop s)) (sin(drop s)) z))
                    (ns_pfwi_X c g us Hs1 Hs2 wpot1 wpot2 (ns_rot (cos(drop s)) (sin(drop s)) z)
                       (ns_yph (ns69_h c) (ns_mer z)))) = VV`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRAL_UNIQUE THEN ONCE_REWRITE_TAC[HAS_INTEGRAL_COMPONENTWISE] THEN
    REWRITE_TAC[DIMINDEX_3] THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) && is_var(rhs(concl th)) &&
                                                     fst(dest_var(rhs(concl th))) = "VV")) THEN
    ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_3];
    ALL_TAC] THEN
  REWRITE_TAC[ns_amean] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < (fstcart (z:real^(3,1)finite_sum))$1 pow 2 + (fstcart z)$2 pow 2` ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < ns_rr2 (z:real^(3,1)finite_sum)` THEN REWRITE_TAC[ns_rr2]; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PFWI_CYLC_CYL2CART; VECTOR_MUL_COMPONENT] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> is_eq(concl th) && is_var(rhs(concl th)) &&
                                                   fst(dest_var(rhs(concl th))) = "VV" &&
                                                   is_comb(lhs(concl th)) &&
                                                   (try fst(dest_const(rator(lhs(concl th)))) = "lambda"
                                                    with Failure _ -> false))) THEN
  ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_3] THEN
  UNDISCH_TAC `&0 < &2 * pi` THEN CONV_TAC REAL_FIELD);;

print_string "NS_PFWI_F17A_LOADED\n";;

(* ------------------------------------------------------------------------- *)
(* The F2 remainder off the axis.  Regrouping the pair sums by m = m1 + m2   *)
(* (NS_PFWI_REGROUP, NS_PFWI_PAIR_SPLIT), the cylindrical components of a   *)
(* wave field (NS_PFWI_WF_CYLC), and the comparison of the three pieces      *)
(* X - mean(X) - WF' in cylindrical components (NS_PFWI_F2REM_OFF).          *)
(* ------------------------------------------------------------------------- *)

let NS_PFWI_REGROUP = prove
 (`!(H1:int->bool) (H2:int->bool) (S:int->bool) (f:int->int->int->complex).
     FINITE H1 /\ FINITE H2 /\ FINITE S
     ==> vsum S (\m. vsum H1 (\m1. vsum H2 (\m2. if m1 + m2 = m then f m1 m2 m else Cx(&0)))) =
         vsum H1 (\m1. vsum H2 (\m2. if (m1 + m2) IN S then f m1 m2 (m1 + m2) else Cx(&0)))`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `vsum H1 (\m1. vsum S (\m. vsum H2 (\m2. if m1 + m2 = m then (f:int->int->int->complex) m1 m2 m
                                              else Cx(&0))))` THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`\(m:int) (m1:int). vsum H2 (\m2. if m1 + m2 = m then (f:int->int->int->complex) m1 m2 m
                                                       else Cx(&0))`;
                   `S:int->bool`; `H1:int->bool`] VSUM_SWAP) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `m1:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`\(m:int) (m2:int). if m1 + m2 = m then (f:int->int->int->complex) m1 m2 m else Cx(&0)`;
                 `S:int->bool`; `H2:int->bool`] VSUM_SWAP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `m2:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  TRANS_TAC EQ_TRANS
   `vsum S (\m:int. if m = m1 + m2 then (f:int->int->int->complex) m1 m2 (m1 + m2) else vec 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `m:int` THEN DISCH_TAC THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
    SUBGOAL_THEN `((m1:int) + m2 = m) <=> (m = m1 + m2)` SUBST1_TAC THENL [MESON_TAC[]; ALL_TAC] THEN
    COND_CASES_TAC THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[VSUM_DELTA] THEN REWRITE_TAC[COMPLEX_VEC_0]]);;

let NS_PFWI_H12_FINITE = prove
 (`!(Hs1:int->bool) (Hs2:int->bool). FINITE Hs1 /\ FINITE Hs2 ==> FINITE (ns_pfwi_h12 Hs1 Hs2)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `IMAGE (\q:int#int. FST q + SND q) (Hs1 CROSS Hs2)` THEN
  ASM_SIMP_TAC[FINITE_IMAGE; FINITE_CROSS] THEN
  REWRITE_TAC[ns_pfwi_h12; SUBSET; IN_ELIM_THM; IN_IMAGE; IN_CROSS; EXISTS_PAIR_THM] THEN
  MESON_TAC[]);;

let NS_PFWI_PAIR_SPLIT = prove
 (`!(H1:int->bool) (H2:int->bool) kap (q:complex) (cc:int->int->complex) (b:int->int->complex)
    (e:int->complex).
     FINITE H1 /\ FINITE H2 /\ ~(kap = &0) /\
     (!m1 m2. m1 IN H1 /\ m2 IN H2 ==> cc m1 m2 = q * b m1 m2 * e (m1 + m2))
     ==> vsum H1 (\m1. vsum H2 (\m2. cc m1 m2)) =
         vsum H1 (\m1. vsum H2 (\m2. if real_of_int m1 * kap + real_of_int m2 * kap = &0
                                     then cc m1 m2 else Cx(&0))) +
         q * vsum (ns_pfwi_h12 H1 H2)
               (\m. vsum H1 (\m1. vsum H2 (\m2. if m1 + m2 = m then b m1 m2 else Cx(&0))) * e m)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `FINITE (ns_pfwi_h12 (H1:int->bool) H2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PFWI_H12_FINITE]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m. vsum H1 (\m1. vsum H2 (\m2. if m1 + m2 = m then (b:int->int->complex) m1 m2 else Cx(&0))) *
        (e:int->complex) m =
        vsum H1 (\m1. vsum H2 (\m2. if m1 + m2 = m then b m1 m2 * e m else Cx(&0)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN ASM_SIMP_TAC[GSYM VSUM_COMPLEX_RMUL] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `m1:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `m2:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_MUL_LZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`H1:int->bool`; `H2:int->bool`; `ns_pfwi_h12 (H1:int->bool) H2`;
                 `\(m1:int) (m2:int) (m:int). (b:int->int->complex) m1 m2 * (e:int->complex) m`]
         NS_PFWI_REGROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; GSYM VSUM_ADD] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `m1:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `m2:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `(real_of_int m1 * kap + real_of_int m2 * kap = &0 <=> m1 + m2 = &0) /\
                ((m1 + m2) IN ns_pfwi_h12 H1 H2 <=> ~(m1 + m2 = &0))` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[GSYM REAL_ADD_RDISTRIB; REAL_ENTIRE] THEN ASM_REWRITE_TAC[] THEN
      REWRITE_TAC[int_eq; int_add_th; int_of_num_th];
      REWRITE_TAC[ns_pfwi_h12; IN_ELIM_THM] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN ASM_CASES_TAC `(m1:int) + m2 = &0` THEN
  ASM_SIMP_TAC[COMPLEX_MUL_RZERO; COMPLEX_ADD_RID; COMPLEX_ADD_LID]);;

let NS_PFWI_ROT_ID = prove
 (`!z:real^(3,1)finite_sum. ns_rot (cos(&0)) (sin(&0)) z = z`,
  GEN_TAC THEN REWRITE_TAC[COS_0; SIN_0; ns_rot] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM PASTECART_FST_SND] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN REAL_ARITH_TAC);;

let NS_PFWI_CYLC_ZERO = prove
 (`!(x:real^3) (u:real^3).
     &0 < x$1 pow 2 + x$2 pow 2 /\ (!i. 1 <= i /\ i <= 3 ==> ns_cylc x u$i = &0) ==> u = vec 0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_cylc x (u:real^3) = vec 0` ASSUME_TAC THENL
   [ASM_SIMP_TAC[CART_EQ; DIMINDEX_3; VEC_COMPONENT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`x:real^3`; `u:real^3`] NS_PF_STATE_AM_CYL2CART_CYLC) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  REWRITE_TAC[ns_cyl2cart; VEC_COMPONENT; VECTOR_MUL_LZERO; VECTOR_ADD_LID]);;

let NS_PFWI_CX_RE = prove
 (`!a b. Cx a = b ==> a = Re b`,
  MESON_TAC[RE_CX]);;

let NS_PFWI_KMPHASE_ADD = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m1:int) (m2:int) (z:real^(3,1)finite_sum) (y:real^2).
     ns_kmphase c g us lab m1 z y + ns_kmphase c g us lab m2 z y = ns_kmphase c g us lab (m1 + m2) z y`,
  REWRITE_TAC[ns_kmphase; int_add_th] THEN REAL_ARITH_TAC);;

(* The cylindrical components of a wave field at an off-axis point.          *)
let NS_PFWI_WF_CYLC = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) a
    (f:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (z:real^(3,1)finite_sum) (y:real^2) i.
     FINITE (ns_labs_at c g z y) /\ FINITE Hs /\ &0 < ns_rr2 z /\ 1 <= i /\ i <= 3
     ==> ns_cylc (fstcart z) (ns_wave_field c g us Hs a f z y)$i =
         sum (ns_labs_at c g z y)
           (\lab. ns_bQ (ns_lband lab) rpow (--a) *
                  sum Hs (\m. Re(f lab m i (ns_lpt2 (ns69_h c) (ns_lband lab) z y) *
                                 cexp(ii * Cx(ns_kmphase c g us lab m z y)))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (fstcart (z:real^(3,1)finite_sum))$1 pow 2 + (fstcart z)$2 pow 2` ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < ns_rr2 (z:real^(3,1)finite_sum)` THEN REWRITE_TAC[ns_rr2]; ALL_TAC] THEN
  MP_TAC(SPEC `fstcart(z:real^(3,1)finite_sum)` NS_PF_STATE_AM_CYLC_LINEAR) THEN DISCH_TAC THEN
  REWRITE_TAC[ns_wave_field] THEN
  ASM_SIMP_TAC[LINEAR_VSUM; o_DEF; LINEAR_CMUL] THEN
  ASM_SIMP_TAC[VSUM_COMPONENT; VECTOR_MUL_COMPONENT; DIMINDEX_3] THEN
  REWRITE_TAC[ns_wave_term] THEN ASM_SIMP_TAC[NS_PFWI_CYLC_CYL2CART] THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_3]);;

print_string "NS_PFWI_F17B_LOADED\n";;

(* The F2 remainder at an off-axis point of the local domain.               *)
let NS_PFWI_F2REM_OFF = prove
 (`!(c:ns69ctx) (g:ns69geo) us a1 a2 (Hs1:int->bool) (Hs2:int->bool)
    (wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (z:real^(3,1)finite_sum).
     ns69_setup c g us /\ 6 <= ns69g_n0 g /\ ns_pfwi_f2hyp c g us a1 a2 Hs1 Hs2 wpot1 wpot2 /\
     &0 < ns_rr2 z /\ z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)
     ==> ns_pfwi_f2rem c g us Hs1 Hs2 wpot1 wpot2 z = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns_pfwi_f2hyp c g us a1 a2 Hs1 Hs2 wpot1 wpot2`) THEN
  REWRITE_TAC[ns_pfwi_f2hyp] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (ns_labs_at c g z (ns_yph (ns69_h c) (ns_mer z)))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_STATE_LABS_AT_FINITE THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `FINITE (ns_pfwi_h12 Hs1 Hs2)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PFWI_H12_FINITE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ns_pfwi_f2rem; ns_phys] THEN
  MATCH_MP_TAC NS_PFWI_CYLC_ZERO THEN EXISTS_TAC `fstcart(z:real^(3,1)finite_sum)` THEN
  CONJ_TAC THENL [UNDISCH_TAC `&0 < ns_rr2 (z:real^(3,1)finite_sum)` THEN REWRITE_TAC[ns_rr2]; ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  SIMP_TAC[NS_PF_STATE_AM_CYLC_LINEAR; LINEAR_SUB; VECTOR_SUB_COMPONENT] THEN
  (* the angular mean *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `a1:real`; `a2:real`; `Hs1:int->bool`; `Hs2:int->bool`;
                 `wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `z:real^(3,1)finite_sum`] NS_PFWI_AMEAN_X) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN SUBST1_TAC THEN
  (* the interaction at the point (angle 0 of the orbit) *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `a1:real`; `a2:real`; `Hs1:int->bool`; `Hs2:int->bool`;
                 `wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `z:real^(3,1)finite_sum`; `&0`] NS_PFWI_X_TRIG) THEN
  ASM_REWRITE_TAC[NS_PFWI_ROT_ID; REAL_MUL_RZERO; COMPLEX_MUL_RZERO; CEXP_0; COMPLEX_MUL_RID] THEN
  DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP NS_PFWI_CX_RE) THEN
  (* the wave field of the F2 amplitudes *)
  ASM_SIMP_TAC[NS_PFWI_WF_CYLC] THEN
  SUBGOAL_THEN
   `sum (ns_labs_at c g z (ns_yph (ns69_h c) (ns_mer z)))
      (\lab. ns_bQ (ns_lband lab) rpow (--(&2 * ns_aexp (ns69_h c) + &1 / &2)) *
             sum (ns_pfwi_h12 Hs1 Hs2)
               (\m. Re(ns_pfwi_f2x c g us Hs1 Hs2 wpot1 wpot2 lab m i
                         (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))) *
                       cexp(ii * Cx(ns_kmphase c g us lab m z (ns_yph (ns69_h c) (ns_mer z))))))) =
    Re(vsum (ns_labs_at c g z (ns_yph (ns69_h c) (ns_mer z)))
      (\lab. Cx(ns_bQ (ns_lband lab) rpow (--(&2 * ns_aexp (ns69_h c) + &1 / &2))) *
             vsum (ns_pfwi_h12 Hs1 Hs2)
               (\m. ns_pfwi_f2x c g us Hs1 Hs2 wpot1 wpot2 lab m i
                      (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))) *
                    cexp(ii * Cx(ns_kmphase c g us lab m z (ns_yph (ns69_h c) (ns_mer z)))))))`
  SUBST1_TAC THENL [ASM_SIMP_TAC[RE_VSUM; RE_MUL_CX]; ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b + c ==> a - b - c = &0`) THEN
  REWRITE_TAC[GSYM RE_ADD] THEN AP_TERM_TAC THEN
  ASM_SIMP_TAC[GSYM VSUM_ADD] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `lab IN ns_labels c g /\
                ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z)) IN ns_ldom (ns69_h c)`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `lab IN ns_labs_at c g z (ns_yph (ns69_h c) (ns_mer z))` THEN
    REWRITE_TAC[ns_labs_at; IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_EDOM_LDOM) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum (ns_pfwi_h12 Hs1 Hs2)
      (\m. ns_pfwi_f2x c g us Hs1 Hs2 wpot1 wpot2 lab m i
             (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))) *
           cexp(ii * Cx(ns_kmphase c g us lab m z (ns_yph (ns69_h c) (ns_mer z))))) =
    vsum (ns_pfwi_h12 Hs1 Hs2)
      (\m. vsum Hs1 (\m1. vsum Hs2 (\m2. if m1 + m2 = m
             then ns_pfwi_tt c g us lab m1 (ns_vamp c g us wpot1 lab m1) m2 (ns_vamp c g us wpot2 lab m2) i
                    (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z)))
             else Cx(&0))) *
           cexp(ii * Cx(ns_kmphase c g us lab m z (ns_yph (ns69_h c) (ns_mer z)))))`
  SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `m:int` THEN DISCH_TAC THEN
    ASM_REWRITE_TAC[ns_pfwi_f2x; ns_pfwi_f2];
    ALL_TAC] THEN
  REWRITE_TAC[NS_PF_STATE_AINT_KAP] THEN
  MATCH_MP_TAC NS_PFWI_PAIR_SPLIT THEN ASM_REWRITE_TAC[NS_PF_STATE_AINT_KAP] THEN
  MAP_EVERY X_GEN_TAC [`m1:int`; `m2:int`] THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM NS_PFWI_KMPHASE_ADD; CX_ADD; COMPLEX_ADD_LDISTRIB; CEXP_ADD]);;

print_string "NS_PFWI_F17C_LOADED\n";;

(* ========================================================================= *)
(* Fragment f18: the F2 remainder on the axis (the wave velocities vanish   *)
(* near the axis, so X vanishes there, the angular mean of X at an axis     *)
(* point is the mean of the constant 0, and no label is active), and the    *)
(* exact identity NS_PFWI_F2_EXACT on the whole local domain.               *)
(* ========================================================================= *)

let NS_PFWI_W_AXIS = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool) a0
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (z:real^(3,1)finite_sum).
     ns69_fixed c /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) a0 (\lab. wpot lab m i)) /\
     ns_rr2 z = &0 /\ z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)
     ==> (!y. ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs wpot) z y = vec 0) /\
         (!j y. ns_gpartial (ns69_h c) j (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs wpot)) z y = vec 0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  ABBREV_TAC `s = {w:real^(3,1)finite_sum | w IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2) /\
                                           ns_XX (ns69_h c) w < ns69_Xa c}` THEN
  SUBGOAL_THEN `open (s:real^(3,1)finite_sum->bool) /\ z IN s` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_DOM_XLT; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[ns_XX; real_div; REAL_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w y. w IN s ==> ns_wave_pot c g us Hs wpot w y = vec 0` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM; ns_local_domain] THEN STRIP_TAC THEN
    REWRITE_TAC[ns_wave_pot] THEN MATCH_MP_TAC NS_PF_SB_WAVE_FIELD_ZERO THEN
    MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `a0:real`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w y. w IN s ==> ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs wpot) w y = vec 0` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ns69_h c`; `ns_wave_pot c g us Hs wpot`; `\x:real^(3,1)finite_sum. vec 0:real^3`;
                   `s:real^(3,1)finite_sum->bool`; `w:real^(3,1)finite_sum`; `y:real^2`] NS_PF_SB_GCURL_LOCAL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[ns_curl; PARTIAL_DERIVATIVE_CONST; VEC_COMPONENT; REAL_SUB_REFL] THEN
    SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VEC_COMPONENT];
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs wpot)`;
                 `\x:real^(3,1)finite_sum. vec 0:real^3`;
                 `s:real^(3,1)finite_sum->bool`; `z:real^(3,1)finite_sum`; `y:real^2`; `j:num`]
                NS_PF_SB_GPARTIAL_LOCAL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[PARTIAL_DERIVATIVE_CONST]]);;

let NS_PFWI_CYLC_0 = prove
 (`!x:real^3. ns_cylc x (vec 0) = vec 0`,
  GEN_TAC THEN MP_TAC(ISPEC `ns_cylc (x:real^3)` LINEAR_0) THEN REWRITE_TAC[NS_PF_STATE_AM_CYLC_LINEAR]);;

let NS_PFWI_CYL2CART_0 = prove
 (`!x:real^3. ns_cyl2cart x (vec 0) = vec 0`,
  REWRITE_TAC[ns_cyl2cart; VEC_COMPONENT; VECTOR_MUL_LZERO; VECTOR_ADD_LID]);;

(* The F2 remainder on the axis.                                             *)
let NS_PFWI_F2REM_AXIS = prove
 (`!(c:ns69ctx) (g:ns69geo) us a1 a2 (Hs1:int->bool) (Hs2:int->bool)
    (wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (z:real^(3,1)finite_sum).
     ns69_fixed c /\ ns_pfwi_f2hyp c g us a1 a2 Hs1 Hs2 wpot1 wpot2 /\
     ns_rr2 z = &0 /\ z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)
     ==> ns_pfwi_f2rem c g us Hs1 Hs2 wpot1 wpot2 z = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `ns_pfwi_f2hyp c g us a1 a2 Hs1 Hs2 wpot1 wpot2` THEN
  REWRITE_TAC[ns_pfwi_f2hyp] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs1:int->bool`; `a1 + &1 / &2`;
                 `wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `z:real^(3,1)finite_sum`] NS_PFWI_W_AXIS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs2:int->bool`; `a2 + &1 / &2`;
                 `wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `z:real^(3,1)finite_sum`] NS_PFWI_W_AXIS) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `!y. ns_pfwi_X c g us Hs1 Hs2 wpot1 wpot2 z y = vec 0` ASSUME_TAC THENL
   [GEN_TAC THEN ASM_REWRITE_TAC[ns_pfwi_X; VEC_COMPONENT; VECTOR_MUL_LZERO; VSUM_0; VECTOR_ADD_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `(fstcart (z:real^(3,1)finite_sum))$1 pow 2 + (fstcart z)$2 pow 2 = &0` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_rr2 (z:real^(3,1)finite_sum) = &0` THEN REWRITE_TAC[ns_rr2]; ALL_TAC] THEN
  REWRITE_TAC[ns_pfwi_f2rem; ns_phys; ns_amean; ns_wave_field] THEN
  ASM_SIMP_TAC[NS_PF_STATE_AM_ROT_AXIS; NS_PFWI_CYLC_0; INTEGRAL_0; VECTOR_MUL_RZERO; NS_PFWI_CYL2CART_0;
               NS_PF_CORE_LABS_AT_AXIS; VSUM_CLAUSES; VECTOR_SUB_REFL]);;

(* D: the exact identity on the local domain.                                *)
let NS_PFWI_F2_EXACT = prove
 (`!(c:ns69ctx) (g:ns69geo) us a1 a2 (Hs1:int->bool) (Hs2:int->bool)
    (wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex).
     ns69_setup c g us /\ 6 <= ns69g_n0 g /\ ns_pfwi_f2hyp c g us a1 a2 Hs1 Hs2 wpot1 wpot2
     ==> !z. z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)
             ==> ns_pfwi_f2rem c g us Hs1 Hs2 wpot1 wpot2 z = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  ASM_CASES_TAC `ns_rr2 (z:real^(3,1)finite_sum) = &0` THENL
   [MATCH_MP_TAC NS_PFWI_F2REM_AXIS THEN MAP_EVERY EXISTS_TAC [`a1:real`; `a2:real`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ns69_setup];
    MATCH_MP_TAC NS_PFWI_F2REM_OFF THEN MAP_EVERY EXISTS_TAC [`a1:real`; `a2:real`] THEN
    ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `z:real^(3,1)finite_sum` NS_PF_SB_RR2_POS) THEN ASM_REAL_ARITH_TAC]);;

print_string "NS_PFWI_F18_LOADED\n";;

(* ========================================================================= *)
(* Fragment f19: the skeleton of F2.  NS_PFWI_F2_CLASS (the amplitude class, *)
(* eventually in n0, from NS_PFWI_F2_CUTCLS with the normal context, the     *)
(* label constant bound and lambda0 > 0, all eventual), NS_PFWI_F2_CONJ and   *)
(* NS_PFWI_F2_EXACT give NS_PF_WAVE_WWINT.                                   *)
(* ========================================================================= *)

let NS_PFWI_F2_CLASS = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
    ns69_setup c g us
    ==> ns_eventually_g g
         (\g'. !a1 a2 (Hs1:int->bool) (Hs2:int->bool)
                (wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
                (wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex).
                 ns_pfwi_f2hyp c g' us a1 a2 Hs1 Hs2 wpot1 wpot2
                 ==> !m i. m IN ns_pfwi_h12 Hs1 Hs2 /\ 1 <= i /\ i <= 3
                           ==> ns_wcls_cut c g' (ns_lenv c g' us) (a1 + a2 - ns_kap)
                                 (\lab. ns_pfwi_f2x c g' us Hs1 Hs2 wpot1 wpot2 lab m i))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_COV_NCTX_EVENTUALLY) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_PHASE_LABEL_CONST_BOUNDS) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CORE_LLAM0_EVENTUALLY) THEN
  REWRITE_TAC[ns_eventually_g] THEN
  DISCH_THEN(X_CHOOSE_TAC `N3:num`) THEN DISCH_THEN(X_CHOOSE_TAC `N1:num`) THEN
  DISCH_THEN(X_CHOOSE_TAC `N2:num`) THEN
  EXISTS_TAC `N1 + N2 + N3 + ns69g_n0 g + 8` THEN X_GEN_TAC `n1:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n1:num`) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n1:num`) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n1:num`) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `g' = ns69g_with_n0 g n1` THEN
  DISCH_TAC THEN DISCH_THEN(X_CHOOSE_TAC `Cl:real`) THEN DISCH_THEN(X_CHOOSE_TAC `c0:real`) THEN
  SUBGOAL_THEN `ns69_setup c g' us /\ ns69g_n0 g' = n1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "g'" THEN REWRITE_TAC[NS_PF_LABELS_WITH_N0; ns69_setup] THEN
    UNDISCH_TAC `ns69_setup c g us` THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MATCH_MP_TAC NS_PF_LABELS_GEO_BASE_MONO; MATCH_MP_TAC NS_PF_LABELS_SLOT_MONO] THEN
    CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PFWI_F2_CUTCLS THEN
  MAP_EVERY EXISTS_TAC [`c0:real`; `Cl:real`] THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [ASM_ARITH_TAC;
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o check (fun th -> is_forall(concl th) &&
       can (find_term ((=) `ns_lx0`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC]);;

(* F2: NS_PF_WAVE_WWINT.                                                     *)
let NS_PF_WAVE_WWINT = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
    ns69_setup c g us
    ==> ns_eventually_g g
         (\g'. !a1 a2 (Hs1:int->bool) (Hs2:int->bool)
                (wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
                (wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex).
                 FINITE Hs1 /\ ~(&0 IN Hs1) /\ (!m. m IN Hs1 ==> --m IN Hs1) /\
                 FINITE Hs2 /\ ~(&0 IN Hs2) /\ (!m. m IN Hs2 ==> --m IN Hs2) /\
                 (!m i. m IN Hs1 /\ 1 <= i /\ i <= 3
                        ==> ns_wcls_cut c g' (ns_lenv c g' us) (a1 + &1 / &2) (\lab. wpot1 lab m i) /\
                            ns_wcls_cut c g' (ns_lenv c g' us) a1 (\lab. ns_vamp c g' us wpot1 lab m i)) /\
                 (!m i. m IN Hs2 /\ 1 <= i /\ i <= 3
                        ==> ns_wcls_cut c g' (ns_lenv c g' us) (a2 + &1 / &2) (\lab. wpot2 lab m i) /\
                            ns_wcls_cut c g' (ns_lenv c g' us) a2 (\lab. ns_vamp c g' us wpot2 lab m i)) /\
                 (!lab m i p. wpot1 lab (--m) i p = cnj(wpot1 lab m i p)) /\
                 (!lab m i p. wpot2 lab (--m) i p = cnj(wpot2 lab m i p))
                 ==> let h = ns69_h c in
                     let W1 = ns_gcurl h (ns_wave_pot c g' us Hs1 wpot1) and
                         W2 = ns_gcurl h (ns_wave_pot c g' us Hs2 wpot2) in
                     let X = \z y. vsum(1..3) (\j. W1 z y$j % ns_gpartial h j W2 z y) +
                                   vsum(1..3) (\j. W2 z y$j % ns_gpartial h j W1 z y) in
                     let Hs12 = {m:int | ?m1 m2. m1 IN Hs1 /\ m2 IN Hs2 /\ m = m1 + m2 /\ ~(m = &0)} in
                     ?f':num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex.
                       (!m i. m IN Hs12 /\ 1 <= i /\ i <= 3
                              ==> ns_wcls_cut c g' (ns_lenv c g' us) (a1 + a2 - ns_kap) (\lab. f' lab m i)) /\
                       (!lab m i p. f' lab (--m) i p = cnj(f' lab m i p)) /\
                       (!l N. ALL (\i. 1 <= i /\ i <= 4) l
                              ==> ?C. !z. z IN ns_local_domain h (ns_bQ (ns69g_n0 g') / &2)
                                          ==> norm(iterated_partial l
                                                (ns_phys h (\z y. X z y - ns_amean X z y -
                                                                 ns_wave_field c g' us Hs12
                                                                   (&2 * ns_aexp h + &1 / &2) f' z y))
                                                z)
                                              <= C * ns_qq h z pow N) /\
                       smooth_map_on (ns_local_domain h (ns_bQ (ns69g_n0 g') / &2))
                                     (ns_phys h (\z y. X z y - ns_amean X z y -
                                                                 ns_wave_field c g' us Hs12
                                                                   (&2 * ns_aexp h + &1 / &2) f' z y)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PFWI_F2_CLASS) THEN
  REWRITE_TAC[ns_eventually_g] THEN DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  EXISTS_TAC `N + ns69g_n0 g + 8` THEN X_GEN_TAC `n1:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n1:num`) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `g' = ns69g_with_n0 g n1` THEN DISCH_THEN(LABEL_TAC "cls") THEN
  SUBGOAL_THEN `ns69_setup c g' us /\ ns69g_n0 g' = n1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "g'" THEN REWRITE_TAC[NS_PF_LABELS_WITH_N0; ns69_setup] THEN
    UNDISCH_TAC `ns69_setup c g us` THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MATCH_MP_TAC NS_PF_LABELS_GEO_BASE_MONO; MATCH_MP_TAC NS_PF_LABELS_SLOT_MONO] THEN
    CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns69_fixed c /\ 8 <= ns69g_n0 g'` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [ASM_MESON_TAC[ns69_setup]; ASM_ARITH_TAC]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `ns_pfwi_f2hyp c g' us a1 a2 Hs1 Hs2 wpot1 wpot2` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_pfwi_f2hyp]; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  EXISTS_TAC `\lab m i p. ns_pfwi_f2x c g' us Hs1 Hs2 wpot1 wpot2 lab m i p` THEN
  REWRITE_TAC[] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g':ns69geo`; `us:real`; `a1:real`; `a2:real`; `Hs1:int->bool`; `Hs2:int->bool`;
                `wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`] NS_PFWI_F2_EXACT) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns_bQ (ns69g_n0 g') / &2`; `ns_pfwi_f2rem c g' us Hs1 Hs2 wpot1 wpot2`]
                NS_PFWI_ZERO_FLAT) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_pfwi_f2rem; ns_pfwi_X; ns_pfwi_h12] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THENL
   [USE_THEN "cls" (fun th -> MP_TAC(MP (SPECL [`a1:real`; `a2:real`; `Hs1:int->bool`; `Hs2:int->bool`;
                                    `wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                                    `wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`] th)
                                    (ASSUME `ns_pfwi_f2hyp c g' us a1 a2 Hs1 Hs2 wpot1 wpot2`))) THEN
    REWRITE_TAC[ns_pfwi_h12; ETA_AX];
    MATCH_MP_TAC NS_PFWI_F2_CONJ THEN MAP_EVERY EXISTS_TAC [`a1:real`; `a2:real`] THEN ASM_REWRITE_TAC[]]);;

print_string "NS_PFWI_F19_LOADED\n";;

