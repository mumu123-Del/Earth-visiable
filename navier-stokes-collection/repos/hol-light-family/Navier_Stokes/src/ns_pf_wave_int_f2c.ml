(* ========================================================================= *)
(* Unit ns_pf_wave_int_f2c: clauses 1-2 of F2. NS_PFWI_F2_CUTCLS: at a fixed *)
(* geometry the F2 amplitudes ns_pfwi_f2x of a harmonic m IN h12 are in      *)
(* W_(a1+a2-kappa) cut; NS_PFWI_F2_CONJ: f2x at -m is the conjugate of f2x   *)
(* at m. Base: ns_pf_wave_int_f2a.ml (it loads ns_pf_wave_int_f1.ml). Route: *)
(* in the transport of wave B by wave A the frequency part is i k m_B        *)
(* (a_A . n) b_i; since n x t . n = 0, a_A . n = r_A . n with the curl       *)
(* remainder r_A in W_(alpha+1/2-kappa) cut, so the eps^(-1/2) of k is       *)
(* absorbed; the chart-operator terms lose kappa, the connection terms 1/R   *)
(* lose nothing. The cut clause is inherited term by term.                   *)
(* ========================================================================= *)

needs "src/ns_pf_wave_int_f2a.ml";;

prioritize_real();;

type_invention_error := true;;

(* ========================================================================= *)
(* Fragment f0: generic W-class lemmas for the envelope weight.  A W class   *)
(* only sees its weight on the labels and the pulse window 0 <= v <= L_s     *)
(* (NS_PFWI_F2C_WCLS_PEQ); there the envelope is in (0,1] when the label     *)
(* rates are positive, so the same-label product of Prop 6.6 applies         *)
(* (NS_PFWI_F2C_WCLS_WMUL); finite sums (NS_PFWI_F2C_WCLS_VSUM); the        *)
(* harmonic set h12 is symmetric (NS_PFWI_F2C_H12_NEG).                      *)
(* ========================================================================= *)

let NS_PFWI_F2C_WCLS_PEQ = prove
 (`!(c:ns69ctx) (g:ns69geo) (P:num#(int#int#int)#bool->real->real) P' alpha
    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
     (!lab v. lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab ==> P' lab v = P lab v) /\
     ns_wcls c g P alpha a
     ==> ns_wcls c g P' alpha a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wcls] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "eq") (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_COV_WB_WEIGHT_EQ THEN
  EXISTS_TAC `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                sqrt(ns_shellw c p) * P lab (ns_vcoord c g lab (sndcart p))` THEN
  ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN ASM_SIMP_TAC[]);;

(* The envelope truncated to 1 off the pulse windows.                        *)
let NS_PFWI_F2C_TRUNC_ENV = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_fixed c /\ &0 < us /\ &0 < ns69g_r0 g /\
     (!lab. lab IN ns_labels c g ==> &0 < ns_llam0 c g lab)
     ==> !lab v. &0 < (if lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
                       then ns_lenv c g us lab v else &1) /\
                 (if lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
                  then ns_lenv c g us lab v else &1) <= &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN COND_CASES_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_CORE_ENVELOPE_FACTS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    REAL_ARITH_TAC]);;

(* Same-label products W_alpha W_beta in W_(alpha+beta), envelope weight.     *)
let NS_PFWI_F2C_WCLS_WMUL = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha beta
    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) b.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ &0 < us /\
     (!lab. lab IN ns_labels c g ==> &0 < ns_llam0 c g lab) /\
     ns_wcls c g (ns_lenv c g us) alpha a /\ ns_wcls c g (ns_lenv c g us) beta b
     ==> ns_wcls c g (ns_lenv c g us) (alpha + beta) (\lab p. a lab p * b lab p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `1 <= ns69g_n0 g /\ &0 < ns69g_r0 g` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `4 <= ns69g_n0 g` MP_TAC THENL
       [UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base]; ARITH_TAC];
      ASM_MESON_TAC[ns_slot_system]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PFWI_F2C_TRUNC_ENV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_PFWI_F2C_WCLS_PEQ THEN
  EXISTS_TAC `\(lab:num#(int#int#int)#bool) v.
                if lab IN ns_labels c g /\ &0 <= v /\ v <= ns_Ls c g lab
                then ns_lenv c g us lab v else &1` THEN
  CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WCLS_WMUL THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC NS_PFWI_F2C_WCLS_PEQ THEN EXISTS_TAC `ns_lenv c g us` THEN
  ASM_SIMP_TAC[]);;

(* Finite sums of a class.                                                   *)
let NS_PFWI_F2C_WCLS_VSUM = prove
 (`!(c:ns69ctx) (g:ns69geo) (P:num#(int#int#int)#bool->real->real) alpha
    (f:A->num#(int#int#int)#bool->real^(3,2)finite_sum->complex) (s:A->bool).
     ns69_fixed c /\ 1 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\ (!lab v. &0 <= P lab v) /\ FINITE s /\
     (!x. x IN s ==> ns_wcls c g P alpha (f x))
     ==> ns_wcls c g P alpha (\lab p. vsum s (\x. f x lab p))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC))))) THEN
  UNDISCH_TAC `FINITE(s:A->bool)` THEN
  SPEC_TAC(`s:A->bool`,`s:A->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN REWRITE_TAC[VSUM_CLAUSES; COMPLEX_VEC_0; NS_PFWI_WCLS_ZERO];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:A`; `s:A->bool`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ih") STRIP_ASSUME_TAC) THEN
  DISCH_THEN(LABEL_TAC "fx") THEN
  SIMP_TAC[VSUM_CLAUSES; ASSUME `FINITE(s:A->bool)`; ASSUME `~((x:A) IN s)`] THEN
  MATCH_MP_TAC NS_PF_WC_WCLS_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[ETA_AX] THEN USE_THEN "fx" MATCH_MP_TAC THEN REWRITE_TAC[IN_INSERT];
    USE_THEN "ih" MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN USE_THEN "fx" MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[IN_INSERT]]);;

(* The harmonic set of a pair is symmetric.                                  *)
let NS_PFWI_F2C_H12_NEG = prove
 (`!(Hs1:int->bool) (Hs2:int->bool) (m:int).
     (!m. m IN Hs1 ==> --m IN Hs1) /\ (!m. m IN Hs2 ==> --m IN Hs2)
     ==> (--m IN ns_pfwi_h12 Hs1 Hs2 <=> m IN ns_pfwi_h12 Hs1 Hs2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_pfwi_h12; IN_ELIM_THM] THEN EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `m1:int` (X_CHOOSE_THEN `m2:int` STRIP_ASSUME_TAC)) THEN
  MAP_EVERY EXISTS_TAC [`--m1:int`; `--m2:int`] THEN ASM_SIMP_TAC[] THEN
  ASM_INT_ARITH_TAC);;

print_string "NS_PFWI_F2C_F0_LOADED\n";;

(* ========================================================================= *)
(* Fragment f1: algebraic identities.  The azimuthal jet frequency is the    *)
(* phase normal component: aint m / R = k m n_th (NS_PFWI_F2C_AINT, from     *)
(* n_th = p_lab / R and aint = m k p_lab).  The phase normal is orthogonal   *)
(* to the curl part of a velocity amplitude: n . a = n . r with r the curl   *)
(* remainder (NS_PFWI_F2C_ORTHO).  The transport of a jet family B by a      *)
(* family A is the sum of the chart-operator terms, the connection term and *)
(* the frequency term i k m_B (n . a_A) b_i (NS_PFWI_F2C_HALF_EQ, any A;     *)
(* NS_PFWI_F2C_HALF_DECOMP, A a velocity amplitude, with n . r).            *)
(* ========================================================================= *)

let NS_PFWI_F2C_AINT = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int) (p:real^(3,2)finite_sum).
     ns_pf_sb_aint c g us lab m / (fstcart p)$1 =
     ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m * ns_lnorm c g us lab p$2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_sb_aint; ns_lnorm; ns_pnormal; VECTOR_3; ns_lp] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_SB_KFREQ_POS) THEN
  SPEC_TAC(`ns_rnz(ns_kfreq (ns69_h c) (ns_lband lab) * (ns69g_x0 g lab)$1 * ns_lptil c g us lab$1)`,
           `r:real`) THEN
  SPEC_TAC(`ns_kfreq (ns69_h c) (ns_lband lab)`,`k:real`) THEN
  SPEC_TAC(`(fstcart(p:real^(3,2)finite_sum))$1`,`x:real`) THEN
  SPEC_TAC(`real_of_int m`,`y:real`) THEN
  CONV_TAC REAL_FIELD);;

let NS_PFWI_F2C_ORTHO = prove
 (`!(c:ns69ctx) (g:ns69geo) us (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    lab (m:int) (p:real^(3,2)finite_sum).
     Cx(ns_lnorm c g us lab p$1) * ns_vamp c g us wpot lab m 1 p +
     Cx(ns_lnorm c g us lab p$2) * ns_vamp c g us wpot lab m 2 p +
     Cx(ns_lnorm c g us lab p$3) * ns_vamp c g us wpot lab m 3 p =
     ns_lnorm c g us lab p$1 % ns_curlrem (ns69_h c) (ns_lband lab) (\k. wpot lab m k) 1 p +
     ns_lnorm c g us lab p$2 % ns_curlrem (ns69_h c) (ns_lband lab) (\k. wpot lab m k) 2 p +
     ns_lnorm c g us lab p$3 % ns_curlrem (ns69_h c) (ns_lband lab) (\k. wpot lab m k) 3 p`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_vamp; ns_lnorm; ns_ccross; ARITH; COMPLEX_CMUL] THEN
  CONV_TAC COMPLEX_RING);;

let NS_PFWI_F2C_HALF_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (mA:int) (CA:num->real^(3,2)finite_sum->complex)
    (mB:int) (CB:num->real^(3,2)finite_sum->complex) i (p:real^(3,2)finite_sum).
     1 <= i /\ i <= 3
     ==> ns_pfwi_kt (\j k. ns_pfwi_jt c g us lab mA CA j k p) (\j k. ns_pfwi_jt c g us lab mB CB j k p)
                    ((fstcart p)$1) i =
         CA 1 p * ns_cop_r (ns69_h c) (ns_lband lab) (CB i) p +
         CA 3 p * ns_cop_z (ns69_h c) (ns_lband lab) (CB i) p +
         (if i = 1 then Cx(--(&1)) * (CA 2 p * (inv((fstcart p)$1) % CB 2 p))
          else if i = 2 then CA 2 p * (inv((fstcart p)$1) % CB 1 p) else Cx(&0)) +
         (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int mB) %
         (ii * ((Cx(ns_lnorm c g us lab p$1) * CA 1 p + Cx(ns_lnorm c g us lab p$2) * CA 2 p +
                 Cx(ns_lnorm c g us lab p$3) * CA 3 p) * CB i p))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[ns_pfwi_kt; ns_pfwi_jt; ARITH; NS_PFWI_F2C_AINT] THEN
  REWRITE_TAC[COMPLEX_CMUL; CX_MUL; CX_NEG; CX_INV; complex_div] THEN
  SPEC_TAC(`inv(Cx((fstcart(p:real^(3,2)finite_sum))$1))`,`d:complex`) THEN GEN_TAC THEN
  CONV_TAC COMPLEX_RING);;

let NS_PFWI_F2C_HALF_DECOMP = prove
 (`!(c:ns69ctx) (g:ns69geo) us (wA:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (mA:int) (B:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) (mB:int) i.
     1 <= i /\ i <= 3
     ==> !lab p.
           ns_pfwi_kt (\j k. ns_pfwi_jt c g us lab mA (ns_vamp c g us wA lab mA) j k p)
                      (\j k. ns_pfwi_jt c g us lab mB (B lab) j k p) ((fstcart p)$1) i =
           ns_vamp c g us wA lab mA 1 p * ns_cop_r (ns69_h c) (ns_lband lab) (B lab i) p +
           ns_vamp c g us wA lab mA 3 p * ns_cop_z (ns69_h c) (ns_lband lab) (B lab i) p +
           (if i = 1 then Cx(--(&1)) * (ns_vamp c g us wA lab mA 2 p * (inv((fstcart p)$1) % B lab 2 p))
            else if i = 2 then ns_vamp c g us wA lab mA 2 p * (inv((fstcart p)$1) % B lab 1 p)
            else Cx(&0)) +
           (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int mB) %
           (ii * ((ns_lnorm c g us lab p$1 % ns_curlrem (ns69_h c) (ns_lband lab) (\k. wA lab mA k) 1 p +
                   ns_lnorm c g us lab p$2 % ns_curlrem (ns69_h c) (ns_lband lab) (\k. wA lab mA k) 2 p +
                   ns_lnorm c g us lab p$3 % ns_curlrem (ns69_h c) (ns_lband lab) (\k. wA lab mA k) 3 p) *
                  B lab i p))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN
  ASM_SIMP_TAC[NS_PFWI_F2C_HALF_EQ] THEN REWRITE_TAC[NS_PFWI_F2C_ORTHO]);;

print_string "NS_PFWI_F2C_F1_LOADED\n";;

(* ========================================================================= *)
(* Fragment f2: the class of the transport of a wave B (class beta, cut) by  *)
(* a wave A (potential in W_(alpha+1/2) cut, velocity amplitude in W_alpha    *)
(* cut): W_(alpha+beta-kappa) (NS_PFWI_F2C_HALF_WCLS), term by term along     *)
(* NS_PFWI_F2C_HALF_DECOMP: a_r D_r b_i and a_z D_z b_i (loss kappa), the     *)
(* connection terms a_th b / R (no loss) and the frequency term              *)
(* k m_B (n . r_A) b_i (r_A in W_(alpha+1/2-kappa), k <= 2 eps^(-1/2)).      *)
(* ========================================================================= *)

(* The context of one transport term (wave A transports wave B).             *)
let ns_pfwi_f2c_hctx = new_definition
 `ns_pfwi_f2c_hctx (c:ns69ctx) (g:ns69geo) us c0 alpha beta
     (wA:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (mA:int)
     (B:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) <=>
    ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ &0 < us /\ ns_pf_cov_nctx c g us c0 /\
    (!lab. lab IN ns_labels c g ==> &0 < ns_llam0 c g lab) /\
    (!k. 1 <= k /\ k <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2) (\lab. wA lab mA k)) /\
    (!k. 1 <= k /\ k <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. ns_vamp c g us wA lab mA k)) /\
    (!k. 1 <= k /\ k <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) beta (\lab. B lab k))`;;

let NS_PFWI_F2C_HCTX_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha beta
    (wA:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (mA:int)
    (B:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex).
     ns_pfwi_f2c_hctx c g us c0 alpha beta wA mA B
     ==> ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ &0 < us /\ ns_pf_cov_nctx c g us c0 /\
         (!lab. lab IN ns_labels c g ==> &0 < ns_llam0 c g lab) /\
         1 <= ns69g_n0 g /\ 4 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\ &0 < ns69_h c /\ ns69_h c < &1 / &2 /\
         (!lab v. &0 <= ns_lenv c g us lab v) /\
         (!k. 1 <= k /\ k <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2) (\lab. wA lab mA k)) /\
         (!k. 1 <= k /\ k <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. ns_vamp c g us wA lab mA k)) /\
         (!k. 1 <= k /\ k <= 3 ==> ns_wcls c g (ns_lenv c g us) alpha (\lab. ns_vamp c g us wA lab mA k)) /\
         (!k. 1 <= k /\ k <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) beta (\lab. B lab k)) /\
         (!k. 1 <= k /\ k <= 3 ==> ns_wcls c g (ns_lenv c g us) beta (\lab. B lab k))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pfwi_f2c_hctx] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `4 <= ns69g_n0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    ASM_MESON_TAC[ns_slot_system];
    REPEAT GEN_TAC THEN REWRITE_TAC[ns_lenv] THEN COND_CASES_TAC THEN SIMP_TAC[REAL_EXP_POS_LE];
    ASM_MESON_TAC[NS_PF_COV_CUT_ACCESS];
    ASM_MESON_TAC[NS_PF_COV_CUT_ACCESS]]);;

(* a_r D_r b_i and a_z D_z b_i.                                              *)
let NS_PFWI_F2C_TERM_OPS = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha beta
    (wA:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (mA:int)
    (B:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) i.
     ns_pfwi_f2c_hctx c g us c0 alpha beta wA mA B /\ 1 <= i /\ i <= 3
     ==> ns_wcls c g (ns_lenv c g us) (alpha + beta - ns_kap)
           (\lab p. ns_vamp c g us wA lab mA 1 p * ns_cop_r (ns69_h c) (ns_lband lab) (B lab i) p) /\
         ns_wcls c g (ns_lenv c g us) (alpha + beta - ns_kap)
           (\lab p. ns_vamp c g us wA lab mA 3 p * ns_cop_z (ns69_h c) (ns_lband lab) (B lab i) p)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP NS_PFWI_F2C_HCTX_FACTS) STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `beta:real`;
                 `\lab. (B:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab i`]
                NS_PFWI_WCLS_COPS) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THEN MATCH_MP_TAC NS_PFWI_F2C_WCLS_WMUL THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[ARITH]);;

(* The connection terms (a_th b / R).                                         *)
let NS_PFWI_F2C_TERM_CONN = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha beta
    (wA:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (mA:int)
    (B:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) i.
     ns_pfwi_f2c_hctx c g us c0 alpha beta wA mA B /\ 1 <= i /\ i <= 3
     ==> ns_wcls c g (ns_lenv c g us) (alpha + beta - ns_kap)
           (\lab p. if i = 1 then Cx(--(&1)) * (ns_vamp c g us wA lab mA 2 p * (inv((fstcart p)$1) % B lab 2 p))
                    else if i = 2 then ns_vamp c g us wA lab mA 2 p * (inv((fstcart p)$1) % B lab 1 p)
                    else Cx(&0))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP NS_PFWI_F2C_HCTX_FACTS) STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!k. 1 <= k /\ k <= 3
        ==> ns_wcls c g (ns_lenv c g us) (alpha + beta - ns_kap)
              (\lab p. ns_vamp c g us wA lab mA 2 p *
                       (inv((fstcart p)$1) %
                        (B:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab k p))`
  (LABEL_TAC "t2") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_WC_WCLS_ALPHA THEN EXISTS_TAC `alpha + beta` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_PFWI_F2C_WCLS_WMUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[ARITH];
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `beta:real`;
                     `\lab. (B:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab k`]
                    NS_PFWI_WCLS_RINV) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN REWRITE_TAC[ARITH] THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `alpha + beta - ns_kap`; `Cx(--(&1))`;
                   `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                      ns_vamp c g us wA lab mA 2 p *
                      (inv((fstcart p)$1) % (B:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab 2 p)`]
                  NS_PFWI_WCLS_CCONST) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "t2" MATCH_MP_TAC THEN ARITH_TAC;
    USE_THEN "t2" MATCH_MP_TAC THEN ARITH_TAC;
    REWRITE_TAC[NS_PFWI_WCLS_ZERO]]);;

print_string "NS_PFWI_F2C_F2A_LOADED\n";;

(* The frequency term k m_B (n . r_A) b_i.                                   *)
let NS_PFWI_F2C_TERM_FREQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha beta
    (wA:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (mA:int)
    (B:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) (mB:int) i.
     ns_pfwi_f2c_hctx c g us c0 alpha beta wA mA B /\ 1 <= i /\ i <= 3
     ==> ns_wcls c g (ns_lenv c g us) (alpha + beta - ns_kap)
           (\lab p. (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int mB) %
                    (ii * ((ns_lnorm c g us lab p$1 % ns_curlrem (ns69_h c) (ns_lband lab) (\k. wA lab mA k) 1 p +
                            ns_lnorm c g us lab p$2 % ns_curlrem (ns69_h c) (ns_lband lab) (\k. wA lab mA k) 2 p +
                            ns_lnorm c g us lab p$3 % ns_curlrem (ns69_h c) (ns_lband lab) (\k. wA lab mA k) 3 p) *
                           B lab i p)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP NS_PFWI_F2C_HCTX_FACTS) STRIP_ASSUME_TAC) THEN
  (* the curl remainders and their normal components *)
  SUBGOAL_THEN
   `!k. 1 <= k /\ k <= 3
        ==> ns_wcls c g (ns_lenv c g us) ((alpha + &1 / &2) - ns_kap)
              (\lab p. ns_lnorm c g us lab p$k %
                       ns_curlrem (ns69_h c) (ns_lband lab)
                         (\k. (wA:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab mA k) k p)`
  (LABEL_TAC "rn") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `alpha + &1 / &2`;
                   `\lab k. (wA:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab mA k`;
                   `k:num`] NS_PF_COV_REM_CUT) THEN
    ASM_SIMP_TAC[] THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `(alpha + &1 / &2) - ns_kap`;
                   `\lab. ns_curlrem (ns69_h c) (ns_lband lab)
                            (\k. (wA:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab mA k) k`;
                   `k:num`] NS_PFWI_WCLS_LN) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_WC_WCLS_ALPHA THEN
  EXISTS_TAC `(((alpha + &1 / &2) - ns_kap) + beta) + --(&1 / &2)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `((alpha + &1 / &2) - ns_kap) + beta`; `--(&1 / &2)`;
                 `&2 * abs(real_of_int mB) * &1`;
                 `\lab:num#(int#int#int)#bool. ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int mB`;
                 `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                    ii * ((ns_lnorm c g us lab p$1 % ns_curlrem (ns69_h c) (ns_lband lab)
                             (\k. (wA:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab (mA:int) k) 1 p +
                           ns_lnorm c g us lab p$2 % ns_curlrem (ns69_h c) (ns_lband lab) (\k. wA lab mA k) 2 p +
                           ns_lnorm c g us lab p$3 % ns_curlrem (ns69_h c) (ns_lband lab) (\k. wA lab mA k) 3 p) *
                          (B:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab i p)`]
                NS_PFWI_WCLS_CMUL) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `mB:int`; `lab:num#(int#int#int)#bool`; `&1`; `&1`] NS_PFWI_KM_BOUND) THEN
    ASM_REWRITE_TAC[REAL_ABS_NUM; REAL_LE_REFL; REAL_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `((alpha + &1 / &2) - ns_kap) + beta`; `ii`;
                 `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                    (ns_lnorm c g us lab p$1 % ns_curlrem (ns69_h c) (ns_lband lab)
                       (\k. (wA:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab (mA:int) k) 1 p +
                     ns_lnorm c g us lab p$2 % ns_curlrem (ns69_h c) (ns_lband lab) (\k. wA lab mA k) 2 p +
                     ns_lnorm c g us lab p$3 % ns_curlrem (ns69_h c) (ns_lband lab) (\k. wA lab mA k) 3 p) *
                    (B:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab i p`]
                NS_PFWI_WCLS_CCONST) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PFWI_F2C_WCLS_WMUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_WC_WCLS_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [USE_THEN "rn" MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_WC_WCLS_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
    USE_THEN "rn" MATCH_MP_TAC THEN ARITH_TAC;
    REWRITE_TAC[ETA_AX] THEN ASM_SIMP_TAC[]]);;

print_string "NS_PFWI_F2C_F2B_LOADED\n";;

(* The transport of B by A: W_(alpha+beta-kappa).                            *)
let NS_PFWI_F2C_HALF_WCLS = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 alpha beta
    (wA:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (mA:int)
    (B:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) (mB:int) i.
     ns_pfwi_f2c_hctx c g us c0 alpha beta wA mA B /\ 1 <= i /\ i <= 3
     ==> ns_wcls c g (ns_lenv c g us) (alpha + beta - ns_kap)
           (\lab p. ns_pfwi_kt (\j k. ns_pfwi_jt c g us lab mA (ns_vamp c g us wA lab mA) j k p)
                               (\j k. ns_pfwi_jt c g us lab mB (B lab) j k p) ((fstcart p)$1) i)`,
  REPEAT GEN_TAC THEN DISCH_THEN(fun th -> STRIP_ASSUME_TAC th THEN
    STRIP_ASSUME_TAC(MATCH_MP NS_PFWI_F2C_HCTX_FACTS (CONJUNCT1 th))) THEN
  MP_TAC(MATCH_MP (ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`;
                           `wA:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`; `mA:int`;
                           `B:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex`; `mB:int`; `i:num`]
                          NS_PFWI_F2C_HALF_DECOMP)
                  (CONJ (ASSUME `1 <= i`) (ASSUME `i <= 3`))) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MATCH_MP_TAC NS_PF_WC_WCLS_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPEC_ALL NS_PFWI_F2C_TERM_OPS) THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_WC_WCLS_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(SPEC_ALL NS_PFWI_F2C_TERM_OPS) THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_WC_WCLS_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PFWI_F2C_TERM_CONN THEN EXISTS_TAC `c0:real` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PFWI_F2C_TERM_FREQ THEN EXISTS_TAC `c0:real` THEN ASM_REWRITE_TAC[]]);;

print_string "NS_PFWI_F2C_F2_LOADED\n";;

(* ========================================================================= *)
(* Fragment f3: the pair coefficient is determined by its ingredients        *)
(* (NS_PFWI_F2C_TT_TRANSFER: amplitudes, their chart operators, the phase    *)
(* normal and the chart point) and vanishes where the amplitudes vanish      *)
(* nearby (NS_PFWI_F2C_TT_VANISH).  Hence it inherits the Z^2-periodicity    *)
(* (NS_PFWI_F2C_TT_ZPER) and the chart-local descent (NS_PFWI_F2C_TT_CDESC)  *)
(* of the amplitudes; cut families vanish near points off the cut domain    *)
(* (NS_PFWI_F2C_NEAR3).                                                      *)
(* ========================================================================= *)

let NS_PFWI_F2C_TT_TRANSFER = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m1:int) (C1:num->real^(3,2)finite_sum->complex)
    (m2:int) (C2:num->real^(3,2)finite_sum->complex) i (p:real^(3,2)finite_sum) q.
     (!k. 1 <= k /\ k <= 3
          ==> C1 k q = C1 k p /\
              ns_cop_r (ns69_h c) (ns_lband lab) (C1 k) q = ns_cop_r (ns69_h c) (ns_lband lab) (C1 k) p /\
              ns_cop_z (ns69_h c) (ns_lband lab) (C1 k) q = ns_cop_z (ns69_h c) (ns_lband lab) (C1 k) p /\
              C2 k q = C2 k p /\
              ns_cop_r (ns69_h c) (ns_lband lab) (C2 k) q = ns_cop_r (ns69_h c) (ns_lband lab) (C2 k) p /\
              ns_cop_z (ns69_h c) (ns_lband lab) (C2 k) q = ns_cop_z (ns69_h c) (ns_lband lab) (C2 k) p) /\
     ns_lnorm c g us lab q = ns_lnorm c g us lab p /\ fstcart q = fstcart p
     ==> ns_pfwi_tt c g us lab m1 C1 m2 C2 i q = ns_pfwi_tt c g us lab m1 C1 m2 C2 i p`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (fun th -> MAP_EVERY (fun k -> STRIP_ASSUME_TAC(REWRITE_RULE[ARITH] (SPEC k th))) [`1`; `2`; `3`])
    STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[ns_pfwi_tt; ns_pfwi_kt; ns_pfwi_jt; ARITH] THEN ASM_REWRITE_TAC[]);;

let NS_PFWI_F2C_TT_VANISH = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m1:int) (C1:num->real^(3,2)finite_sum->complex)
    (m2:int) (C2:num->real^(3,2)finite_sum->complex) i (p:real^(3,2)finite_sum) V.
     open V /\ p IN V /\
     (!k q. 1 <= k /\ k <= 3 /\ q IN V ==> C1 k q = Cx(&0)) /\
     (!k q. 1 <= k /\ k <= 3 /\ q IN V ==> C2 k q = Cx(&0))
     ==> ns_pfwi_tt c g us lab m1 C1 m2 C2 i p = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!k. 1 <= k /\ k <= 3
                    ==> C1 k p = Cx(&0) /\ ns_cop_r (ns69_h c) (ns_lband lab) (C1 k) p = Cx(&0) /\
                        ns_cop_z (ns69_h c) (ns_lband lab) (C1 k) p = Cx(&0) /\
                        C2 k p = Cx(&0) /\ ns_cop_r (ns69_h c) (ns_lband lab) (C2 k) p = Cx(&0) /\
                        ns_cop_z (ns69_h c) (ns_lband lab) (C2 k) p = Cx(&0)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ns69_h c`; `ns_lband lab`; `(C1:num->real^(3,2)finite_sum->complex) k`;
                   `V:real^(3,2)finite_sum->bool`; `p:real^(3,2)finite_sum`] NS_PF_COV_OPS_ZERO) THEN
    MP_TAC(ISPECL [`ns69_h c`; `ns_lband lab`; `(C2:num->real^(3,2)finite_sum->complex) k`;
                   `V:real^(3,2)finite_sum->bool`; `p:real^(3,2)finite_sum`] NS_PF_COV_OPS_ZERO) THEN
    ASM_SIMP_TAC[COMPLEX_VEC_0];
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th -> MAP_EVERY (fun k -> STRIP_ASSUME_TAC(REWRITE_RULE[ARITH] (SPEC k th)))
                                    [`1`; `2`; `3`]) THEN
  REWRITE_TAC[ns_pfwi_tt; ns_pfwi_kt; ns_pfwi_jt; ARITH] THEN ASM_REWRITE_TAC[complex_div] THEN
  REWRITE_TAC[COMPLEX_MUL_LZERO; COMPLEX_MUL_RZERO; COMPLEX_ADD_LID; COMPLEX_ADD_RID; COMPLEX_SUB_REFL;
              COMPLEX_SUB_RZERO; COMPLEX_SUB_LZERO; COMPLEX_NEG_0; COND_ID]);;

(* One amplitude: periodicity and descent pass to the chart operators.       *)
let NS_PFWI_F2C_AMP_ZPER = prove
 (`!h n (f:real^(3,2)finite_sum->complex) p a.
     ns_zper f /\ ns_zvec a
     ==> f (ns_tshift a p) = f p /\ ns_cop_r h n f (ns_tshift a p) = ns_cop_r h n f p /\
         ns_cop_z h n f (ns_tshift a p) = ns_cop_z h n f p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `f:real^(3,2)finite_sum->complex`; `p:real^(3,2)finite_sum`; `a:real^2`]
                NS_PF_COV_OPS_ZPER) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ns_zper (f:real^(3,2)finite_sum->complex)` THEN REWRITE_TAC[ns_zper] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

let NS_PFWI_F2C_AMP_CDESC = prove
 (`!(c:ns69ctx) lab (f:real^(3,2)finite_sum->complex) n p k.
     ns69_fixed c /\ ns_cdesc c lab f /\ ns_lband lab <= n + 2 /\ n <= ns_lband lab + 2 /\ ns_zvec k /\
     ns_chart (ns69_h c) n (ns_unchart (ns69_h c) (ns_lband lab) (fstcart p)) IN ns_cdom (ns69_h c)
     ==> f (ns_tshift (ns_Jipow (ns_clev (ns69_h c) n - ns_clev (ns69_h c) (ns_lband lab)) k) p) = f p /\
         ns_cop_r (ns69_h c) (ns_lband lab) f
           (ns_tshift (ns_Jipow (ns_clev (ns69_h c) n - ns_clev (ns69_h c) (ns_lband lab)) k) p) =
         ns_cop_r (ns69_h c) (ns_lband lab) f p /\
         ns_cop_z (ns69_h c) (ns_lband lab) f
           (ns_tshift (ns_Jipow (ns_clev (ns69_h c) n - ns_clev (ns69_h c) (ns_lband lab)) k) p) =
         ns_cop_z (ns69_h c) (ns_lband lab) f p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `lab:num#(int#int#int)#bool`; `ns69_h c`; `ns_lband lab`;
                 `f:real^(3,2)finite_sum->complex`] NS_PF_COV_OPS_CDESC) THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `ns_cdesc c lab (f:real^(3,2)finite_sum->complex)` THEN REWRITE_TAC[ns_cdesc] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* The pair coefficient inherits periodicity and descent.                    *)
let NS_PFWI_F2C_TT_ZPER = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m1:int) (C1:num->real^(3,2)finite_sum->complex)
    (m2:int) (C2:num->real^(3,2)finite_sum->complex) i (p:real^(3,2)finite_sum) a.
     (!k. 1 <= k /\ k <= 3 ==> ns_zper (C1 k) /\ ns_zper (C2 k)) /\ ns_zvec a
     ==> ns_pfwi_tt c g us lab m1 C1 m2 C2 i (ns_tshift a p) = ns_pfwi_tt c g us lab m1 C1 m2 C2 i p`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "z") ASSUME_TAC) THEN
  MATCH_MP_TAC NS_PFWI_F2C_TT_TRANSFER THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    USE_THEN "z" (fun th -> STRIP_ASSUME_TAC(MATCH_MP (SPEC `k:num` th) (CONJ (ASSUME `1 <= k`) (ASSUME `k <= 3`)))) THEN
    MP_TAC(ISPECL [`ns69_h c`; `ns_lband lab`; `(C1:num->real^(3,2)finite_sum->complex) k`;
                   `p:real^(3,2)finite_sum`; `a:real^2`] NS_PFWI_F2C_AMP_ZPER) THEN
    MP_TAC(ISPECL [`ns69_h c`; `ns_lband lab`; `(C2:num->real^(3,2)finite_sum->complex) k`;
                   `p:real^(3,2)finite_sum`; `a:real^2`] NS_PFWI_F2C_AMP_ZPER) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    MATCH_MP_TAC NS_PF_COV_LNORM_SHIFT THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ns_tshift; FSTCART_PASTECART]]);;

let NS_PFWI_F2C_TT_CDESC = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m1:int) (C1:num->real^(3,2)finite_sum->complex)
    (m2:int) (C2:num->real^(3,2)finite_sum->complex) i n (p:real^(3,2)finite_sum) k.
     ns69_fixed c /\ 8 <= ns_lband lab /\
     (!j. 1 <= j /\ j <= 3 ==> ns_cdesc c lab (C1 j) /\ ns_cdesc c lab (C2 j)) /\
     ns_lband lab <= n + 2 /\ n <= ns_lband lab + 2 /\ ns_zvec k /\
     ns_chart (ns69_h c) n (ns_unchart (ns69_h c) (ns_lband lab) (fstcart p)) IN ns_cdom (ns69_h c)
     ==> ns_pfwi_tt c g us lab m1 C1 m2 C2 i
           (ns_tshift (ns_Jipow (ns_clev (ns69_h c) n - ns_clev (ns69_h c) (ns_lband lab)) k) p) =
         ns_pfwi_tt c g us lab m1 C1 m2 C2 i p`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "d") STRIP_ASSUME_TAC))) THEN
  MATCH_MP_TAC NS_PFWI_F2C_TT_TRANSFER THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    USE_THEN "d" (fun th -> STRIP_ASSUME_TAC(MATCH_MP (SPEC `j:num` th) (CONJ (ASSUME `1 <= j`) (ASSUME `j <= 3`)))) THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `lab:num#(int#int#int)#bool`; `(C1:num->real^(3,2)finite_sum->complex) j`;
                   `n:num`; `p:real^(3,2)finite_sum`; `k:real^2`] NS_PFWI_F2C_AMP_CDESC) THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `lab:num#(int#int#int)#bool`; `(C2:num->real^(3,2)finite_sum->complex) j`;
                   `n:num`; `p:real^(3,2)finite_sum`; `k:real^2`] NS_PFWI_F2C_AMP_CDESC) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    MATCH_MP_TAC NS_PF_COV_LNORM_DECK THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[ns_tshift; FSTCART_PASTECART]]);;

print_string "NS_PFWI_F2C_F3A_LOADED\n";;

(* The cut facts of one label of a cut family.                               *)
let NS_PFWI_F2C_CUT_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab.
     ns_wcls_cut c g P alpha a /\ lab IN ns_labels c g
     ==> smooth_map_on (ns_ldom (ns69_h c)) (a lab) /\ ns_zper (a lab) /\ ns_cdesc c lab (a lab)`,
  REWRITE_TAC[ns_wcls_cut] THEN MESON_TAC[]);;

(* Three cut components vanish near a point off the cut domain.              *)
let NS_PFWI_F2C_NEAR3 = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha (A:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab p.
     ns69_fixed c /\ ns_slot_system c g /\
     (!k. 1 <= k /\ k <= 3 ==> ns_wcls_cut c g P alpha (\lab. A lab k)) /\
     lab IN ns_labels c g /\ p IN ns_ldom (ns69_h c) /\ ~(p IN ns_Omcut c g lab)
     ==> ?V. open V /\ p IN V /\ (!k q. 1 <= k /\ k <= 3 /\ q IN V ==> A lab k q = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!k. 1 <= k /\ k <= 3
                    ==> ?V. open V /\ p IN V /\
                            (!q. q IN V ==> (A:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
                                              lab k q = vec 0)`
  MP_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P:num#(int#int#int)#bool->real->real`; `alpha:real`;
                   `\lab. (A:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab k`;
                   `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_COV_CUT_ZERO_NEAR) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th) THEN MP_TAC(SPEC `3` th)) THEN
  REWRITE_TAC[ARITH] THEN
  DISCH_THEN(X_CHOOSE_THEN `V3:real^(3,2)finite_sum->bool` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `V2:real^(3,2)finite_sum->bool` STRIP_ASSUME_TAC) THEN
  DISCH_THEN(X_CHOOSE_THEN `V1:real^(3,2)finite_sum->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `V1 INTER V2 INTER V3:real^(3,2)finite_sum->bool` THEN
  ASM_SIMP_TAC[OPEN_INTER; IN_INTER] THEN
  MAP_EVERY X_GEN_TAC [`k:num`; `q:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `k = 1 \/ k = 2 \/ k = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN ASM_SIMP_TAC[GSYM COMPLEX_VEC_0]);;

print_string "NS_PFWI_F2C_F3_LOADED\n";;

(* ========================================================================= *)
(* Fragment f4: the class of the F2 amplitudes and NS_PFWI_F2_CUTCLS.  The   *)
(* pair coefficient (w1.grad)w2 + (w2.grad)w1 is in W_(a1+a2-kappa)          *)
(* (NS_PFWI_F2C_PAIR_WCLS, two transport terms), hence the finite sum f2     *)
(* (NS_PFWI_F2C_F2_WCLS) and the cut amplitude f2x, which agrees with f2 on  *)
(* E+ (NS_PFWI_F2C_F2X_WCLS).  The cut clause: f2x is smooth on the chart    *)
(* domain (each pair term is smooth on E+ and zero near the points off the   *)
(* cut domain), periodic and descends (the ingredients do), and vanishes off *)
(* the cut domain (NS_PFWI_F2C_CUTPROPS).                                    *)
(* ========================================================================= *)

let NS_PFWI_F2C_SETUP_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_setup c g us
     ==> ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ &0 < us /\
         1 <= ns69g_n0 g /\ 4 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\ &0 < ns69_h c /\ ns69_h c < &1 / &2 /\
         ns_slow_partition (ns69g_sm g) /\ open (ns_ldom (ns69_h c)) /\
         (!lab v. &0 <= ns_lenv c g us lab v)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `4 <= ns69g_n0 g /\ ns_slow_partition (ns69g_sm g)` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base]; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM] THEN REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    ASM_MESON_TAC[ns_slot_system];
    REPEAT GEN_TAC THEN REWRITE_TAC[ns_lenv] THEN COND_CASES_TAC THEN SIMP_TAC[REAL_EXP_POS_LE]]);;

(* The pair coefficient of two harmonics.                                    *)
let NS_PFWI_F2C_PAIR_WCLS = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 a1 a2 (Hs1:int->bool) (Hs2:int->bool)
    (wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (m1:int) (m2:int) i.
     ns69_setup c g us /\ ns_pf_cov_nctx c g us c0 /\
     (!lab. lab IN ns_labels c g ==> &0 < ns_llam0 c g lab) /\
     ns_pfwi_f2hyp c g us a1 a2 Hs1 Hs2 wpot1 wpot2 /\ m1 IN Hs1 /\ m2 IN Hs2 /\ 1 <= i /\ i <= 3
     ==> ns_wcls c g (ns_lenv c g us) (a1 + a2 - ns_kap)
           (\lab p. ns_pfwi_tt c g us lab m1 (ns_vamp c g us wpot1 lab m1) m2 (ns_vamp c g us wpot2 lab m2) i p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PFWI_F2C_SETUP_FACTS) THEN
  UNDISCH_TAC `ns_pfwi_f2hyp c g us a1 a2 Hs1 Hs2 wpot1 wpot2` THEN
  REWRITE_TAC[ns_pfwi_f2hyp] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pfwi_tt] THEN
  MATCH_MP_TAC NS_PF_WC_WCLS_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PFWI_F2C_HALF_WCLS THEN EXISTS_TAC `c0:real` THEN
    ASM_REWRITE_TAC[ns_pfwi_f2c_hctx] THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_WC_WCLS_ALPHA THEN EXISTS_TAC `a2 + a1 - ns_kap` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_PFWI_F2C_HALF_WCLS THEN EXISTS_TAC `c0:real` THEN
    ASM_REWRITE_TAC[ns_pfwi_f2c_hctx] THEN ASM_SIMP_TAC[]]);;

(* The F2 amplitude (sum over m1 + m2 = m).                                  *)
let NS_PFWI_F2C_F2_WCLS = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 a1 a2 (Hs1:int->bool) (Hs2:int->bool)
    (wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (m:int) i.
     ns69_setup c g us /\ ns_pf_cov_nctx c g us c0 /\
     (!lab. lab IN ns_labels c g ==> &0 < ns_llam0 c g lab) /\
     ns_pfwi_f2hyp c g us a1 a2 Hs1 Hs2 wpot1 wpot2 /\ 1 <= i /\ i <= 3
     ==> ns_wcls c g (ns_lenv c g us) (a1 + a2 - ns_kap)
           (\lab p. ns_pfwi_f2 c g us Hs1 Hs2 wpot1 wpot2 lab m i p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PFWI_F2C_SETUP_FACTS) THEN
  SUBGOAL_THEN `FINITE(Hs1:int->bool) /\ FINITE(Hs2:int->bool)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_pfwi_f2hyp]; ALL_TAC] THEN
  REWRITE_TAC[ns_pfwi_f2] THEN
  MATCH_MP_TAC NS_PFWI_F2C_WCLS_VSUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `m1:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PFWI_F2C_WCLS_VSUM THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `m2:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  ASM_CASES_TAC `m1 + m2:int = m` THEN ASM_REWRITE_TAC[NS_PFWI_WCLS_ZERO] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `a1:real`; `a2:real`;
                 `Hs1:int->bool`; `Hs2:int->bool`;
                 `wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `m1:int`; `m2:int`; `i:num`] NS_PFWI_F2C_PAIR_WCLS) THEN
  ASM_REWRITE_TAC[]);;

(* The cut amplitude: equal to f2 on E+.                                     *)
let NS_PFWI_F2C_F2X_WCLS = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 a1 a2 (Hs1:int->bool) (Hs2:int->bool)
    (wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (m:int) i.
     ns69_setup c g us /\ ns_pf_cov_nctx c g us c0 /\
     (!lab. lab IN ns_labels c g ==> &0 < ns_llam0 c g lab) /\
     ns_pfwi_f2hyp c g us a1 a2 Hs1 Hs2 wpot1 wpot2 /\ m IN ns_pfwi_h12 Hs1 Hs2 /\ 1 <= i /\ i <= 3
     ==> ns_wcls c g (ns_lenv c g us) (a1 + a2 - ns_kap)
           (\lab. ns_pfwi_f2x c g us Hs1 Hs2 wpot1 wpot2 lab m i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PFWI_F2C_SETUP_FACTS) THEN
  MATCH_MP_TAC NS_PF_WC_WCLS_EQ THEN
  EXISTS_TAC `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                ns_pfwi_f2 c g us Hs1 Hs2 wpot1 wpot2 lab m i p` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PFWI_F2C_F2_WCLS THEN EXISTS_TAC `c0:real` THEN ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` ASSUME_TAC THENL
     [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_EDOM_LDOM) THEN
      ASM SET_TAC[];
      ASM_REWRITE_TAC[ns_pfwi_f2x]]]);;

print_string "NS_PFWI_F2C_F4A_LOADED\n";;

(* A pair term vanishes near a chart point off the cut domain.               *)
let NS_PFWI_F2C_PAIR_ZERO_NEAR = prove
 (`!(c:ns69ctx) (g:ns69geo) us a1 a2 (Hs1:int->bool) (Hs2:int->bool)
    (wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (m1:int) (m2:int) i lab p.
     ns69_setup c g us /\ ns_pfwi_f2hyp c g us a1 a2 Hs1 Hs2 wpot1 wpot2 /\ m1 IN Hs1 /\ m2 IN Hs2 /\
     lab IN ns_labels c g /\ p IN ns_ldom (ns69_h c) /\ ~(p IN ns_Omcut c g lab)
     ==> ?V. open V /\ p IN V /\
             (!q. q IN V
                  ==> ns_pfwi_tt c g us lab m1 (ns_vamp c g us wpot1 lab m1) m2 (ns_vamp c g us wpot2 lab m2) i q =
                      Cx(&0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PFWI_F2C_SETUP_FACTS) THEN
  UNDISCH_TAC `ns_pfwi_f2hyp c g us a1 a2 Hs1 Hs2 wpot1 wpot2` THEN
  REWRITE_TAC[ns_pfwi_f2hyp] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `a1:real`;
                 `\lab k. ns_vamp c g us (wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m1 k`;
                 `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PFWI_F2C_NEAR3) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `V1:real^(3,2)finite_sum->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `a2:real`;
                 `\lab k. ns_vamp c g us (wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m2 k`;
                 `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PFWI_F2C_NEAR3) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `V2:real^(3,2)finite_sum->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `V1 INTER V2:real^(3,2)finite_sum->bool` THEN ASM_SIMP_TAC[OPEN_INTER; IN_INTER] THEN
  X_GEN_TAC `q:real^(3,2)finite_sum` THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PFWI_F2C_TT_VANISH THEN EXISTS_TAC `V1 INTER V2:real^(3,2)finite_sum->bool` THEN
  ASM_SIMP_TAC[OPEN_INTER; IN_INTER] THEN RULE_ASSUM_TAC BETA_RULE THEN ASM_SIMP_TAC[]);;

(* A pair term is smooth on the chart domain.                                *)
let NS_PFWI_F2C_PAIR_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 a1 a2 (Hs1:int->bool) (Hs2:int->bool)
    (wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (m1:int) (m2:int) i lab.
     ns69_setup c g us /\ ns_pf_cov_nctx c g us c0 /\
     (!lab. lab IN ns_labels c g ==> &0 < ns_llam0 c g lab) /\
     ns_pfwi_f2hyp c g us a1 a2 Hs1 Hs2 wpot1 wpot2 /\ m1 IN Hs1 /\ m2 IN Hs2 /\ 1 <= i /\ i <= 3 /\
     lab IN ns_labels c g
     ==> smooth_map_on (ns_ldom (ns69_h c))
           (\p. ns_pfwi_tt c g us lab m1 (ns_vamp c g us wpot1 lab m1) m2 (ns_vamp c g us wpot2 lab m2) i p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PFWI_F2C_SETUP_FACTS) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `a1:real`; `a2:real`;
                 `Hs1:int->bool`; `Hs2:int->bool`;
                 `wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `m1:int`; `m2:int`; `i:num`] NS_PFWI_F2C_PAIR_WCLS) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o CONJUNCT1 o MATCH_MP NS_PF_COV_WCLS_ACCESS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_LOCAL_EQ THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:real^(3,2)finite_sum` THEN DISCH_TAC THEN
  ASM_CASES_TAC `(x:real^(3,2)finite_sum) IN ns_Omcut c g lab` THENL
   [MAP_EVERY EXISTS_TAC
     [`ns_Edom c g lab`;
      `\p. ns_pfwi_tt c g us lab m1 (ns_vamp c g us wpot1 lab m1) m2 (ns_vamp c g us wpot2 lab m2) i p`] THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM; NS_PF_CLASSES_EDOM_LDOM] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`]
                  NS_PF_COV_OMCUT_DOM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_ECL_EDOM) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `a1:real`; `a2:real`;
                   `Hs1:int->bool`; `Hs2:int->bool`;
                   `wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                   `wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                   `m1:int`; `m2:int`; `i:num`; `lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`]
                  NS_PFWI_F2C_PAIR_ZERO_NEAR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `V:real^(3,2)finite_sum->bool` STRIP_ASSUME_TAC) THEN
    MAP_EVERY EXISTS_TAC [`V INTER ns_ldom (ns69_h c):real^(3,2)finite_sum->bool`;
                          `\p:real^(3,2)finite_sum. Cx(&0)`] THEN
    ASM_SIMP_TAC[OPEN_INTER; IN_INTER; INTER_SUBSET; SMOOTH_MAP_ON_CONST]]);;

print_string "NS_PFWI_F2C_F4B_LOADED\n";;

(* The F2 amplitude is determined by, and vanishes with, its pair terms.     *)
let NS_PFWI_F2C_F2_TRANSFER = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs1:int->bool) (Hs2:int->bool)
    (wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab (m:int) i
    (p:real^(3,2)finite_sum) q.
     (!m1 m2. m1 IN Hs1 /\ m2 IN Hs2
              ==> ns_pfwi_tt c g us lab m1 (ns_vamp c g us wpot1 lab m1) m2 (ns_vamp c g us wpot2 lab m2) i q =
                  ns_pfwi_tt c g us lab m1 (ns_vamp c g us wpot1 lab m1) m2 (ns_vamp c g us wpot2 lab m2) i p)
     ==> ns_pfwi_f2 c g us Hs1 Hs2 wpot1 wpot2 lab m i q = ns_pfwi_f2 c g us Hs1 Hs2 wpot1 wpot2 lab m i p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfwi_f2] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `m1:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `m2:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[]);;

let NS_PFWI_F2C_F2_VANISH = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs1:int->bool) (Hs2:int->bool)
    (wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab (m:int) i
    (p:real^(3,2)finite_sum).
     (!m1 m2. m1 IN Hs1 /\ m2 IN Hs2
              ==> ns_pfwi_tt c g us lab m1 (ns_vamp c g us wpot1 lab m1) m2 (ns_vamp c g us wpot2 lab m2) i p =
                  Cx(&0))
     ==> ns_pfwi_f2 c g us Hs1 Hs2 wpot1 wpot2 lab m i p = Cx(&0)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfwi_f2; GSYM COMPLEX_VEC_0] THEN
  MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `m1:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `m2:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[COMPLEX_VEC_0]);;

(* The cut clause of the F2 amplitudes at one label.                         *)
let NS_PFWI_F2C_CUTPROPS = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 a1 a2 (Hs1:int->bool) (Hs2:int->bool)
    (wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (m:int) i lab.
     ns69_setup c g us /\ 8 <= ns69g_n0 g /\ ns_pf_cov_nctx c g us c0 /\
     (!lab. lab IN ns_labels c g ==> &0 < ns_llam0 c g lab) /\
     ns_pfwi_f2hyp c g us a1 a2 Hs1 Hs2 wpot1 wpot2 /\ m IN ns_pfwi_h12 Hs1 Hs2 /\ 1 <= i /\ i <= 3 /\
     lab IN ns_labels c g
     ==> smooth_map_on (ns_ldom (ns69_h c)) (ns_pfwi_f2x c g us Hs1 Hs2 wpot1 wpot2 lab m i) /\
         ns_zper (ns_pfwi_f2x c g us Hs1 Hs2 wpot1 wpot2 lab m i) /\
         (!p. ~(p IN ns_Omcut c g lab) /\ (!k. ns_zvec k ==> ~(ns_tshift k p IN ns_Omcut c g lab))
              ==> ns_pfwi_f2x c g us Hs1 Hs2 wpot1 wpot2 lab m i p = vec 0) /\
         ns_cdesc c lab (ns_pfwi_f2x c g us Hs1 Hs2 wpot1 wpot2 lab m i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PFWI_F2C_SETUP_FACTS) THEN
  SUBGOAL_THEN `8 <= ns_lband lab` ASSUME_TAC THENL
   [UNDISCH_TAC `(lab:num#(int#int#int)#bool) IN ns_labels c g` THEN
    REWRITE_TAC[ns_labels; IN_ELIM_THM] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(Hs1:int->bool) /\ FINITE(Hs2:int->bool)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_pfwi_f2hyp]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!m1 m2 k. m1 IN Hs1 /\ m2 IN Hs2 /\ 1 <= k /\ k <= 3
              ==> ns_zper (ns_vamp c g us wpot1 lab m1 k) /\ ns_zper (ns_vamp c g us wpot2 lab m2 k) /\
                  ns_cdesc c lab (ns_vamp c g us wpot1 lab m1 k) /\
                  ns_cdesc c lab (ns_vamp c g us wpot2 lab m2 k)`
  (LABEL_TAC "amp") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `ns_pfwi_f2hyp c g us a1 a2 Hs1 Hs2 wpot1 wpot2` THEN
    REWRITE_TAC[ns_pfwi_f2hyp] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `a1:real`;
                   `\lab. ns_vamp c g us (wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m1 k`;
                   `lab:num#(int#int#int)#bool`] NS_PFWI_F2C_CUT_FACTS) THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `a2:real`;
                   `\lab. ns_vamp c g us (wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m2 k`;
                   `lab:num#(int#int#int)#bool`] NS_PFWI_F2C_CUT_FACTS) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* smoothness on the chart domain *)
    MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `\p:real^(3,2)finite_sum. ns_pfwi_f2 c g us Hs1 Hs2 wpot1 wpot2 lab m i p` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN ASM_REWRITE_TAC[ns_pfwi_f2x];
      ALL_TAC] THEN
    REWRITE_TAC[ns_pfwi_f2] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `m1:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `m2:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    ASM_CASES_TAC `m1 + m2:int = m` THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `a1:real`; `a2:real`;
                   `Hs1:int->bool`; `Hs2:int->bool`;
                   `wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                   `wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                   `m1:int`; `m2:int`; `i:num`; `lab:num#(int#int#int)#bool`] NS_PFWI_F2C_PAIR_SMOOTH) THEN
    ASM_REWRITE_TAC[];
    (* periodicity *)
    REWRITE_TAC[ns_zper] THEN MAP_EVERY X_GEN_TAC [`p:real^(3,2)finite_sum`; `a:real^2`] THEN DISCH_TAC THEN
    REWRITE_TAC[ns_pfwi_f2x; NS_PF_CLASSES_TSHIFT_LDOM] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PFWI_F2C_F2_TRANSFER THEN
    MAP_EVERY X_GEN_TAC [`m1:int`; `m2:int`] THEN STRIP_TAC THEN
    MATCH_MP_TAC NS_PFWI_F2C_TT_ZPER THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    USE_THEN "amp" (MP_TAC o SPECL [`m1:int`; `m2:int`; `k:num`]) THEN ASM_SIMP_TAC[];
    (* vanishing off the cut domain *)
    X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN
    REWRITE_TAC[ns_pfwi_f2x] THEN COND_CASES_TAC THEN REWRITE_TAC[COMPLEX_VEC_0] THEN
    MATCH_MP_TAC NS_PFWI_F2C_F2_VANISH THEN
    MAP_EVERY X_GEN_TAC [`m1:int`; `m2:int`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `a1:real`; `a2:real`;
                   `Hs1:int->bool`; `Hs2:int->bool`;
                   `wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                   `wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                   `m1:int`; `m2:int`; `i:num`; `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`]
                  NS_PFWI_F2C_PAIR_ZERO_NEAR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `V:real^(3,2)finite_sum->bool` STRIP_ASSUME_TAC) THEN ASM_SIMP_TAC[];
    (* descent *)
    REWRITE_TAC[ns_cdesc] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`; `k:real^2`] THEN STRIP_TAC THEN
    REWRITE_TAC[ns_pfwi_f2x; NS_PF_CLASSES_TSHIFT_LDOM] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PFWI_F2C_F2_TRANSFER THEN
    MAP_EVERY X_GEN_TAC [`m1:int`; `m2:int`] THEN STRIP_TAC THEN
    MATCH_MP_TAC NS_PFWI_F2C_TT_CDESC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `j:num` THEN STRIP_TAC THEN
    USE_THEN "amp" (MP_TAC o SPECL [`m1:int`; `m2:int`; `j:num`]) THEN ASM_SIMP_TAC[]]);;

print_string "NS_PFWI_F2C_F4C_LOADED\n";;

(* NS_PFWI_F2_CUTCLS: the cut class of the F2 amplitudes at a fixed          *)
(* geometry.                                                                 *)
let NS_PFWI_F2_CUTCLS = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 Cl a1 a2 (Hs1:int->bool) (Hs2:int->bool)
    (wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (m:int) i.
     ns69_setup c g us /\ 8 <= ns69g_n0 g /\ ns_pf_cov_nctx c g us c0 /\
     (!lab. lab IN ns_labels c g ==> abs(ns_lp c g us lab) <= Cl) /\
     (!lab. lab IN ns_labels c g ==> &0 < ns_llam0 c g lab) /\
     ns_pfwi_f2hyp c g us a1 a2 Hs1 Hs2 wpot1 wpot2 /\
     m IN ns_pfwi_h12 Hs1 Hs2 /\ 1 <= i /\ i <= 3
     ==> ns_wcls_cut c g (ns_lenv c g us) (a1 + a2 - ns_kap)
           (\lab. ns_pfwi_f2x c g us Hs1 Hs2 wpot1 wpot2 lab m i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!lab. lab IN ns_labels c g
          ==> smooth_map_on (ns_ldom (ns69_h c)) (ns_pfwi_f2x c g us Hs1 Hs2 wpot1 wpot2 lab m i) /\
              ns_zper (ns_pfwi_f2x c g us Hs1 Hs2 wpot1 wpot2 lab m i) /\
              (!p. ~(p IN ns_Omcut c g lab) /\ (!k. ns_zvec k ==> ~(ns_tshift k p IN ns_Omcut c g lab))
                   ==> ns_pfwi_f2x c g us Hs1 Hs2 wpot1 wpot2 lab m i p = vec 0) /\
              ns_cdesc c lab (ns_pfwi_f2x c g us Hs1 Hs2 wpot1 wpot2 lab m i)`
  (LABEL_TAC "cut") THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `a1:real`; `a2:real`;
                   `Hs1:int->bool`; `Hs2:int->bool`;
                   `wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                   `wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                   `m:int`; `i:num`; `lab:num#(int#int#int)#bool`] NS_PFWI_F2C_CUTPROPS) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_wcls_cut] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PFWI_F2C_F2X_WCLS THEN EXISTS_TAC `c0:real` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    USE_THEN "cut" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(lab:num#(int#int#int)#bool) IN ns_labels c g`))) THEN
    SIMP_TAC[];
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    USE_THEN "cut" (fun th -> MP_TAC(MATCH_MP th (ASSUME `(lab:num#(int#int#int)#bool) IN ns_labels c g`))) THEN
    SIMP_TAC[]]);;

print_string "NS_PFWI_F2C_F4_LOADED\n";;

(* ========================================================================= *)
(* Fragment f5: conjugate symmetry, NS_PFWI_F2_CONJ.  On the chart domain    *)
(* the velocity amplitudes of -m are the conjugates of those of m            *)
(* (NS_PFWI_VAMP_NEG), so are their chart operators (NS_PFWI_COP_CNJ); the   *)
(* frequencies change sign and the phase normal is real, so every jet of -m  *)
(* is the conjugate jet (NS_PFWI_F2C_JT_CNJ), and so is the transport        *)
(* (NS_PFWI_F2C_KT_CNJ) and the pair coefficient (NS_PFWI_F2C_TT_CNJ).       *)
(* Reindexing m1 -> -m1, m2 -> -m2 on the symmetric harmonic sets gives      *)
(* the F2 amplitude of -m (NS_PFWI_F2C_F2_CNJ).                              *)
(* ========================================================================= *)

(* A sum over a symmetric set of integers, reflected.                        *)
let NS_PFWI_F2C_VSUM_NEG = prove
 (`!(H:int->bool) (f:int->complex).
     (!m. m IN H ==> --m IN H) ==> vsum H f = vsum H (\m. f(--m))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:int->complex`; `\m:int. --m`; `H:int->bool`] VSUM_BIJECTION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN X_GEN_TAC `y:int` THEN DISCH_TAC THEN REWRITE_TAC[EXISTS_UNIQUE] THEN
    EXISTS_TAC `--y:int` THEN ASM_SIMP_TAC[INT_NEG_NEG] THEN INT_ARITH_TAC;
    REWRITE_TAC[o_DEF]]);;

(* The jets of -m and conjugate amplitudes.                                  *)
let NS_PFWI_F2C_JT_CNJ = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int) (C:num->real^(3,2)finite_sum->complex) C' s
    (p:real^(3,2)finite_sum) j k.
     open s /\ p IN s /\ (!q. q IN s ==> C' k q = cnj(C k q)) /\ C k differentiable (at p)
     ==> ns_pfwi_jt c g us lab (--m) C' j k p = cnj(ns_pfwi_jt c g us lab m C j k p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns_lband lab`; `s:real^(3,2)finite_sum->bool`;
                 `(C:num->real^(3,2)finite_sum->complex) k`; `(C':num->real^(3,2)finite_sum->complex) k`;
                 `p:real^(3,2)finite_sum`] NS_PFWI_COP_CNJ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pfwi_jt; NS_PFWI_F2C_AINT] THEN
  ASM_CASES_TAC `j = 1` THEN ASM_REWRITE_TAC[] THENL
   [ALL_TAC;
    ASM_CASES_TAC `j = 2` THEN ASM_REWRITE_TAC[] THENL
     [ALL_TAC; ASM_CASES_TAC `j = 4` THEN ASM_REWRITE_TAC[]]] THEN
  REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_II; CNJ_CX; int_neg_th; CX_NEG; CX_MUL] THEN
  CONV_TAC COMPLEX_RING);;

(* The transport of conjugate jet families.                                  *)
let NS_PFWI_F2C_KT_CNJ = prove
 (`!(v:num->num->complex) v' (u:num->num->complex) u' x1 i.
     (!j k. 1 <= k /\ k <= 3 ==> v' j k = cnj(v j k)) /\ (!j k. 1 <= k /\ k <= 3 ==> u' j k = cnj(u j k))
     ==> ns_pfwi_kt v' u' x1 i = cnj(ns_pfwi_kt v u x1 i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfwi_kt] THEN ASM_SIMP_TAC[ARITH] THEN
  COND_CASES_TAC THEN REWRITE_TAC[CNJ_ADD; CNJ_SUB; CNJ_MUL; CNJ_DIV; CNJ_CX] THEN
  COND_CASES_TAC THEN REWRITE_TAC[CNJ_ADD; CNJ_SUB; CNJ_MUL; CNJ_DIV; CNJ_CX]);;

(* The pair coefficient of -m1, -m2 and conjugate amplitudes.                *)
let NS_PFWI_F2C_TT_CNJ = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m1:int) (C1:num->real^(3,2)finite_sum->complex) C1'
    (m2:int) (C2:num->real^(3,2)finite_sum->complex) C2' i s (p:real^(3,2)finite_sum).
     open s /\ p IN s /\
     (!k q. 1 <= k /\ k <= 3 /\ q IN s ==> C1' k q = cnj(C1 k q)) /\
     (!k q. 1 <= k /\ k <= 3 /\ q IN s ==> C2' k q = cnj(C2 k q)) /\
     (!k. 1 <= k /\ k <= 3 ==> C1 k differentiable (at p) /\ C2 k differentiable (at p))
     ==> ns_pfwi_tt c g us lab (--m1) C1' (--m2) C2' i p = cnj(ns_pfwi_tt c g us lab m1 C1 m2 C2 i p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfwi_tt; CNJ_ADD] THEN
  BINOP_TAC THEN MATCH_MP_TAC NS_PFWI_F2C_KT_CNJ THEN CONJ_TAC THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `k:num`] THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PFWI_F2C_JT_CNJ THEN EXISTS_TAC `s:real^(3,2)finite_sum->bool` THEN
  ASM_SIMP_TAC[]);;

print_string "NS_PFWI_F2C_F5A_LOADED\n";;

(* The F2 amplitude of -m on the chart domain.                               *)
let NS_PFWI_F2C_F2_CNJ = prove
 (`!(c:ns69ctx) (g:ns69geo) us a1 a2 (Hs1:int->bool) (Hs2:int->bool)
    (wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab (m:int) i
    (p:real^(3,2)finite_sum).
     ns69_fixed c /\ ns_pfwi_f2hyp c g us a1 a2 Hs1 Hs2 wpot1 wpot2 /\ lab IN ns_labels c g /\
     p IN ns_ldom (ns69_h c)
     ==> ns_pfwi_f2 c g us Hs1 Hs2 wpot1 wpot2 lab (--m) i p =
         cnj(ns_pfwi_f2 c g us Hs1 Hs2 wpot1 wpot2 lab m i p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `open (ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM]; ALL_TAC] THEN
  UNDISCH_TAC `ns_pfwi_f2hyp c g us a1 a2 Hs1 Hs2 wpot1 wpot2` THEN
  REWRITE_TAC[ns_pfwi_f2hyp] THEN STRIP_TAC THEN
  (* smoothness of the amplitudes on the chart domain *)
  SUBGOAL_THEN
   `(!m1 k. m1 IN Hs1 /\ 1 <= k /\ k <= 3
            ==> smooth_map_on (ns_ldom (ns69_h c)) (ns_vamp c g us wpot1 lab m1 k)) /\
    (!m2 k. m2 IN Hs2 /\ 1 <= k /\ k <= 3
            ==> smooth_map_on (ns_ldom (ns69_h c)) (ns_vamp c g us wpot2 lab m2 k))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN REPEAT STRIP_TAC THENL
     [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `a1:real`;
                     `\lab. ns_vamp c g us (wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
                              lab m1 k`; `lab:num#(int#int#int)#bool`] NS_PFWI_F2C_CUT_FACTS);
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `a2:real`;
                     `\lab. ns_vamp c g us (wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
                              lab m2 k`; `lab:num#(int#int#int)#bool`] NS_PFWI_F2C_CUT_FACTS)] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the pair terms *)
  SUBGOAL_THEN
   `!m1 m2. m1 IN Hs1 /\ m2 IN Hs2
            ==> ns_pfwi_tt c g us lab (--m1) (ns_vamp c g us wpot1 lab (--m1))
                           (--m2) (ns_vamp c g us wpot2 lab (--m2)) i p =
                cnj(ns_pfwi_tt c g us lab m1 (ns_vamp c g us wpot1 lab m1) m2 (ns_vamp c g us wpot2 lab m2) i p)`
  (LABEL_TAC "tt") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PFWI_F2C_TT_CNJ THEN
    EXISTS_TAC `ns_ldom (ns69_h c)` THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PFWI_VAMP_NEG THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `a1 + &1 / &2`] THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PFWI_VAMP_NEG THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `a2 + &1 / &2`] THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `ns_ldom (ns69_h c)` THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pfwi_f2] THEN
  SIMP_TAC[CNJ_VSUM; ASSUME `FINITE(Hs1:int->bool)`; ASSUME `FINITE(Hs2:int->bool)`] THEN
  GEN_REWRITE_TAC LAND_CONV
   [MATCH_MP NS_PFWI_F2C_VSUM_NEG (ASSUME `!m:int. m IN Hs1 ==> --m IN Hs1`)] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `m1:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV
   [MATCH_MP NS_PFWI_F2C_VSUM_NEG (ASSUME `!m:int. m IN Hs2 ==> --m IN Hs2`)] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `m2:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `--m1 + --m2 = --m <=> m1 + m2 = (m:int)` SUBST1_TAC THENL
   [INT_ARITH_TAC; ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[CNJ_CX] THEN USE_THEN "tt" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* NS_PFWI_F2_CONJ: conjugate symmetry of the F2 amplitudes.                 *)
let NS_PFWI_F2_CONJ = prove
 (`!(c:ns69ctx) (g:ns69geo) us a1 a2 (Hs1:int->bool) (Hs2:int->bool)
    (wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex).
     ns69_setup c g us /\ 8 <= ns69g_n0 g /\ ns_pfwi_f2hyp c g us a1 a2 Hs1 Hs2 wpot1 wpot2
     ==> !lab (m:int) i (p:real^(3,2)finite_sum).
           ns_pfwi_f2x c g us Hs1 Hs2 wpot1 wpot2 lab (--m) i p =
           cnj(ns_pfwi_f2x c g us Hs1 Hs2 wpot1 wpot2 lab m i p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `m:int`; `i:num`; `p:real^(3,2)finite_sum`] THEN
  SUBGOAL_THEN `ns69_fixed c` ASSUME_TAC THENL [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  SUBGOAL_THEN `--m IN ns_pfwi_h12 Hs1 Hs2 <=> m IN ns_pfwi_h12 Hs1 Hs2` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PFWI_F2C_H12_NEG THEN ASM_MESON_TAC[ns_pfwi_f2hyp]; ALL_TAC] THEN
  REWRITE_TAC[ns_pfwi_f2x] THEN ASM_REWRITE_TAC[] THEN
  COND_CASES_TAC THEN REWRITE_TAC[CNJ_CX] THEN
  MATCH_MP_TAC NS_PFWI_F2C_F2_CNJ THEN MAP_EVERY EXISTS_TAC [`a1:real`; `a2:real`] THEN
  ASM_REWRITE_TAC[]);;

print_string "NS_PFWI_F2C_F5_LOADED\n";;

