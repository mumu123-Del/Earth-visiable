(* ========================================================================= *)
(* ns_pf_wave_int_f2a.ml: the F2 definitions and the polar layer of          *)
(* F2 = NS_PF_WAVE_WWINT, on top of ns_pf_wave_int_f1.ml. Definitions:       *)
(* ns_pfwi_f2hyp (the hypotheses of F2), the chart jets ns_pfwi_jt, the      *)
(* complexified transport ns_pfwi_kt, the pair coefficient ns_pfwi_tt, the   *)
(* harmonic set ns_pfwi_h12, the F2 amplitudes ns_pfwi_f2 and ns_pfwi_f2x,   *)
(* the interaction field ns_pfwi_X, the F2 remainder ns_pfwi_f2rem and the   *)
(* label field ns_pfwi_lf. Results: NS_PFWI_X_BRIDGE, NS_PFWI_MT_PW,         *)
(* NS_PFWI_LF_MT, NS_PFWI_X_POLAR, NS_PFWI_X_TRIG, NS_PFWI_TRIG_INT3.        *)
(* ========================================================================= *)

needs "src/ns_pf_wave_int_f1.ml";;

prioritize_real();;

type_invention_error := true;;

(* ========================================================================= *)
(* Fragment f12: F2 = NS_PF_WAVE_WWINT, definitions.  For a label, harmonic *)
(* m and amplitude C, the chart jets of the wave term (value, D_r and D_z    *)
(* with the frequency, and the azimuthal derivative over R); the complex    *)
(* transport coefficient of two jet families (the complexified cylindrical  *)
(* transport, NS_PF_WC_K_TRANS2); the F2 amplitude of harmonic m (the sum   *)
(* of the pair coefficients with m1 + m2 = m); the interaction field X and  *)
(* the F2 remainder; the label field (one label, all harmonics).            *)
(* ========================================================================= *)

let ns_pfwi_f2hyp = new_definition
 `ns_pfwi_f2hyp (c:ns69ctx) (g:ns69geo) us a1 a2 (Hs1:int->bool) (Hs2:int->bool)
     (wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
     (wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) <=>
    FINITE Hs1 /\ ~(&0 IN Hs1) /\ (!m. m IN Hs1 ==> --m IN Hs1) /\
    FINITE Hs2 /\ ~(&0 IN Hs2) /\ (!m. m IN Hs2 ==> --m IN Hs2) /\
    (!m i. m IN Hs1 /\ 1 <= i /\ i <= 3
           ==> ns_wcls_cut c g (ns_lenv c g us) (a1 + &1 / &2) (\lab. wpot1 lab m i) /\
               ns_wcls_cut c g (ns_lenv c g us) a1 (\lab. ns_vamp c g us wpot1 lab m i)) /\
    (!m i. m IN Hs2 /\ 1 <= i /\ i <= 3
           ==> ns_wcls_cut c g (ns_lenv c g us) (a2 + &1 / &2) (\lab. wpot2 lab m i) /\
               ns_wcls_cut c g (ns_lenv c g us) a2 (\lab. ns_vamp c g us wpot2 lab m i)) /\
    (!lab m i p. wpot1 lab (--m) i p = cnj(wpot1 lab m i p)) /\
    (!lab m i p. wpot2 lab (--m) i p = cnj(wpot2 lab m i p))`;;

(* The chart jets: j = 1 radial, j = 2 axial, j = 4 azimuthal over R, else  *)
(* the value.                                                                *)
let ns_pfwi_jt = new_definition
 `ns_pfwi_jt (c:ns69ctx) (g:ns69geo) us lab (m:int) (C:num->real^(3,2)finite_sum->complex) j i
             (p:real^(3,2)finite_sum) =
    if j = 1 then ns_cop_r (ns69_h c) (ns_lband lab) (C i) p +
                  ii * Cx(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m * ns_lnorm c g us lab p$1) * C i p
    else if j = 2 then ns_cop_z (ns69_h c) (ns_lband lab) (C i) p +
                  ii * Cx(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m * ns_lnorm c g us lab p$3) * C i p
    else if j = 4 then ii * Cx(ns_pf_sb_aint c g us lab m / (fstcart p)$1) * C i p
    else C i p`;;

(* The complexified cylindrical transport (v.grad)u in chart jets.          *)
let ns_pfwi_kt = new_definition
 `ns_pfwi_kt (v:num->num->complex) (u:num->num->complex) x1 i =
    if i = 1 then v 0 1 * u 1 1 + v 0 2 * (u 4 1 - u 0 2 / Cx x1) + v 0 3 * u 2 1
    else if i = 2 then v 0 1 * u 1 2 + v 0 2 * (u 4 2 + u 0 1 / Cx x1) + v 0 3 * u 2 2
    else v 0 1 * u 1 3 + v 0 2 * u 4 3 + v 0 3 * u 2 3`;;

(* The pair coefficient: (w1.grad)w2 + (w2.grad)w1.                          *)
let ns_pfwi_tt = new_definition
 `ns_pfwi_tt (c:ns69ctx) (g:ns69geo) us lab (m1:int) (C1:num->real^(3,2)finite_sum->complex)
             (m2:int) (C2:num->real^(3,2)finite_sum->complex) i (p:real^(3,2)finite_sum) =
    ns_pfwi_kt (\j k. ns_pfwi_jt c g us lab m1 C1 j k p) (\j k. ns_pfwi_jt c g us lab m2 C2 j k p)
               ((fstcart p)$1) i +
    ns_pfwi_kt (\j k. ns_pfwi_jt c g us lab m2 C2 j k p) (\j k. ns_pfwi_jt c g us lab m1 C1 j k p)
               ((fstcart p)$1) i`;;

let ns_pfwi_h12 = new_definition
 `ns_pfwi_h12 (Hs1:int->bool) (Hs2:int->bool) =
    {m:int | ?m1 m2. m1 IN Hs1 /\ m2 IN Hs2 /\ m = m1 + m2 /\ ~(m = &0)}`;;

(* The F2 amplitude of harmonic m.                                          *)
let ns_pfwi_f2 = new_definition
 `ns_pfwi_f2 (c:ns69ctx) (g:ns69geo) us (Hs1:int->bool) (Hs2:int->bool)
             (wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
             (wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
             lab (m:int) i (p:real^(3,2)finite_sum) =
    vsum Hs1 (\m1. vsum Hs2 (\m2. if m1 + m2 = m
                                  then ns_pfwi_tt c g us lab m1 (ns_vamp c g us wpot1 lab m1)
                                                  m2 (ns_vamp c g us wpot2 lab m2) i p
                                  else Cx(&0)))`;;

let ns_pfwi_f2x = new_definition
 `ns_pfwi_f2x (c:ns69ctx) (g:ns69geo) us (Hs1:int->bool) (Hs2:int->bool)
              (wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
              (wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
              lab (m:int) i (p:real^(3,2)finite_sum) =
    if p IN ns_ldom (ns69_h c) /\ m IN ns_pfwi_h12 Hs1 Hs2 /\ lab IN ns_labels c g /\ 1 <= i /\ i <= 3
    then ns_pfwi_f2 c g us Hs1 Hs2 wpot1 wpot2 lab m i p else Cx(&0)`;;

(* The interaction field of two wave fields (lifted).                        *)
let ns_pfwi_X = new_definition
 `ns_pfwi_X (c:ns69ctx) (g:ns69geo) us (Hs1:int->bool) (Hs2:int->bool)
            (wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
            (wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) =
    \z y. vsum(1..3) (\j. ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs1 wpot1) z y$j %
                          ns_gpartial (ns69_h c) j (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs2 wpot2)) z y) +
          vsum(1..3) (\j. ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs2 wpot2) z y$j %
                          ns_gpartial (ns69_h c) j (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs1 wpot1)) z y)`;;

let ns_pfwi_f2rem = new_definition
 `ns_pfwi_f2rem (c:ns69ctx) (g:ns69geo) us (Hs1:int->bool) (Hs2:int->bool)
                (wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
                (wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) =
    ns_phys (ns69_h c)
      (\z y. ns_pfwi_X c g us Hs1 Hs2 wpot1 wpot2 z y - ns_amean (ns_pfwi_X c g us Hs1 Hs2 wpot1 wpot2) z y -
             ns_wave_field c g us (ns_pfwi_h12 Hs1 Hs2) (&2 * ns_aexp (ns69_h c) + &1 / &2)
               (\lab m i p. ns_pfwi_f2x c g us Hs1 Hs2 wpot1 wpot2 lab m i p) z y)`;;

(* One label, all harmonics (physical, unnormalized).                        *)
let ns_pfwi_lf = new_definition
 `ns_pfwi_lf (c:ns69ctx) (g:ns69geo) us lab (H:int->bool) (C:int->num->real^(3,2)finite_sum->complex) =
    \x:real^(3,1)finite_sum. vsum H (\m. ns_pf_wc_pterm c g us lab m (C m) (vec 0) x)`;;

(* Cylindrical components and derivatives are linear.                        *)
let NS_PFWI_CYL_VSUM = prove
 (`!(s:A->bool) (f:A->real^(3,1)finite_sum->real^3) w.
     FINITE s ==> ns_pfpol_cyl (\x. vsum s (\k. f k x)) w = vsum s (\k. ns_pfpol_cyl (f k) w)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfpol_cyl] THEN
  SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN
  ASM_SIMP_TAC[VSUM_COMPONENT; DIMINDEX_3; ARITH; DOT_LSUM; VECTOR_3]);;

let NS_PFWI_CD_VSUM = prove
 (`!(s:A->bool) (f:A->real^(3,1)finite_sum->real^3) i k w.
     FINITE s /\ 1 <= k /\ k <= 3 /\ (!a. a IN s ==> f a differentiable (at (ns_pfpol_pol w)))
     ==> ns_pfpol_cd (\x. vsum s (\a. f a x)) i k w = sum s (\a. ns_pfpol_cd (f a) i k w)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfpol_cd] THEN
  SUBGOAL_THEN `(\w. lift(ns_pfpol_cyl (\x. vsum s (\a. (f:A->real^(3,1)finite_sum->real^3) a x)) w$k)) =
                (\w. vsum s (\a. lift(ns_pfpol_cyl (f a) w$k)))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `v:real^(3,1)finite_sum` THEN
    ASM_SIMP_TAC[NS_PFWI_CYL_VSUM; VSUM_COMPONENT; DIMINDEX_3; LIFT_SUM; o_DEF];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`i:num`; `\a:A. \w:real^(3,1)finite_sum. lift(ns_pfpol_cyl ((f:A->real^(3,1)finite_sum->real^3) a) w$k)`;
                 `s:A->bool`; `w:real^(3,1)finite_sum`] PARTIAL_DERIVATIVE_VSUM) THEN
  ASM_SIMP_TAC[NS_PF_POLAR_CYL_DIFF; ETA_AX] THEN DISCH_THEN(K ALL_TAC) THEN
  ASM_SIMP_TAC[DROP_VSUM; o_DEF]);;

(* A conjugate-symmetric finite sum is real.                                 *)
let NS_PFWI_SUM_REAL = prove
 (`!(H:int->bool) (f:int->complex).
     FINITE H /\ (!m. m IN H ==> --m IN H) /\ (!m. m IN H ==> f(--m) = cnj(f m))
     ==> real(vsum H f)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_CNJ] THEN ASM_SIMP_TAC[CNJ_VSUM] THEN
  CONV_TAC SYM_CONV THEN
  MP_TAC(ISPECL [`f:int->complex`; `\m:int. --m`; `H:int->bool`] VSUM_BIJECTION) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[] THEN X_GEN_TAC `y:int` THEN DISCH_TAC THEN REWRITE_TAC[EXISTS_UNIQUE] THEN
    EXISTS_TAC `--y:int` THEN ASM_SIMP_TAC[INT_NEG_NEG] THEN INT_ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[]]);;

print_string "NS_PFWI_F12A_LOADED\n";;

(* ========================================================================= *)
(* Fragment f13: polar form of a label field.  With conjugate-symmetric     *)
(* amplitudes on a symmetric harmonic set, the cylindrical components and    *)
(* derivatives of the label field are the (real) complex sums of the chart   *)
(* jets times the phases (NS_PFWI_LF_POLAR).                                 *)
(* ========================================================================= *)

let NS_PFWI_EE_NEG = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (m:int) th (G:real^(3,2)finite_sum).
     cexp(ii * Cx(ns_pf_sb_aint c g us lab (--m) * th + ns_pf_sb_crem c g us lab (--m) G)) =
     cnj(cexp(ii * Cx(ns_pf_sb_aint c g us lab m * th + ns_pf_sb_crem c g us lab m G)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[CNJ_CEXP; CNJ_MUL; CNJ_II; CNJ_CX] THEN AP_TERM_TAC THEN
  REWRITE_TAC[ns_pf_sb_aint; ns_pf_sb_crem; int_neg_th] THEN
  REWRITE_TAC[CX_ADD; CX_MUL; CX_NEG; CX_SUB] THEN CONV_TAC COMPLEX_RING);;

(* A real multiple of a conjugate-symmetric sum, from its real parts.        *)
let NS_PFWI_CX_SUM_RE = prove
 (`!(H:int->bool) (f:int->complex) (x:int->real) z0.
     FINITE H /\ (!m. m IN H ==> --m IN H) /\ (!m. m IN H ==> f(--m) = cnj(f m)) /\ real z0 /\
     (!m. m IN H ==> x m = Re(z0 * f m))
     ==> Cx(sum H x) = z0 * vsum H f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `sum H (x:int->real) = Re(z0 * vsum H f)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL; RE_VSUM] THEN MATCH_MP_TAC SUM_EQ THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[GSYM REAL] THEN MATCH_MP_TAC REAL_MUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PFWI_SUM_REAL THEN ASM_REWRITE_TAC[]);;

(* The polar form of a label field.                                         *)
let NS_PFWI_LF_POLAR = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (H:int->bool) (C:int->num->real^(3,2)finite_sum->complex)
    (w:real^(3,1)finite_sum) G s.
     ns69_fixed c /\ ns_slot_system c g /\ FINITE H /\ (!m. m IN H ==> --m IN H) /\
     &0 < fstcart w$1 /\
     ns_pfpol_gr (ns69_h c) (ns_lband lab) (vec 0) (ns_chart (ns69_h c) (ns_lband lab) (fstcart w)) = G /\
     G IN ns_Edom c g lab /\ open s /\ G IN s /\
     (!m k q. m IN H /\ 1 <= k /\ k <= 3 /\ q IN s ==> C (--m) k q = cnj(C m k q)) /\
     (!m k. m IN H /\ 1 <= k /\ k <= 3 ==> C m k differentiable (at G)) /\
     (!m. m IN H ==> ns_pf_wc_pterm c g us lab m (C m) (vec 0) differentiable (at (ns_pfpol_pol w)))
     ==> !i. 1 <= i /\ i <= 3
             ==> Cx(ns_pfpol_cyl (ns_pfwi_lf c g us lab H C) w$i) =
                   vsum H (\m. ns_pfwi_jt c g us lab m (C m) 0 i G *
                               cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart w) +
                                            ns_pf_sb_crem c g us lab m G))) /\
                 Cx(ns_pfpol_cd (ns_pfwi_lf c g us lab H C) 1 i w) =
                   Cx(inv(sqrt(ns_bQ (ns_lband lab)))) *
                   vsum H (\m. ns_pfwi_jt c g us lab m (C m) 1 i G *
                               cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart w) +
                                            ns_pf_sb_crem c g us lab m G))) /\
                 Cx(ns_pfpol_cd (ns_pfwi_lf c g us lab H C) 2 i w) =
                   Cx(inv(sqrt(ns_bQ (ns_lband lab)))) *
                   vsum H (\m. ns_pfwi_jt c g us lab m (C m) 2 i G *
                               cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart w) +
                                            ns_pf_sb_crem c g us lab m G))) /\
                 Cx(ns_pfpol_cd (ns_pfwi_lf c g us lab H C) 4 i w) =
                   Cx((fstcart G)$1) *
                   vsum H (\m. ns_pfwi_jt c g us lab m (C m) 4 i G *
                               cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart w) +
                                            ns_pf_sb_crem c g us lab m G)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~((fstcart(G:real^(3,2)finite_sum))$1 = &0)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_EDOM_LDOM) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `G:real^(3,2)finite_sum`) THEN
    ASM_REWRITE_TAC[ns_ldom; ns_cdom; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `EE = \m:int. cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart(w:real^(3,1)finite_sum)) +
                                      ns_pf_sb_crem c g us lab m G))` THEN
  SUBGOAL_THEN `!m:int. cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart(w:real^(3,1)finite_sum)) +
                                     ns_pf_sb_crem c g us lab m G)) = EE m` (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "EE" THEN REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!m:int. EE(--m) = cnj(EE m)` ASSUME_TAC THENL
   [EXPAND_TAC "EE" THEN REWRITE_TAC[NS_PFWI_EE_NEG]; ALL_TAC] THEN
  (* the term facts *)
  SUBGOAL_THEN
   `!m. m IN H
        ==> ns_pfpol_cyl (ns_pf_wc_pterm c g us lab m ((C:int->num->real^(3,2)finite_sum->complex) m) (vec 0)) w$i =
              Re(Cx(&1) * (ns_pfwi_jt c g us lab m (C m) 0 i G * EE m)) /\
            ns_pfpol_cd (ns_pf_wc_pterm c g us lab m (C m) (vec 0)) 1 i w =
              Re(Cx(inv(sqrt(ns_bQ (ns_lband lab)))) * (ns_pfwi_jt c g us lab m (C m) 1 i G * EE m)) /\
            ns_pfpol_cd (ns_pf_wc_pterm c g us lab m (C m) (vec 0)) 2 i w =
              Re(Cx(inv(sqrt(ns_bQ (ns_lband lab)))) * (ns_pfwi_jt c g us lab m (C m) 2 i G * EE m)) /\
            ns_pfpol_cd (ns_pf_wc_pterm c g us lab m (C m) (vec 0)) 4 i w =
              Re(Cx((fstcart G)$1) * (ns_pfwi_jt c g us lab m (C m) 4 i G * EE m))`
  ASSUME_TAC THENL
   [X_GEN_TAC `m:int` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `m:int`;
                   `(C:int->num->real^(3,2)finite_sum->complex) m`; `vec 0:real^2`; `w:real^(3,1)finite_sum`;
                   `G:real^(3,2)finite_sum`; `i:num`] NS_PF_WC_TERM_CD) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[ns_pfwi_jt; ARITH] THEN
    EXPAND_TAC "EE" THEN REWRITE_TAC[COMPLEX_MUL_LID; COMPLEX_MUL_ASSOC] THEN
    AP_TERM_TAC THEN REWRITE_TAC[CX_DIV] THEN
    UNDISCH_TAC `~((fstcart(G:real^(3,2)finite_sum))$1 = &0)` THEN
    REWRITE_TAC[GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD;
    ALL_TAC] THEN
  (* the conjugate symmetry of the jets *)
  SUBGOAL_THEN
   `!m j. m IN H
          ==> ns_pfwi_jt c g us lab (--m) ((C:int->num->real^(3,2)finite_sum->complex) (--m)) j i G * EE(--m) =
              cnj(ns_pfwi_jt c g us lab m (C m) j i G * EE m)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[CNJ_MUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`ns69_h c`; `ns_lband lab`; `s:real^(3,2)finite_sum->bool`;
                   `(C:int->num->real^(3,2)finite_sum->complex) m i`; `(C:int->num->real^(3,2)finite_sum->complex) (--m) i`;
                   `G:real^(3,2)finite_sum`] NS_PFWI_COP_CNJ) THEN
    ASM_SIMP_TAC[] THEN STRIP_TAC THEN
    REWRITE_TAC[ns_pfwi_jt] THEN
    ASM_CASES_TAC `j = 1` THEN ASM_REWRITE_TAC[] THEN
    TRY(ASM_CASES_TAC `j = 2` THEN ASM_REWRITE_TAC[]) THEN
    TRY(ASM_CASES_TAC `j = 4` THEN ASM_REWRITE_TAC[]) THEN
    ASM_SIMP_TAC[CNJ_ADD; CNJ_MUL; CNJ_II; CNJ_CX; int_neg_th; ns_pf_sb_aint] THEN
    REWRITE_TAC[REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG; CX_NEG; real_div; CX_MUL; CX_INV] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[ns_pfwi_lf] THEN
  ASM_SIMP_TAC[NS_PFWI_CYL_VSUM; NS_PFWI_CD_VSUM; ETA_AX; VSUM_COMPONENT; DIMINDEX_3] THEN
  CONJ_TAC THENL [GEN_REWRITE_TAC RAND_CONV [GSYM COMPLEX_MUL_LID]; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_PFWI_CX_SUM_RE THEN ASM_SIMP_TAC[REAL_CX]);;

print_string "NS_PFWI_F13A_LOADED\n";;

(* ========================================================================= *)
(* Fragment f14: the transport of one label field by another in polar form  *)
(* (NS_PFWI_LF_MT): the cylindrical components are inv(sqrt Q) times the    *)
(* double sum over the harmonic pairs of the pair coefficients times the    *)
(* product of the phases.                                                    *)
(* ========================================================================= *)

(* The complex transport is bilinear in the jet families.                    *)
let NS_PFWI_KT_BILIN = prove
 (`!(H1:A->bool) (H2:B->bool) (f:A->num->num->complex) (h:B->num->num->complex) x1 i.
     FINITE H1 /\ FINITE H2
     ==> ns_pfwi_kt (\j k. vsum H1 (\m1. f m1 j k)) (\j k. vsum H2 (\m2. h m2 j k)) x1 i =
         vsum H1 (\m1. vsum H2 (\m2. ns_pfwi_kt (f m1) (h m2) x1 i))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfwi_kt] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[VSUM_ADD; VSUM_SUB; VSUM_COMPLEX_LMUL; VSUM_COMPLEX_RMUL; complex_div] THEN
  COND_CASES_TAC THEN ASM_SIMP_TAC[VSUM_ADD; VSUM_SUB; VSUM_COMPLEX_LMUL; VSUM_COMPLEX_RMUL; complex_div]);;

(* Scalar factors of the two jet families multiply.                          *)
let NS_PFWI_KT_SCALE = prove
 (`!(a:num->num->complex) (b:num->num->complex) e1 e2 x1 i.
     ns_pfwi_kt (\j k. a j k * e1) (\j k. b j k * e2) x1 i = ns_pfwi_kt a b x1 i * (e1 * e2)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pfwi_kt; complex_div] THEN
  SPEC_TAC(`inv(Cx x1)`,`d:complex`) THEN GEN_TAC THEN
  ASM_CASES_TAC `i = 1` THEN ASM_REWRITE_TAC[] THENL [CONV_TAC COMPLEX_RING; ALL_TAC] THEN
  ASM_CASES_TAC `i = 2` THEN ASM_REWRITE_TAC[] THEN CONV_TAC COMPLEX_RING);;

print_string "NS_PFWI_F14A_LOADED\n";;

(* The transport of a label field by another, polar form.                    *)
let NS_PFWI_LF_MT = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (H1:int->bool) (H2:int->bool)
    (C1:int->num->real^(3,2)finite_sum->complex) (C2:int->num->real^(3,2)finite_sum->complex)
    (w:real^(3,1)finite_sum) G s.
     ns69_fixed c /\ ns_slot_system c g /\
     FINITE H1 /\ (!m. m IN H1 ==> --m IN H1) /\ FINITE H2 /\ (!m. m IN H2 ==> --m IN H2) /\
     &0 < fstcart w$1 /\
     ns_pfpol_gr (ns69_h c) (ns_lband lab) (vec 0) (ns_chart (ns69_h c) (ns_lband lab) (fstcart w)) = G /\
     G IN ns_Edom c g lab /\ open s /\ G IN s /\
     (!m k q. m IN H1 /\ 1 <= k /\ k <= 3 /\ q IN s ==> C1 (--m) k q = cnj(C1 m k q)) /\
     (!m k q. m IN H2 /\ 1 <= k /\ k <= 3 /\ q IN s ==> C2 (--m) k q = cnj(C2 m k q)) /\
     (!m k. m IN H1 /\ 1 <= k /\ k <= 3 ==> C1 m k differentiable (at G)) /\
     (!m k. m IN H2 /\ 1 <= k /\ k <= 3 ==> C2 m k differentiable (at G)) /\
     (!m. m IN H1 ==> ns_pf_wc_pterm c g us lab m (C1 m) (vec 0) differentiable (at (ns_pfpol_pol w))) /\
     (!m. m IN H2 ==> ns_pf_wc_pterm c g us lab m (C2 m) (vec 0) differentiable (at (ns_pfpol_pol w)))
     ==> !i. 1 <= i /\ i <= 3
             ==> Cx(ns_pfpol_cyl (\z. ns_pfwi_mt (ns_pfwi_lf c g us lab H1 C1) (ns_pfwi_lf c g us lab H2 C2) z) w$i) =
                 Cx(inv(sqrt(ns_bQ (ns_lband lab)))) *
                 vsum H1 (\m1. vsum H2 (\m2. ns_pfwi_tt c g us lab m1 (C1 m1) m2 (C2 m2) i G *
                   (cexp(ii * Cx(ns_pf_sb_aint c g us lab m1 * drop(sndcart w) + ns_pf_sb_crem c g us lab m1 G)) *
                    cexp(ii * Cx(ns_pf_sb_aint c g us lab m2 * drop(sndcart w) + ns_pf_sb_crem c g us lab m2 G)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_chart (ns69_h c) (ns_lband lab) (fstcart(w:real^(3,1)finite_sum)) = fstcart(G:real^(3,2)finite_sum)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pfpol_gr (ns69_h c) (ns_lband lab) (vec 0)
                   (ns_chart (ns69_h c) (ns_lband lab) (fstcart(w:real^(3,1)finite_sum))) = G` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[NS_PF_POLAR_GR];
    ALL_TAC] THEN
  SUBGOAL_THEN `fstcart(w:real^(3,1)finite_sum)$1 = sqrt(ns_bQ (ns_lband lab)) * (fstcart(G:real^(3,2)finite_sum))$1 /\
                ~(sqrt(ns_bQ (ns_lband lab)) = &0) /\ ~((fstcart(G:real^(3,2)finite_sum))$1 = &0)`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `ns_lband lab` NS_PF_POLAR_BQ_POS) THEN DISCH_TAC THEN
    SUBGOAL_THEN `&0 < sqrt(ns_bQ (ns_lband lab))` ASSUME_TAC THENL
     [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN
    UNDISCH_TAC `ns_chart (ns69_h c) (ns_lband lab) (fstcart(w:real^(3,1)finite_sum)) = fstcart(G:real^(3,2)finite_sum)` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[ns_chart; VECTOR_3] THEN
    UNDISCH_TAC `&0 < fstcart(w:real^(3,1)finite_sum)$1` THEN
    UNDISCH_TAC `&0 < sqrt(ns_bQ (ns_lband lab))` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ABBREV_TAC `EE = \m:int. cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart(w:real^(3,1)finite_sum)) +
                                      ns_pf_sb_crem c g us lab m G))` THEN
  SUBGOAL_THEN `!m:int. cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart(w:real^(3,1)finite_sum)) +
                                     ns_pf_sb_crem c g us lab m G)) = EE m` ASSUME_TAC THENL
   [EXPAND_TAC "EE" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `H1:int->bool`;
                 `C1:int->num->real^(3,2)finite_sum->complex`; `w:real^(3,1)finite_sum`;
                 `G:real^(3,2)finite_sum`; `s:real^(3,2)finite_sum->bool`] NS_PFWI_LF_POLAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "P1") THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `H2:int->bool`;
                 `C2:int->num->real^(3,2)finite_sum->complex`; `w:real^(3,1)finite_sum`;
                 `G:real^(3,2)finite_sum`; `s:real^(3,2)finite_sum->bool`] NS_PFWI_LF_POLAR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "P2") THEN
  SUBGOAL_THEN `ns_pfwi_lf c g us lab H1 C1 differentiable (at (ns_pfpol_pol w)) /\
                ns_pfwi_lf c g us lab H2 C2 differentiable (at (ns_pfpol_pol w))` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_pfwi_lf] THEN CONJ_TAC THEN MATCH_MP_TAC DIFFERENTIABLE_VSUM THEN ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN
   `vsum H1 (\m1. vsum H2 (\m2. ns_pfwi_tt c g us lab m1 (C1 m1) m2 (C2 m2) i G * (EE m1 * EE m2))) =
    ns_pfwi_kt (\j k. vsum H1 (\m. ns_pfwi_jt c g us lab m (C1 m) j k G * EE m))
               (\j k. vsum H2 (\m. ns_pfwi_jt c g us lab m (C2 m) j k G * EE m)) ((fstcart G)$1) i +
    ns_pfwi_kt (\j k. vsum H2 (\m. ns_pfwi_jt c g us lab m (C2 m) j k G * EE m))
               (\j k. vsum H1 (\m. ns_pfwi_jt c g us lab m (C1 m) j k G * EE m)) ((fstcart G)$1) i`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[NS_PFWI_KT_BILIN; NS_PFWI_KT_SCALE] THEN
    MP_TAC(ISPECL [`\(m2:int) (m1:int). ns_pfwi_kt (\j k. ns_pfwi_jt c g us lab m2 ((C2:int->num->real^(3,2)finite_sum->complex) m2) j k G)
                                          (\j k. ns_pfwi_jt c g us lab m1 ((C1:int->num->real^(3,2)finite_sum->complex) m1) j k G)
                                          ((fstcart G)$1) i * ((EE:int->complex) m2 * EE m1)`;
                   `H2:int->bool`; `H1:int->bool`] VSUM_SWAP) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    ASM_SIMP_TAC[GSYM VSUM_ADD; FINITE_NUMSEG] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `m1:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[GSYM VSUM_ADD] THEN
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `m2:int` THEN DISCH_TAC THEN REWRITE_TAC[ns_pfwi_tt] THEN
    CONV_TAC COMPLEX_RING;
    ALL_TAC] THEN
  REWRITE_TAC[ns_pfwi_kt] THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST_ALL_TAC) THEN REWRITE_TAC[ARITH] THEN
  REWRITE_TAC[ns_pfwi_mt; NS_PF_POLAR_CYL_COMPONENTS; DOT_LADD; VECTOR_ADD_COMPONENT] THEN
  MP_TAC(ISPECL [`ns_pfwi_lf c g us lab H1 C1`; `ns_pfwi_lf c g us lab H2 C2`; `w:real^(3,1)finite_sum`]
                NS_PF_WC_K_TRANS2) THEN
  MP_TAC(ISPECL [`ns_pfwi_lf c g us lab H2 C2`; `ns_pfwi_lf c g us lab H1 C1`; `w:real^(3,1)finite_sum`]
                NS_PF_WC_K_TRANS2) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CX_ADD; CX_MUL; CX_SUB; CX_DIV] THEN
  USE_THEN "P1" (fun th -> MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th) THEN MP_TAC(SPEC `3` th)) THEN
  USE_THEN "P2" (fun th -> MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th) THEN MP_TAC(SPEC `3` th)) THEN
  REWRITE_TAC[ARITH] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CX_MUL; CX_INV] THEN
  UNDISCH_TAC `~(sqrt(ns_bQ (ns_lband lab)) = &0)` THEN
  UNDISCH_TAC `~((fstcart(G:real^(3,2)finite_sum))$1 = &0)` THEN
  REWRITE_TAC[GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD);;

print_string "NS_PFWI_F14_LOADED\n";;

(* ========================================================================= *)
(* Fragment f15: the interaction field off the axis.  The lifted wave       *)
(* velocity is the wave field of the velocity amplitudes and its graph      *)
(* partials are physical partials (NS_PFWI_W_GP), so X is the bilinear      *)
(* transport of the two physical wave fields (NS_PFWI_X_BRIDGE).  Near an   *)
(* off-axis point one of two distinct labels has no amplitude               *)
(* (NS_PFWI_EXCL_NEAR, from NS_PF_STATE_ONE_LABEL_X and the closed          *)
(* supports), so the transport is the sum over the active labels of the    *)
(* transport of the label fields (NS_PFWI_MT_PW).                            *)
(* ========================================================================= *)

let NS_PFWI_W_GP = prove
 (`!(c:ns69ctx) (g:ns69geo) us a (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (x:real^(3,1)finite_sum).
     ns69_setup c g us /\ FINITE Hs /\ ~(&0 IN Hs) /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3
            ==> ns_wcls_cut c g (ns_lenv c g us) (a + &1 / &2) (\lab. wpot lab m i) /\
                ns_wcls_cut c g (ns_lenv c g us) a (\lab. ns_vamp c g us wpot lab m i)) /\
     &0 < ns_rr2 x /\ x IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)
     ==> ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs wpot) x (ns_yph (ns69_h c) (ns_mer x)) =
           ns_phys (ns69_h c) (ns_wave_field c g us Hs (ns_aexp (ns69_h c)) (ns_vamp c g us wpot)) x /\
         (!j. ns_gpartial (ns69_h c) j (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs wpot)) x
                (ns_yph (ns69_h c) (ns_mer x)) =
              partial_derivative j
                (ns_phys (ns69_h c) (ns_wave_field c g us Hs (ns_aexp (ns69_h c)) (ns_vamp c g us wpot))) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN
   `!w y. &0 < ns_rr2 w /\ drop(sndcart w) < &1
          ==> ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs wpot) w y =
              ns_wave_field c g us Hs (ns_aexp (ns69_h c)) (ns_vamp c g us wpot) w y`
  (LABEL_TAC "weq") THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[ns_wave_pot] THEN
    FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_WC_WAVE_CURL_GEN) THEN
    DISCH_THEN(MP_TAC o SPECL [`Hs:int->bool`; `ns_aexp (ns69_h c) - &1 / &2`;
                               `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                               `w:real^(3,1)finite_sum`; `y:real^2`]) THEN
    REWRITE_TAC[REAL_SUB_ADD; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN EXISTS_TAC `a + &1 / &2` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `drop(sndcart(x:real^(3,1)finite_sum)) < &1` ASSUME_TAC THENL
   [UNDISCH_TAC `x IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)` THEN
    SIMP_TAC[ns_local_domain; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `open {w:real^((3,1)finite_sum,2)finite_sum |
                       &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)} /\
                pastecart x (ns_yph (ns69_h c) (ns_mer x)) IN
                {w:real^((3,1)finite_sum,2)finite_sum |
                       &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)}`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_SB_OPEN_LIFT] THEN REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ns_phys] THEN USE_THEN "weq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN
  TRANS_TAC EQ_TRANS `ns_gpartial (ns69_h c) j (ns_wave_field c g us Hs (ns_aexp (ns69_h c)) (ns_vamp c g us wpot))
                        x (ns_yph (ns69_h c) (ns_mer x))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_WC_GPARTIAL_LOCAL THEN
    EXISTS_TAC `{w:real^((3,1)finite_sum,2)finite_sum |
                   &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)}` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:real^((3,1)finite_sum,2)finite_sum` THEN
    REWRITE_TAC[IN_ELIM_THM; ns_local_domain] THEN STRIP_TAC THEN
    USE_THEN "weq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`ns69_h c`; `ns_wave_field c g us Hs (ns_aexp (ns69_h c)) (ns_vamp c g us wpot)`;
                   `{w:real^((3,1)finite_sum,2)finite_sum |
                       &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)}`;
                   `x:real^(3,1)finite_sum`; `j:num`] NS_PF_GRAPH_PHYS_PD_ON) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_SB_WAVE_FIELD_LIFT_SMOOTH THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `a:real`] THEN ASM_SIMP_TAC[];
      REWRITE_TAC[ns_phys] THEN DISCH_THEN(ACCEPT_TAC o SYM)]]);;

(* The interaction field off the axis.                                       *)
let NS_PFWI_X_BRIDGE = prove
 (`!(c:ns69ctx) (g:ns69geo) us a1 a2 (Hs1:int->bool) (Hs2:int->bool)
    (wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (x:real^(3,1)finite_sum).
     ns69_setup c g us /\ ns_pfwi_f2hyp c g us a1 a2 Hs1 Hs2 wpot1 wpot2 /\
     &0 < ns_rr2 x /\ x IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)
     ==> ns_pfwi_X c g us Hs1 Hs2 wpot1 wpot2 x (ns_yph (ns69_h c) (ns_mer x)) =
         ns_pfwi_mt (ns_phys (ns69_h c) (ns_wave_field c g us Hs1 (ns_aexp (ns69_h c)) (ns_vamp c g us wpot1)))
                    (ns_phys (ns69_h c) (ns_wave_field c g us Hs2 (ns_aexp (ns69_h c)) (ns_vamp c g us wpot2))) x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pfwi_f2hyp] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `a1:real`; `Hs1:int->bool`;
                 `wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `x:real^(3,1)finite_sum`] NS_PFWI_W_GP) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `a2:real`; `Hs2:int->bool`;
                 `wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `x:real^(3,1)finite_sum`] NS_PFWI_W_GP) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_pfwi_X; ns_pfwi_mt]);;

let NS_PFWI_MT_SYM = prove
 (`!(E:real^(3,1)finite_sum->real^3) u z. ns_pfwi_mt E u z = ns_pfwi_mt u E z`,
  REWRITE_TAC[ns_pfwi_mt] THEN REPEAT GEN_TAC THEN MATCH_ACCEPT_TAC VECTOR_ADD_SYM);;

(* The label chart point depends continuously on the physical point.         *)
let NS_PFWI_LPT2_CONT = prove
 (`!h n. (\x:real^(3,1)finite_sum. ns_lpt2 h n x (ns_yph h (ns_mer x))) continuous_on {x | &0 < ns_rr2 x}`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_lpt2] THEN MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN CONJ_TAC THENL
   [SUBGOAL_THEN `(\x:real^(3,1)finite_sum. ns_chart h n (ns_mer x)) =
                  (\m:real^3. ns_chart h n m) o ns_mer` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN REWRITE_TAC[NS_PF_POLAR_MER_SMOOTH];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^3)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
      SUBGOAL_THEN `(\m:real^3. ns_chart h n m) =
                    (\m. vector[&0; &0; inv(ns_bQ n)] +
                         vector[m$1 / sqrt(ns_bQ n); m$2 / ns_bQ n rpow ns_dexp h; --(m$3) / ns_bQ n]:real^3)`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; ns_chart; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT] THEN
        REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_ADD THEN REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
      MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN REWRITE_TAC[linear] THEN
      REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC];
    SUBGOAL_THEN `(\x:real^(3,1)finite_sum. ns_Jpow (ns_clev h n) (ns_yph h (ns_mer x))) =
                  ns_Jpow (ns_clev h n) o (\x. ns_yph h (ns_mer x))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN REWRITE_TAC[NS_PF_GRAPH_YPH_SMOOTH];
      MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN REWRITE_TAC[NS_PF_CLASSES_JPOW_LINEAR]]]);;

print_string "NS_PFWI_F15A_LOADED\n";;

let NS_PFWI_IN_PCROSS = prove
 (`!(p:real^(M,N)finite_sum) s t. p IN s PCROSS t <=> fstcart p IN s /\ sndcart p IN t`,
  REPEAT GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM PASTECART_FST_SND] THEN
  REWRITE_TAC[PASTECART_IN_PCROSS]);;

(* Off its closed support a label has no amplitude near the point.           *)
let NS_PFWI_SUPP_NEAR = prove
 (`!(c:ns69ctx) (g:ns69geo) P0 a0 (H0:int->bool)
    (Fa:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab (z:real^(3,1)finite_sum).
     ns69_fixed c /\ lab IN ns_labels c g /\
     (!m k. m IN H0 /\ 1 <= k /\ k <= 3 ==> ns_wcls_cut c g P0 a0 (\lab. Fa lab m k)) /\
     &0 < ns_rr2 z /\
     ~(fstcart(ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))) IN ns_Kstar c g lab /\
       sndcart(ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))) IN ns_rect c g (ns69g_r0 g) lab)
     ==> ?U. open U /\ z IN U /\
             (!x m k. x IN U /\ m IN H0 /\ 1 <= k /\ k <= 3
                      ==> Fa lab m k (ns_lpt2 (ns69_h c) (ns_lband lab) x (ns_yph (ns69_h c) (ns_mer x))) = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `{x:real^(3,1)finite_sum | x IN {x | &0 < ns_rr2 x} /\
               ns_lpt2 (ns69_h c) (ns_lband lab) x (ns_yph (ns69_h c) (ns_mer x)) IN
               (:real^(3,2)finite_sum) DIFF (ns_Kstar c g lab PCROSS ns_rect c g (ns69g_r0 g) lab)}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
    REWRITE_TAC[NS_PFWI_LPT2_CONT; NS_FL_OPEN_RR2_POS; GSYM closed] THEN
    MATCH_MP_TAC CLOSED_PCROSS THEN REWRITE_TAC[NS_PF_CLASSES_CLOSED_RECT; ns_Kstar; CLOSED_CLOSURE];
    ASM_REWRITE_TAC[IN_ELIM_THM; IN_DIFF; IN_UNIV; NS_PFWI_IN_PCROSS];
    REWRITE_TAC[IN_ELIM_THM; IN_DIFF; IN_UNIV; NS_PFWI_IN_PCROSS] THEN
    MAP_EVERY X_GEN_TAC [`x:real^(3,1)finite_sum`; `m:int`; `k:num`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P0:num#(int#int#int)#bool->real->real`; `a0:real`;
                   `\lab. (Fa:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k`;
                   `lab:num#(int#int#int)#bool`] NS_PF_SB_SUPPORT_OF_CUT) THEN
    ASM_SIMP_TAC[] THEN
    DISCH_THEN(MP_TAC o SPEC `ns_lpt2 (ns69_h c) (ns_lband lab) x (ns_yph (ns69_h c) (ns_mer x))` o CONJUNCT2) THEN
    UNDISCH_TAC `~(fstcart(ns_lpt2 (ns69_h c) (ns_lband lab) x (ns_yph (ns69_h c) (ns_mer x))) IN ns_Kstar c g lab /\
                   sndcart(ns_lpt2 (ns69_h c) (ns_lband lab) x (ns_yph (ns69_h c) (ns_mer x))) IN
                   ns_rect c g (ns69g_r0 g) lab)` THEN
    REWRITE_TAC[COMPLEX_VEC_0] THEN CONV_TAC TAUT]);;

(* Exclusivity: near an off-axis point one of two distinct labels is silent. *)
let NS_PFWI_EXCL_NEAR = prove
 (`!(c:ns69ctx) (g:ns69geo) us P1 P2 alpha beta (H1:int->bool) (H2:int->bool)
    (A:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (B:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab lab' (z:real^(3,1)finite_sum).
     ns69_setup c g us /\ 6 <= ns69g_n0 g /\
     (!m k. m IN H1 /\ 1 <= k /\ k <= 3 ==> ns_wcls_cut c g P1 alpha (\lab. A lab m k)) /\
     (!m k. m IN H2 /\ 1 <= k /\ k <= 3 ==> ns_wcls_cut c g P2 beta (\lab. B lab m k)) /\
     lab IN ns_labels c g /\ lab' IN ns_labels c g /\ ~(lab = lab') /\ &0 < ns_rr2 z
     ==> ?U. open U /\ z IN U /\
             ((!x m k. x IN U /\ m IN H1 /\ 1 <= k /\ k <= 3
                       ==> A lab m k (ns_lpt2 (ns69_h c) (ns_lband lab) x (ns_yph (ns69_h c) (ns_mer x))) = Cx(&0)) \/
              (!x m k. x IN U /\ m IN H2 /\ 1 <= k /\ k <= 3
                       ==> B lab' m k (ns_lpt2 (ns69_h c) (ns_lband lab') x (ns_yph (ns69_h c) (ns_mer x))) = Cx(&0)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ ns_slot_system c g` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  ASM_CASES_TAC
   `fstcart(ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))) IN ns_Kstar c g lab /\
    sndcart(ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))) IN ns_rect c g (ns69g_r0 g) lab`
  THENL
   [SUBGOAL_THEN
     `~(fstcart(ns_lpt2 (ns69_h c) (ns_lband lab') z (ns_yph (ns69_h c) (ns_mer z))) IN ns_Kstar c g lab' /\
        sndcart(ns_lpt2 (ns69_h c) (ns_lband lab') z (ns_yph (ns69_h c) (ns_mer z))) IN ns_rect c g (ns69g_r0 g) lab')`
    ASSUME_TAC THENL
     [STRIP_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `lab':num#(int#int#int)#bool`;
                     `z:real^(3,1)finite_sum`; `ns_yph (ns69_h c) (ns_mer z)`] NS_PF_STATE_ONE_LABEL_X) THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC NS_PF_STATE_CLEV_LE_ILEV THEN ASM_REWRITE_TAC[] THENL
       [UNDISCH_TAC `(lab:num#(int#int#int)#bool) IN ns_labels c g`;
        UNDISCH_TAC `(lab':num#(int#int#int)#bool) IN ns_labels c g`] THEN
      REWRITE_TAC[ns_labels; IN_ELIM_THM] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P2:num#(int#int#int)#bool->real->real`; `beta:real`;
                   `H2:int->bool`; `B:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                   `lab':num#(int#int#int)#bool`; `z:real^(3,1)finite_sum`] NS_PFWI_SUPP_NEAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `U:real^(3,1)finite_sum->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `U:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P1:num#(int#int#int)#bool->real->real`; `alpha:real`;
                   `H1:int->bool`; `A:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                   `lab:num#(int#int#int)#bool`; `z:real^(3,1)finite_sum`] NS_PFWI_SUPP_NEAR) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `U:real^(3,1)finite_sum->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `U:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[]]);;

print_string "NS_PFWI_F15B_LOADED\n";;

(* Finitely many open neighbourhoods have a common one.                      *)
let NS_PFWI_FIN_INTER = prove
 (`!(H:A->bool) (P:A->(real^(3,1)finite_sum->bool)->bool) (z:real^(3,1)finite_sum).
     FINITE H /\ (!m U V. P m U /\ V SUBSET U ==> P m V) /\
     (!m. m IN H ==> ?U. open U /\ z IN U /\ P m U)
     ==> ?U. open U /\ z IN U /\ (!m. m IN H ==> P m U)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `!m:A. m IN H ==> ?U. open U /\ (z:real^(3,1)finite_sum) IN U /\ P m U` THEN
  UNDISCH_TAC `FINITE (H:A->bool)` THEN SPEC_TAC(`H:A->bool`,`H:A->bool`) THEN
  MATCH_MP_TAC FINITE_INDUCT_STRONG THEN CONJ_TAC THENL
   [DISCH_TAC THEN EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
    REWRITE_TAC[OPEN_UNIV; IN_UNIV; NOT_IN_EMPTY];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`a:A`; `s:A->bool`] THEN STRIP_TAC THEN
  REWRITE_TAC[FORALL_IN_INSERT] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `U2:real^(3,1)finite_sum->bool` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
  FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `U1:real^(3,1)finite_sum->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `U1 INTER U2:real^(3,1)finite_sum->bool` THEN ASM_SIMP_TAC[OPEN_INTER; IN_INTER] THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) && length(fst(strip_forall(concl th))) = 3)) THEN
    EXISTS_TAC `U2:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[INTER_SUBSET];
    X_GEN_TAC `m:A` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) && length(fst(strip_forall(concl th))) = 3)) THEN
    EXISTS_TAC `U1:real^(3,1)finite_sum->bool` THEN ASM_SIMP_TAC[INTER_SUBSET]]);;

(* A label field with vanishing amplitudes vanishes.                          *)
let NS_PFWI_LF_ZERO = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (H:int->bool) (C:int->num->real^(3,2)finite_sum->complex) x.
     (!m k. m IN H /\ 1 <= k /\ k <= 3
            ==> C m k (ns_lpt2 (ns69_h c) (ns_lband lab) x (ns_yph (ns69_h c) (ns_mer x))) = Cx(&0))
     ==> ns_pfwi_lf c g us lab H C x = vec 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfwi_lf; ns_pf_wc_pterm; ns_phys; VECTOR_ADD_RID] THEN
  MATCH_MP_TAC VSUM_EQ_0 THEN X_GEN_TAC `m:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_SB_WAVE_TERM_ZERO THEN ASM_SIMP_TAC[COMPLEX_VEC_0]);;

(* The transport vanishes where one factor vanishes nearby.                  *)
let NS_PFWI_MT_VANISH = prove
 (`!(E:real^(3,1)finite_sum->real^3) u U z.
     open U /\ z IN U /\ (!x. x IN U ==> u x = vec 0)
     ==> ns_pfwi_mt E u z = vec 0 /\ ns_pfwi_mt u E z = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_pfwi_mt E (u:real^(3,1)finite_sum->real^3) z = vec 0` ASSUME_TAC THENL
   [TRANS_TAC EQ_TRANS `ns_pfwi_mt E (\x:real^(3,1)finite_sum. vec 0:real^3) z` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[NS_PFWI_MT_ZERO]] THEN
    MATCH_MP_TAC NS_PFWI_MT_LOCAL THEN EXISTS_TAC `U:real^(3,1)finite_sum->bool` THEN ASM_SIMP_TAC[];
    ASM_MESON_TAC[NS_PFWI_MT_SYM]]);;

(* Off the label's enlarged domain its label field vanishes near the point.  *)
let NS_PFWI_LF_OFF_EDOM = prove
 (`!(c:ns69ctx) (g:ns69geo) us P0 a0 (H:int->bool)
    (A:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab (z:real^(3,1)finite_sum).
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ FINITE H /\ lab IN ns_labels c g /\
     (!m k. m IN H /\ 1 <= k /\ k <= 3 ==> ns_wcls_cut c g P0 a0 (\lab. A lab m k)) /\
     &0 < ns_rr2 z /\ z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2) /\
     ~(ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z)) IN ns_Edom c g lab)
     ==> ?U. open U /\ z IN U /\ (!x. x IN U ==> ns_pfwi_lf c g us lab H (A lab) x = vec 0)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MP_TAC(ISPECL [`H:int->bool`;
                 `\(m:int) (U:real^(3,1)finite_sum->bool).
                    !x k. x IN U /\ 1 <= k /\ k <= 3
                          ==> (A:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k
                                (ns_lpt2 (ns69_h c) (ns_lband lab) x (ns_yph (ns69_h c) (ns_mer x))) = Cx(&0)`;
                 `z:real^(3,1)finite_sum`] NS_PFWI_FIN_INTER) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `m:int` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                   `(A:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m`;
                   `z:real^(3,1)finite_sum`; `ns_yph (ns69_h c) (ns_mer z)`; `ns_bQ (ns69g_n0 g) / &2`]
                  NS_PF_WC_TERM_VANISH) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P0:num#(int#int#int)#bool->real->real`; `a0:real`;
                     `\lab. (A:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k`;
                     `lab:num#(int#int#int)#bool`] NS_PF_SB_SUPPORT_OF_CUT) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `O:real^((3,1)finite_sum,2)finite_sum->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `{x:real^(3,1)finite_sum | &0 < ns_rr2 x /\ pastecart x (ns_yph (ns69_h c) (ns_mer x)) IN O}` THEN
    ASM_SIMP_TAC[NS_PF_GRAPH_OPEN_GRAPH_PRE; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`pastecart x (ns_yph (ns69_h c) (ns_mer x)):real^((3,1)finite_sum,2)finite_sum`;
                                   `k:num`] o check (fun th -> is_forall(concl th) &&
                                     can (find_term ((=) `ns_lpt2`)) (concl th))) THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; COMPLEX_VEC_0];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `U:real^(3,1)finite_sum->bool` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `U:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PFWI_LF_ZERO THEN ASM_SIMP_TAC[]);;

print_string "NS_PFWI_F15C_LOADED\n";;

(* Near an off-axis point a physical wave field is a finite sum of label     *)
(* fields (from NS_PF_WC_WAVE_LOCAL).                                        *)
let NS_PFWI_PW_LOCAL = prove
 (`!(c:ns69ctx) (g:ns69geo) us a (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (z:real^(3,1)finite_sum).
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ FINITE Hs /\
     (!m i. m IN Hs /\ 1 <= i /\ i <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) a (\lab. ns_vamp c g us wpot lab m i)) /\
     &0 < ns_rr2 z /\ z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)
     ==> ?U L. open U /\ z IN U /\ FINITE L /\ L SUBSET ns_labels c g /\
               ns_labs_at c g z (ns_yph (ns69_h c) (ns_mer z)) SUBSET L /\
               (!lab. lab IN L ==> smooth_map_on U (ns_pfwi_lf c g us lab Hs (ns_vamp c g us wpot lab))) /\
               (!x. x IN U
                    ==> ns_phys (ns69_h c) (ns_wave_field c g us Hs (ns_aexp (ns69_h c)) (ns_vamp c g us wpot)) x =
                        vsum L (\lab. ns_bQ (ns_lband lab) rpow (--ns_aexp (ns69_h c)) %
                                      ns_pfwi_lf c g us lab Hs (ns_vamp c g us wpot lab) x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN
   `!lab m i. lab IN ns_labels c g /\ m IN Hs /\ 1 <= i /\ i <= 3
              ==> smooth_map_on (ns_ldom (ns69_h c)) (ns_vamp c g us wpot lab m i) /\
                  (!p. ~(ns_vamp c g us wpot lab m i p = vec 0)
                       ==> p IN ns_ldom (ns69_h c) /\ sndcart p IN ns_rect c g (ns69g_r0 g) lab /\
                           fstcart p IN ns_Kstar c g lab)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `a:real`;
                   `\lab. ns_vamp c g us (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i`;
                   `lab:num#(int#int#int)#bool`] NS_PF_SB_SUPPORT_OF_CUT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `ns_aexp (ns69_h c)`;
                 `ns_vamp c g us (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)`;
                 `z:real^(3,1)finite_sum`; `ns_yph (ns69_h c) (ns_mer z)`; `ns_bQ (ns69g_n0 g) / &2`]
                NS_PF_WC_WAVE_LOCAL) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `O:real^((3,1)finite_sum,2)finite_sum->bool`
    (X_CHOOSE_THEN `L:(num#(int#int#int)#bool)->bool` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `{x:real^(3,1)finite_sum | &0 < ns_rr2 x /\ pastecart x (ns_yph (ns69_h c) (ns_mer x)) IN O}` THEN
  EXISTS_TAC `L:(num#(int#int#int)#bool)->bool` THEN
  ASM_SIMP_TAC[NS_PF_GRAPH_OPEN_GRAPH_PRE; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `pastecart z (ns_yph (ns69_h c) (ns_mer z)):real^((3,1)finite_sum,2)finite_sum` o
      check (fun th -> is_forall(concl th) && can (find_term ((=) `ns_labs_at`)) (concl th))) THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART];
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `lab IN ns_labels c g` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ns_pfwi_lf] THEN MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN
    ASM_SIMP_TAC[NS_PF_GRAPH_OPEN_GRAPH_PRE] THEN X_GEN_TAC `m:int` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `m:int`;
                   `ns_vamp c g us (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m`;
                   `z:real^(3,1)finite_sum`; `ns_bQ (ns69g_n0 g) / &2`] NS_PF_WC_LOPU_TERM) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{x:real^(3,1)finite_sum | &0 < ns_rr2 x /\
                  pastecart x (ns_yph (ns69_h c) (ns_mer x)) IN
                  {w | &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)}}` THEN
    ASM_REWRITE_TAC[ETA_AX] THEN
    UNDISCH_TAC `(O:real^((3,1)finite_sum,2)finite_sum->bool) SUBSET
                 {w | &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)}` THEN
    SET_TAC[];
    X_GEN_TAC `x:real^(3,1)finite_sum` THEN STRIP_TAC THEN
    REWRITE_TAC[ns_phys; ns_pfwi_lf; ns_pf_wc_pterm; VECTOR_ADD_RID] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `pastecart x (ns_yph (ns69_h c) (ns_mer x)):real^((3,1)finite_sum,2)finite_sum` o
      check (fun th -> is_forall(concl th) && can (find_term ((=) `ns_wave_field`)) (concl th))) THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; ETA_AX]]);;

print_string "NS_PFWI_F15D_LOADED\n";;

(* The transport of two physical wave fields as a sum over the active labels.*)
let NS_PFWI_MT_PW = prove
 (`!(c:ns69ctx) (g:ns69geo) us a1 a2 (Hs1:int->bool) (Hs2:int->bool)
    (wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (z:real^(3,1)finite_sum).
     ns69_setup c g us /\ 6 <= ns69g_n0 g /\ ns_pfwi_f2hyp c g us a1 a2 Hs1 Hs2 wpot1 wpot2 /\
     &0 < ns_rr2 z /\ z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)
     ==> ns_pfwi_mt (ns_phys (ns69_h c) (ns_wave_field c g us Hs1 (ns_aexp (ns69_h c)) (ns_vamp c g us wpot1)))
                    (ns_phys (ns69_h c) (ns_wave_field c g us Hs2 (ns_aexp (ns69_h c)) (ns_vamp c g us wpot2))) z =
         vsum (ns_labs_at c g z (ns_yph (ns69_h c) (ns_mer z)))
           (\lab. (ns_bQ (ns_lband lab) rpow (--ns_aexp (ns69_h c))) pow 2 %
                  ns_pfwi_mt (ns_pfwi_lf c g us lab Hs1 (ns_vamp c g us wpot1 lab))
                             (ns_pfwi_lf c g us lab Hs2 (ns_vamp c g us wpot2 lab)) z)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pfwi_f2hyp] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `a1:real`; `Hs1:int->bool`;
                 `wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `z:real^(3,1)finite_sum`] NS_PFWI_PW_LOCAL) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `U1:real^(3,1)finite_sum->bool`
    (X_CHOOSE_THEN `L1:(num#(int#int#int)#bool)->bool` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `a2:real`; `Hs2:int->bool`;
                 `wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `z:real^(3,1)finite_sum`] NS_PFWI_PW_LOCAL) THEN
  ASM_SIMP_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `U2:real^(3,1)finite_sum->bool`
    (X_CHOOSE_THEN `L2:(num#(int#int#int)#bool)->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `open (U1 INTER U2:real^(3,1)finite_sum->bool) /\ z IN U1 INTER U2` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[OPEN_INTER; IN_INTER]; ALL_TAC] THEN
  (* replace both fields by their label sums *)
  TRANS_TAC EQ_TRANS
   `ns_pfwi_mt (\x. vsum L1 (\lab. ns_bQ (ns_lband lab) rpow (--ns_aexp (ns69_h c)) %
                                   ns_pfwi_lf c g us lab Hs1 (ns_vamp c g us wpot1 lab) x))
               (\x. vsum L2 (\lab. ns_bQ (ns_lband lab) rpow (--ns_aexp (ns69_h c)) %
                                   ns_pfwi_lf c g us lab Hs2 (ns_vamp c g us wpot2 lab) x)) z` THEN
  CONJ_TAC THENL
   [TRANS_TAC EQ_TRANS
     `ns_pfwi_mt (ns_phys (ns69_h c) (ns_wave_field c g us Hs1 (ns_aexp (ns69_h c)) (ns_vamp c g us wpot1)))
                 (\x. vsum L2 (\lab. ns_bQ (ns_lband lab) rpow (--ns_aexp (ns69_h c)) %
                                     ns_pfwi_lf c g us lab Hs2 (ns_vamp c g us wpot2 lab) x)) z` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_PFWI_MT_LOCAL THEN EXISTS_TAC `U1 INTER U2:real^(3,1)finite_sum->bool` THEN
      ASM_SIMP_TAC[IN_INTER];
      ONCE_REWRITE_TAC[NS_PFWI_MT_SYM] THEN
      MATCH_MP_TAC NS_PFWI_MT_LOCAL THEN EXISTS_TAC `U1 INTER U2:real^(3,1)finite_sum->bool` THEN
      ASM_SIMP_TAC[IN_INTER]];
    ALL_TAC] THEN
  (* expand bilinearly *)
  MP_TAC(ISPECL [`\x. vsum L1 (\lab. ns_bQ (ns_lband lab) rpow (--ns_aexp (ns69_h c)) %
                                     ns_pfwi_lf c g us lab Hs1 (ns_vamp c g us wpot1 lab) x)`;
                 `U1 INTER U2:real^(3,1)finite_sum->bool`; `L2:(num#(int#int#int)#bool)->bool`;
                 `\lab:num#(int#int#int)#bool. ns_bQ (ns_lband lab) rpow (--ns_aexp (ns69_h c))`;
                 `\lab:num#(int#int#int)#bool. ns_pfwi_lf c g us lab Hs2 (ns_vamp c g us wpot2 lab)`;
                 `z:real^(3,1)finite_sum`] NS_PFWI_MT_VSUM) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `U2:real^(3,1)finite_sum->bool` THEN ASM_SIMP_TAC[INTER_SUBSET];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!lab'. lab' IN L2
           ==> ns_pfwi_mt (\x. vsum L1 (\lab. ns_bQ (ns_lband lab) rpow (--ns_aexp (ns69_h c)) %
                                             ns_pfwi_lf c g us lab Hs1 (ns_vamp c g us wpot1 lab) x))
                          (ns_pfwi_lf c g us lab' Hs2 (ns_vamp c g us wpot2 lab')) z =
               (if lab' IN L1
                then ns_bQ (ns_lband lab') rpow (--ns_aexp (ns69_h c)) %
                     ns_pfwi_mt (ns_pfwi_lf c g us lab' Hs1 (ns_vamp c g us wpot1 lab'))
                                (ns_pfwi_lf c g us lab' Hs2 (ns_vamp c g us wpot2 lab')) z
                else vec 0)`
  ASSUME_TAC THENL
   [X_GEN_TAC `lab':num#(int#int#int)#bool` THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[NS_PFWI_MT_SYM] THEN
    MP_TAC(ISPECL [`ns_pfwi_lf c g us lab' Hs2 (ns_vamp c g us wpot2 lab')`;
                   `U1 INTER U2:real^(3,1)finite_sum->bool`; `L1:(num#(int#int#int)#bool)->bool`;
                   `\lab:num#(int#int#int)#bool. ns_bQ (ns_lband lab) rpow (--ns_aexp (ns69_h c))`;
                   `\lab:num#(int#int#int)#bool. ns_pfwi_lf c g us lab Hs1 (ns_vamp c g us wpot1 lab)`;
                   `z:real^(3,1)finite_sum`] NS_PFWI_MT_VSUM) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
      EXISTS_TAC `U1:real^(3,1)finite_sum->bool` THEN ASM_SIMP_TAC[INTER_SUBSET];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[GSYM VSUM_DELTA] THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    COND_CASES_TAC THENL [ASM_MESON_TAC[NS_PFWI_MT_SYM]; ALL_TAC] THEN
    REWRITE_TAC[VECTOR_MUL_EQ_0] THEN DISJ2_TAC THEN
    SUBGOAL_THEN `lab IN ns_labels c g /\ lab' IN ns_labels c g` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `(L1:(num#(int#int#int)#bool)->bool) SUBSET ns_labels c g` THEN
      UNDISCH_TAC `(L2:(num#(int#int#int)#bool)->bool) SUBSET ns_labels c g` THEN
      UNDISCH_TAC `(lab:num#(int#int#int)#bool) IN L1` THEN
      UNDISCH_TAC `(lab':num#(int#int#int)#bool) IN L2` THEN SET_TAC[];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `ns_lenv c g us`; `ns_lenv c g us`; `a1:real`; `a2:real`;
                   `Hs1:int->bool`; `Hs2:int->bool`; `ns_vamp c g us wpot1`; `ns_vamp c g us wpot2`;
                   `lab:num#(int#int#int)#bool`; `lab':num#(int#int#int)#bool`; `z:real^(3,1)finite_sum`]
                  NS_PFWI_EXCL_NEAR) THEN
    ASM_SIMP_TAC[ETA_AX] THEN
    DISCH_THEN(X_CHOOSE_THEN `V:real^(3,1)finite_sum->bool` (CONJUNCTS_THEN2 ASSUME_TAC
      (CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC))) THENL
     [MP_TAC(ISPECL [`ns_pfwi_lf c g us lab' Hs2 (ns_vamp c g us wpot2 lab')`;
                     `ns_pfwi_lf c g us lab Hs1 (ns_vamp c g us wpot1 lab)`;
                     `V:real^(3,1)finite_sum->bool`; `z:real^(3,1)finite_sum`] NS_PFWI_MT_VANISH) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PFWI_LF_ZERO THEN ASM_SIMP_TAC[];
        SIMP_TAC[]];
      MP_TAC(ISPECL [`ns_pfwi_lf c g us lab Hs1 (ns_vamp c g us wpot1 lab)`;
                     `ns_pfwi_lf c g us lab' Hs2 (ns_vamp c g us wpot2 lab')`;
                     `V:real^(3,1)finite_sum->bool`; `z:real^(3,1)finite_sum`] NS_PFWI_MT_VANISH) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PFWI_LF_ZERO THEN ASM_SIMP_TAC[];
        SIMP_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `vsum L2 (\lab'. ns_bQ (ns_lband lab') rpow (--ns_aexp (ns69_h c)) %
                    ns_pfwi_mt (\x. vsum L1 (\lab. ns_bQ (ns_lband lab) rpow (--ns_aexp (ns69_h c)) %
                                                   ns_pfwi_lf c g us lab Hs1 (ns_vamp c g us wpot1 lab) x))
                               (ns_pfwi_lf c g us lab' Hs2 (ns_vamp c g us wpot2 lab')) z) =
    vsum {lab | lab IN L2 /\ lab IN L1}
      (\lab. (ns_bQ (ns_lband lab) rpow (--ns_aexp (ns69_h c))) pow 2 %
             ns_pfwi_mt (ns_pfwi_lf c g us lab Hs1 (ns_vamp c g us wpot1 lab))
                        (ns_pfwi_lf c g us lab Hs2 (ns_vamp c g us wpot2 lab)) z)`
  SUBST1_TAC THENL
   [REWRITE_TAC[VSUM_RESTRICT_SET] THEN MATCH_MP_TAC VSUM_EQ THEN
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN
    REWRITE_TAC[VECTOR_MUL_RZERO; VECTOR_MUL_ASSOC; REAL_POW_2];
    ALL_TAC] THEN
  MATCH_MP_TAC VSUM_SUPERSET THEN CONJ_TAC THENL
   [UNDISCH_TAC `ns_labs_at c g z (ns_yph (ns69_h c) (ns_mer z)) SUBSET L1` THEN
    UNDISCH_TAC `ns_labs_at c g z (ns_yph (ns69_h c) (ns_mer z)) SUBSET L2` THEN SET_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lab IN ns_labels c g` ASSUME_TAC THENL
   [UNDISCH_TAC `(L1:(num#(int#int#int)#bool)->bool) SUBSET ns_labels c g` THEN
    UNDISCH_TAC `(lab:num#(int#int#int)#bool) IN L1` THEN SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `~(ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z)) IN ns_Edom c g lab)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `~((lab:num#(int#int#int)#bool) IN ns_labs_at c g z (ns_yph (ns69_h c) (ns_mer z)))` THEN
    ASM_REWRITE_TAC[ns_labs_at; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `ns_lenv c g us`; `a1:real`; `Hs1:int->bool`;
                 `ns_vamp c g us wpot1`; `lab:num#(int#int#int)#bool`; `z:real^(3,1)finite_sum`]
                NS_PFWI_LF_OFF_EDOM) THEN
  ASM_SIMP_TAC[ETA_AX] THEN DISCH_THEN(X_CHOOSE_THEN `V:real^(3,1)finite_sum->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`ns_pfwi_lf c g us lab Hs2 (ns_vamp c g us wpot2 lab)`;
                 `ns_pfwi_lf c g us lab Hs1 (ns_vamp c g us wpot1 lab)`;
                 `V:real^(3,1)finite_sum->bool`; `z:real^(3,1)finite_sum`] NS_PFWI_MT_VANISH) THEN
  ASM_SIMP_TAC[VECTOR_MUL_RZERO]);;

print_string "NS_PFWI_F15_LOADED\n";;

(* ========================================================================= *)
(* Fragment f16: the polar form of the interaction field (NS_PFWI_X_POLAR):  *)
(* at a polar point off the axis, the cylindrical components of X are the   *)
(* sum over the active labels of Q^(-(2A+1/2)) times the double sum over    *)
(* the harmonic pairs of the pair coefficients times the two phases.        *)
(* ========================================================================= *)

let NS_PFWI_CYL_POINT = prove
 (`!(u:real^(3,1)finite_sum->real^3) v w. u (ns_pfpol_pol w) = v (ns_pfpol_pol w)
                                         ==> ns_pfpol_cyl u w = ns_pfpol_cyl v w`,
  SIMP_TAC[ns_pfpol_cyl]);;

let NS_PFWI_CYL_CMUL = prove
 (`!r (u:real^(3,1)finite_sum->real^3) w. ns_pfpol_cyl (\x. r % u x) w = r % ns_pfpol_cyl u w`,
  REWRITE_TAC[ns_pfpol_cyl; DOT_LMUL; VECTOR_MUL_COMPONENT] THEN
  SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_MUL_COMPONENT]);;

(* A wave term of a cut amplitude is differentiable off the axis.          *)
let NS_PFWI_PTERM_DIFF = prove
 (`!(c:ns69ctx) (g:ns69geo) us P0 a0 (A:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    lab (m:int) (z:real^(3,1)finite_sum) qb.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ lab IN ns_labels c g /\
     (!k. 1 <= k /\ k <= 3 ==> ns_wcls_cut c g P0 a0 (\lab. A lab m k)) /\
     &0 < ns_rr2 z /\ z IN ns_local_domain (ns69_h c) qb
     ==> ns_pf_wc_pterm c g us lab m (A lab m) (vec 0) differentiable (at z)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `m:int`;
                 `(A:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m`;
                 `z:real^(3,1)finite_sum`; `qb:real`] NS_PF_WC_LOPU_TERM) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P0:num#(int#int#int)#bool->real->real`; `a0:real`;
                   `\lab. (A:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k`;
                   `lab:num#(int#int#int)#bool`] NS_PF_SB_SUPPORT_OF_CUT) THEN
    ASM_SIMP_TAC[];
    DISCH_THEN(ASSUME_TAC o CONJUNCT1)] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
  EXISTS_TAC `{x:real^(3,1)finite_sum | &0 < ns_rr2 x /\
                pastecart x (ns_yph (ns69_h c) (ns_mer x)) IN
                {w | &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}}` THEN
  ASM_SIMP_TAC[NS_PF_WC_OPEN_U0] THEN REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART] THEN ASM_REWRITE_TAC[]);;

(* The polar form of the interaction field.                                  *)
let NS_PFWI_X_POLAR = prove
 (`!(c:ns69ctx) (g:ns69geo) us a1 a2 (Hs1:int->bool) (Hs2:int->bool)
    (wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (w:real^(3,1)finite_sum).
     ns69_setup c g us /\ 6 <= ns69g_n0 g /\ ns_pfwi_f2hyp c g us a1 a2 Hs1 Hs2 wpot1 wpot2 /\
     &0 < fstcart w$1 /\ ns_pfpol_pol w IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)
     ==> !i. 1 <= i /\ i <= 3
             ==> Cx(ns_pfpol_cyl (ns_phys (ns69_h c) (ns_pfwi_X c g us Hs1 Hs2 wpot1 wpot2)) w$i) =
                 vsum (ns_labs_at c g (ns_pfpol_pol w) (ns_yph (ns69_h c) (fstcart w)))
                   (\lab. Cx(ns_bQ (ns_lband lab) rpow (--(&2 * ns_aexp (ns69_h c) + &1 / &2))) *
                          vsum Hs1 (\m1. vsum Hs2 (\m2.
                            ns_pfwi_tt c g us lab m1 (ns_vamp c g us wpot1 lab m1) m2 (ns_vamp c g us wpot2 lab m2) i
                              (ns_pfpol_gr (ns69_h c) (ns_lband lab) (vec 0)
                                 (ns_chart (ns69_h c) (ns_lband lab) (fstcart w))) *
                            (cexp(ii * Cx(ns_pf_sb_aint c g us lab m1 * drop(sndcart w) +
                                          ns_pf_sb_crem c g us lab m1
                                            (ns_pfpol_gr (ns69_h c) (ns_lband lab) (vec 0)
                                               (ns_chart (ns69_h c) (ns_lband lab) (fstcart w))))) *
                             cexp(ii * Cx(ns_pf_sb_aint c g us lab m2 * drop(sndcart w) +
                                          ns_pf_sb_crem c g us lab m2
                                            (ns_pfpol_gr (ns69_h c) (ns_lband lab) (vec 0)
                                               (ns_chart (ns69_h c) (ns_lband lab) (fstcart w)))))))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `&0 < ns_rr2 (ns_pfpol_pol w) /\ ns_mer (ns_pfpol_pol w) = fstcart(w:real^(3,1)finite_sum)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_PF_POLAR_POL_RR2] THEN ASM_SIMP_TAC[REAL_POW_LT] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV o RAND_CONV) [GSYM PASTECART_FST_SND] THEN
    MATCH_MP_TAC NS_PF_POLAR_MER_POL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  UNDISCH_TAC `ns_pfwi_f2hyp c g us a1 a2 Hs1 Hs2 wpot1 wpot2` THEN
  DISCH_THEN(fun th -> ASSUME_TAC th THEN STRIP_ASSUME_TAC(REWRITE_RULE[ns_pfwi_f2hyp] th)) THEN
  (* the physical field at the point *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `a1:real`; `a2:real`; `Hs1:int->bool`; `Hs2:int->bool`;
                 `wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `ns_pfpol_pol(w:real^(3,1)finite_sum)`] NS_PFWI_X_BRIDGE) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `a1:real`; `a2:real`; `Hs1:int->bool`; `Hs2:int->bool`;
                 `wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `ns_pfpol_pol(w:real^(3,1)finite_sum)`] NS_PFWI_MT_PW) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN DISCH_TAC THEN
  ABBREV_TAC `L0 = ns_labs_at c g (ns_pfpol_pol w) (ns_yph (ns69_h c) (fstcart(w:real^(3,1)finite_sum)))` THEN
  SUBGOAL_THEN `FINITE (L0:(num#(int#int#int)#bool)->bool) /\ L0 SUBSET ns_labels c g` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "L0" THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_STATE_LABS_AT_FINITE THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      REWRITE_TAC[ns_labs_at; SUBSET; IN_ELIM_THM] THEN MESON_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_pfpol_cyl (ns_phys (ns69_h c) (ns_pfwi_X c g us Hs1 Hs2 wpot1 wpot2)) w =
    ns_pfpol_cyl (\x. vsum L0 (\lab. (ns_bQ (ns_lband lab) rpow (--ns_aexp (ns69_h c))) pow 2 %
                                     ns_pfwi_mt (ns_pfwi_lf c g us lab Hs1 (ns_vamp c g us wpot1 lab))
                                                (ns_pfwi_lf c g us lab Hs2 (ns_vamp c g us wpot2 lab)) x)) w`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PFWI_CYL_POINT THEN REWRITE_TAC[ns_phys] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ns_pfwi_X c g us Hs1 Hs2 wpot1 wpot2 (ns_pfpol_pol w) (ns_yph (ns69_h c) (fstcart(w:real^(3,1)finite_sum))) =
                 ns_pfwi_mt (ns_phys (ns69_h c) (ns_wave_field c g us Hs1 (ns_aexp (ns69_h c)) (ns_vamp c g us wpot1)))
                            (ns_phys (ns69_h c) (ns_wave_field c g us Hs2 (ns_aexp (ns69_h c)) (ns_vamp c g us wpot2)))
                            (ns_pfpol_pol w)` THEN
    DISCH_THEN SUBST1_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PFWI_CYL_VSUM; NS_PFWI_CYL_CMUL; VSUM_COMPONENT; DIMINDEX_3; VECTOR_MUL_COMPONENT] THEN
  REWRITE_TAC[GSYM VSUM_CX; CX_MUL] THEN MATCH_MP_TAC VSUM_EQ THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `lab IN ns_labels c g /\
                ns_pfpol_gr (ns69_h c) (ns_lband lab) (vec 0) (ns_chart (ns69_h c) (ns_lband lab) (fstcart(w:real^(3,1)finite_sum)))
                  IN ns_Edom c g lab` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(lab:num#(int#int#int)#bool) IN L0` THEN EXPAND_TAC "L0" THEN
    REWRITE_TAC[ns_labs_at; IN_ELIM_THM] THEN
    SUBGOAL_THEN `ns_lpt2 (ns69_h c) (ns_lband lab) (ns_pfpol_pol w) (ns_yph (ns69_h c) (fstcart(w:real^(3,1)finite_sum))) =
                  ns_pfpol_gr (ns69_h c) (ns_lband lab) (vec 0) (ns_chart (ns69_h c) (ns_lband lab) (fstcart(w:real^(3,1)finite_sum)))`
    SUBST1_TAC THENL
     [MP_TAC(ISPECL [`ns69_h c`; `ns_lband lab`; `vec 0:real^2`; `ns_pfpol_pol(w:real^(3,1)finite_sum)`] NS_PF_WC_LPT2_GR) THEN
      ASM_REWRITE_TAC[VECTOR_ADD_RID];
      SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `G = ns_pfpol_gr (ns69_h c) (ns_lband lab) (vec 0) (ns_chart (ns69_h c) (ns_lband lab) (fstcart(w:real^(3,1)finite_sum)))` THEN
  SUBGOAL_THEN `(G:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_EDOM_LDOM) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `Hs1:int->bool`; `Hs2:int->bool`;
                 `ns_vamp c g us wpot1 lab`; `ns_vamp c g us wpot2 lab`; `w:real^(3,1)finite_sum`;
                 `G:real^(3,2)finite_sum`; `ns_ldom (ns69_h c)`] NS_PFWI_LF_MT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM] THEN REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PFWI_VAMP_NEG THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `a1 + &1 / &2`] THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PFWI_VAMP_NEG THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `a2 + &1 / &2`] THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `ns_ldom (ns69_h c)` THEN ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM] THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `a1:real`;
                     `\lab. ns_vamp c g us (wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k`;
                     `lab:num#(int#int#int)#bool`] NS_PF_SB_SUPPORT_OF_CUT) THEN
      ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `ns_ldom (ns69_h c)` THEN ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM] THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `a2:real`;
                     `\lab. ns_vamp c g us (wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k`;
                     `lab:num#(int#int#int)#bool`] NS_PF_SB_SUPPORT_OF_CUT) THEN
      ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PFWI_PTERM_DIFF THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `a1:real`; `ns_bQ (ns69g_n0 g) / &2`] THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PFWI_PTERM_DIFF THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `a2:real`; `ns_bQ (ns69g_n0 g) / &2`] THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[COMPLEX_MUL_ASSOC; GSYM CX_MUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[REAL_POW_2; GSYM REAL_MUL_ASSOC; NS_PF_WC_QS_2A]);;

print_string "NS_PFWI_F16A_LOADED\n";;

let NS_PFWI_ROT_ADD = prove
 (`!s t (z:real^(3,1)finite_sum).
     ns_rot (cos s) (sin s) (ns_rot (cos t) (sin t) z) = ns_rot (cos(s + t)) (sin(s + t)) z`,
  REWRITE_TAC[ns_rot; FSTCART_PASTECART; SNDCART_PASTECART; VECTOR_3; COS_ADD; SIN_ADD; PASTECART_INJ] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN CONV_TAC REAL_RING);;

let NS_PFWI_CYLC_CYL2CART = prove
 (`!(x:real^3) V. &0 < x$1 pow 2 + x$2 pow 2 ==> ns_cylc x (ns_cyl2cart x V) = V`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_cylc; ns_cyl2cart; ns_er; ns_eth] THEN
  SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; DOT_3; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
           BASIS_COMPONENT; ARITH] THEN
  SUBGOAL_THEN `sqrt((x:real^3)$1 pow 2 + x$2 pow 2) pow 2 = x$1 pow 2 + x$2 pow 2 /\
                ~(sqrt(x$1 pow 2 + x$2 pow 2) = &0)` MP_TAC THENL
   [ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE; SQRT_POS_LT; REAL_LT_IMP_NZ]; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

(* The integral over a period of a triple trigonometric sum.                 *)
let NS_PFWI_TRIG_INT3 = prove
 (`!(L:A->bool) (H1:B->bool) (H2:C->bool) (cc:A->B->C->complex) (M:A->B->C->real).
     FINITE L /\ FINITE H1 /\ FINITE H2 /\
     (!l m1 m2. l IN L /\ m1 IN H1 /\ m2 IN H2 ==> integer(M l m1 m2))
     ==> ((\s:real^1. lift(Re(vsum L (\l. vsum H1 (\m1. vsum H2 (\m2.
                       cc l m1 m2 * cexp(ii * Cx(M l m1 m2 * drop s))))))))
          has_integral
          lift(&2 * pi * Re(vsum L (\l. vsum H1 (\m1. vsum H2 (\m2.
                       if M l m1 m2 = &0 then cc l m1 m2 else Cx(&0)))))))
         (interval[lift(&0),lift(&2 * pi)])`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[RE_VSUM; GSYM SUM_LMUL; LIFT_SUM; o_DEF] THEN
  MATCH_MP_TAC HAS_INTEGRAL_VSUM THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:A` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC HAS_INTEGRAL_VSUM THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `m1:B` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MATCH_MP_TAC HAS_INTEGRAL_VSUM THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `m2:C` THEN DISCH_TAC THEN
  REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`(cc:A->B->C->complex) l m1 m2`; `(M:A->B->C->real) l m1 m2`] NS_PF_STATE_MODE_HAS) THEN
  ASM_SIMP_TAC[] THEN COND_CASES_TAC THEN REWRITE_TAC[RE_CX; REAL_MUL_RZERO; LIFT_NUM]);;

print_string "NS_PFWI_F16B_LOADED\n";;

(* Cartesian cylindrical components at a polar point are its polar ones.     *)
let NS_PFWI_CYLC_POL = prove
 (`!(u:real^(3,1)finite_sum->real^3) (m:real^3) th.
     &0 < m$1
     ==> ns_cylc (fstcart(ns_pfpol_pol(pastecart m (lift th)))) (u (ns_pfpol_pol(pastecart m (lift th)))) =
         ns_pfpol_cyl u (pastecart m (lift th))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_cylc; ns_pfpol_cyl; SNDCART_PASTECART; LIFT_DROP] THEN
  ASM_SIMP_TAC[NS_PF_POLAR_ER_POL]);;

(* The interaction field along a rotation orbit, as a trigonometric sum.     *)
let NS_PFWI_X_TRIG = prove
 (`!(c:ns69ctx) (g:ns69geo) us a1 a2 (Hs1:int->bool) (Hs2:int->bool)
    (wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) (z:real^(3,1)finite_sum) s.
     ns69_setup c g us /\ 6 <= ns69g_n0 g /\ ns_pfwi_f2hyp c g us a1 a2 Hs1 Hs2 wpot1 wpot2 /\
     &0 < ns_rr2 z /\ z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)
     ==> !i. 1 <= i /\ i <= 3
             ==> Cx(ns_cylc (fstcart (ns_rot (cos s) (sin s) z))
                     (ns_pfwi_X c g us Hs1 Hs2 wpot1 wpot2 (ns_rot (cos s) (sin s) z)
                        (ns_yph (ns69_h c) (ns_mer z)))$i) =
                 vsum (ns_labs_at c g z (ns_yph (ns69_h c) (ns_mer z)))
                   (\lab. vsum Hs1 (\m1. vsum Hs2 (\m2.
                     (Cx(ns_bQ (ns_lband lab) rpow (--(&2 * ns_aexp (ns69_h c) + &1 / &2))) *
                      ns_pfwi_tt c g us lab m1 (ns_vamp c g us wpot1 lab m1) m2 (ns_vamp c g us wpot2 lab m2) i
                        (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))) *
                      (cexp(ii * Cx(ns_kmphase c g us lab m1 z (ns_yph (ns69_h c) (ns_mer z)))) *
                       cexp(ii * Cx(ns_kmphase c g us lab m2 z (ns_yph (ns69_h c) (ns_mer z)))))) *
                     cexp(ii * Cx((ns_pf_sb_aint c g us lab m1 + ns_pf_sb_aint c g us lab m2) * s)))))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns_pfwi_f2hyp c g us a1 a2 Hs1 Hs2 wpot1 wpot2`) THEN
  REWRITE_TAC[ns_pfwi_f2hyp] THEN STRIP_TAC THEN
  ABBREV_TAC `m0 = ns_mer(z:real^(3,1)finite_sum)` THEN
  SUBGOAL_THEN `&0 < (m0:real^3)$1` ASSUME_TAC THENL
   [EXPAND_TAC "m0" THEN REWRITE_TAC[ns_mer; VECTOR_3] THEN ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_pfpol_pol(pastecart m0 (lift(ns_angle z + s))) = ns_rot (cos s) (sin s) z` ASSUME_TAC THENL
   [MP_TAC(SPEC `z:real^(3,1)finite_sum` NS_PF_WC_POL_MER_ANGLE) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM th]) THEN
    ONCE_REWRITE_TAC[NS_PF_STATE_POL_ROT] THEN REWRITE_TAC[NS_PFWI_ROT_ADD] THEN
    REWRITE_TAC[REAL_ADD_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_mer(ns_rot (cos s) (sin s) z) = (m0:real^3)` ASSUME_TAC THENL
   [EXPAND_TAC "m0" THEN MATCH_MP_TAC NS_PF_STATE_MER_ROT THEN REWRITE_TAC[NS_PF_STATE_AM_COS_SIN];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_pfwi_X c g us Hs1 Hs2 wpot1 wpot2 (ns_rot (cos s) (sin s) z) (ns_yph (ns69_h c) m0) =
                ns_phys (ns69_h c) (ns_pfwi_X c g us Hs1 Hs2 wpot1 wpot2) (ns_rot (cos s) (sin s) z)`
  SUBST1_TAC THENL [ASM_REWRITE_TAC[ns_phys]; ALL_TAC] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM o check (fun th -> can (find_term ((=) `ns_pfpol_pol`)) (concl th))) THEN
  ASM_SIMP_TAC[NS_PFWI_CYLC_POL; ETA_AX] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `a1:real`; `a2:real`; `Hs1:int->bool`; `Hs2:int->bool`;
                 `wpot1:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `wpot2:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `pastecart (m0:real^3) (lift(ns_angle z + s))`] NS_PFWI_X_POLAR) THEN
  ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP] THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN `ns_pfpol_pol(pastecart m0 (lift(ns_angle z + s))) = ns_rot (cos s) (sin s) z`
    SUBST1_TAC THENL
     [MP_TAC(SPEC `z:real^(3,1)finite_sum` NS_PF_WC_POL_MER_ANGLE) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM th]) THEN
      ONCE_REWRITE_TAC[NS_PF_STATE_POL_ROT] THEN REWRITE_TAC[NS_PFWI_ROT_ADD] THEN
      REWRITE_TAC[REAL_ADD_SYM];
      ASM_SIMP_TAC[NS_PF_STATE_AM_LD_ROT]];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `i:num`) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `ns_pfpol_pol(pastecart m0 (lift(ns_angle z + s))) = ns_rot (cos s) (sin s) z`
  SUBST1_TAC THENL
   [MP_TAC(SPEC `z:real^(3,1)finite_sum` NS_PF_WC_POL_MER_ANGLE) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> GEN_REWRITE_TAC (RAND_CONV o RAND_CONV) [GSYM th]) THEN
    ONCE_REWRITE_TAC[NS_PF_STATE_POL_ROT] THEN REWRITE_TAC[NS_PFWI_ROT_ADD] THEN
    REWRITE_TAC[REAL_ADD_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_labs_at c g (ns_rot (cos s) (sin s) z) (ns_yph (ns69_h c) m0) =
                ns_labs_at c g z (ns_yph (ns69_h c) m0)` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_STATE_LABS_AT_ROT THEN REWRITE_TAC[NS_PF_STATE_AM_COS_SIN];
    ALL_TAC] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `ns_pfpol_gr (ns69_h c) (ns_lband lab) (vec 0) (ns_chart (ns69_h c) (ns_lband lab) m0) =
                ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) m0)` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`ns69_h c`; `ns_lband lab`; `vec 0:real^2`; `z:real^(3,1)finite_sum`] NS_PF_WC_LPT2_GR) THEN
    ASM_REWRITE_TAC[VECTOR_ADD_RID] THEN SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[NS_PF_SB_KMPHASE_SPLIT] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `m1:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  ASM_SIMP_TAC[GSYM VSUM_COMPLEX_LMUL] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `m2:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM COMPLEX_MUL_ASSOC; GSYM CEXP_ADD] THEN
  REPEAT AP_TERM_TAC THEN
  REWRITE_TAC[CX_ADD; CX_MUL] THEN CONV_TAC COMPLEX_RING);;

print_string "NS_PFWI_F16C_LOADED\n";;

print_string "NS_PF_WAVE_INT_F2A_LOADED\n";;
