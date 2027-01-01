(* ========================================================================= *)
(* File ns_pf_wave_int_f1.ml: the field-level form F1 = NS_PF_WAVE_MEANINT   *)
(* of Lemma 9.2 (a mean increment interacting with the waves).               *)
(*                                                                           *)
(* Route: the interaction is EXACTLY the wave field of the L9.2 coefficient  *)
(* plus the cylindrical connection terms (NS_PFWI_F1_EXACT; remainder zero   *)
(* on the local domain), and these amplitudes are in W_(alpha+mu-1/2) cut    *)
(* (NS_PFWI_F1_CLASS, from the W-class calculus of fragments f8-f11).        *)
(* ========================================================================= *)

needs "src/ns_pf_state_covid.ml";;
needs "src/ns_pf_state_res.ml";;
needs "src/ns_pf_cov_l77.ml";;
needs "src/ns_pf_cycle_core.ml";;
needs "src/ns_pf_wavecurl_p91a.ml";;

prioritize_real();;

type_invention_error := true;;

(* ========================================================================= *)
(* Fragment f1: definitions.  For a mean increment (dPsi, dv), its band-n   *)
(* chart readings vrow (the radial, azimuthal and axial rows, normalized by *)
(* Q^A; they are the increment of NS_PF_STATE_CCYL_CHANGE); the L9.2         *)
(* transport coefficient of an amplitude family a against a mean field v    *)
(* (exactly as in the Lemma 9.2 statements); the cylindrical connection     *)
(* terms of (V.grad)W + (W.grad)V, (-2 v_th a_th, v_th a_r + v_r a_th, 0)/R;  *)
(* the F1 amplitudes ns_pfwi_f1 (coefficient plus connections, with a =     *)
(* vamp and v = vrow at the label's band).                                   *)
(* ========================================================================= *)

let ns_pfwi_vrow = new_definition
 `ns_pfwi_vrow h n (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1)
               (p:real^(3,2)finite_sum) =
    vector[--drop(ns_cop_z h n (ns_view h n (ns_aexp h - &1 / &2) dPsi) p);
           drop(ns_view h n (ns_aexp h) dv p);
           drop(ns_cop_r h n (ns_view h n (ns_aexp h - &1 / &2) dPsi) p) +
           drop(ns_view h n (ns_aexp h - &1 / &2) dPsi p) / (fstcart p)$1]:real^3`;;

let ns_pfwi_l92 = new_definition
 `ns_pfwi_l92 (c:ns69ctx) (g:ns69geo) us (m:int) (a:num->real^(3,2)finite_sum->complex)
              (v:real^(3,2)finite_sum->real^3) (lab:num#(int#int#int)#bool) i (p:real^(3,2)finite_sum) =
    let n = ns_lband lab and h = ns69_h c in
    let nr = ns_lnorm c g us lab p in
    Cx(v p$1) * ns_cop_r h n (a i) p +
    Cx(v p$2 / (fstcart p)$1) * ii * Cx(ns_kfreq h n * real_of_int m * nr$2 * (fstcart p)$1) * a i p +
    Cx(v p$3) * ns_cop_z h n (a i) p +
    ii * Cx(ns_kfreq h n * real_of_int m * (v p$1 * nr$1 + v p$3 * nr$3)) * a i p +
    vsum (1..3) (\k. a k p *
      Cx(drop(if k = 1 then ns_cop_r h n (\q. lift(v q$i)) p
              else if k = 3 then ns_cop_z h n (\q. lift(v q$i)) p
              else vec 0)))`;;

let ns_pfwi_conn = new_definition
 `ns_pfwi_conn (a:num->real^(3,2)finite_sum->complex) (v:real^(3,2)finite_sum->real^3) i
               (p:real^(3,2)finite_sum) =
    if i = 1 then --(Cx(&2 * v p$2 / (fstcart p)$1) * a 2 p)
    else if i = 2 then Cx(v p$2 / (fstcart p)$1) * a 1 p + Cx(v p$1 / (fstcart p)$1) * a 2 p
    else Cx(&0)`;;

let ns_pfwi_f1 = new_definition
 `ns_pfwi_f1 (c:ns69ctx) (g:ns69geo) us
             (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
             (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1)
             (lab:num#(int#int#int)#bool) (m:int) i (p:real^(3,2)finite_sum) =
    ns_pfwi_l92 c g us m (\k. ns_vamp c g us wpot lab m k)
                (ns_pfwi_vrow (ns69_h c) (ns_lband lab) dPsi dv) lab i p +
    ns_pfwi_conn (\k. ns_vamp c g us wpot lab m k) (ns_pfwi_vrow (ns69_h c) (ns_lband lab) dPsi dv) i p`;;

(* The iterated partials of the zero function vanish.                       *)
let NS_PFWI_ITERATED_PARTIAL_ZERO = prove
 (`!l (x:real^M). iterated_partial l (\x:real^M. vec 0:real^N) x = vec 0`,
  SUBGOAL_THEN `!l. iterated_partial l (\x:real^M. vec 0:real^N) = (\x. vec 0)`
    (fun th -> REWRITE_TAC[th]) THEN
  LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[iterated_partial; FUN_EQ_THM; PARTIAL_DERIVATIVE_CONST]);;

(* A field vanishing on an open set is flat and smooth there.                *)
let NS_PFWI_ZERO_FLAT = prove
 (`!h qb (F0:real^(3,1)finite_sum->real^3).
     &0 < h /\ h < &1 / &2 /\ (!z. z IN ns_local_domain h qb ==> F0 z = vec 0)
     ==> (!l N. ALL (\i. 1 <= i /\ i <= 4) l
                ==> ?C. !z. z IN ns_local_domain h qb
                            ==> norm(iterated_partial l F0 z) <= C * ns_qq h z pow N) /\
         smooth_map_on (ns_local_domain h qb) F0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open (ns_local_domain h qb)` ASSUME_TAC THENL [ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN]; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `&0` THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`l:num list`; `ns_local_domain h qb`; `F0:real^(3,1)finite_sum->real^3`;
                   `\z:real^(3,1)finite_sum. vec 0:real^3`; `z:real^(3,1)finite_sum`]
                  NS_FL_ITERATED_PARTIAL_LOCAL) THEN
    ASM_SIMP_TAC[NS_PFWI_ITERATED_PARTIAL_ZERO; NORM_0; REAL_MUL_LZERO; REAL_LE_REFL];
    MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN EXISTS_TAC `\z:real^(3,1)finite_sum. vec 0:real^3` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_CONST]]);;

(* The F1 amplitudes, cut to the chart domain, the harmonic set, the labels *)
(* and the components (no junk enters the conjugate symmetry).              *)
let ns_pfwi_f1x = new_definition
 `ns_pfwi_f1x (c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
              (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
              (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1)
              (lab:num#(int#int#int)#bool) (m:int) i (p:real^(3,2)finite_sum) =
    if p IN ns_ldom (ns69_h c) /\ m IN Hs /\ lab IN ns_labels c g /\ 1 <= i /\ i <= 3
    then ns_pfwi_f1 c g us wpot dPsi dv lab m i p else Cx(&0)`;;

(* The hypotheses of F1 at a geometry (verbatim from NS_PF_WAVE_MEANINT).   *)
let ns_pfwi_f1hyp = new_definition
 `ns_pfwi_f1hyp (c:ns69ctx) (g:ns69geo) us alpha mu mu0 (Hs:int->bool)
                (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
                (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1) <=>
    FINITE Hs /\ ~(&0 IN Hs) /\ (!m. m IN Hs ==> --m IN Hs) /\
    (!m i. m IN Hs /\ 1 <= i /\ i <= 3
           ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + &1 / &2) (\lab. wpot lab m i) /\
               ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. ns_vamp c g us wpot lab m i)) /\
    (!lab m i p. wpot lab (--m) i p = cnj(wpot lab m i p)) /\
    ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) mu0 dPsi /\
    ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) mu dv /\
    ns_mcls c (ns69g_n0 g) (mu + &1)
      (\n p. lift(--drop(ns_cop_z (ns69_h c) n
                           (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p))) /\
    ns_mcls c (ns69g_n0 g) mu
      (\n p. lift(drop(ns_cop_r (ns69_h c) n
                         (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p) +
                  drop(ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi p) /
                  (fstcart p)$1)) /\
    (!p. (fstcart p)$1 = &0 ==> dPsi p = vec 0 /\ dv p = vec 0)`;;

(* The F1 interaction field minus the wave field of the amplitudes f1x.      *)
let ns_pfwi_f1rem = new_definition
 `ns_pfwi_f1rem (c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
                (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
                (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1) =
    let h = ns69_h c in
    let W = ns_gcurl h (ns_wave_pot c g us Hs wpot) in
    let V = \z y. ns_gcurl h (\z y. drop(dPsi(pastecart (ns_mer z) y)) % ns_eth (fstcart z)) z y +
                  drop(dv(pastecart (ns_mer z) y)) % ns_eth (fstcart z) in
    ns_phys h (\z y. vsum(1..3) (\j. W z y$j % ns_gpartial h j V z y) +
                     vsum(1..3) (\j. V z y$j % ns_gpartial h j W z y) -
                     ns_wave_field c g us Hs (&2 * ns_aexp h + &1 / &2)
                       (\lab m i p. ns_pfwi_f1x c g us Hs wpot dPsi dv lab m i p) z y)`;;

(* ========================================================================= *)
(* Fragment f3: conjugate symmetry of the F1 amplitudes (NS_PFWI_F1_CONJ).  *)
(* On the chart domain the velocity amplitudes of -m are the conjugates of  *)
(* those of m (NS_PF_STATE_VAMP_CONJ), so are their chart derivatives; the  *)
(* mean rows, the phase normal and the frequencies are real.                *)
(* ========================================================================= *)

(* Chart operators commute with conjugation (locally).                       *)
let NS_PFWI_COP_CNJ = prove
 (`!h n s (f:real^(3,2)finite_sum->complex) f' p.
     open s /\ p IN s /\ (!q. q IN s ==> f' q = cnj(f q)) /\ f differentiable (at p)
     ==> ns_cop_r h n f' p = cnj(ns_cop_r h n f p) /\
         ns_cop_z h n f' p = cnj(ns_cop_z h n f p) /\ f' p = cnj(f p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!j. partial_derivative j (f':real^(3,2)finite_sum->complex) p =
                    cnj(partial_derivative j f p)` ASSUME_TAC THENL
   [GEN_TAC THEN TRANS_TAC EQ_TRANS `partial_derivative j (\q. cnj((f:real^(3,2)finite_sum->complex) q)) p` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `s:real^(3,2)finite_sum->bool` THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_PF_STATE_PD_CNJ THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[ns_cop_r; ns_cop_z; ns_tdir; CNJ_ADD; NS_PF_STATE_CNJ_CMUL]);;

(* The velocity amplitudes of -m on the chart domain.                        *)
let NS_PFWI_VAMP_NEG = prove
 (`!(c:ns69ctx) (g:ns69geo) us P1 alpha1
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab (m:int) i p.
     ns69_fixed c /\ lab IN ns_labels c g /\
     (!k q. wpot lab (--m) k q = cnj(wpot lab m k q)) /\
     (!k. 1 <= k /\ k <= 3 ==> ns_wcls_cut c g P1 alpha1 (\lab. wpot lab m k)) /\
     p IN ns_ldom (ns69_h c)
     ==> ns_vamp c g us wpot lab (--m) i p = cnj(ns_vamp c g us wpot lab m i p)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_STATE_VAMP_CONJ THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `P1:num#(int#int#int)#bool->real->real`; `alpha1:real`;
                 `\lab. (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k`;
                 `lab:num#(int#int#int)#bool`] NS_PF_SB_SUPPORT_OF_CUT) THEN
  ASM_SIMP_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM]);;

(* The L9.2 coefficient and the connections of conjugate amplitudes.        *)
let NS_PFWI_L92_CNJ = prove
 (`!(c:ns69ctx) (g:ns69geo) us (m:int) (a:num->real^(3,2)finite_sum->complex) a'
    (v:real^(3,2)finite_sum->real^3) lab i p s.
     open s /\ p IN s /\ (!k q. 1 <= k /\ k <= 3 /\ q IN s ==> a' k q = cnj(a k q)) /\
     (!k. 1 <= k /\ k <= 3 ==> a k differentiable (at p)) /\ 1 <= i /\ i <= 3
     ==> ns_pfwi_l92 c g us (--m) a' v lab i p = cnj(ns_pfwi_l92 c g us m a v lab i p) /\
         ns_pfwi_conn a' v i p = cnj(ns_pfwi_conn a v i p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!k. 1 <= k /\ k <= 3
                    ==> ns_cop_r (ns69_h c) (ns_lband lab) ((a':num->real^(3,2)finite_sum->complex) k) p =
                        cnj(ns_cop_r (ns69_h c) (ns_lband lab) (a k) p) /\
                        ns_cop_z (ns69_h c) (ns_lband lab) (a' k) p = cnj(ns_cop_z (ns69_h c) (ns_lband lab) (a k) p) /\
                        a' k p = cnj(a k p)`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NS_PFWI_COP_CNJ THEN EXISTS_TAC `s:real^(3,2)finite_sum->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. k IN 1..3
                    ==> (a':num->real^(3,2)finite_sum->complex) k p *
                        Cx(drop(if k = 1 then ns_cop_r (ns69_h c) (ns_lband lab) (\q. lift((v:real^(3,2)finite_sum->real^3) q$i)) p
                                else if k = 3 then ns_cop_z (ns69_h c) (ns_lband lab) (\q. lift(v q$i)) p
                                else vec 0)) =
                        cnj(a k p *
                            Cx(drop(if k = 1 then ns_cop_r (ns69_h c) (ns_lband lab) (\q. lift(v q$i)) p
                                    else if k = 3 then ns_cop_z (ns69_h c) (ns_lband lab) (\q. lift(v q$i)) p
                                    else vec 0)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_NUMSEG] THEN REPEAT STRIP_TAC THEN ASM_SIMP_TAC[CNJ_MUL; CNJ_CX]; ALL_TAC] THEN
  SUBGOAL_THEN `(a':num->real^(3,2)finite_sum->complex) 1 p = cnj(a 1 p) /\ a' 2 p = cnj(a 2 p) /\
                a' i p = cnj(a i p) /\
                ns_cop_r (ns69_h c) (ns_lband lab) (a' i) p = cnj(ns_cop_r (ns69_h c) (ns_lband lab) (a i) p) /\
                ns_cop_z (ns69_h c) (ns_lband lab) (a' i) p = cnj(ns_cop_z (ns69_h c) (ns_lband lab) (a i) p)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[ARITH]; ALL_TAC] THEN
  REWRITE_TAC[ns_pfwi_l92; ns_pfwi_conn; LET_DEF; LET_END_DEF] THEN
  SIMP_TAC[CNJ_VSUM; FINITE_NUMSEG] THEN
  SUBGOAL_THEN `vsum (1..3) (\k. (a':num->real^(3,2)finite_sum->complex) k p *
                    Cx(drop(if k = 1 then ns_cop_r (ns69_h c) (ns_lband lab) (\q. lift((v:real^(3,2)finite_sum->real^3) q$i)) p
                            else if k = 3 then ns_cop_z (ns69_h c) (ns_lband lab) (\q. lift(v q$i)) p
                            else vec 0))) =
                vsum (1..3) (\k. cnj(a k p *
                    Cx(drop(if k = 1 then ns_cop_r (ns69_h c) (ns_lband lab) (\q. lift(v q$i)) p
                            else if k = 3 then ns_cop_z (ns69_h c) (ns_lband lab) (\q. lift(v q$i)) p
                            else vec 0))))` SUBST1_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_CX; CNJ_II; CNJ_NEG] THEN
  REWRITE_TAC[int_neg_th; REAL_MUL_LNEG; REAL_MUL_RNEG; REAL_NEG_NEG; CX_NEG] THEN
  ASM_CASES_TAC `i = 1` THEN ASM_REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_CX; CNJ_NEG] THEN
  ASM_CASES_TAC `i = 2` THEN ASM_REWRITE_TAC[CNJ_ADD; CNJ_MUL; CNJ_CX; CNJ_NEG] THEN
  SIMP_TAC[CNJ_VSUM; FINITE_NUMSEG; CNJ_MUL; CNJ_CX] THEN
  REWRITE_TAC[COMPLEX_MUL_RNEG; COMPLEX_MUL_LNEG; COMPLEX_NEG_NEG; COMPLEX_MUL_ASSOC]);;

(* C: conjugate symmetry of the F1 amplitudes.                               *)
let NS_PFWI_F1_CONJ = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha mu mu0 (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1).
     ns69_fixed c /\ ns_pfwi_f1hyp c g us alpha mu mu0 Hs wpot dPsi dv
     ==> !lab m i p. ns_pfwi_f1x c g us Hs wpot dPsi dv lab (--m) i p =
                     cnj(ns_pfwi_f1x c g us Hs wpot dPsi dv lab m i p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pfwi_f1hyp] THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `m:int`; `i:num`; `p:real^(3,2)finite_sum`] THEN
  REWRITE_TAC[ns_pfwi_f1x] THEN
  SUBGOAL_THEN `--m IN (Hs:int->bool) <=> m IN Hs` SUBST1_TAC THENL
   [ASM_MESON_TAC[INT_NEG_NEG]; ALL_TAC] THEN
  COND_CASES_TAC THENL [ALL_TAC; REWRITE_TAC[CNJ_CX]] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th -> is_conj(concl th) &&
     can (find_term ((=) `ns_ldom (ns69_h c)`)) (concl th))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  REWRITE_TAC[ns_pfwi_f1] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `m:int`;
                 `\k. ns_vamp c g us wpot lab m k`; `\k. ns_vamp c g us wpot lab (--m) k`;
                 `ns_pfwi_vrow (ns69_h c) (ns_lband lab) dPsi dv`; `lab:num#(int#int#int)#bool`; `i:num`;
                 `p:real^(3,2)finite_sum`; `ns_ldom (ns69_h c)`] NS_PFWI_L92_CNJ) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PFWI_VAMP_NEG THEN
      MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `alpha + &1 / &2`] THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `ns_ldom (ns69_h c)` THEN ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM] THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `alpha:real`;
                     `\lab. ns_vamp c g us (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k`;
                     `lab:num#(int#int#int)#bool`] NS_PF_SB_SUPPORT_OF_CUT) THEN
      ASM_SIMP_TAC[]];
    SIMP_TAC[CNJ_ADD]]);;

(* ========================================================================= *)
(* Fragment f4: the mean increment field in polar form.  V is the lifted   *)
(* mean field of F1 (graph curl of dPsi e_th plus dv e_th).  Off the axis,  *)
(* the cylindrical components of its physical restriction at a polar point  *)
(* are Q_n^(-A) vrow_n at the band-n chart point (any band n >= n0 whose   *)
(* chart contains the point), and their polar derivatives are the chart     *)
(* derivatives of vrow (D_r and D_z, times Q_n^(-A-1/2)).                   *)
(* ========================================================================= *)

let ns_pfwi_V = new_definition
 `ns_pfwi_V (c:ns69ctx) (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1) =
    \z y. ns_gcurl (ns69_h c) (\z y. drop(dPsi(pastecart (ns_mer z) y)) % ns_eth (fstcart z)) z y +
          drop(dv(pastecart (ns_mer z) y)) % ns_eth (fstcart z)`;;

(* The curl of an azimuthal field Phi(mer z) e_th on a general open set.    *)
let NS_PFWI_CURL_AZI_CYL = prove
 (`!(R:real^3->bool) (Phi:real^3->real^1) (m:real^3) s.
     open R /\ (!x. x IN R ==> &0 < x$1) /\ smooth_map_on R Phi /\ m IN R
     ==> ns_pfpol_cyl (ns_curl (\z. drop(Phi(ns_mer z)) % ns_eth(fstcart z))) (pastecart m s) =
         vector[--(ns_d1 2 (drop o Phi) m); &0; ns_d1 1 (drop o Phi) m + drop(Phi m) / m$1]`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `u = \z:real^(3,1)finite_sum. drop((Phi:real^3->real^1)(ns_mer z)) % ns_eth(fstcart z)` THEN
  SUBGOAL_THEN `&0 < (m:real^3)$1` ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `open {z:real^(3,1)finite_sum | &0 < ns_rr2 z /\ ns_mer z IN R}` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_POLAR_OPEN_MER_PRE]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {z:real^(3,1)finite_sum | &0 < ns_rr2 z /\ ns_mer z IN R}
                  (u:real^(3,1)finite_sum->real^3)` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN `(\z:real^(3,1)finite_sum. (Phi:real^3->real^1)(ns_mer z)) = Phi o ns_mer` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `R:real^3->bool` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN SIMP_TAC[];
        MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < ns_rr2 z}` THEN
        REWRITE_TAC[NS_PF_POLAR_MER_SMOOTH] THEN SET_TAC[]];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < ns_rr2 z}` THEN
      REWRITE_TAC[NS_PF_SB_ETH_SMOOTH] THEN SET_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_pfpol_pol(pastecart m s) IN {z:real^(3,1)finite_sum | &0 < ns_rr2 z /\ ns_mer z IN R}`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; NS_PF_POLAR_POL_RR2; FSTCART_PASTECART] THEN
    ASM_SIMP_TAC[NS_PF_POLAR_MER_POL; REAL_POW_LT];
    ALL_TAC] THEN
  SUBGOAL_THEN `(u:real^(3,1)finite_sum->real^3) differentiable (at (ns_pfpol_pol(pastecart m s)))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < ns_rr2 z /\ ns_mer z IN R}` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(Phi:real^3->real^1) differentiable (at m)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `R:real^3->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `open {w:real^(3,1)finite_sum | fstcart w IN R}` ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
    ASM_SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. partial_derivative k (\w. lift(ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w$1)) (pastecart m s) = vec 0 /\
                    partial_derivative k (\w. lift(ns_pfpol_cyl u w$3)) (pastecart m s) = vec 0 /\
                    partial_derivative k (\w. lift(ns_pfpol_cyl u w$2)) (pastecart m s) =
                    partial_derivative k ((Phi:real^3->real^1) o fstcart) (pastecart m s)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `!w. w IN {w:real^(3,1)finite_sum | fstcart w IN R}
                      ==> ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) w = vector[&0; drop(Phi(fstcart w)); &0]`
    ASSUME_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN EXPAND_TAC "u" THEN
      MATCH_MP_TAC NS_PF_STATE_AZI_CYL_EQ THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS `partial_derivative k (\w:real^(3,1)finite_sum. vec 0:real^1) (pastecart m s)`;
      TRANS_TAC EQ_TRANS `partial_derivative k (\w:real^(3,1)finite_sum. vec 0:real^1) (pastecart m s)`;
      ALL_TAC] THEN
    TRY(CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[PARTIAL_DERIVATIVE_CONST]]) THEN
    MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `{w:real^(3,1)finite_sum | fstcart w IN R}` THEN
    ASM_SIMP_TAC[IN_ELIM_THM; FSTCART_PASTECART; VECTOR_3; LIFT_NUM; o_THM; LIFT_DROP];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Phi:real^3->real^1`; `pastecart (m:real^3) (s:real^1)`] NS_PF_STATE_PD_FST) THEN
  ASM_REWRITE_TAC[FSTCART_PASTECART] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`u:real^(3,1)finite_sum->real^3`; `pastecart (m:real^3) (s:real^1)`] NS_PF_POLAR_K_CURL) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[FSTCART_PASTECART] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; NS_PF_POLAR_CYL_COMPONENTS; VECTOR_3] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_pfpol_cd; ns_d1] THEN ASM_SIMP_TAC[ARITH; DROP_VEC] THEN
  SUBGOAL_THEN `lift o drop o (Phi:real^3->real^1) = Phi` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_pfpol_cyl (u:real^(3,1)finite_sum->real^3) (pastecart m s)$2 = drop(Phi m)` SUBST1_TAC THENL
   [EXPAND_TAC "u" THEN MP_TAC(ISPECL [`Phi:real^3->real^1`; `pastecart (m:real^3) (s:real^1)`] NS_PF_STATE_AZI_CYL_EQ) THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[VECTOR_3];
    ALL_TAC] THEN
  REWRITE_TAC[FSTCART_PASTECART] THEN REAL_ARITH_TAC);;

(* The meridional region of a local domain.                                  *)
let NS_PFWI_LD_POL = prove
 (`!h qb (m:real^3) s s'.
     ns_pfpol_pol(pastecart m s) IN ns_local_domain h qb <=>
     ns_pfpol_pol(pastecart m s') IN ns_local_domain h qb`,
  REWRITE_TAC[ns_local_domain; IN_ELIM_THM; ns_qq; NS_PF_POLAR_POL_COMPONENTS; FSTCART_PASTECART;
              ns_pfpol_pol; SNDCART_PASTECART; VECTOR_3; LIFT_DROP]);;

let NS_PFWI_RSET = prove
 (`!h qb. &0 < h /\ h < &1 / &2
          ==> open {m:real^3 | &0 < m$1 /\ ns_pfpol_pol(pastecart m (lift(&0))) IN ns_local_domain h qb}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{m:real^3 | &0 < m$1 /\ ns_pfpol_pol(pastecart m (lift(&0))) IN ns_local_domain h qb} =
                {m:real^3 | m$1 > &0} INTER
                {m | (\m. ns_pfpol_pol(pastecart m (lift(&0)))) m IN ns_local_domain h qb}` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt]; ALL_TAC] THEN
  MATCH_MP_TAC OPEN_INTER THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN] THEN
  GEN_TAC THEN
  MP_TAC(MATCH_MP SMOOTH_MAP_ON_CONTINUOUS NS_PF_STATE_POL0_SMOOTH) THEN
  SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV]);;

(* The restriction of a mean-class field along the graph, as a function of  *)
(* the meridional point, is smooth on the meridional region.               *)
let NS_PFWI_PHI_SMOOTH = prove
 (`!(c:ns69ctx) n0 a alpha (G:real^(3,2)finite_sum->real^N) qb.
     ns69_fixed c /\ ns_Mcls c n0 a alpha G /\ (!p. (fstcart p)$1 = &0 ==> G p = vec 0) /\
     qb <= ns_bQ n0 / &2
     ==> smooth_map_on {m:real^3 | &0 < m$1 /\
                                   ns_pfpol_pol(pastecart m (lift(&0))) IN ns_local_domain (ns69_h c) qb}
                       (\m. G(pastecart m (ns_yph (ns69_h c) m)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC `\m:real^3. ns_restrict (ns69_h c) (G:real^(3,2)finite_sum->real^N)
                           (ns_pfpol_pol(pastecart m (lift(&0))))` THEN
  ASM_SIMP_TAC[NS_PFWI_RSET] THEN CONJ_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; ns_restrict] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[NS_PF_POLAR_MER_POL];
    SUBGOAL_THEN `(\m:real^3. ns_restrict (ns69_h c) (G:real^(3,2)finite_sum->real^N)
                                (ns_pfpol_pol(pastecart m (lift(&0))))) =
                  ns_restrict (ns69_h c) G o (\m. ns_pfpol_pol(pastecart m (lift(&0))))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_local_domain (ns69_h c) qb` THEN
    ASM_SIMP_TAC[NS_PFWI_RSET; NS_LOC_DOMAIN_OPEN] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN SIMP_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^3)` THEN
      REWRITE_TAC[SUBSET_UNIV; NS_PF_STATE_POL0_SMOOTH];
      MATCH_MP_TAC NS_PF_SB_MEAN_RESTRICT_SMOOTH THEN
      MAP_EVERY EXISTS_TAC [`n0:num`; `a:real`; `alpha:real`] THEN ASM_REWRITE_TAC[]]]);;

(* The lifted azimuthal field of a mean-class scalar is smooth off the axis. *)
let NS_PFWI_ETHLIFT_SMOOTH = prove
 (`!(c:ns69ctx) n0 a alpha (G:real^(3,2)finite_sum->real^1) qb.
     ns69_fixed c /\ ns_Mcls c n0 a alpha G /\ qb <= ns_bQ n0 / &2
     ==> smooth_map_on {w:real^((3,1)finite_sum,2)finite_sum |
                          &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}
                       (\w. drop(G(pastecart (ns_mer (fstcart w)) (sndcart w))) % ns_eth (fstcart (fstcart w)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_LIFT] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_SB_MEAN_LIFT_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`n0:num`; `a:real`; `alpha:real`] THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `(\w:real^((3,1)finite_sum,2)finite_sum. ns_eth (fstcart (fstcart w))) =
                  (\z. ns_eth (fstcart z)) o fstcart` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `{z:real^(3,1)finite_sum | &0 < ns_rr2 z}` THEN
    ASM_SIMP_TAC[NS_PF_SB_OPEN_LIFT; NS_FL_OPEN_RR2_POS; NS_PF_SB_ETH_SMOOTH] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN SIMP_TAC[];
      MATCH_MP_TAC NS_PF_POLAR_SMOOTH_LINEAR THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_LIFT; LINEAR_FSTCART]]]);;

(* Meridional derivatives of a chart function read along the graph.         *)
let NS_PFWI_GRAPH_D1 = prove
 (`!h n (F1:real^(3,2)finite_sum->real^1) (Phi:real^3->real^1) cc (m:real^3).
     &0 < m$1 /\ F1 differentiable (at (ns_pfpol_gr h n (vec 0) (ns_chart h n m))) /\
     (!x. Phi x = cc % F1(ns_pfpol_gr h n (vec 0) (ns_chart h n x)))
     ==> Phi differentiable (at m) /\
         ns_d1 1 (drop o Phi) m = cc * inv(sqrt(ns_bQ n)) * drop(ns_cop_r h n F1 (ns_pfpol_gr h n (vec 0) (ns_chart h n m))) /\
         ns_d1 2 (drop o Phi) m = cc * inv(sqrt(ns_bQ n)) * drop(ns_cop_z h n F1 (ns_pfpol_gr h n (vec 0) (ns_chart h n m)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `Phi = (\x:real^3. cc % (F1:real^(3,2)finite_sum->real^1)(ns_pfpol_gr h n (vec 0) (ns_chart h n x)))`
  SUBST_ALL_TAC THENL [ASM_REWRITE_TAC[FUN_EQ_THM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `vec 0:real^2`; `F1:real^(3,2)finite_sum->real^1`;
                 `pastecart (m:real^3) (lift(&0))`] NS_PF_WC_GR_POLAR_PD) THEN
  ASM_REWRITE_TAC[FSTCART_PASTECART] THEN STRIP_TAC THEN
  ABBREV_TAC `H = \w:real^(3,1)finite_sum. cc % (F1:real^(3,2)finite_sum->real^1)(ns_pfpol_gr h n (vec 0) (ns_chart h n (fstcart w)))` THEN
  SUBGOAL_THEN `(H:real^(3,1)finite_sum->real^1) differentiable (at (pastecart m (lift(&0))))` ASSUME_TAC THENL
   [EXPAND_TAC "H" THEN MATCH_MP_TAC DIFFERENTIABLE_CMUL THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  SUBGOAL_THEN `(\x:real^3. cc % (F1:real^(3,2)finite_sum->real^1)(ns_pfpol_gr h n (vec 0) (ns_chart h n x))) =
                H o (\x. pastecart x (lift(&0)))` SUBST1_TAC THENL
   [EXPAND_TAC "H" THEN REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART]; ALL_TAC] THEN
  SUBGOAL_THEN `(\x:real^3. pastecart x (lift(&0))) differentiable (at m)` ASSUME_TAC THENL
   [REWRITE_TAC[LIFT_NUM] THEN MATCH_MP_TAC DIFFERENTIABLE_LINEAR THEN
    MATCH_MP_TAC LINEAR_PASTECART THEN REWRITE_TAC[LINEAR_ID; LINEAR_ZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `((H:real^(3,1)finite_sum->real^1) o (\x:real^3. pastecart x (lift(&0)))) differentiable (at m)` ASSUME_TAC THENL
   [MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!j. 1 <= j /\ j <= 3
                    ==> partial_derivative j ((H:real^(3,1)finite_sum->real^1) o (\x:real^3. pastecart x (lift(&0)))) m =
                        partial_derivative j (H:real^(3,1)finite_sum->real^1) (pastecart m (lift(&0)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`(H:real^(3,1)finite_sum->real^1) o (\x:real^3. pastecart x (lift(&0)))`; `pastecart (m:real^3) (lift(&0))`; `j:num`]
                  NS_PF_STATE_PD_FST) THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `(:real^(3,1)finite_sum)` THEN
    REWRITE_TAC[OPEN_UNIV; IN_UNIV; o_THM] THEN EXPAND_TAC "H" THEN REWRITE_TAC[FSTCART_PASTECART];
    ALL_TAC] THEN
  REWRITE_TAC[ns_d1] THEN
  SUBGOAL_THEN `lift o drop o ((H:real^(3,1)finite_sum->real^1) o (\x:real^3. pastecart x (lift(&0)))) = H o (\x. pastecart x (lift(&0)))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  ASM_SIMP_TAC[ARITH] THEN EXPAND_TAC "H" THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CMUL; ETA_AX] THEN
  REWRITE_TAC[DROP_CMUL] THEN REAL_ARITH_TAC);;

(* The mean increment field in polar form.                                   *)
let NS_PFWI_EV_CYL = prove
 (`!(c:ns69ctx) (g:ns69geo) (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1)
    mu mu0 n (w:real^(3,1)finite_sum).
     ns69_fixed c /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) mu0 dPsi /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) mu dv /\
     (!p. (fstcart p)$1 = &0 ==> dPsi p = vec 0 /\ dv p = vec 0) /\
     ns69g_n0 g <= n /\ &0 < fstcart w$1 /\
     ns_pfpol_pol w IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2) /\
     ns_pfpol_gr (ns69_h c) n (vec 0) (ns_chart (ns69_h c) n (fstcart w)) IN ns_ldom (ns69_h c)
     ==> ns_pfpol_cyl (ns_phys (ns69_h c) (ns_pfwi_V c dPsi dv)) w =
         ns_bQ n rpow (--ns_aexp (ns69_h c)) %
         ns_pfwi_vrow (ns69_h c) n dPsi dv
           (ns_pfpol_gr (ns69_h c) n (vec 0) (ns_chart (ns69_h c) n (fstcart w)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  ABBREV_TAC `m = fstcart(w:real^(3,1)finite_sum)` THEN
  ABBREV_TAC `G = ns_pfpol_gr (ns69_h c) n (vec 0) (ns_chart (ns69_h c) n (m:real^3))` THEN
  ABBREV_TAC `qb = ns_bQ (ns69g_n0 g) / &2` THEN
  SUBGOAL_THEN `w = pastecart (m:real^3) (sndcart(w:real^(3,1)finite_sum))` SUBST1_TAC THENL
   [EXPAND_TAC "m" THEN REWRITE_TAC[PASTECART_FST_SND]; ALL_TAC] THEN
  ABBREV_TAC `s = sndcart(w:real^(3,1)finite_sum)` THEN
  SUBGOAL_THEN `ns_pfpol_pol (pastecart (m:real^3) s) IN ns_local_domain (ns69_h c) qb` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pfpol_pol w IN ns_local_domain (ns69_h c) qb` THEN
    MAP_EVERY EXPAND_TAC ["m"; "s"] THEN REWRITE_TAC[PASTECART_FST_SND];
    ALL_TAC] THEN
  ABBREV_TAC `R = {x:real^3 | &0 < x$1 /\ ns_pfpol_pol(pastecart x (lift(&0))) IN ns_local_domain (ns69_h c) qb}` THEN
  SUBGOAL_THEN `open (R:real^3->bool) /\ (!x. x IN R ==> &0 < x$1) /\ (m:real^3) IN R` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "R" THEN ASM_SIMP_TAC[NS_PFWI_RSET; IN_ELIM_THM] THEN
    MP_TAC(ISPECL [`ns69_h c`; `qb:real`; `m:real^3`; `s:real^1`; `lift(&0)`] NS_PFWI_LD_POL) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `Phi = \x:real^3. (dPsi:real^(3,2)finite_sum->real^1)(pastecart x (ns_yph (ns69_h c) x))` THEN
  ABBREV_TAC `Phv = \x:real^3. (dv:real^(3,2)finite_sum->real^1)(pastecart x (ns_yph (ns69_h c) x))` THEN
  SUBGOAL_THEN `smooth_map_on R (Phi:real^3->real^1)` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Phi"; "R"] THEN MATCH_MP_TAC NS_PFWI_PHI_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`ns69g_n0 g`; `ns_aexp (ns69_h c) - &1 / &2`; `mu0:real`] THEN
    EXPAND_TAC "qb" THEN ASM_SIMP_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  (* the physical field at the polar point *)
  SUBGOAL_THEN
   `ns_phys (ns69_h c) (ns_pfwi_V c dPsi dv) (ns_pfpol_pol(pastecart m s)) =
    ns_curl (\z. drop((Phi:real^3->real^1)(ns_mer z)) % ns_eth(fstcart z)) (ns_pfpol_pol(pastecart m s)) +
    drop((Phv:real^3->real^1)(ns_mer (ns_pfpol_pol(pastecart m s)))) % ns_eth(fstcart(ns_pfpol_pol(pastecart m s)))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_phys; ns_pfwi_V] THEN
    MP_TAC(ISPECL [`ns69_h c`;
                   `{w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w) /\
                                                             fstcart w IN ns_local_domain (ns69_h c) qb}`;
                   `\z y. drop((dPsi:real^(3,2)finite_sum->real^1)(pastecart (ns_mer z) y)) % ns_eth (fstcart z)`;
                   `vec 0:real^2`; `ns_pfpol_pol(pastecart (m:real^3) s)`] NS_PF_POLAR_SHIFT_CURL) THEN
    REWRITE_TAC[VECTOR_ADD_RID; ETA_AX] THEN ANTS_TAC THENL
     [ASM_SIMP_TAC[NS_PF_SB_OPEN_LIFT; IN_ELIM_THM; FSTCART_PASTECART; NS_PF_POLAR_POL_RR2;
                   REAL_POW_LT] THEN
      MATCH_MP_TAC NS_PFWI_ETHLIFT_SMOOTH THEN
      MAP_EVERY EXISTS_TAC [`ns69g_n0 g`; `ns_aexp (ns69_h c) - &1 / &2`; `mu0:real`] THEN
      EXPAND_TAC "qb" THEN ASM_SIMP_TAC[REAL_LE_REFL];
      DISCH_THEN(SUBST1_TAC o SYM)] THEN
    MAP_EVERY EXPAND_TAC ["Phi"; "Phv"] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; ns_phys];
    ALL_TAC] THEN
  (* the cylindrical components *)
  SUBGOAL_THEN
   `ns_pfpol_cyl (ns_phys (ns69_h c) (ns_pfwi_V c dPsi dv)) (pastecart m s) =
    ns_pfpol_cyl (ns_curl (\z. drop((Phi:real^3->real^1)(ns_mer z)) % ns_eth(fstcart z))) (pastecart m s) +
    ns_pfpol_cyl (\z. drop((Phv:real^3->real^1)(ns_mer z)) % ns_eth(fstcart z)) (pastecart m s)`
  SUBST1_TAC THENL
   [REWRITE_TAC[GSYM NS_PF_STATE_CYL_ADD] THEN REWRITE_TAC[ns_pfpol_cyl] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`R:real^3->bool`; `Phi:real^3->real^1`; `m:real^3`; `s:real^1`] NS_PFWI_CURL_AZI_CYL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`Phv:real^3->real^1`; `pastecart (m:real^3) (s:real^1)`] NS_PF_STATE_AZI_CYL_EQ) THEN
  ASM_SIMP_TAC[FSTCART_PASTECART] THEN DISCH_THEN SUBST1_TAC THEN
  (* chart forms of Phi and Phv *)
  SUBGOAL_THEN `&0 < ns_bQ n rpow (ns_aexp (ns69_h c) - &1 / &2) /\ &0 < ns_bQ n rpow (ns_aexp (ns69_h c)) /\
                &0 < sqrt(ns_bQ n) /\ &0 < ns_bQ n` STRIP_ASSUME_TAC THENL
   [MP_TAC(SPEC `n:num` NS_PF_POLAR_BQ_POS) THEN SIMP_TAC[RPOW_POS_LT; SQRT_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(!x. (Phi:real^3->real^1) x =
         inv(ns_bQ n rpow (ns_aexp (ns69_h c) - &1 / &2)) %
         ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (dPsi:real^(3,2)finite_sum->real^1) (ns_pfpol_gr (ns69_h c) n (vec 0) (ns_chart (ns69_h c) n x))) /\
    (!x. (Phv:real^3->real^1) x =
         inv(ns_bQ n rpow (ns_aexp (ns69_h c))) %
         ns_view (ns69_h c) n (ns_aexp (ns69_h c)) (dv:real^(3,2)finite_sum->real^1) (ns_pfpol_gr (ns69_h c) n (vec 0) (ns_chart (ns69_h c) n x)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_PF_STATE_VIEW_GRAPH; NS_PF_WC_UNCHART_CHART; VECTOR_ADD_RID; VECTOR_MUL_ASSOC] THEN
    MAP_EVERY EXPAND_TAC ["Phi"; "Phv"] THEN ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ; VECTOR_MUL_LID];
    ALL_TAC] THEN
  SUBGOAL_THEN `(ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (dPsi:real^(3,2)finite_sum->real^1)) differentiable (at G)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `ns_aexp (ns69_h c) - &1 / &2`; `mu0:real`;
                   `dPsi:real^(3,2)finite_sum->real^1`; `n:num`] NS_PF_SB_MCLS_VIEW) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (dPsi:real^(3,2)finite_sum->real^1)`;
                 `Phi:real^3->real^1`; `inv(ns_bQ n rpow (ns_aexp (ns69_h c) - &1 / &2))`; `m:real^3`]
                NS_PFWI_GRAPH_D1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_pfwi_vrow; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
              VECTOR_3; DROP_CMUL] THEN
  SUBGOAL_THEN `(m:real^3)$1 = sqrt(ns_bQ n) * (fstcart(G:real^(3,2)finite_sum))$1` SUBST1_TAC THENL
   [EXPAND_TAC "G" THEN REWRITE_TAC[NS_PF_POLAR_GR; ns_chart; VECTOR_3] THEN
    UNDISCH_TAC `&0 < sqrt(ns_bQ n)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:num`; `ns_aexp (ns69_h c)`] NS_PF_WC_BQ_RPOW_HALF) THEN
  ASM_SIMP_TAC[RPOW_NEG; REAL_LT_IMP_LE] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < (fstcart(G:real^(3,2)finite_sum))$1` ASSUME_TAC THENL
   [UNDISCH_TAC `(G:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
    SIMP_TAC[ns_ldom; ns_cdom; IN_ELIM_THM];
    ALL_TAC] THEN
  UNDISCH_TAC `inv (ns_bQ n rpow (ns_aexp (ns69_h c) - &1 / &2)) * inv (sqrt (ns_bQ n)) =
               inv (ns_bQ n rpow ns_aexp (ns69_h c))` THEN
  UNDISCH_TAC `&0 < sqrt(ns_bQ n)` THEN UNDISCH_TAC `&0 < (fstcart(G:real^(3,2)finite_sum))$1` THEN
  CONV_TAC REAL_FIELD);;

(* The band-n mean rows are smooth on the chart domain.                      *)
let NS_PFWI_VROW_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1)
    mu mu0 n k.
     ns69_fixed c /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) mu0 dPsi /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) mu dv /\
     ns69g_n0 g <= n /\ 4 <= n /\ 1 <= k /\ k <= 3
     ==> smooth_map_on (ns_ldom (ns69_h c)) (\q. lift(ns_pfwi_vrow (ns69_h c) n dPsi dv q$k))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `ns_aexp (ns69_h c) - &1 / &2`; `mu0:real`;
                 `dPsi:real^(3,2)finite_sum->real^1`; `n:num`] NS_PF_SB_MCLS_VIEW) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `ns_aexp (ns69_h c)`; `mu:real`;
                 `dv:real^(3,2)finite_sum->real^1`; `n:num`] NS_PF_SB_MCLS_VIEW) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `n:num`;
                 `ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (dPsi:real^(3,2)finite_sum->real^1)`]
                NS_PF_COV_OPS_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `V = ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) (dPsi:real^(3,2)finite_sum->real^1)` THEN
  SUBGOAL_THEN `k = 1 \/ k = 2 \/ k = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ns_pfwi_vrow; VECTOR_3; LIFT_DROP] THENL
   [REWRITE_TAC[LIFT_NEG; LIFT_DROP] THEN MATCH_MP_TAC SMOOTH_MAP_ON_NEG_OPEN THEN ASM_REWRITE_TAC[ETA_AX];
    ASM_REWRITE_TAC[ETA_AX];
    SUBGOAL_THEN `(\q:real^(3,2)finite_sum. lift(drop(ns_cop_r (ns69_h c) n V q) + drop((V:real^(3,2)finite_sum->real^1) q) / fstcart q$1)) =
                  (\q. ns_cop_r (ns69_h c) n V q + inv(fstcart q$1) % V q)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; LIFT_ADD; LIFT_DROP] THEN GEN_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[GSYM DROP_EQ; DROP_CMUL; LIFT_DROP] THEN REWRITE_TAC[real_div; REAL_MUL_SYM];
      ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[ETA_AX]]);;

(* The chart map is affine, hence continuous.                               *)
let NS_PFWI_CHART_CONT = prove
 (`!h n (x:real^3). (ns_chart h n) continuous at x`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `ns_chart h n =
                (\x:real^3. vector[&0; &0; inv(ns_bQ n)] +
                            (\x. vector[x$1 * inv(sqrt(ns_bQ n)); x$2 * inv(ns_bQ n rpow ns_dexp h);
                                        --(x$3) * inv(ns_bQ n)]:real^3) x)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_chart; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
                real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ADD THEN REWRITE_TAC[CONTINUOUS_CONST] THEN
  MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN
  REWRITE_TAC[linear; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

(* The open set of polar points where the band-n reading applies.          *)
let NS_PFWI_WSET_OPEN = prove
 (`!h n qb. &0 < h /\ h < &1 / &2
            ==> open {w:real^(3,1)finite_sum | &0 < fstcart w$1 /\
                        ns_pfpol_pol w IN ns_local_domain h qb /\
                        ns_pfpol_gr h n (vec 0) (ns_chart h n (fstcart w)) IN ns_ldom h}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `{w:real^(3,1)finite_sum | &0 < fstcart w$1 /\ ns_pfpol_pol w IN ns_local_domain h qb /\
                              ns_pfpol_gr h n (vec 0) (ns_chart h n (fstcart w)) IN ns_ldom h} =
    {w | &0 < fstcart w$1} INTER ({w | ns_pfpol_pol w IN ns_local_domain h qb} INTER
    {w | (\w. ns_chart h n (fstcart w)) w IN ns_cdom h})` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; ns_ldom; NS_PF_POLAR_GR; FSTCART_PASTECART]; ALL_TAC] THEN
  MATCH_MP_TAC OPEN_INTER THEN REWRITE_TAC[NS_PF_WC_OPEN_RPOS] THEN
  MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN; NS_PF_CLASSES_OPEN_CDOM] THEN GEN_TAC THENL
   [MP_TAC(MATCH_MP SMOOTH_MAP_ON_CONTINUOUS NS_PF_POLAR_POL_SMOOTH) THEN
    SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV] THEN REWRITE_TAC[ETA_AX];
    SUBGOAL_THEN `(\w:real^(3,1)finite_sum. ns_chart h n (fstcart w)) = ns_chart h n o fstcart` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_AT_COMPOSE THEN
    SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART; NS_PFWI_CHART_CONT]]);;

(* The polar derivatives of the cylindrical components of the mean field. *)
let NS_PFWI_EV_CD = prove
 (`!(c:ns69ctx) (g:ns69geo) (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1)
    mu mu0 n (w:real^(3,1)finite_sum) k.
     ns69_fixed c /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) mu0 dPsi /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) mu dv /\
     (!p. (fstcart p)$1 = &0 ==> dPsi p = vec 0 /\ dv p = vec 0) /\
     ns69g_n0 g <= n /\ 4 <= n /\ &0 < fstcart w$1 /\
     ns_pfpol_pol w IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2) /\
     ns_pfpol_gr (ns69_h c) n (vec 0) (ns_chart (ns69_h c) n (fstcart w)) IN ns_ldom (ns69_h c) /\
     1 <= k /\ k <= 3
     ==> ns_pfpol_cyl (ns_phys (ns69_h c) (ns_pfwi_V c dPsi dv)) w$k =
           ns_bQ n rpow (--ns_aexp (ns69_h c)) *
           ns_pfwi_vrow (ns69_h c) n dPsi dv (ns_pfpol_gr (ns69_h c) n (vec 0) (ns_chart (ns69_h c) n (fstcart w)))$k /\
         ns_pfpol_cd (ns_phys (ns69_h c) (ns_pfwi_V c dPsi dv)) 1 k w =
           ns_bQ n rpow (--ns_aexp (ns69_h c)) * inv(sqrt(ns_bQ n)) *
           drop(ns_cop_r (ns69_h c) n (\q. lift(ns_pfwi_vrow (ns69_h c) n dPsi dv q$k))
                  (ns_pfpol_gr (ns69_h c) n (vec 0) (ns_chart (ns69_h c) n (fstcart w)))) /\
         ns_pfpol_cd (ns_phys (ns69_h c) (ns_pfwi_V c dPsi dv)) 2 k w =
           ns_bQ n rpow (--ns_aexp (ns69_h c)) * inv(sqrt(ns_bQ n)) *
           drop(ns_cop_z (ns69_h c) n (\q. lift(ns_pfwi_vrow (ns69_h c) n dPsi dv q$k))
                  (ns_pfpol_gr (ns69_h c) n (vec 0) (ns_chart (ns69_h c) n (fstcart w)))) /\
         ns_pfpol_cd (ns_phys (ns69_h c) (ns_pfwi_V c dPsi dv)) 4 k w = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  ABBREV_TAC `W = {w:real^(3,1)finite_sum | &0 < fstcart w$1 /\
                     ns_pfpol_pol w IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2) /\
                     ns_pfpol_gr (ns69_h c) n (vec 0) (ns_chart (ns69_h c) n (fstcart w)) IN ns_ldom (ns69_h c)}` THEN
  SUBGOAL_THEN `open (W:real^(3,1)finite_sum->bool) /\ w IN W` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN ASM_SIMP_TAC[NS_PFWI_WSET_OPEN; IN_ELIM_THM]; ALL_TAC] THEN
  ABBREV_TAC `F1 = \q:real^(3,2)finite_sum. lift(ns_pfwi_vrow (ns69_h c) n dPsi dv q$k)` THEN
  SUBGOAL_THEN `!w'. w' IN W
                     ==> lift(ns_pfpol_cyl (ns_phys (ns69_h c) (ns_pfwi_V c dPsi dv)) w'$k) =
                         ns_bQ n rpow (--ns_aexp (ns69_h c)) %
                         (F1:real^(3,2)finite_sum->real^1)
                           (ns_pfpol_gr (ns69_h c) n (vec 0) (ns_chart (ns69_h c) n (fstcart w')))`
  ASSUME_TAC THENL
   [EXPAND_TAC "W" THEN REWRITE_TAC[IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN EXPAND_TAC "F1" THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `dPsi:real^(3,2)finite_sum->real^1`; `dv:real^(3,2)finite_sum->real^1`;
                   `mu:real`; `mu0:real`; `n:num`; `w':real^(3,1)finite_sum`] NS_PFWI_EV_CYL) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[VECTOR_MUL_COMPONENT; LIFT_CMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(F1:real^(3,2)finite_sum->real^1) differentiable
                  (at (ns_pfpol_gr (ns69_h c) n (vec 0) (ns_chart (ns69_h c) n (fstcart (w:real^(3,1)finite_sum)))))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM] THEN EXPAND_TAC "F1" THEN
    MATCH_MP_TAC NS_PFWI_VROW_SMOOTH THEN MAP_EVERY EXISTS_TAC [`g:ns69geo`; `mu:real`; `mu0:real`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns69_h c`; `n:num`; `vec 0:real^2`; `F1:real^(3,2)finite_sum->real^1`;
                 `w:real^(3,1)finite_sum`] NS_PF_WC_GR_POLAR_PD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!j. partial_derivative j (\w':real^(3,1)finite_sum. lift(ns_pfpol_cyl (ns_phys (ns69_h c) (ns_pfwi_V c dPsi dv)) w'$k)) (w:real^(3,1)finite_sum) =
        ns_bQ n rpow (--ns_aexp (ns69_h c)) %
        partial_derivative j (\w':real^(3,1)finite_sum. (F1:real^(3,2)finite_sum->real^1)
                                     (ns_pfpol_gr (ns69_h c) n (vec 0) (ns_chart (ns69_h c) n (fstcart w')))) w`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    TRANS_TAC EQ_TRANS
     `partial_derivative j (\w':real^(3,1)finite_sum. ns_bQ n rpow (--ns_aexp (ns69_h c)) %
                                 (F1:real^(3,2)finite_sum->real^1)
                                   (ns_pfpol_gr (ns69_h c) n (vec 0) (ns_chart (ns69_h c) n (fstcart w')))) (w:real^(3,1)finite_sum)` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `W:real^(3,1)finite_sum->bool` THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC PARTIAL_DERIVATIVE_CMUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pfpol_cd] THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `w:real^(3,1)finite_sum` o check (fun th -> is_forall(concl th) &&
      can (find_term ((=) `ns_pfpol_cyl`)) (concl th) && is_imp(snd(dest_forall(concl th))))) THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "F1" THEN REWRITE_TAC[GSYM LIFT_CMUL; LIFT_EQ] THEN SIMP_TAC[];
    REWRITE_TAC[DROP_CMUL] THEN REAL_ARITH_TAC;
    REWRITE_TAC[DROP_CMUL] THEN REAL_ARITH_TAC;
    REWRITE_TAC[VECTOR_MUL_RZERO; DROP_VEC]]);;

(* ========================================================================= *)
(* Fragment f5: the transport of one wave term by the mean increment field. *)
(* With u = Re(C(G) e^(i k m Phi)) e (one physical wave term, label lab, at  *)
(* a polar point whose label chart point G lies in E+) and E_V the physical *)
(* mean field, the cylindrical components of (E_V.grad)u + (u.grad)E_V are   *)
(* Q^(-A-1/2) Re(f e^(i k m Phi)) with f the L9.2 coefficient plus the       *)
(* connection terms (NS_PFWI_MT_U), by the polar transport formula          *)
(* NS_PF_WC_K_TRANS2, the term calculus NS_PF_WC_TERM_CD and                *)
(* NS_PFWI_EV_CD.                                                            *)
(* ========================================================================= *)

(* The lifted mean field is smooth off the axis.                             *)
let NS_PFWI_V_LIFT_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1)
    mu mu0 qb.
     ns69_fixed c /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) mu0 dPsi /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) mu dv /\ qb <= ns_bQ (ns69g_n0 g) / &2
     ==> smooth_map_on {w:real^((3,1)finite_sum,2)finite_sum |
                          &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}
                       (\w. ns_pfwi_V c dPsi dv (fstcart w) (sndcart w))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  ABBREV_TAC `O = {w:real^((3,1)finite_sum,2)finite_sum |
                     &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) qb}` THEN
  ABBREV_TAC `U = \z y. drop((dPsi:real^(3,2)finite_sum->real^1)(pastecart (ns_mer z) y)) % ns_eth (fstcart z)` THEN
  SUBGOAL_THEN `smooth_map_on O (\w. (U:real^(3,1)finite_sum->real^2->real^3) (fstcart w) (sndcart w))`
  ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["O"; "U"] THEN REWRITE_TAC[] THEN MATCH_MP_TAC NS_PFWI_ETHLIFT_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`ns69g_n0 g`; `ns_aexp (ns69_h c) - &1 / &2`; `mu0:real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `open (O:real^((3,1)finite_sum,2)finite_sum->bool) /\
                O INTER {w | &0 < ns_rr2 (fstcart w)} = O` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "O" THEN
    SIMP_TAC[NS_PF_SB_OPEN_LIFT; ASSUME `&0 < ns69_h c`; ASSUME `ns69_h c < &1 / &2`] THEN
    REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM] THEN MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!i. smooth_map_on O (\w. ns_gpartial (ns69_h c) i (U:real^(3,1)finite_sum->real^2->real^3)
                                           (fstcart w) (sndcart w))` ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`ns69_h c`; `U:real^(3,1)finite_sum->real^2->real^3`; `i:num`;
                   `O:real^((3,1)finite_sum,2)finite_sum->bool`] NS_PF_GRAPH_GPARTIAL_SMOOTH_ON) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pfwi_V] THEN
  SUBGOAL_THEN `(\z y. drop((dPsi:real^(3,2)finite_sum->real^1)(pastecart (ns_mer z) y)) % ns_eth (fstcart z)) =
                (U:real^(3,1)finite_sum->real^2->real^3)` SUBST1_TAC THENL
   [EXPAND_TAC "U" THEN REWRITE_TAC[]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[ns_gcurl] THEN MATCH_MP_TAC NS_PF_SB_SMOOTH_VECTOR3 THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_PF_SB_SM_SUB THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC NS_PF_STATE_AM_SM_COMPONENT THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `ns_aexp (ns69_h c)`; `mu:real`;
                   `dv:real^(3,2)finite_sum->real^1`; `qb:real`] NS_PFWI_ETHLIFT_SMOOTH) THEN
    ASM_REWRITE_TAC[]]);;

(* The physical mean field is smooth off the axis.                           *)
let NS_PFWI_EV_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1)
    mu mu0 qb.
     ns69_fixed c /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) mu0 dPsi /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) mu dv /\ qb <= ns_bQ (ns69g_n0 g) / &2
     ==> smooth_map_on {z | z IN ns_local_domain (ns69_h c) qb /\ &0 < ns_rr2 z}
                       (ns_phys (ns69_h c) (ns_pfwi_V c dPsi dv))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MATCH_MP_TAC NS_PF_SB_PHYS_ON_LIFT THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PFWI_V_LIFT_SMOOTH THEN
  MAP_EVERY EXISTS_TAC [`g:ns69geo`; `mu:real`; `mu0:real`] THEN ASM_REWRITE_TAC[]);;

(* The transport of one wave term by the mean field, in polar form.        *)
let NS_PFWI_MT_U = prove
 (`!(c:ns69ctx) (g:ns69geo) us (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1)
    mu mu0 lab (m:int) (C:num->real^(3,2)finite_sum->complex) (w:real^(3,1)finite_sum) G.
     ns69_fixed c /\ ns_slot_system c g /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) mu0 dPsi /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) mu dv /\
     (!p. (fstcart p)$1 = &0 ==> dPsi p = vec 0 /\ dv p = vec 0) /\
     ns69g_n0 g <= ns_lband lab /\ 4 <= ns_lband lab /\ &0 < fstcart w$1 /\
     ns_pfpol_pol w IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2) /\
     ns_pfpol_gr (ns69_h c) (ns_lband lab) (vec 0) (ns_chart (ns69_h c) (ns_lband lab) (fstcart w)) = G /\
     G IN ns_Edom c g lab /\ (!i. 1 <= i /\ i <= 3 ==> C i differentiable (at G)) /\
     ns_pf_wc_pterm c g us lab m C (vec 0) differentiable (at (ns_pfpol_pol w))
     ==> !i. 1 <= i /\ i <= 3
             ==> ns_pfpol_cyl
                   (\z. vsum(1..3) (\j. ns_phys (ns69_h c) (ns_pfwi_V c dPsi dv) z$j %
                                        partial_derivative j (ns_pf_wc_pterm c g us lab m C (vec 0)) z) +
                        vsum(1..3) (\j. ns_pf_wc_pterm c g us lab m C (vec 0) z$j %
                                        partial_derivative j (ns_phys (ns69_h c) (ns_pfwi_V c dPsi dv)) z)) w$i =
                 Re(Cx(ns_bQ (ns_lband lab) rpow (--ns_aexp (ns69_h c)) * inv(sqrt(ns_bQ (ns_lband lab)))) *
                    (ns_pfwi_l92 c g us m C (ns_pfwi_vrow (ns69_h c) (ns_lband lab) dPsi dv) lab i G +
                     ns_pfwi_conn C (ns_pfwi_vrow (ns69_h c) (ns_lband lab) dPsi dv) i G) *
                    cexp(ii * Cx(ns_pf_sb_aint c g us lab m * drop(sndcart w) + ns_pf_sb_crem c g us lab m G)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `(G:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_EDOM_LDOM) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_phys (ns69_h c) (ns_pfwi_V c dPsi dv) differentiable (at (ns_pfpol_pol w))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2) /\
                                          &0 < ns_rr2 z}` THEN
    ASM_SIMP_TAC[NS_PF_SB_OPEN_DOM_OFFAXIS; IN_ELIM_THM; NS_PF_POLAR_POL_RR2; REAL_POW_LT] THEN
    MATCH_MP_TAC NS_PFWI_EV_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`g:ns69geo`; `mu:real`; `mu0:real`] THEN ASM_REWRITE_TAC[REAL_LE_REFL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_phys (ns69_h c) (ns_pfwi_V c dPsi dv)`; `ns_pf_wc_pterm c g us lab m C (vec 0)`;
                 `w:real^(3,1)finite_sum`] NS_PF_WC_K_TRANS2) THEN
  MP_TAC(ISPECL [`ns_pf_wc_pterm c g us lab m C (vec 0)`; `ns_phys (ns69_h c) (ns_pfwi_V c dPsi dv)`;
                 `w:real^(3,1)finite_sum`] NS_PF_WC_K_TRANS2) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_NZ] THEN REPEAT STRIP_TAC THEN
  MAP_EVERY (fun k -> MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `m:int`;
                 `C:num->real^(3,2)finite_sum->complex`; `vec 0:real^2`; `w:real^(3,1)finite_sum`;
                 `G:real^(3,2)finite_sum`; k] NS_PF_WC_TERM_CD) THEN
                      ASM_SIMP_TAC[ARITH] THEN STRIP_TAC) [`1`; `2`; `3`] THEN
  MAP_EVERY (fun k -> MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `dPsi:real^(3,2)finite_sum->real^1`;
                 `dv:real^(3,2)finite_sum->real^1`; `mu:real`; `mu0:real`; `ns_lband lab`;
                 `w:real^(3,1)finite_sum`; k] NS_PFWI_EV_CD) THEN
                      ASM_REWRITE_TAC[ARITH] THEN STRIP_TAC) [`1`; `2`; `3`] THEN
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
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `m:int`;
                 `G:real^(3,2)finite_sum`] NS_PF_WC_AINT_NORMAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN
  REWRITE_TAC[NS_PF_POLAR_CYL_COMPONENTS; DOT_LADD; VECTOR_ADD_COMPONENT] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[NS_PF_WC_RE_PUSH] THEN AP_TERM_TAC THEN
  REWRITE_TAC[ns_pfwi_l92; ns_pfwi_conn; LET_DEF; LET_END_DEF; VSUM_3; ARITH; DROP_VEC] THEN
  REWRITE_TAC[CX_MUL; CX_INV; CX_DIV; CX_ADD; CX_SUB; CX_NEG] THEN
  UNDISCH_TAC `~(sqrt(ns_bQ (ns_lband lab)) = &0)` THEN
  UNDISCH_TAC `~((fstcart(G:real^(3,2)finite_sum))$1 = &0)` THEN
  REWRITE_TAC[GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD);;

(* ========================================================================= *)
(* Fragment f6: the mean transport of the physical wave field.  The local   *)
(* bilinear operator mt(E,u) = (E.grad)u + (u.grad)E is linear in u; for one *)
(* physical wave term it is the wave term of the L9.2 coefficient plus the  *)
(* connections where the label's E+ contains the lifted point, zero         *)
(* otherwise (NS_PFWI_MT_TERM, from NS_PFWI_MT_U); summed over the labels    *)
(* (NS_PFWI_MT_WAVE, after NS_PF_WC_LOPU_WAVE of ns_pf_wavecurl_p91a.ml).    *)
(* ========================================================================= *)

let ns_pfwi_mt = new_definition
 `ns_pfwi_mt (E:real^(3,1)finite_sum->real^3) (u:real^(3,1)finite_sum->real^3) z =
    vsum(1..3) (\j. E z$j % partial_derivative j u z) +
    vsum(1..3) (\j. u z$j % partial_derivative j E z)`;;

let NS_PFWI_MT_LOCAL = prove
 (`!(E:real^(3,1)finite_sum->real^3) U (u:real^(3,1)finite_sum->real^3) v z.
     open U /\ z IN U /\ (!x. x IN U ==> u x = v x)
     ==> ns_pfwi_mt E u z = ns_pfwi_mt E v z`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfwi_mt] THEN
  SUBGOAL_THEN `!j. partial_derivative j (u:real^(3,1)finite_sum->real^3) z = partial_derivative j v z`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `U:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    ASM_SIMP_TAC[]]);;

let NS_PFWI_MT_VSUM = prove
 (`!(E:real^(3,1)finite_sum->real^3) U (s:A->bool) (r:A->real) (u:A->real^(3,1)finite_sum->real^3) z.
     open U /\ z IN U /\ FINITE s /\ (!k. k IN s ==> smooth_map_on U (u k))
     ==> ns_pfwi_mt E (\x. vsum s (\k. r k % u k x)) z = vsum s (\k. r k % ns_pfwi_mt E (u k) z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfwi_mt] THEN
  SUBGOAL_THEN `!j. partial_derivative j (\x. vsum s (\k. (r:A->real) k % (u:A->real^(3,1)finite_sum->real^3) k x)) z =
                    vsum s (\k. r k % partial_derivative j (u k) z)` (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC(ISPECL [`U:real^(3,1)finite_sum->bool`; `s:A->bool`; `r:A->real`;
                       `u:A->real^(3,1)finite_sum->real^3`] NS_PF_WC_PD_VSUM_CMUL) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[VSUM_3] THEN
  ASM_SIMP_TAC[VSUM_COMPONENT; DIMINDEX_3; ARITH; VECTOR_MUL_COMPONENT] THEN
  ASM_SIMP_TAC[GSYM VSUM_LMUL; GSYM VSUM_RMUL] THEN
  ASM_SIMP_TAC[GSYM VSUM_ADD] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:A` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  REWRITE_TAC[VECTOR_ADD_LDISTRIB; VECTOR_MUL_ASSOC] THEN
  REWRITE_TAC[REAL_MUL_SYM] THEN VECTOR_ARITH_TAC);;

let NS_PFWI_MT_ZERO = prove
 (`!(E:real^(3,1)finite_sum->real^3) z. ns_pfwi_mt E (\x:real^(3,1)finite_sum. vec 0:real^3) z = vec 0`,
  REWRITE_TAC[ns_pfwi_mt; PARTIAL_DERIVATIVE_CONST; VECTOR_MUL_RZERO; VEC_COMPONENT;
              VECTOR_MUL_LZERO; VSUM_0; VECTOR_ADD_LID]);;

(* The mean transport of one physical wave term, in Cartesian form.         *)
let NS_PFWI_MT_PHYS = prove
 (`!(c:ns69ctx) (g:ns69geo) us (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1)
    mu mu0 lab (m:int) (C:num->real^(3,2)finite_sum->complex) (z:real^(3,1)finite_sum).
     ns69_fixed c /\ ns_slot_system c g /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) mu0 dPsi /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) mu dv /\
     (!p. (fstcart p)$1 = &0 ==> dPsi p = vec 0 /\ dv p = vec 0) /\
     ns69g_n0 g <= ns_lband lab /\ 4 <= ns_lband lab /\ &0 < ns_rr2 z /\
     z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2) /\
     ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z)) IN ns_Edom c g lab /\
     (!i. 1 <= i /\ i <= 3
          ==> C i differentiable (at (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))))) /\
     ns_pf_wc_pterm c g us lab m C (vec 0) differentiable (at z)
     ==> ns_pfwi_mt (ns_phys (ns69_h c) (ns_pfwi_V c dPsi dv)) (ns_pf_wc_pterm c g us lab m C (vec 0)) z =
         (ns_bQ (ns_lband lab) rpow (--ns_aexp (ns69_h c)) * inv(sqrt(ns_bQ (ns_lband lab)))) %
         ns_wave_term (ns_kmphase c g us lab m z (ns_yph (ns69_h c) (ns_mer z)))
           (\i. ns_pfwi_l92 c g us m C (ns_pfwi_vrow (ns69_h c) (ns_lband lab) dPsi dv) lab i
                  (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))) +
                ns_pfwi_conn C (ns_pfwi_vrow (ns69_h c) (ns_lband lab) dPsi dv) i
                  (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))))
           (fstcart z)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pfwi_mt] THEN
  MP_TAC(SPEC `z:real^(3,1)finite_sum` NS_PF_WC_POL_MER_ANGLE) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < (ns_mer z)$1` ASSUME_TAC THENL
   [REWRITE_TAC[ns_mer; VECTOR_3] THEN ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `dPsi:real^(3,2)finite_sum->real^1`;
                 `dv:real^(3,2)finite_sum->real^1`; `mu:real`; `mu0:real`; `lab:num#(int#int#int)#bool`; `m:int`;
                 `C:num->real^(3,2)finite_sum->complex`;
                 `pastecart (ns_mer z) (lift(ns_angle z)):real^(3,1)finite_sum`;
                 `ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))`] NS_PFWI_MT_U) THEN
  ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP] THEN
  ANTS_TAC THENL [REWRITE_TAC[GSYM NS_PF_WC_LPT2_GR; VECTOR_ADD_RID]; ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`ns_kmphase c g us lab m z (ns_yph (ns69_h c) (ns_mer z))`;
                 `\i. ns_pfwi_l92 c g us m C (ns_pfwi_vrow (ns69_h c) (ns_lband lab) dPsi dv) lab i
                        (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))) +
                      ns_pfwi_conn C (ns_pfwi_vrow (ns69_h c) (ns_lband lab) dPsi dv) i
                        (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z)))`;
                 `pastecart (ns_mer z) (lift(ns_angle z)):real^(3,1)finite_sum`] NS_PF_WC_WAVE_TERM_CYL) THEN
  ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_WC_CYL_EQ THEN EXISTS_TAC `ns_angle z` THEN
  REWRITE_TAC[DOT_LMUL; VECTOR_MUL_COMPONENT] THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o
    check (fun th -> can (find_term ((=) `ns_pfwi_l92`)) (concl th) && is_forall (concl th))) THEN
  DISCH_THEN(fun th -> MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th) THEN MP_TAC(SPEC `3` th)) THEN
  REWRITE_TAC[ARITH; ns_pfpol_cyl; VECTOR_3; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP] THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[NS_PF_SB_KMPHASE_SPLIT; RE_MUL_CX; GSYM COMPLEX_MUL_ASSOC]);;

(* The mean transport of one physical wave term: the wave term of the F1     *)
(* coefficient where the label's E+ contains the lifted point, else zero.   *)
let NS_PFWI_MT_TERM = prove
 (`!(c:ns69ctx) (g:ns69geo) us (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1)
    mu mu0 lab (m:int) (C:num->real^(3,2)finite_sum->complex) (z:real^(3,1)finite_sum).
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) mu0 dPsi /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) mu dv /\
     (!p. (fstcart p)$1 = &0 ==> dPsi p = vec 0 /\ dv p = vec 0) /\
     ns69g_n0 g <= ns_lband lab /\ 4 <= ns_lband lab /\
     (!i. 1 <= i /\ i <= 3
          ==> smooth_map_on (ns_ldom (ns69_h c)) (C i) /\
              (!p. ~(C i p = vec 0)
                   ==> p IN ns_ldom (ns69_h c) /\ sndcart p IN ns_rect c g (ns69g_r0 g) lab /\
                       fstcart p IN ns_Kstar c g lab)) /\
     &0 < ns_rr2 z /\ z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)
     ==> ns_pfwi_mt (ns_phys (ns69_h c) (ns_pfwi_V c dPsi dv)) (ns_pf_wc_pterm c g us lab m C (vec 0)) z =
         if ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z)) IN ns_Edom c g lab
         then (ns_bQ (ns_lband lab) rpow (--ns_aexp (ns69_h c)) * inv(sqrt(ns_bQ (ns_lband lab)))) %
              ns_wave_term (ns_kmphase c g us lab m z (ns_yph (ns69_h c) (ns_mer z)))
                (\i. ns_pfwi_l92 c g us m C (ns_pfwi_vrow (ns69_h c) (ns_lband lab) dPsi dv) lab i
                       (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))) +
                     ns_pfwi_conn C (ns_pfwi_vrow (ns69_h c) (ns_lband lab) dPsi dv) i
                       (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))))
                (fstcart z)
         else vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `m:int`;
                 `C:num->real^(3,2)finite_sum->complex`; `z:real^(3,1)finite_sum`;
                 `ns_bQ (ns69g_n0 g) / &2`] NS_PF_WC_LOPU_TERM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_CASES_TAC `ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z)) IN ns_Edom c g lab` THEN
  ASM_REWRITE_TAC[] THENL
   [MATCH_MP_TAC NS_PFWI_MT_PHYS THEN MAP_EVERY EXISTS_TAC [`mu:real`; `mu0:real`] THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `i:num` THEN STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `ns_ldom (ns69_h c)` THEN ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM] THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_EDOM_LDOM) THEN
      ASM SET_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `{x:real^(3,1)finite_sum | &0 < ns_rr2 x /\
                    pastecart x (ns_yph (ns69_h c) (ns_mer x)) IN
                    {w:real^((3,1)finite_sum,2)finite_sum |
                       &0 < ns_rr2 (fstcart w) /\
                       fstcart w IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)}}` THEN
      ASM_SIMP_TAC[NS_PF_WC_OPEN_U0] THEN REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART] THEN
      ASM_REWRITE_TAC[]];
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `C:num->real^(3,2)finite_sum->complex`;
                   `z:real^(3,1)finite_sum`; `ns_yph (ns69_h c) (ns_mer z)`; `ns_bQ (ns69g_n0 g) / &2`]
                  NS_PF_WC_TERM_VANISH) THEN
    ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `O:real^((3,1)finite_sum,2)finite_sum->bool` STRIP_ASSUME_TAC) THEN
    TRANS_TAC EQ_TRANS `ns_pfwi_mt (ns_phys (ns69_h c) (ns_pfwi_V c dPsi dv))
                          (\x:real^(3,1)finite_sum. vec 0:real^3) z` THEN
    CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[NS_PFWI_MT_ZERO]] THEN
    MATCH_MP_TAC NS_PFWI_MT_LOCAL THEN
    EXISTS_TAC `{x:real^(3,1)finite_sum | &0 < ns_rr2 x /\ pastecart x (ns_yph (ns69_h c) (ns_mer x)) IN O}` THEN
    ASM_SIMP_TAC[NS_PF_GRAPH_OPEN_GRAPH_PRE; IN_ELIM_THM] THEN
    X_GEN_TAC `x:real^(3,1)finite_sum` THEN STRIP_TAC THEN
    REWRITE_TAC[ns_pf_wc_pterm; ns_phys; VECTOR_ADD_RID] THEN
    MATCH_MP_TAC NS_PF_SB_WAVE_TERM_ZERO THEN X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`pastecart x (ns_yph (ns69_h c) (ns_mer x)):real^((3,1)finite_sum,2)finite_sum`;
                                   `i:num`] o check (fun th -> is_forall(concl th) &&
                                     can (find_term ((=) `ns_lpt2`)) (concl th))) THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART]]);;

print_string "NS_PFWI_F6A_LOADED\n";;

(* The mean transport of a physical wave field at an off-axis point.        *)
let NS_PFWI_MT_WAVE = prove
 (`!(c:ns69ctx) (g:ns69geo) us (Hs:int->bool)
    (a:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1) mu mu0 (z:real^(3,1)finite_sum).
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ FINITE Hs /\ 4 <= ns69g_n0 g /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) mu0 dPsi /\
     ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) mu dv /\
     (!p. (fstcart p)$1 = &0 ==> dPsi p = vec 0 /\ dv p = vec 0) /\
     (!lab m i. lab IN ns_labels c g /\ m IN Hs /\ 1 <= i /\ i <= 3
                ==> smooth_map_on (ns_ldom (ns69_h c)) (a lab m i) /\
                    (!p. ~(a lab m i p = vec 0)
                         ==> p IN ns_ldom (ns69_h c) /\ sndcart p IN ns_rect c g (ns69g_r0 g) lab /\
                             fstcart p IN ns_Kstar c g lab)) /\
     &0 < ns_rr2 z /\ z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)
     ==> ns_pfwi_mt (ns_phys (ns69_h c) (ns_pfwi_V c dPsi dv))
                    (ns_phys (ns69_h c) (ns_wave_field c g us Hs (ns_aexp (ns69_h c)) a)) z =
         vsum (ns_labs_at c g z (ns_yph (ns69_h c) (ns_mer z)))
           (\lab. ns_bQ (ns_lband lab) rpow (--(&2 * ns_aexp (ns69_h c) + &1 / &2)) %
                  vsum Hs (\m. ns_wave_term (ns_kmphase c g us lab m z (ns_yph (ns69_h c) (ns_mer z)))
                                 (\i. ns_pfwi_l92 c g us m (a lab m) (ns_pfwi_vrow (ns69_h c) (ns_lband lab) dPsi dv)
                                        lab i (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))) +
                                      ns_pfwi_conn (a lab m) (ns_pfwi_vrow (ns69_h c) (ns_lband lab) dPsi dv) i
                                        (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))))
                                 (fstcart z)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `ns_aexp (ns69_h c)`;
                 `a:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `z:real^(3,1)finite_sum`; `ns_yph (ns69_h c) (ns_mer z)`; `ns_bQ (ns69g_n0 g) / &2`]
                NS_PF_WC_WAVE_LOCAL) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `O:real^((3,1)finite_sum,2)finite_sum->bool`
    (X_CHOOSE_THEN `L:(num#(int#int#int)#bool)->bool` STRIP_ASSUME_TAC)) THEN
  ABBREV_TAC `U = {x:real^(3,1)finite_sum | &0 < ns_rr2 x /\ pastecart x (ns_yph (ns69_h c) (ns_mer x)) IN O}` THEN
  SUBGOAL_THEN `open (U:real^(3,1)finite_sum->bool) /\ (z:real^(3,1)finite_sum) IN U` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "U" THEN ASM_SIMP_TAC[NS_PF_GRAPH_OPEN_GRAPH_PRE; IN_ELIM_THM]; ALL_TAC] THEN
  (* the per-term facts *)
  SUBGOAL_THEN
   `!lab m. lab IN L /\ m IN Hs
            ==> smooth_map_on U (ns_pf_wc_pterm c g us lab m
                   ((a:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m) (vec 0)) /\
                ns_pfwi_mt (ns_phys (ns69_h c) (ns_pfwi_V c dPsi dv))
                           (ns_pf_wc_pterm c g us lab m (a lab m) (vec 0)) z =
                if ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z)) IN ns_Edom c g lab
                then (ns_bQ (ns_lband lab) rpow (--ns_aexp (ns69_h c)) * inv(sqrt(ns_bQ (ns_lband lab)))) %
                     ns_wave_term (ns_kmphase c g us lab m z (ns_yph (ns69_h c) (ns_mer z)))
                       (\i. ns_pfwi_l92 c g us m (a lab m) (ns_pfwi_vrow (ns69_h c) (ns_lband lab) dPsi dv)
                              lab i (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))) +
                            ns_pfwi_conn (a lab m) (ns_pfwi_vrow (ns69_h c) (ns_lband lab) dPsi dv) i
                              (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))))
                       (fstcart z)
                else vec 0`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `lab IN ns_labels c g` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `ns69g_n0 g <= ns_lband lab /\ 4 <= ns_lband lab` STRIP_ASSUME_TAC THENL
     [UNDISCH_TAC `lab IN ns_labels c g` THEN REWRITE_TAC[ns_labels; IN_ELIM_THM] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `m:int`;
                     `(a:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m`;
                     `z:real^(3,1)finite_sum`; `ns_bQ (ns69g_n0 g) / &2`] NS_PF_WC_LOPU_TERM) THEN
      ANTS_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
      DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
      EXISTS_TAC `{x:real^(3,1)finite_sum | &0 < ns_rr2 x /\
                    pastecart x (ns_yph (ns69_h c) (ns_mer x)) IN
                    {w | &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)}}` THEN
      ASM_REWRITE_TAC[] THEN EXPAND_TAC "U" THEN
      UNDISCH_TAC `(O:real^((3,1)finite_sum,2)finite_sum->bool) SUBSET
                   {w | &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)}` THEN
      SET_TAC[];
      MATCH_MP_TAC NS_PFWI_MT_TERM THEN MAP_EVERY EXISTS_TAC [`mu:real`; `mu0:real`] THEN
      ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]];
    ALL_TAC] THEN
  (* the physical field near z as a label sum *)
  SUBGOAL_THEN
   `ns_pfwi_mt (ns_phys (ns69_h c) (ns_pfwi_V c dPsi dv))
               (ns_phys (ns69_h c) (ns_wave_field c g us Hs (ns_aexp (ns69_h c)) a)) z =
    ns_pfwi_mt (ns_phys (ns69_h c) (ns_pfwi_V c dPsi dv))
               (\x. vsum L (\lab. ns_bQ (ns_lband lab) rpow (--ns_aexp (ns69_h c)) %
                                  vsum Hs (\m. &1 % ns_pf_wc_pterm c g us lab m
                                     ((a:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m)
                                     (vec 0) x))) z`
  SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PFWI_MT_LOCAL THEN EXISTS_TAC `U:real^(3,1)finite_sum->bool` THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real^(3,1)finite_sum` THEN DISCH_TAC THEN
    REWRITE_TAC[ns_phys; VECTOR_MUL_LID; ns_pf_wc_pterm; VECTOR_ADD_RID] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `pastecart x (ns_yph (ns69_h c) (ns_mer x)):real^((3,1)finite_sum,2)finite_sum` o
      check (fun th -> is_forall(concl th) && can (find_term ((=) `ns_wave_field`)) (concl th))) THEN
    REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN ANTS_TAC THENL
     [UNDISCH_TAC `(x:real^(3,1)finite_sum) IN U` THEN EXPAND_TAC "U" THEN SIMP_TAC[IN_ELIM_THM];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`ns_phys (ns69_h c) (ns_pfwi_V c dPsi dv)`; `U:real^(3,1)finite_sum->bool`;
                 `L:(num#(int#int#int)#bool)->bool`;
                 `\lab:num#(int#int#int)#bool. ns_bQ (ns_lband lab) rpow (--ns_aexp (ns69_h c))`;
                 `\(lab:num#(int#int#int)#bool) (x:real^(3,1)finite_sum).
                    vsum Hs (\m. &1 % ns_pf_wc_pterm c g us lab m
                      ((a:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m) (vec 0) x)`;
                 `z:real^(3,1)finite_sum`] NS_PFWI_MT_VSUM)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    REWRITE_TAC[VECTOR_MUL_LID] THEN MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_SIMP_TAC[ETA_AX];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN
   `!lab. lab IN L
          ==> ns_pfwi_mt (ns_phys (ns69_h c) (ns_pfwi_V c dPsi dv))
                (\x. vsum Hs (\m. &1 % ns_pf_wc_pterm c g us lab m
                   ((a:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m) (vec 0) x)) z =
              vsum Hs (\m. &1 % ns_pfwi_mt (ns_phys (ns69_h c) (ns_pfwi_V c dPsi dv))
                                  (ns_pf_wc_pterm c g us lab m (a lab m) (vec 0)) z)`
  ASSUME_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    MP_TAC(BETA_RULE(ISPECL [`ns_phys (ns69_h c) (ns_pfwi_V c dPsi dv)`; `U:real^(3,1)finite_sum->bool`;
                   `Hs:int->bool`; `\m:int. &1`;
                   `\(m:int) (x:real^(3,1)finite_sum). ns_pf_wc_pterm c g us lab m
                      ((a:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m) (vec 0) x`;
                   `z:real^(3,1)finite_sum`] NS_PFWI_MT_VSUM)) THEN
    ASM_SIMP_TAC[ETA_AX];
    ALL_TAC] THEN
  ASM_SIMP_TAC[VECTOR_MUL_LID] THEN
  SUBGOAL_THEN `ns_labs_at c g z (ns_yph (ns69_h c) (ns_mer z)) SUBSET L` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `pastecart z (ns_yph (ns69_h c) (ns_mer z)):real^((3,1)finite_sum,2)finite_sum` o
      check (fun th -> is_forall(concl th) && can (find_term ((=) `ns_labs_at`)) (concl th))) THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART];
    ALL_TAC] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `vsum L (\lab. if lab IN ns_labs_at c g z (ns_yph (ns69_h c) (ns_mer z))
                            then ns_bQ (ns_lband lab) rpow (--(&2 * ns_aexp (ns69_h c) + &1 / &2)) %
                                 vsum Hs (\m. ns_wave_term (ns_kmphase c g us lab m z (ns_yph (ns69_h c) (ns_mer z)))
                                   (\i. ns_pfwi_l92 c g us m
                                          ((a:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m)
                                          (ns_pfwi_vrow (ns69_h c) (ns_lband lab) dPsi dv) lab i
                                          (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))) +
                                        ns_pfwi_conn (a lab m) (ns_pfwi_vrow (ns69_h c) (ns_lband lab) dPsi dv) i
                                          (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))))
                                   (fstcart z))
                            else vec 0)` THEN
  CONJ_TAC THENL
   [ASM_SIMP_TAC[GSYM VSUM_RESTRICT_SET] THEN AP_THM_TAC THEN AP_TERM_TAC THEN ASM SET_TAC[];
    MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `lab IN ns_labels c g` ASSUME_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[ns_labs_at; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    COND_CASES_TAC THENL
     [SUBGOAL_THEN `!m. m IN Hs ==> ns_pfwi_mt (ns_phys (ns69_h c) (ns_pfwi_V c dPsi dv))
                      (ns_pf_wc_pterm c g us lab m
                      ((a:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m) (vec 0)) z =
                      (ns_bQ (ns_lband lab) rpow (--ns_aexp (ns69_h c)) * inv(sqrt(ns_bQ (ns_lband lab)))) %
                      ns_wave_term (ns_kmphase c g us lab m z (ns_yph (ns69_h c) (ns_mer z)))
                        (\i. ns_pfwi_l92 c g us m (a lab m) (ns_pfwi_vrow (ns69_h c) (ns_lband lab) dPsi dv)
                               lab i (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))) +
                             ns_pfwi_conn (a lab m) (ns_pfwi_vrow (ns69_h c) (ns_lband lab) dPsi dv) i
                               (ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z))))
                        (fstcart z)` ASSUME_TAC THENL
       [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[VSUM_LMUL; VECTOR_MUL_ASSOC; NS_PF_WC_QS_2A];
      SUBGOAL_THEN `!m. m IN Hs ==> ns_pfwi_mt (ns_phys (ns69_h c) (ns_pfwi_V c dPsi dv))
                      (ns_pf_wc_pterm c g us lab m
                      ((a:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m) (vec 0)) z = vec 0`
      ASSUME_TAC THENL [REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[VSUM_0; VECTOR_MUL_RZERO] THEN
      CONV_TAC SYM_CONV THEN REWRITE_TAC[VECTOR_MUL_EQ_0] THEN DISJ2_TAC THEN
      MATCH_MP_TAC VSUM_EQ_0 THEN ASM_SIMP_TAC[]]]);;

print_string "NS_PFWI_F6_LOADED\n";;

(* ========================================================================= *)
(* Fragment f7: the F1 remainder vanishes on the local domain.  Off the     *)
(* axis the lifted wave velocity is the wave field of the velocity          *)
(* amplitudes (NS_PF_WC_WAVE_CURL_GEN), the graph partials are physical     *)
(* partials (NS_PF_GRAPH_PHYS_PD_ON), and the interaction is the mean       *)
(* transport of the physical wave field (NS_PFWI_MT_WAVE), which is the     *)
(* wave field of the F1 amplitudes.  Near the axis the wave potential, so   *)
(* the wave velocity, vanishes and no label is active.                      *)
(* ========================================================================= *)

(* The lifted wave velocity is the wave field of the velocity amplitudes.  *)
let NS_PFWI_W_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha mu mu0 (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1) (w:real^(3,1)finite_sum) (y:real^2).
     ns69_setup c g us /\ ns_pfwi_f1hyp c g us alpha mu mu0 Hs wpot dPsi dv /\
     &0 < ns_rr2 w /\ drop(sndcart w) < &1
     ==> ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs wpot) w y =
         ns_wave_field c g us Hs (ns_aexp (ns69_h c)) (ns_vamp c g us wpot) w y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pfwi_f1hyp] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_wave_pot] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_WC_WAVE_CURL_GEN) THEN
  DISCH_THEN(MP_TAC o SPECL [`Hs:int->bool`; `ns_aexp (ns69_h c) - &1 / &2`;
                             `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                             `w:real^(3,1)finite_sum`; `y:real^2`]) THEN
  REWRITE_TAC[REAL_SUB_ADD; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN EXISTS_TAC `alpha + &1 / &2` THEN ASM_SIMP_TAC[]);;

(* The F1 remainder at an off-axis point of the local domain.               *)
let NS_PFWI_F1REM_OFF = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha mu mu0 (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1) (z:real^(3,1)finite_sum).
     ns69_setup c g us /\ 4 <= ns69g_n0 g /\ ns_pfwi_f1hyp c g us alpha mu mu0 Hs wpot dPsi dv /\
     &0 < ns_rr2 z /\ z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)
     ==> ns_pfwi_f1rem c g us Hs wpot dPsi dv z = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ns69_setup]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `alpha:real`; `mu:real`; `mu0:real`; `Hs:int->bool`;
                 `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                 `dPsi:real^(3,2)finite_sum->real^1`; `dv:real^(3,2)finite_sum->real^1`] NS_PFWI_W_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(LABEL_TAC "weq") THEN
  UNDISCH_TAC `ns_pfwi_f1hyp c g us alpha mu mu0 Hs wpot dPsi dv` THEN
  REWRITE_TAC[ns_pfwi_f1hyp] THEN STRIP_TAC THEN
  SUBGOAL_THEN `drop(sndcart(z:real^(3,1)finite_sum)) < &1` ASSUME_TAC THENL
   [UNDISCH_TAC `z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)` THEN
    SIMP_TAC[ns_local_domain; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `open {w:real^((3,1)finite_sum,2)finite_sum |
                       &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)} /\
                pastecart z (ns_yph (ns69_h c) (ns_mer z)) IN
                {w:real^((3,1)finite_sum,2)finite_sum |
                       &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)}`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_SB_OPEN_LIFT] THEN REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the amplitudes of the velocity wave field *)
  SUBGOAL_THEN
   `!lab m i. lab IN ns_labels c g /\ m IN Hs /\ 1 <= i /\ i <= 3
              ==> smooth_map_on (ns_ldom (ns69_h c)) (ns_vamp c g us wpot lab m i) /\
                  (!p. ~(ns_vamp c g us wpot lab m i p = vec 0)
                       ==> p IN ns_ldom (ns69_h c) /\ sndcart p IN ns_rect c g (ns69g_r0 g) lab /\
                           fstcart p IN ns_Kstar c g lab)`
  ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `alpha:real`;
                   `\lab. ns_vamp c g us (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i`;
                   `lab:num#(int#int#int)#bool`] NS_PF_SB_SUPPORT_OF_CUT) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the graph partials of the lifted fields at the lifted point *)
  SUBGOAL_THEN
   `!j. ns_gpartial (ns69_h c) j (ns_pfwi_V c dPsi dv) z (ns_yph (ns69_h c) (ns_mer z)) =
        partial_derivative j (ns_phys (ns69_h c) (ns_pfwi_V c dPsi dv)) z`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`ns69_h c`; `ns_pfwi_V c dPsi dv`;
                   `{w:real^((3,1)finite_sum,2)finite_sum |
                       &0 < ns_rr2 (fstcart w) /\ fstcart w IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)}`;
                   `z:real^(3,1)finite_sum`; `j:num`] NS_PF_GRAPH_PHYS_PD_ON) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PFWI_V_LIFT_SMOOTH THEN
      MAP_EVERY EXISTS_TAC [`g:ns69geo`; `mu:real`; `mu0:real`] THEN ASM_REWRITE_TAC[REAL_LE_REFL];
      REWRITE_TAC[ns_phys] THEN DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j. ns_gpartial (ns69_h c) j (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs wpot)) z (ns_yph (ns69_h c) (ns_mer z)) =
        partial_derivative j (ns_phys (ns69_h c) (ns_wave_field c g us Hs (ns_aexp (ns69_h c)) (ns_vamp c g us wpot))) z`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    TRANS_TAC EQ_TRANS `ns_gpartial (ns69_h c) j (ns_wave_field c g us Hs (ns_aexp (ns69_h c)) (ns_vamp c g us wpot))
                          z (ns_yph (ns69_h c) (ns_mer z))` THEN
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
                     `z:real^(3,1)finite_sum`; `j:num`] NS_PF_GRAPH_PHYS_PD_ON) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_SB_WAVE_FIELD_LIFT_SMOOTH THEN
        MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `alpha:real`] THEN ASM_SIMP_TAC[];
        REWRITE_TAC[ns_phys] THEN DISCH_THEN(ACCEPT_TAC o SYM)]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs wpot) z (ns_yph (ns69_h c) (ns_mer z)) =
    ns_phys (ns69_h c) (ns_wave_field c g us Hs (ns_aexp (ns69_h c)) (ns_vamp c g us wpot)) z /\
    ns_pfwi_V c dPsi dv z (ns_yph (ns69_h c) (ns_mer z)) = ns_phys (ns69_h c) (ns_pfwi_V c dPsi dv) z`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_phys] THEN
    USE_THEN "weq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the mean transport of the physical wave field *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`; `ns_vamp c g us wpot`;
                 `dPsi:real^(3,2)finite_sum->real^1`; `dv:real^(3,2)finite_sum->real^1`; `mu:real`; `mu0:real`;
                 `z:real^(3,1)finite_sum`] NS_PFWI_MT_WAVE) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_TAC] THEN
  (* the remainder *)
  REWRITE_TAC[ns_pfwi_f1rem] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  SUBGOAL_THEN `(\z y. ns_gcurl (ns69_h c) (\z y. drop((dPsi:real^(3,2)finite_sum->real^1)(pastecart (ns_mer z) y)) %
                                                  ns_eth (fstcart z)) z y +
                       drop((dv:real^(3,2)finite_sum->real^1)(pastecart (ns_mer z) y)) % ns_eth (fstcart z)) =
                ns_pfwi_V c dPsi dv` SUBST1_TAC THENL
   [REWRITE_TAC[ns_pfwi_V]; ALL_TAC] THEN
  REWRITE_TAC[ns_phys] THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(VECTOR_ARITH `(b:real^N) + a = c ==> a + (b - c) = vec 0`) THEN
  TRANS_TAC EQ_TRANS `ns_pfwi_mt (ns_phys (ns69_h c) (ns_pfwi_V c dPsi dv))
                        (ns_phys (ns69_h c) (ns_wave_field c g us Hs (ns_aexp (ns69_h c)) (ns_vamp c g us wpot))) z` THEN
  CONJ_TAC THENL [REWRITE_TAC[ns_pfwi_mt]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_wave_field] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
  REWRITE_TAC[ns_labs_at; IN_ELIM_THM] THEN STRIP_TAC THEN
  AP_TERM_TAC THEN MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `m:int` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `ns_lpt2 (ns69_h c) (ns_lband lab) z (ns_yph (ns69_h c) (ns_mer z)) IN ns_ldom (ns69_h c)`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_EDOM_LDOM) THEN
    ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_wave_term] THEN ASM_REWRITE_TAC[ns_pfwi_f1x; ns_pfwi_f1; ARITH; ETA_AX]);;

(* The F1 remainder on the axis.                                             *)
let NS_PFWI_F1REM_AXIS = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha mu mu0 (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1) (z:real^(3,1)finite_sum).
     ns69_fixed c /\ ns_pfwi_f1hyp c g us alpha mu mu0 Hs wpot dPsi dv /\
     ns_rr2 z = &0 /\ z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)
     ==> ns_pfwi_f1rem c g us Hs wpot dPsi dv z = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  UNDISCH_TAC `ns_pfwi_f1hyp c g us alpha mu mu0 Hs wpot dPsi dv` THEN
  REWRITE_TAC[ns_pfwi_f1hyp] THEN STRIP_TAC THEN
  ABBREV_TAC `s = {w:real^(3,1)finite_sum | w IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2) /\
                                           ns_XX (ns69_h c) w < ns69_Xa c}` THEN
  SUBGOAL_THEN `open (s:real^(3,1)finite_sum->bool) /\ z IN s` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN ASM_SIMP_TAC[NS_PF_SB_OPEN_DOM_XLT; IN_ELIM_THM] THEN
    ASM_REWRITE_TAC[ns_XX; real_div; REAL_MUL_LZERO];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w y. w IN s ==> ns_wave_pot c g us Hs wpot w y = vec 0` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM; ns_local_domain] THEN STRIP_TAC THEN
    REWRITE_TAC[ns_wave_pot] THEN MATCH_MP_TAC NS_PF_SB_WAVE_FIELD_ZERO THEN
    MAP_EVERY EXISTS_TAC [`ns_lenv c g us`; `alpha + &1 / &2`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!w y. w IN s ==> ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs wpot) w y = vec 0` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ns69_h c`; `ns_wave_pot c g us Hs wpot`; `\x:real^(3,1)finite_sum. vec 0:real^3`;
                   `s:real^(3,1)finite_sum->bool`; `w:real^(3,1)finite_sum`; `y:real^2`] NS_PF_SB_GCURL_LOCAL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[ns_curl; PARTIAL_DERIVATIVE_CONST; VEC_COMPONENT; REAL_SUB_REFL] THEN
    SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VEC_COMPONENT];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. ns_gpartial (ns69_h c) j (ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs wpot)) z
                      (ns_yph (ns69_h c) (ns_mer z)) = vec 0` ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`ns69_h c`; `ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs wpot)`;
                   `\x:real^(3,1)finite_sum. vec 0:real^3`;
                   `s:real^(3,1)finite_sum->bool`; `z:real^(3,1)finite_sum`; `ns_yph (ns69_h c) (ns_mer z)`; `j:num`]
                  NS_PF_SB_GPARTIAL_LOCAL) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; SIMP_TAC[PARTIAL_DERIVATIVE_CONST]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_gcurl (ns69_h c) (ns_wave_pot c g us Hs wpot) z (ns_yph (ns69_h c) (ns_mer z)) = vec 0`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[ns_pfwi_f1rem] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[ns_phys] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_wave_field] THEN ASM_SIMP_TAC[NS_PF_CORE_LABS_AT_AXIS; VSUM_CLAUSES] THEN
  REWRITE_TAC[VEC_COMPONENT; VECTOR_MUL_LZERO; VECTOR_MUL_RZERO; VSUM_0; VECTOR_ADD_LID; VECTOR_SUB_REFL]);;

print_string "NS_PFWI_F7_LOADED\n";;

(* ========================================================================= *)
(* Fragment f8: W-class calculus for the F1 amplitudes (envelope weight      *)
(* P = lenv; no bound P <= 1 is needed).  Mean-class times wave-class        *)
(* (NS_PFWI_WCLS_MMUL, after NS_PF_CLASSES_WCLS_MMUL), chart operators of a *)
(* cut class (NS_PFWI_WCLS_COPS, from NS_PF_COV_WB_COPR/COPZ), the factor    *)
(* 1/R (NS_PFWI_WCLS_RINV, no loss, from NS_PF_COV_RINV_WDOM), the phase     *)
(* normal components as multipliers (NS_PFWI_WCLS_LN, from the normal       *)
(* context), label constants (NS_PFWI_WCLS_CMUL) and complex constants.     *)
(* ========================================================================= *)

(* The facts at a point of the wave-class set.                               *)
let NS_PFWI_WSET = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab (p:real^(3,2)finite_sum).
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\
     p IN {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
               &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}
     ==> lab IN ns_labels c g /\ ns69g_n0 g <= ns_lband lab /\ p IN ns_cshell c /\ p IN ns_Ecl c g lab /\
         p IN ns_Edom c g lab /\ p IN ns_ldom (ns69_h c) /\
         &1 <= ns_bS (ns_lband lab) * ns_shelld c p /\ &1 <= ns_shelld c p /\
         &0 < ns_shellw c p /\ ns_shellw c p <= &1 /\
         &0 < ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)) /\
         &0 <= sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)) /\
         &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`]
         NS_PF_COV_WDOM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `(lab:num#(int#int#int)#bool) IN ns_labels c g` THEN SIMP_TAC[ns_labels; IN_ELIM_THM]);;

(* Mean class times wave class, envelope weight.                             *)
let NS_PFWI_WCLS_MMUL = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha beta (f:num->real^(3,2)finite_sum->real^1)
    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->real^N).
    ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ ns_mcls c (ns69g_n0 g) alpha f /\
    ns_wcls c g (ns_lenv c g us) beta a
    ==> ns_wcls c g (ns_lenv c g us) (alpha + beta) (\lab p. drop(f (ns_lband lab) p) % a lab p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_mcls; ns_wcls] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
   (CONJUNCTS_THEN2 (CONJUNCTS_THEN2 (LABEL_TAC "f") (LABEL_TAC "wf"))
    (CONJUNCTS_THEN2 (LABEL_TAC "a") (LABEL_TAC "wa")))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL [ASM_MESON_TAC[ns_slot_system]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!lab. lab IN ns_labels c g
          ==> smooth_map_on (ns_Edom c g lab) ((f:num->real^(3,2)finite_sum->real^1) (ns_lband lab))`
  (LABEL_TAC "fE") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `ns_ldom (ns69_h c)` THEN REWRITE_TAC[NS_PF_CLASSES_EDOM_LDOM] THEN
    USE_THEN "f" (MP_TAC o SPEC `ns_lband (lab:num#(int#int#int)#bool)`) THEN
    ANTS_TAC THENL
     [UNDISCH_TAC `lab IN ns_labels c g` THEN SIMP_TAC[ns_labels; IN_ELIM_THM]; SIMP_TAC[]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    USE_THEN "a" (MP_TAC o C MP (ASSUME `lab IN ns_labels c g`) o SPEC `lab:num#(int#int#int)#bool`) THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
      ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM; ETA_AX];
      ASM_SIMP_TAC[VECTOR_MUL_RZERO]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_WEIGHT THEN
  EXISTS_TAC `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                ns_shellw c p * (sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))` THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN
    BETA_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                   `p:real^(3,2)finite_sum`] NS_PFWI_WSET) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REWRITE_TAC[]];
    GEN_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[NS_PF_CLASSES_BEPS];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_DROPMUL THEN
  EXISTS_TAC `\lab:num#(int#int#int)#bool. if lab IN ns_labels c g then ns_Edom c g lab else {}` THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN BETA_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_ECL_EDOM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[OPEN_EMPTY; NS_PF_CLASSES_SMOOTH_EMPTY; NS_PF_CLASSES_OPEN_EDOM; ETA_AX] THEN
    ASM SET_TAC[];
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN
    BETA_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                   `p:real^(3,2)finite_sum`] NS_PFWI_WSET) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE];
    GEN_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[NS_PF_CLASSES_BEPS];
    REWRITE_TAC[ETA_AX] THEN
    MP_TAC(ISPECL [`\n:num. if ns69g_n0 g <= n then ns_cshell c else {}`;
                   `ns_beps (ns69_h c)`; `ns_bS`; `\n:num. ns_shelld c`; `\n:num. ns_shellw c`;
                   `alpha:real`; `f:num->real^(3,2)finite_sum->real^1`;
                   `\lab:num#(int#int#int)#bool.
                      {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\
                           p IN ns_cshell c /\ &0 <= ns_vcoord c g lab (sndcart p) /\
                           ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}`;
                   `ns_lband`] NS_PF_CLASSES_WB_REINDEX) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN
      MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN
      BETA_TAC THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                     `p:real^(3,2)finite_sum`] NS_PFWI_WSET) THEN
      ASM_SIMP_TAC[];
      REWRITE_TAC[]];
    ASM_REWRITE_TAC[]]);;

(* The chart operators D_r, D_z of a cut class (exponent loss kappa).       *)
let NS_PFWI_WCLS_COPS = prove
 (`!(c:ns69ctx) (g:ns69geo) us beta (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex).
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\
     ns_wcls_cut c g (ns_lenv c g us) beta a
     ==> ns_wcls c g (ns_lenv c g us) (beta - ns_kap)
           (\lab p. ns_cop_r (ns69_h c) (ns_lband lab) (a lab) p) /\
         ns_wcls c g (ns_lenv c g us) (beta - ns_kap)
           (\lab p. ns_cop_z (ns69_h c) (ns_lband lab) (a lab) p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `4 <= ns69g_n0 g /\ &0 < ns69g_r0 g` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base];
      ASM_MESON_TAC[ns_slot_system]];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_COV_CUT_ACCESS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_COV_WCLS_ACCESS) THEN
  SUBGOAL_THEN
   `!lab. lab IN ns_labels c g
          ==> smooth_map_on (ns_ldom (ns69_h c))
                (\p. ns_cop_r (ns69_h c) (ns_lband lab)
                       ((a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab) p) /\
              smooth_map_on (ns_ldom (ns69_h c)) (\p. ns_cop_z (ns69_h c) (ns_lband lab) (a lab) p) /\
              (!p. p IN ns_Ecl c g lab /\ ~(p IN ns_Om c g lab)
                   ==> ns_cop_r (ns69_h c) (ns_lband lab) (a lab) p = vec 0 /\
                       ns_cop_z (ns69_h c) (ns_lband lab) (a lab) p = vec 0)`
  (LABEL_TAC "lab") THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    SUBGOAL_THEN `4 <= ns_lband lab` ASSUME_TAC THENL
     [UNDISCH_TAC `(lab:num#(int#int#int)#bool) IN ns_labels c g` THEN
      REWRITE_TAC[ns_labels; IN_ELIM_THM] THEN ASM_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `smooth_map_on (ns_ldom (ns69_h c))
                    ((a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab)`
    ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `ns_lband lab`;
                   `(a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab`] NS_PF_COV_OPS_SMOOTH) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `beta:real`;
                   `a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`; `lab:num#(int#int#int)#bool`;
                   `p:real^(3,2)finite_sum`] NS_PF_COV_CUT_ZERO_NEAR) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_Ecl c g lab` THEN SIMP_TAC[ns_Ecl; IN_ELIM_THM];
        ASM_REWRITE_TAC[ns_Omcut; IN_ELIM_THM]];
      ALL_TAC] THEN
    DISCH_THEN(X_CHOOSE_THEN `V:real^(3,2)finite_sum->bool` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`ns69_h c`; `ns_lband lab`; `(a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab`;
                   `V:real^(3,2)finite_sum->bool`; `p:real^(3,2)finite_sum`] NS_PF_COV_OPS_ZERO) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_wcls] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    USE_THEN "lab" (MP_TAC o C MP (ASSUME `lab IN ns_labels c g`) o SPEC `lab:num#(int#int#int)#bool`) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `ns_ldom (ns69_h c)` THEN ASM_REWRITE_TAC[NS_PF_CLASSES_EDOM_LDOM];
    MATCH_MP_TAC NS_PF_COV_WB_COPR THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    USE_THEN "lab" (MP_TAC o C MP (ASSUME `lab IN ns_labels c g`) o SPEC `lab:num#(int#int#int)#bool`) THEN
    STRIP_TAC THEN ASM_SIMP_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `ns_ldom (ns69_h c)` THEN ASM_REWRITE_TAC[NS_PF_CLASSES_EDOM_LDOM];
    MATCH_MP_TAC NS_PF_COV_WB_COPZ THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]]);;

print_string "NS_PFWI_F8A_LOADED\n";;

(* The factor 1/R on a wave class (no loss).                                 *)
let NS_PFWI_WCLS_RINV = prove
 (`!(c:ns69ctx) (g:ns69geo) us beta (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex).
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ ns_wcls c g (ns_lenv c g us) beta a
     ==> ns_wcls c g (ns_lenv c g us) beta (\lab p. inv(fstcart p$1) % a lab p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL [ASM_MESON_TAC[ns_slot_system]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_COV_WCLS_ACCESS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_COV_RINV_WDOM) THEN
  SUBGOAL_THEN `!p:real^(3,2)finite_sum. p IN ns_ldom (ns69_h c)
                  ==> &0 < fstcart p$1 /\ fstcart p$1 rpow --(&1) = inv(fstcart p$1)`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ns_ldom; ns_cdom; IN_ELIM_THM] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[RPOW_NEG; RPOW_POW; REAL_POW_1];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!lab. lab IN ns_labels c g
          ==> smooth_map_on (ns_Edom c g lab) (\p:real^(3,2)finite_sum. lift(fstcart p$1 rpow --(&1)))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_ldom (ns69_h c)}` THEN
    ASM_REWRITE_TAC[] THEN MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`]
      NS_PF_CLASSES_EDOM_LDOM) THEN ASM SET_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_wcls] THEN CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
      EXISTS_TAC `\p:real^(3,2)finite_sum. drop(lift(fstcart p$1 rpow --(&1))) %
                    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab p` THEN
      ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM] THEN CONJ_TAC THENL
       [X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
        SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` ASSUME_TAC THENL
         [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_EDOM_LDOM) THEN
          ASM SET_TAC[];
          ASM_SIMP_TAC[]];
        MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM; ETA_AX]];
      ASM_SIMP_TAC[VECTOR_MUL_RZERO]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_LOCAL THEN
  EXISTS_TAC `\lab:num#(int#int#int)#bool. ns_ldom (ns69_h c)` THEN
  EXISTS_TAC `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                drop((\lab p. lift(fstcart p$1 rpow --(&1))) lab p) %
                (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab p` THEN
  CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN BETA_TAC THEN
    ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM; LIFT_DROP] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                   `p:real^(3,2)finite_sum`] NS_PFWI_WSET) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_COV_WB_WEIGHT_EQ THEN
  EXISTS_TAC `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                &1 * (sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))` THEN
  CONJ_TAC THENL [REWRITE_TAC[REAL_MUL_LID]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_COV_WB_EXP_EQ THEN EXISTS_TAC `&0 + beta` THEN
  CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_DROPMUL THEN
  EXISTS_TAC `\lab:num#(int#int#int)#bool. if lab IN ns_labels c g then ns_Edom c g lab else {}` THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN BETA_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_ECL_EDOM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[OPEN_EMPTY; NS_PF_CLASSES_SMOOTH_EMPTY; NS_PF_CLASSES_OPEN_EDOM; ETA_AX] THEN
    ASM SET_TAC[];
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN
    BETA_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                   `p:real^(3,2)finite_sum`] NS_PFWI_WSET) THEN
    ASM_SIMP_TAC[REAL_LE_01];
    GEN_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[NS_PF_CLASSES_BEPS];
    REWRITE_TAC[ETA_AX] THEN ASM_REWRITE_TAC[];
    ASM_REWRITE_TAC[]]);;

(* The jets of the phase normal on the doubled-box part of the wave set.    *)
let NS_PFWI_LN_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ ns_pf_cov_nctx c g us c0
     ==> ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                               fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
                               &0 <= ns_vcoord c g lab (sndcart p) /\
                               ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
                   (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                   (\lab. ns_shelld c) (\lab p. &1) (&0) (\lab. ns_lnorm c g us lab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  UNDISCH_TAC `ns_pf_cov_nctx c g us c0` THEN REWRITE_TAC[ns_pf_cov_nctx] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "nsm")
    (CONJUNCTS_THEN2 (LABEL_TAC "nlow") (LABEL_TAC "njet")))) THEN
  REWRITE_TAC[ns_wbound; NS_PF_CLASSES_DIM5] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  USE_THEN "njet" (fun th -> MP_TAC(MATCH_MP th (ASSUME `ALL (\i. 1 <= i /\ i <= 5) l`))) THEN
  DISCH_THEN(X_CHOOSE_THEN `C':real` (X_CHOOSE_THEN `b:num` (LABEL_TAC "bd"))) THEN
  MAP_EVERY EXISTS_TAC [`abs C'`; `b:num`] THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                `p:real^(3,2)finite_sum`] NS_PF_COV_WDOM_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `C' * ns_bS (ns_lband lab) pow b` THEN CONJ_TAC THENL
   [USE_THEN "bd" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_BEPS) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[RPOW_0; REAL_MUL_LID; REAL_MUL_RID] THEN
  TRANS_TAC REAL_LE_TRANS `abs C' * ns_bS (ns_lband lab) pow b` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_ABS_LE] THEN
    MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[ns_bS; REAL_LE_POW_2];
    MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN REWRITE_TAC[ns_bS; REAL_LE_POW_2] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[REAL_LE_POW_2]]);;

print_string "NS_PFWI_F8B_LOADED\n";;

(* A phase-normal component as a multiplier of a cut class (no loss).       *)
let NS_PFWI_WCLS_LN = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 beta (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) k.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ ns_pf_cov_nctx c g us c0 /\
     ns_wcls_cut c g (ns_lenv c g us) beta a /\ 1 <= k /\ k <= 3
     ==> ns_wcls c g (ns_lenv c g us) beta (\lab p. ns_lnorm c g us lab p$k % a lab p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g /\ ns_slow_partition (ns69g_sm g)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[ns_slot_system];
      UNDISCH_TAC `ns_geo_base c g` THEN REWRITE_TAC[ns_geo_base] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_COV_CUT_ACCESS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_COV_WCLS_ACCESS) THEN
  SUBGOAL_THEN `!lab. smooth_map_on (ns_Edom c g lab) (\q:real^(3,2)finite_sum. lift(ns_lnorm c g us lab q$k)) /\
                      smooth_map_on (ns_Edom c g lab) (ns_lnorm c g us lab)`
  ASSUME_TAC THENL
   [GEN_TAC THEN MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`]
      NS_PF_PHASE_LNORM_SMOOTH) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_wcls] THEN CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`ns_Edom c g lab`; `\q:real^(3,2)finite_sum. lift(ns_lnorm c g us lab q$k)`;
                     `(a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab`]
                    SMOOTH_MAP_ON_MUL_DROP_OPEN) THEN
      ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM; LIFT_DROP; ETA_AX];
      ASM_SIMP_TAC[VECTOR_MUL_RZERO]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_COV_WB_EXTEND_ZERO THEN
  EXISTS_TAC `\lab. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                        fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
                        &0 <= ns_vcoord c g lab (sndcart p) /\
                        ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_COV_WB_WEIGHT_EQ THEN
    EXISTS_TAC `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                  &1 * (sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))` THEN
    CONJ_TAC THENL [REWRITE_TAC[REAL_MUL_LID]; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_COV_WB_EXP_EQ THEN EXISTS_TAC `&0 + beta` THEN
    CONJ_TAC THENL [ALL_TAC; REAL_ARITH_TAC] THEN
    SUBGOAL_THEN `(\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                     ns_lnorm c g us lab p$k % (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab p) =
                  (\lab p. drop((\lab p. lift(ns_lnorm c g us lab p$k)) lab p) % a lab p)` SUBST1_TAC THENL
     [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_CLASSES_WB_DROPMUL THEN
    EXISTS_TAC `\lab:num#(int#int#int)#bool. if lab IN ns_labels c g then ns_Edom c g lab else {}` THEN
    REPEAT CONJ_TAC THENL
     [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN BETA_TAC THEN COND_CASES_TAC THEN
      ASM_SIMP_TAC[OPEN_EMPTY; NS_PF_CLASSES_SMOOTH_EMPTY; NS_PF_CLASSES_OPEN_EDOM; ETA_AX] THEN
      REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                     `p:real^(3,2)finite_sum`] NS_PF_COV_WDOM_FACTS) THEN
      ASM_SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN
      REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                     `p:real^(3,2)finite_sum`] NS_PF_COV_WDOM_FACTS) THEN
      ASM_SIMP_TAC[REAL_LE_01];
      GEN_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[NS_PF_CLASSES_BEPS];
      MP_TAC(ISPECL [`\lab:num#(int#int#int)#bool. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\
                        p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                        fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
                        &0 <= ns_vcoord c g lab (sndcart p) /\
                        ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}`;
                     `\lab:num#(int#int#int)#bool. if lab IN ns_labels c g then ns_Edom c g lab else {}`;
                     `\lab:num#(int#int#int)#bool. ns_beps (ns69_h c) (ns_lband lab)`;
                     `\lab:num#(int#int#int)#bool. ns_bS (ns_lband lab)`;
                     `\lab:num#(int#int#int)#bool. ns_shelld c`;
                     `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). &1`; `&0`;
                     `\lab:num#(int#int#int)#bool. ns_lnorm c g us lab`; `k:num`] NS_PF_COV_WB_COMPONENT) THEN
      ANTS_TAC THENL
       [CONJ_TAC THENL
         [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN BETA_TAC THEN COND_CASES_TAC THEN
          ASM_SIMP_TAC[OPEN_EMPTY; NS_PF_CLASSES_SMOOTH_EMPTY; NS_PF_CLASSES_OPEN_EDOM; ETA_AX] THEN
          REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN
          MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                         `p:real^(3,2)finite_sum`] NS_PF_COV_WDOM_FACTS) THEN
          ASM_SIMP_TAC[];
          MATCH_MP_TAC NS_PFWI_LN_WB THEN EXISTS_TAC `c0:real` THEN ASM_REWRITE_TAC[]];
        REWRITE_TAC[]];
      MATCH_MP_TAC NS_PF_COV_WB_SUBSET THEN
      EXISTS_TAC `\lab:num#(int#int#int)#bool. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\
                    p IN ns_Ecl c g lab /\ p IN ns_cshell c /\ &0 <= ns_vcoord c g lab (sndcart p) /\
                    ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}` THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[IN_ELIM_THM] THEN SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`j:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN X_GEN_TAC `l:num list` THEN
    SUBGOAL_THEN `~((x:real^(3,2)finite_sum) IN ns_Omcut c g j) /\ x IN ns_ldom (ns69_h c)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [DISCH_TAC THEN
        MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `j:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`]
               NS_PF_COV_OMCUT_DOM) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_MESON_TAC[];
        UNDISCH_TAC `(x:real^(3,2)finite_sum) IN ns_Ecl c g j` THEN
        REWRITE_TAC[ns_Ecl; IN_ELIM_THM] THEN SIMP_TAC[]];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `beta:real`;
                   `a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex`;
                   `j:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] NS_PF_COV_CUT_ZERO_NEAR) THEN
    ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `V:real^(3,2)finite_sum->bool` STRIP_ASSUME_TAC) THEN
    TRANS_TAC EQ_TRANS `iterated_partial l (\q:real^(3,2)finite_sum. vec 0:complex) x` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN EXISTS_TAC `V:real^(3,2)finite_sum->bool` THEN
      ASM_SIMP_TAC[VECTOR_MUL_RZERO];
      REWRITE_TAC[NS_PF_CLASSES_ITERATED_PARTIAL_CONST; COND_ID]];
    MAP_EVERY X_GEN_TAC [`j:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN BETA_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `j:num#(int#int#int)#bool`;
                   `x:real^(3,2)finite_sum`] NS_PFWI_WSET) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[NS_PF_CLASSES_BEPS]]);;

(* Label constants: |r_lab| <= K eps^gamma shifts the exponent by gamma.    *)
let NS_PFWI_WCLS_CMUL = prove
 (`!(c:ns69ctx) (g:ns69geo) us beta gamma K (r:num#(int#int#int)#bool->real)
    (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex).
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\
     (!lab. lab IN ns_labels c g ==> abs(r lab) <= K * ns_beps (ns69_h c) (ns_lband lab) rpow gamma) /\
     ns_wcls c g (ns_lenv c g us) beta a
     ==> ns_wcls c g (ns_lenv c g us) (beta + gamma) (\lab p. r lab % a lab p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL [ASM_MESON_TAC[ns_slot_system]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_COV_WCLS_ACCESS) THEN
  REWRITE_TAC[ns_wcls] THEN CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM; ETA_AX];
      ASM_SIMP_TAC[VECTOR_MUL_RZERO]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_CMUL THEN
  MAP_EVERY EXISTS_TAC [`\lab:num#(int#int#int)#bool. if lab IN ns_labels c g then ns_Edom c g lab else {}`;
                        `K:real`] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN BETA_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_ECL_EDOM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[OPEN_EMPTY; NS_PF_CLASSES_SMOOTH_EMPTY; NS_PF_CLASSES_OPEN_EDOM; ETA_AX] THEN
    ASM SET_TAC[];
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN
    BETA_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                   `p:real^(3,2)finite_sum`] NS_PFWI_WSET) THEN
    ASM_SIMP_TAC[];
    GEN_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[NS_PF_CLASSES_BEPS];
    X_GEN_TAC `lab:num#(int#int#int)#bool` THEN BETA_TAC THEN
    ASM_CASES_TAC `(lab:num#(int#int#int)#bool) IN ns_labels c g` THEN ASM_SIMP_TAC[] THEN
    REWRITE_TAC[EMPTY_GSPEC];
    ASM_REWRITE_TAC[]]);;

(* Complex constants.                                                        *)
let NS_PFWI_WCLS_CCONST = prove
 (`!(c:ns69ctx) (g:ns69geo) us beta (z:complex) (a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex).
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ ns_wcls c g (ns_lenv c g us) beta a
     ==> ns_wcls c g (ns_lenv c g us) beta (\lab p. z * a lab p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL [ASM_MESON_TAC[ns_slot_system]; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_COV_WCLS_ACCESS) THEN
  REWRITE_TAC[ns_wcls] THEN CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`ns_Edom c g lab`; `( * ):complex->complex->complex`;
                     `\p:real^(3,2)finite_sum. z:complex`;
                     `(a:num#(int#int#int)#bool->real^(3,2)finite_sum->complex) lab`]
                    SMOOTH_MAP_ON_BILINEAR_OPEN) THEN
      ASM_SIMP_TAC[BILINEAR_COMPLEX_MUL; SMOOTH_MAP_ON_CONST; NS_PF_CLASSES_OPEN_EDOM; ETA_AX];
      ASM_SIMP_TAC[COMPLEX_VEC_0; COMPLEX_MUL_RZERO]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_COV_WB_CCONST THEN
  EXISTS_TAC `\lab:num#(int#int#int)#bool. if lab IN ns_labels c g then ns_Edom c g lab else {}` THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN BETA_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_ECL_EDOM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN COND_CASES_TAC THEN
    ASM_SIMP_TAC[OPEN_EMPTY; NS_PF_CLASSES_SMOOTH_EMPTY; NS_PF_CLASSES_OPEN_EDOM; ETA_AX] THEN
    ASM SET_TAC[];
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN
    BETA_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                   `p:real^(3,2)finite_sum`] NS_PFWI_WSET) THEN
    ASM_SIMP_TAC[];
    GEN_TAC THEN BETA_TAC THEN ASM_SIMP_TAC[NS_PF_CLASSES_BEPS];
    ASM_REWRITE_TAC[]]);;

print_string "NS_PFWI_F8C_LOADED\n";;

(* ========================================================================= *)
(* Fragment f9: the class of the L9.2 coefficient plus connections, for an  *)
(* amplitude family a in W_alpha cut and mean rows v with v_r in M_(mu+1),  *)
(* v_th, v_z in M_mu: W_(alpha+mu-1/2) (NS_PFWI_L92_WCLS).  Term by term:    *)
(* v_r D_r a_i and v_z D_z a_i (loss kappa only), k m p_lab (v_th/R) a_i     *)
(* (n_th R = p_lab; k <= 2 eps^(-1/2)), k m (v_r n_r + v_z n_z) a_i (normal   *)
(* multipliers), a_r D_r v_i + a_z D_z v_i (mean operators) and the         *)
(* connections (v/R) a.                                                      *)
(* ========================================================================= *)

let NS_PFWI_KFREQ_BOUND = prove
 (`!h n. &0 < h ==> &0 < ns_kfreq h n /\ ns_kfreq h n <= &2 * ns_beps h n rpow --(&1 / &2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_CLASSES_BEPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= ns_beps h n rpow --(&1 / &2)` ASSUME_TAC THENL
   [REWRITE_TAC[RPOW_NEG] THEN MATCH_MP_TAC REAL_INV_1_LE THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RPOW_1_LE THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[ns_kfreq] THEN
  MP_TAC(SPEC `--(ns_beps h n rpow --(&1 / &2))` FLOOR) THEN ASM_REAL_ARITH_TAC);;

(* The term context.                                                         *)
let ns_pfwi_tctx = new_definition
 `ns_pfwi_tctx (c:ns69ctx) (g:ns69geo) us c0 Cl alpha mu
               (a:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex)
               (v:num->real^(3,2)finite_sum->real^3) <=>
    ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ 8 <= ns69g_n0 g /\ ns_pf_cov_nctx c g us c0 /\
    (!lab. lab IN ns_labels c g ==> abs(ns_lp c g us lab) <= Cl) /\
    (!k. 1 <= k /\ k <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. a lab k)) /\
    ns_mcls c (ns69g_n0 g) (mu + &1) (\n p. lift(v n p$1)) /\
    ns_mcls c (ns69g_n0 g) mu (\n p. lift(v n p$2)) /\
    ns_mcls c (ns69g_n0 g) mu (\n p. lift(v n p$3))`;;

let NS_PFWI_TCTX_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 Cl alpha mu
    (a:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) (v:num->real^(3,2)finite_sum->real^3).
     ns_pfwi_tctx c g us c0 Cl alpha mu a v
     ==> ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ 8 <= ns69g_n0 g /\
         1 <= ns69g_n0 g /\ 4 <= ns69g_n0 g /\ &0 < ns69g_r0 g /\ ns_pf_cov_nctx c g us c0 /\
         &0 < ns69_h c /\ ns69_h c < &1 / &2 /\
         (!lab v. &0 <= ns_lenv c g us lab v) /\
         (!lab. lab IN ns_labels c g ==> abs(ns_lp c g us lab) <= Cl) /\
         (!k. 1 <= k /\ k <= 3 ==> ns_wcls_cut c g (ns_lenv c g us) alpha (\lab. a lab k)) /\
         (!k. 1 <= k /\ k <= 3 ==> ns_wcls c g (ns_lenv c g us) alpha (\lab. a lab k)) /\
         ns_mcls c (ns69g_n0 g) (mu + &1) (\n p. lift(v n p$1)) /\
         ns_mcls c (ns69g_n0 g) mu (\n p. lift(v n p$2)) /\
         ns_mcls c (ns69g_n0 g) mu (\n p. lift(v n p$3)) /\
         (!k. 1 <= k /\ k <= 3 ==> ns_mcls c (ns69g_n0 g) mu (\n p. lift(v n p$k)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pfwi_tctx] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [ASM_ARITH_TAC;
    ASM_ARITH_TAC;
    ASM_MESON_TAC[ns_slot_system];
    REPEAT GEN_TAC THEN REWRITE_TAC[ns_lenv] THEN COND_CASES_TAC THEN SIMP_TAC[REAL_EXP_POS_LE];
    ASM_MESON_TAC[NS_PF_COV_CUT_ACCESS];
    GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `k = 1 \/ k = 2 \/ k = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_CLASSES_MCLS_ALPHA THEN EXISTS_TAC `mu + &1` THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

(* W1: v_r D_r a_i.                                                         *)
let NS_PFWI_TERM_W1 = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 Cl alpha mu
    (a:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) (v:num->real^(3,2)finite_sum->real^3) i.
     ns_pfwi_tctx c g us c0 Cl alpha mu a v /\ 1 <= i /\ i <= 3
     ==> ns_wcls c g (ns_lenv c g us) (alpha + mu - &1 / &2)
           (\lab p. v (ns_lband lab) p$1 % ns_cop_r (ns69_h c) (ns_lband lab) (a lab i) p)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP NS_PFWI_TCTX_FACTS) ASSUME_TAC) THEN
  MATCH_MP_TAC NS_PF_WC_WCLS_ALPHA THEN EXISTS_TAC `(mu + &1) + (alpha - ns_kap)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `mu + &1`; `alpha - ns_kap`;
                 `\n p. lift((v:num->real^(3,2)finite_sum->real^3) n p$1)`;
                 `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                    ns_cop_r (ns69_h c) (ns_lband lab)
                      ((a:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab i) p`]
                NS_PFWI_WCLS_MMUL) THEN
  REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `alpha:real`;
                 `\lab. (a:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab i`]
                NS_PFWI_WCLS_COPS) THEN
  ASM_SIMP_TAC[]);;

(* W3: v_z D_z a_i.                                                         *)
let NS_PFWI_TERM_W3 = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 Cl alpha mu
    (a:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) (v:num->real^(3,2)finite_sum->real^3) i.
     ns_pfwi_tctx c g us c0 Cl alpha mu a v /\ 1 <= i /\ i <= 3
     ==> ns_wcls c g (ns_lenv c g us) (alpha + mu - &1 / &2)
           (\lab p. v (ns_lband lab) p$3 % ns_cop_z (ns69_h c) (ns_lband lab) (a lab i) p)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP NS_PFWI_TCTX_FACTS) ASSUME_TAC) THEN
  MATCH_MP_TAC NS_PF_WC_WCLS_ALPHA THEN EXISTS_TAC `mu + (alpha - ns_kap)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `mu:real`; `alpha - ns_kap`;
                 `\n p. lift((v:num->real^(3,2)finite_sum->real^3) n p$3)`;
                 `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                    ns_cop_z (ns69_h c) (ns_lband lab)
                      ((a:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab i) p`]
                NS_PFWI_WCLS_MMUL) THEN
  REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `alpha:real`;
                 `\lab. (a:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab i`]
                NS_PFWI_WCLS_COPS) THEN
  ASM_SIMP_TAC[]);;

(* The frequency multiplier k m (times a bounded label constant).            *)
let NS_PFWI_KM_BOUND = prove
 (`!(c:ns69ctx) (m:int) lab (r:real) K.
     &0 < ns69_h c /\ abs r <= K
     ==> abs(ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m * r) <=
         (&2 * abs(real_of_int m) * K) * ns_beps (ns69_h c) (ns_lband lab) rpow --(&1 / &2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PFWI_KFREQ_BOUND) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN
  SUBGOAL_THEN `abs(ns_kfreq (ns69_h c) (ns_lband lab)) = ns_kfreq (ns69_h c) (ns_lband lab)` SUBST1_TAC THENL
   [ASM_SIMP_TAC[REAL_ABS_REFL; REAL_LT_IMP_LE]; ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS
   `(&2 * ns_beps (ns69_h c) (ns_lband lab) rpow --(&1 / &2)) * (abs(real_of_int m) * K)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_LT_IMP_LE; REAL_LE_MUL; REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN REAL_ARITH_TAC]);;

(* W2: k m p_lab (v_th / R) a_i.                                            *)
let NS_PFWI_TERM_W2 = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 Cl alpha mu
    (a:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) (v:num->real^(3,2)finite_sum->real^3)
    (m:int) i.
     ns_pfwi_tctx c g us c0 Cl alpha mu a v /\ 1 <= i /\ i <= 3
     ==> ns_wcls c g (ns_lenv c g us) (alpha + mu - &1 / &2)
           (\lab p. (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m * ns_lp c g us lab) %
                    (ii * (v (ns_lband lab) p$2 % (inv(fstcart p$1) % a lab i p))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP NS_PFWI_TCTX_FACTS) ASSUME_TAC) THEN
  MATCH_MP_TAC NS_PF_WC_WCLS_ALPHA THEN EXISTS_TAC `(mu + alpha) + --(&1 / &2)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `mu + alpha`; `--(&1 / &2)`;
                 `&2 * abs(real_of_int m) * Cl`;
                 `\lab:num#(int#int#int)#bool. ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m * ns_lp c g us lab`;
                 `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                    ii * ((v:num->real^(3,2)finite_sum->real^3) (ns_lband lab) p$2 %
                          (inv(fstcart p$1) % (a:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab i p))`]
                NS_PFWI_WCLS_CMUL) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN MATCH_MP_TAC NS_PFWI_KM_BOUND THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `mu + alpha`; `ii`;
                 `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                    (v:num->real^(3,2)finite_sum->real^3) (ns_lband lab) p$2 %
                    (inv(fstcart p$1) % (a:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab i p)`]
                NS_PFWI_WCLS_CCONST) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `mu:real`; `alpha:real`;
                 `\n p. lift((v:num->real^(3,2)finite_sum->real^3) n p$2)`;
                 `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                    inv(fstcart p$1) % (a:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab i p`]
                NS_PFWI_WCLS_MMUL) THEN
  REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `alpha:real`;
                 `\lab. (a:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab i`]
                NS_PFWI_WCLS_RINV) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]);;

print_string "NS_PFWI_F9A_LOADED\n";;

(* W4: k m (v_r n_r + v_z n_z) a_i.                                         *)
let NS_PFWI_TERM_W4 = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 Cl alpha mu
    (a:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) (v:num->real^(3,2)finite_sum->real^3)
    (m:int) i.
     ns_pfwi_tctx c g us c0 Cl alpha mu a v /\ 1 <= i /\ i <= 3
     ==> ns_wcls c g (ns_lenv c g us) (alpha + mu - &1 / &2)
           (\lab p. (ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) %
                    (ii * (v (ns_lband lab) p$1 % (ns_lnorm c g us lab p$1 % a lab i p) +
                           v (ns_lband lab) p$3 % (ns_lnorm c g us lab p$3 % a lab i p))))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP NS_PFWI_TCTX_FACTS) ASSUME_TAC) THEN
  MATCH_MP_TAC NS_PF_WC_WCLS_ALPHA THEN EXISTS_TAC `(mu + alpha) + --(&1 / &2)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `mu + alpha`; `--(&1 / &2)`;
                 `&2 * abs(real_of_int m) * &1`;
                 `\lab:num#(int#int#int)#bool. ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m`;
                 `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                    ii * ((v:num->real^(3,2)finite_sum->real^3) (ns_lband lab) p$1 %
                          (ns_lnorm c g us lab p$1 %
                           (a:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab i p) +
                          v (ns_lband lab) p$3 % (ns_lnorm c g us lab p$3 % a lab i p))`]
                NS_PFWI_WCLS_CMUL) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `m:int`; `lab:num#(int#int#int)#bool`; `&1`; `&1`] NS_PFWI_KM_BOUND) THEN
    ASM_REWRITE_TAC[REAL_ABS_NUM; REAL_LE_REFL; REAL_MUL_RID];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `mu + alpha`; `ii`;
                 `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                    (v:num->real^(3,2)finite_sum->real^3) (ns_lband lab) p$1 %
                    (ns_lnorm c g us lab p$1 %
                     (a:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab i p) +
                    v (ns_lband lab) p$3 % (ns_lnorm c g us lab p$3 % a lab i p)`]
                NS_PFWI_WCLS_CCONST) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_WC_WCLS_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_WC_WCLS_ALPHA THEN EXISTS_TAC `(mu + &1) + alpha` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `mu + &1`; `alpha:real`;
                   `\n p. lift((v:num->real^(3,2)finite_sum->real^3) n p$1)`;
                   `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                      ns_lnorm c g us lab p$1 %
                      (a:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab i p`]
                  NS_PFWI_WCLS_MMUL) THEN
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`;
                   `\lab. (a:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab i`; `1`]
                  NS_PFWI_WCLS_LN) THEN
    REWRITE_TAC[ARITH] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `mu:real`; `alpha:real`;
                   `\n p. lift((v:num->real^(3,2)finite_sum->real^3) n p$3)`;
                   `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                      ns_lnorm c g us lab p$3 %
                      (a:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab i p`]
                  NS_PFWI_WCLS_MMUL) THEN
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `alpha:real`;
                   `\lab. (a:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab i`; `3`]
                  NS_PFWI_WCLS_LN) THEN
    REWRITE_TAC[ARITH] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

(* W5: a_r D_r v_i + a_z D_z v_i.                                           *)
let NS_PFWI_TERM_W5 = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 Cl alpha mu
    (a:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) (v:num->real^(3,2)finite_sum->real^3) i.
     ns_pfwi_tctx c g us c0 Cl alpha mu a v /\ 1 <= i /\ i <= 3
     ==> ns_wcls c g (ns_lenv c g us) (alpha + mu - &1 / &2)
           (\lab p. drop(ns_cop_r (ns69_h c) (ns_lband lab) (\q. lift(v (ns_lband lab) q$i)) p) % a lab 1 p +
                    drop(ns_cop_z (ns69_h c) (ns_lband lab) (\q. lift(v (ns_lband lab) q$i)) p) % a lab 3 p)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP NS_PFWI_TCTX_FACTS) ASSUME_TAC) THEN
  SUBGOAL_THEN `ns_mcls c (ns69g_n0 g) mu (\n p. lift((v:num->real^(3,2)finite_sum->real^3) n p$i))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `mu:real`;
                 `\n p. lift((v:num->real^(3,2)finite_sum->real^3) n p$i)`] NS_PF_CLASSES_MCLS_OPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_WC_WCLS_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_WC_WCLS_ALPHA THEN EXISTS_TAC `(mu - ns_kap) + alpha` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [REWRITE_TAC[ns_kap] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `mu - ns_kap`; `alpha:real`;
                   `\n. ns_cop_r (ns69_h c) n (\p. lift((v:num->real^(3,2)finite_sum->real^3) n p$i))`;
                   `\lab. (a:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab 1`]
                  NS_PFWI_WCLS_MMUL) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[ARITH];
    MATCH_MP_TAC NS_PF_WC_WCLS_ALPHA THEN EXISTS_TAC `(mu + &1) + alpha` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `mu + &1`; `alpha:real`;
                   `\n. ns_cop_z (ns69_h c) n (\p. lift((v:num->real^(3,2)finite_sum->real^3) n p$i))`;
                   `\lab. (a:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab 3`]
                  NS_PFWI_WCLS_MMUL) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[ARITH]]);;

print_string "NS_PFWI_F9B_LOADED\n";;

(* The zero family.                                                          *)
let NS_PFWI_WCLS_ZERO = prove
 (`!(c:ns69ctx) (g:ns69geo) P alpha.
     ns_wcls c g P alpha (\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). Cx(&0))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wcls; SMOOTH_MAP_ON_CONST; ns_wbound; COMPLEX_VEC_0] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN MAP_EVERY EXISTS_TAC [`&0`; `0`] THEN
  REWRITE_TAC[NS_PF_CLASSES_ITERATED_PARTIAL_CONST; REAL_MUL_LZERO] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[NORM_0; COMPLEX_NORM_CX; REAL_ABS_NUM; REAL_LE_REFL; COMPLEX_VEC_0]);;

(* W6: the connection terms (v/R) a.                                        *)
let NS_PFWI_TERM_W6 = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 Cl alpha mu
    (a:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) (v:num->real^(3,2)finite_sum->real^3) i.
     ns_pfwi_tctx c g us c0 Cl alpha mu a v /\ 1 <= i /\ i <= 3
     ==> ns_wcls c g (ns_lenv c g us) (alpha + mu - &1 / &2)
           (\lab p. if i = 1 then --(&2) % (v (ns_lband lab) p$2 % (inv(fstcart p$1) % a lab 2 p))
                    else if i = 2 then v (ns_lband lab) p$2 % (inv(fstcart p$1) % a lab 1 p) +
                                       v (ns_lband lab) p$1 % (inv(fstcart p$1) % a lab 2 p)
                    else Cx(&0))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP NS_PFWI_TCTX_FACTS) STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!k. 1 <= k /\ k <= 3
        ==> ns_wcls c g (ns_lenv c g us) (mu + alpha)
              (\lab p. (v:num->real^(3,2)finite_sum->real^3) (ns_lband lab) p$2 %
                       (inv(fstcart p$1) % (a:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab k p))`
  (LABEL_TAC "t2") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `mu:real`; `alpha:real`;
                   `\n p. lift((v:num->real^(3,2)finite_sum->real^3) n p$2)`;
                   `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                      inv(fstcart p$1) % (a:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab k p`]
                  NS_PFWI_WCLS_MMUL) THEN
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `alpha:real`;
                   `\lab. (a:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab k`]
                  NS_PFWI_WCLS_RINV) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN REWRITE_TAC[ARITH] THENL
   [MATCH_MP_TAC NS_PF_WC_WCLS_ALPHA THEN EXISTS_TAC `(mu + alpha) + &0` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `mu + alpha`; `&0`; `&2`;
                   `\lab:num#(int#int#int)#bool. --(&2)`;
                   `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                      (v:num->real^(3,2)finite_sum->real^3) (ns_lband lab) p$2 %
                      (inv(fstcart p$1) % (a:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab 2 p)`]
                  NS_PFWI_WCLS_CMUL) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[RPOW_0; REAL_MUL_RID; REAL_ABS_NEG; REAL_ABS_NUM; REAL_LE_REFL] THEN
    USE_THEN "t2" MATCH_MP_TAC THEN ARITH_TAC;
    MATCH_MP_TAC NS_PF_WC_WCLS_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_WC_WCLS_ALPHA THEN EXISTS_TAC `mu + alpha` THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; USE_THEN "t2" MATCH_MP_TAC THEN ARITH_TAC];
      MATCH_MP_TAC NS_PF_WC_WCLS_ALPHA THEN EXISTS_TAC `(mu + &1) + alpha` THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `mu + &1`; `alpha:real`;
                     `\n p. lift((v:num->real^(3,2)finite_sum->real^3) n p$1)`;
                     `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
                        inv(fstcart p$1) % (a:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab 2 p`]
                    NS_PFWI_WCLS_MMUL) THEN
      REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `alpha:real`;
                     `\lab. (a:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab 2`]
                    NS_PFWI_WCLS_RINV) THEN
      REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[ARITH]];
    REWRITE_TAC[NS_PFWI_WCLS_ZERO]]);;

print_string "NS_PFWI_F9C_LOADED\n";;

(* The L9.2 coefficient plus connections: W_(alpha+mu-1/2).                  *)
let NS_PFWI_L92_WCLS = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 Cl alpha mu (m:int)
    (a:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) (v:num->real^(3,2)finite_sum->real^3) i.
     ns_pfwi_tctx c g us c0 Cl alpha mu a v /\ 1 <= i /\ i <= 3
     ==> ns_wcls c g (ns_lenv c g us) (alpha + mu - &1 / &2)
           (\lab p. ns_pfwi_l92 c g us m (a lab) (v (ns_lband lab)) lab i p +
                    ns_pfwi_conn (a lab) (v (ns_lband lab)) i p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PFWI_TCTX_FACTS) THEN
  MATCH_MP_TAC NS_PF_WC_WCLS_EQ THEN
  EXISTS_TAC
   `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum).
      (v:num->real^(3,2)finite_sum->real^3) (ns_lband lab) p$1 %
        ns_cop_r (ns69_h c) (ns_lband lab) ((a:num#(int#int#int)#bool->num->real^(3,2)finite_sum->complex) lab i) p +
      ((ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m * ns_lp c g us lab) %
        (ii * (v (ns_lband lab) p$2 % (inv(fstcart p$1) % a lab i p))) +
      (v (ns_lband lab) p$3 % ns_cop_z (ns69_h c) (ns_lband lab) (a lab i) p +
      ((ns_kfreq (ns69_h c) (ns_lband lab) * real_of_int m) %
        (ii * (v (ns_lband lab) p$1 % (ns_lnorm c g us lab p$1 % a lab i p) +
               v (ns_lband lab) p$3 % (ns_lnorm c g us lab p$3 % a lab i p))) +
      ((drop(ns_cop_r (ns69_h c) (ns_lband lab) (\q. lift(v (ns_lband lab) q$i)) p) % a lab 1 p +
        drop(ns_cop_z (ns69_h c) (ns_lband lab) (\q. lift(v (ns_lband lab) q$i)) p) % a lab 3 p) +
       (if i = 1 then --(&2) % (v (ns_lband lab) p$2 % (inv(fstcart p$1) % a lab 2 p))
        else if i = 2 then v (ns_lband lab) p$2 % (inv(fstcart p$1) % a lab 1 p) +
                           v (ns_lband lab) p$1 % (inv(fstcart p$1) % a lab 2 p)
        else Cx(&0))))))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_WC_WCLS_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PFWI_TERM_W1 THEN MAP_EVERY EXISTS_TAC [`c0:real`; `Cl:real`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_WC_WCLS_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PFWI_TERM_W2 THEN MAP_EVERY EXISTS_TAC [`c0:real`; `Cl:real`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_WC_WCLS_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PFWI_TERM_W3 THEN MAP_EVERY EXISTS_TAC [`c0:real`; `Cl:real`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_WC_WCLS_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PFWI_TERM_W4 THEN MAP_EVERY EXISTS_TAC [`c0:real`; `Cl:real`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_WC_WCLS_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PFWI_TERM_W5 THEN MAP_EVERY EXISTS_TAC [`c0:real`; `Cl:real`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PFWI_TERM_W6 THEN MAP_EVERY EXISTS_TAC [`c0:real`; `Cl:real`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(fstcart(p:real^(3,2)finite_sum)$1 = &0)` ASSUME_TAC THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_EDOM_LDOM) THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN(MP_TAC o SPEC `p:real^(3,2)finite_sum`) THEN
    ASM_REWRITE_TAC[ns_ldom; ns_cdom; IN_ELIM_THM] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_pfwi_l92; ns_pfwi_conn; LET_DEF; LET_END_DEF; VSUM_3; ARITH; DROP_VEC] THEN
  REWRITE_TAC[CONJUNCT1(CONJUNCT2(SPEC_ALL NS_PF_PHASE_LNORM_COMPS))] THEN
  REWRITE_TAC[COMPLEX_CMUL] THEN
  ASM_CASES_TAC `i = 1` THEN ASM_REWRITE_TAC[] THEN TRY(ASM_CASES_TAC `i = 2` THEN ASM_REWRITE_TAC[]) THEN
  REWRITE_TAC[CX_MUL; CX_INV; CX_DIV; CX_ADD; CX_SUB; CX_NEG] THEN
  UNDISCH_TAC `~(fstcart(p:real^(3,2)finite_sum)$1 = &0)` THEN
  REWRITE_TAC[GSYM CX_INJ] THEN CONV_TAC COMPLEX_FIELD);;

print_string "NS_PFWI_F9_LOADED\n";;

(* ========================================================================= *)
(* Fragment f10: the cut clause of the F1 amplitudes.  Partials and chart   *)
(* operators commute with a shift preserving an open set on which the       *)
(* function is invariant (NS_PFWI_SHIFT_PD, _COPS); band views of a mean    *)
(* class are invariant under the descent shifts at points of the chart      *)
(* domain (NS_PFWI_VIEW_DECK: the shift is a band-N lattice vector when the *)
(* neighbour level is not finer, else one of the finer band n' > N >= n0);   *)
(* hence so are the mean rows (NS_PFWI_VROW_SHIFT).  The L9.2 coefficient   *)
(* vanishes where the amplitudes vanish nearby (NS_PFWI_L92_VANISH) and is  *)
(* determined by its ingredients (NS_PFWI_L92_TRANSFER).                     *)
(* ========================================================================= *)

let NS_PFWI_SHIFT_PD = prove
 (`!O (f:real^(3,2)finite_sum->real^N) s i q.
     open O /\ (!x. x IN O ==> ns_tshift s x IN O) /\ (!x. x IN O ==> f (ns_tshift s x) = f x) /\ q IN O
     ==> partial_derivative i f (ns_tshift s q) = partial_derivative i f q`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_CLASSES_TSHIFT_ADD; NS_PF_CLASSES_TRANSLATE_PARTIAL] THEN
  MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `O:real^(3,2)finite_sum->bool` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `x:real^(3,2)finite_sum` THEN DISCH_TAC THEN
  REWRITE_TAC[GSYM NS_PF_CLASSES_TSHIFT_ADD] THEN ASM_SIMP_TAC[]);;

let NS_PFWI_SHIFT_COPS = prove
 (`!h n O (f:real^(3,2)finite_sum->real^N) s q.
     open O /\ (!x. x IN O ==> ns_tshift s x IN O) /\ (!x. x IN O ==> f (ns_tshift s x) = f x) /\ q IN O
     ==> ns_cop_r h n f (ns_tshift s q) = ns_cop_r h n f q /\
         ns_cop_z h n f (ns_tshift s q) = ns_cop_z h n f q`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_cop_r; ns_cop_z; ns_tdir] THEN
  SUBGOAL_THEN `!i. partial_derivative i (f:real^(3,2)finite_sum->real^N) (ns_tshift s q) =
                    partial_derivative i f q`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PFWI_SHIFT_PD THEN EXISTS_TAC `O:real^(3,2)finite_sum->bool` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[ns_tshift; FSTCART_PASTECART]]);;

let NS_PFWI_JIPOW_COMP = prove
 (`!a b (y:real^2). ns_Jipow a (ns_Jipow b y) = ns_Jipow (a + b) y`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ns_Jipow; ADD_CLAUSES]);;

(* Band views of a mean class are invariant under the descent shifts.        *)
let NS_PFWI_VIEW_DECK = prove
 (`!(c:ns69ctx) n0 e beta (G:real^(3,2)finite_sum->real^N) N n' k p.
     ns69_fixed c /\ ns_Mcls c n0 e beta G /\ n0 <= N /\ 8 <= N /\ N <= n' + 2 /\ n' <= N + 2 /\
     ns_zvec k /\ p IN ns_ldom (ns69_h c) /\
     ns_chart (ns69_h c) n' (ns_unchart (ns69_h c) N (fstcart p)) IN ns_cdom (ns69_h c)
     ==> ns_view (ns69_h c) N e G
           (ns_tshift (ns_Jipow (ns_clev (ns69_h c) n' - ns_clev (ns69_h c) N) k) p) =
         ns_view (ns69_h c) N e G p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `!n q a. n0 <= n /\ q IN ns_ldom (ns69_h c) /\ ns_zvec a
                        ==> ns_view (ns69_h c) n e (G:real^(3,2)finite_sum->real^N) (ns_tshift a q) =
                            ns_view (ns69_h c) n e G q` (LABEL_TAC "zp") THENL
   [UNDISCH_TAC `ns_Mcls c n0 e beta (G:real^(3,2)finite_sum->real^N)` THEN
    REWRITE_TAC[ns_Mcls; ns_mcls] THEN MESON_TAC[];
    ALL_TAC] THEN
  ASM_CASES_TAC `ns_clev (ns69_h c) n' <= ns_clev (ns69_h c) N` THENL
   [SUBGOAL_THEN `ns_clev (ns69_h c) n' - ns_clev (ns69_h c) N = 0` SUBST1_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ns_Jipow] THEN USE_THEN "zp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(N:num) < n'` ASSUME_TAC THENL
   [ASM_CASES_TAC `(n':num) <= N` THENL [ALL_TAC; ASM_ARITH_TAC] THEN
    SUBGOAL_THEN `ns_clev (ns69_h c) n' <= ns_clev (ns69_h c) N` MP_TAC THENL
     [REWRITE_TAC[ns_clev] THEN MATCH_MP_TAC NS_PF_COV_ILEV_MONO THEN
      REPEAT CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; ASM_ARITH_TAC; ASM_ARITH_TAC];
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_Jipow (ns_clev (ns69_h c) N)
                  (ns_Jipow (ns_clev (ns69_h c) n' - ns_clev (ns69_h c) N) k) =
                ns_Jipow (ns_clev (ns69_h c) n') k` ASSUME_TAC THENL
   [REWRITE_TAC[NS_PFWI_JIPOW_COMP] THEN AP_THM_TAC THEN AP_TERM_TAC THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "zp" (MP_TAC o SPECL [`n':num`;
     `pastecart (ns_chart (ns69_h c) n' (ns_unchart (ns69_h c) N (fstcart p)))
                (ns_Jpow (ns_clev (ns69_h c) n') (ns_Jipow (ns_clev (ns69_h c) N) (sndcart p))):real^(3,2)finite_sum`;
     `k:real^2`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[ns_view; ns_tshift; FSTCART_PASTECART; SNDCART_PASTECART; NS_PF_WC_UNCHART_CHART] THEN
  MP_TAC(SPEC `ns_clev (ns69_h c) n'` NS_PF_POLAR_JIPOW_LINEAR) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP LINEAR_ADD th]) THEN
  MP_TAC(SPEC `ns_clev (ns69_h c) N` NS_PF_POLAR_JIPOW_LINEAR) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[MATCH_MP LINEAR_ADD th]) THEN
  ASM_REWRITE_TAC[NS_PF_POLAR_JIPOW_JPOW] THEN
  MP_TAC(SPEC `n':num` NS_PF_POLAR_BQ_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(ns_bQ n' rpow e = &0)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_POS_LT; REAL_LT_IMP_NZ]; ALL_TAC] THEN
  ASM_SIMP_TAC[VECTOR_MUL_LCANCEL]);;

(* The mean rows inherit the invariance of the two views.                    *)
let NS_PFWI_VROW_SHIFT = prove
 (`!h N (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1) O s q.
     open O /\ (!x. x IN O ==> ns_tshift s x IN O) /\
     (!x. x IN O ==> ns_view h N (ns_aexp h - &1 / &2) dPsi (ns_tshift s x) =
                     ns_view h N (ns_aexp h - &1 / &2) dPsi x) /\
     (!x. x IN O ==> ns_view h N (ns_aexp h) dv (ns_tshift s x) = ns_view h N (ns_aexp h) dv x) /\
     q IN O
     ==> ns_pfwi_vrow h N dPsi dv (ns_tshift s q) = ns_pfwi_vrow h N dPsi dv q`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `N:num`; `O:real^(3,2)finite_sum->bool`;
                 `ns_view h N (ns_aexp h - &1 / &2) (dPsi:real^(3,2)finite_sum->real^1)`;
                 `s:real^2`; `q:real^(3,2)finite_sum`] NS_PFWI_SHIFT_COPS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ns_pfwi_vrow] THEN REWRITE_TAC[ns_tshift; FSTCART_PASTECART]);;

(* The L9.2 coefficient vanishes where all amplitudes vanish nearby.        *)
let NS_PFWI_L92_VANISH = prove
 (`!(c:ns69ctx) (g:ns69geo) us (m:int) (a:num->real^(3,2)finite_sum->complex)
    (v:real^(3,2)finite_sum->real^3) lab i p V.
     open V /\ p IN V /\ (!k q. 1 <= k /\ k <= 3 /\ q IN V ==> a k q = Cx(&0)) /\ 1 <= i /\ i <= 3
     ==> ns_pfwi_l92 c g us m a v lab i p + ns_pfwi_conn a v i p = Cx(&0)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!k. 1 <= k /\ k <= 3
                    ==> (a:num->real^(3,2)finite_sum->complex) k p = Cx(&0) /\
                        ns_cop_r (ns69_h c) (ns_lband lab) (a k) p = Cx(&0) /\
                        ns_cop_z (ns69_h c) (ns_lband lab) (a k) p = Cx(&0)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ns69_h c`; `ns_lband lab`; `(a:num->real^(3,2)finite_sum->complex) k`;
                   `V:real^(3,2)finite_sum->bool`; `p:real^(3,2)finite_sum`] NS_PF_COV_OPS_ZERO) THEN
    ASM_SIMP_TAC[COMPLEX_VEC_0];
    ALL_TAC] THEN
  SUBGOAL_THEN `(a:num->real^(3,2)finite_sum->complex) 1 p = Cx(&0) /\ a 2 p = Cx(&0) /\ a 3 p = Cx(&0) /\
                a i p = Cx(&0) /\ ns_cop_r (ns69_h c) (ns_lband lab) (a i) p = Cx(&0) /\
                ns_cop_z (ns69_h c) (ns_lband lab) (a i) p = Cx(&0)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ARITH]; ALL_TAC] THEN
  REWRITE_TAC[ns_pfwi_l92; ns_pfwi_conn; LET_DEF; LET_END_DEF; VSUM_3] THEN
  ASM_REWRITE_TAC[COMPLEX_MUL_RZERO; COMPLEX_MUL_LZERO; COMPLEX_ADD_LID; COMPLEX_ADD_RID;
                  COMPLEX_NEG_0; COND_ID]);;

(* The L9.2 coefficient is determined by its ingredients.                    *)
let NS_PFWI_L92_TRANSFER = prove
 (`!(c:ns69ctx) (g:ns69geo) us (m:int) (a:num->real^(3,2)finite_sum->complex)
    (v:real^(3,2)finite_sum->real^3) lab i p q.
     (!k. 1 <= k /\ k <= 3 ==> a k q = a k p) /\
     ns_cop_r (ns69_h c) (ns_lband lab) (a i) q = ns_cop_r (ns69_h c) (ns_lband lab) (a i) p /\
     ns_cop_z (ns69_h c) (ns_lband lab) (a i) q = ns_cop_z (ns69_h c) (ns_lband lab) (a i) p /\
     v q = v p /\
     ns_cop_r (ns69_h c) (ns_lband lab) (\x. lift(v x$i)) q =
       ns_cop_r (ns69_h c) (ns_lband lab) (\x. lift(v x$i)) p /\
     ns_cop_z (ns69_h c) (ns_lband lab) (\x. lift(v x$i)) q =
       ns_cop_z (ns69_h c) (ns_lband lab) (\x. lift(v x$i)) p /\
     ns_lnorm c g us lab q = ns_lnorm c g us lab p /\ fstcart q = fstcart p /\ 1 <= i /\ i <= 3
     ==> ns_pfwi_l92 c g us m a v lab i q + ns_pfwi_conn a v i q =
         ns_pfwi_l92 c g us m a v lab i p + ns_pfwi_conn a v i p`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(a:num->real^(3,2)finite_sum->complex) 1 q = a 1 p /\ a 2 q = a 2 p /\ a 3 q = a 3 p /\
                a i q = a i p` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[ARITH]; ALL_TAC] THEN
  REWRITE_TAC[ns_pfwi_l92; ns_pfwi_conn; LET_DEF; LET_END_DEF; VSUM_3] THEN ASM_REWRITE_TAC[]);;

print_string "NS_PFWI_F10A_LOADED\n";;

(* ========================================================================= *)
(* Fragment f11: the cut clause of the F1 amplitudes (smoothness on the      *)
(* chart domain, Z^2-periodicity, vanishing off the cut domain, descent),   *)
(* NS_PFWI_F1_CUTPROPS; with NS_PFWI_L92_WCLS this gives the cut class at a  *)
(* fixed geometry (NS_PFWI_F1_CUTCLS).                                       *)
(* ========================================================================= *)

let NS_PFWI_F1_CUTPROPS = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha mu mu0 (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1) (m:int) i lab.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ 8 <= ns69g_n0 g /\
     ns_pfwi_f1hyp c g us alpha mu mu0 Hs wpot dPsi dv /\ m IN Hs /\ 1 <= i /\ i <= 3 /\
     lab IN ns_labels c g /\
     smooth_map_on (ns_Edom c g lab) (\p. ns_pfwi_f1 c g us wpot dPsi dv lab m i p)
     ==> smooth_map_on (ns_ldom (ns69_h c)) (ns_pfwi_f1x c g us Hs wpot dPsi dv lab m i) /\
         ns_zper (ns_pfwi_f1x c g us Hs wpot dPsi dv lab m i) /\
         (!p. ~(p IN ns_Omcut c g lab) /\ (!k. ns_zvec k ==> ~(ns_tshift k p IN ns_Omcut c g lab))
              ==> ns_pfwi_f1x c g us Hs wpot dPsi dv lab m i p = vec 0) /\
         ns_cdesc c lab (ns_pfwi_f1x c g us Hs wpot dPsi dv lab m i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  UNDISCH_TAC `ns_pfwi_f1hyp c g us alpha mu mu0 Hs wpot dPsi dv` THEN
  REWRITE_TAC[ns_pfwi_f1hyp] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69g_n0 g <= ns_lband lab /\ 8 <= ns_lband lab` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(lab:num#(int#int#int)#bool) IN ns_labels c g` THEN
    REWRITE_TAC[ns_labels; IN_ELIM_THM] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g /\ ns_slow_partition (ns69g_sm g)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [ASM_MESON_TAC[ns_slot_system];
      UNDISCH_TAC `ns_geo_base c g` THEN REWRITE_TAC[ns_geo_base] THEN REPEAT STRIP_TAC THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `open (ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_LDOM]; ALL_TAC] THEN
  (* the amplitude facts *)
  SUBGOAL_THEN
   `!k. 1 <= k /\ k <= 3
        ==> ns_wcls_cut c g (ns_lenv c g us) alpha
              (\lab. ns_vamp c g us (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k)`
  (LABEL_TAC "cut") THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. 1 <= k /\ k <= 3
        ==> ns_zper (ns_vamp c g us (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k) /\
            ns_cdesc c lab (ns_vamp c g us wpot lab m k)`
  (LABEL_TAC "zc") THENL
   [GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "cut" (fun th -> ASSUME_TAC(MATCH_MP th (ASSUME `1 <= k /\ k <= 3`))) THEN CONJ_TAC THENL
     [FIRST_ASSUM(MP_TAC o CONJUNCT2 o MATCH_MP NS_PF_COV_CUT_ACCESS) THEN
      DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN ASM_REWRITE_TAC[] THEN SIMP_TAC[];
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `alpha:real`;
                     `\lab. ns_vamp c g us (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k`;
                     `lab:num#(int#int#int)#bool`] NS_PF_COV_CUT_CDESC) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* the band views are Z^2-periodic on the chart domain *)
  SUBGOAL_THEN
   `(!x a. x IN ns_ldom (ns69_h c) /\ ns_zvec a
           ==> ns_view (ns69_h c) (ns_lband lab) (ns_aexp (ns69_h c) - &1 / &2) (dPsi:real^(3,2)finite_sum->real^1) (ns_tshift a x) =
               ns_view (ns69_h c) (ns_lband lab) (ns_aexp (ns69_h c) - &1 / &2) dPsi x) /\
    (!x a. x IN ns_ldom (ns69_h c) /\ ns_zvec a
           ==> ns_view (ns69_h c) (ns_lband lab) (ns_aexp (ns69_h c)) (dv:real^(3,2)finite_sum->real^1) (ns_tshift a x) =
               ns_view (ns69_h c) (ns_lband lab) (ns_aexp (ns69_h c)) dv x)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [UNDISCH_TAC `ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c) - &1 / &2) mu0 (dPsi:real^(3,2)finite_sum->real^1)`;
      UNDISCH_TAC `ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) mu (dv:real^(3,2)finite_sum->real^1)`] THEN
    REWRITE_TAC[ns_Mcls; ns_mcls] THEN DISCH_THEN(MP_TAC o SPEC `ns_lband lab` o CONJUNCT1) THEN
    ASM_REWRITE_TAC[] THEN MESON_TAC[];
    ALL_TAC] THEN
  (* local vanishing off the cut domain *)
  SUBGOAL_THEN
   `!p. p IN ns_ldom (ns69_h c) /\ ~(p IN ns_Omcut c g lab)
        ==> ?V. open V /\ p IN V /\ V SUBSET ns_ldom (ns69_h c) /\
                (!q. q IN V ==> ns_pfwi_f1x c g us Hs wpot dPsi dv lab m i q = vec 0)`
  (LABEL_TAC "van") THENL
   [GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN
     `!k. 1 <= k /\ k <= 3
          ==> ?V. open V /\ p IN V /\
                  (!q. q IN V ==> ns_vamp c g us (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
                                    lab m k q = vec 0)`
    MP_TAC THENL
     [REPEAT STRIP_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `ns_lenv c g us`; `alpha:real`;
                     `\lab. ns_vamp c g us (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k`;
                     `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] NS_PF_COV_CUT_ZERO_NEAR) THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    DISCH_THEN(fun th -> MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th) THEN MP_TAC(SPEC `3` th)) THEN
    REWRITE_TAC[ARITH] THEN
    DISCH_THEN(X_CHOOSE_THEN `V3:real^(3,2)finite_sum->bool` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `V2:real^(3,2)finite_sum->bool` STRIP_ASSUME_TAC) THEN
    DISCH_THEN(X_CHOOSE_THEN `V1:real^(3,2)finite_sum->bool` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `V1 INTER V2 INTER V3 INTER ns_ldom (ns69_h c):real^(3,2)finite_sum->bool` THEN
    ASM_SIMP_TAC[OPEN_INTER; IN_INTER] THEN CONJ_TAC THENL [SET_TAC[]; ALL_TAC] THEN
    X_GEN_TAC `q:real^(3,2)finite_sum` THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[ns_pfwi_f1x; ns_pfwi_f1; COMPLEX_VEC_0] THEN
    MATCH_MP_TAC NS_PFWI_L92_VANISH THEN
    EXISTS_TAC `V1 INTER V2 INTER V3:real^(3,2)finite_sum->bool` THEN
    ASM_SIMP_TAC[OPEN_INTER; IN_INTER] THEN
    MAP_EVERY X_GEN_TAC [`k:num`; `y:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `k = 1 \/ k = 2 \/ k = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN ASM_SIMP_TAC[GSYM COMPLEX_VEC_0];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [(* smoothness on the chart domain *)
    MATCH_MP_TAC SMOOTH_MAP_ON_LOCAL_EQ THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    ASM_CASES_TAC `(x:real^(3,2)finite_sum) IN ns_Omcut c g lab` THENL
     [MAP_EVERY EXISTS_TAC [`ns_Edom c g lab`; `\p. ns_pfwi_f1 c g us wpot dPsi dv lab m i p`] THEN
      ASM_SIMP_TAC[NS_PF_CLASSES_OPEN_EDOM; NS_PF_CLASSES_EDOM_LDOM] THEN CONJ_TAC THENL
       [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`]
                      NS_PF_COV_OMCUT_DOM) THEN
        ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
        MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_ECL_EDOM) THEN
        ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        X_GEN_TAC `y:real^(3,2)finite_sum` THEN DISCH_TAC THEN
        SUBGOAL_THEN `(y:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` ASSUME_TAC THENL
         [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_EDOM_LDOM) THEN
          ASM SET_TAC[];
          ASM_REWRITE_TAC[ns_pfwi_f1x]]];
      USE_THEN "van" (MP_TAC o SPEC `x:real^(3,2)finite_sum`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `V:real^(3,2)finite_sum->bool` STRIP_ASSUME_TAC) THEN
      MAP_EVERY EXISTS_TAC [`V:real^(3,2)finite_sum->bool`; `\q:real^(3,2)finite_sum. vec 0:complex`] THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_CONST]];
    (* periodicity *)
    REWRITE_TAC[ns_zper] THEN MAP_EVERY X_GEN_TAC [`p:real^(3,2)finite_sum`; `a:real^2`] THEN DISCH_TAC THEN
    REWRITE_TAC[ns_pfwi_f1x; NS_PF_CLASSES_TSHIFT_LDOM] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th -> is_conj(concl th) &&
       can (find_term ((=) `ns_ldom (ns69_h c)`)) (concl th))) THEN
    SUBGOAL_THEN `!x. x IN ns_ldom (ns69_h c)
                      ==> ns_pfwi_vrow (ns69_h c) (ns_lband lab) dPsi dv (ns_tshift a x) =
                          ns_pfwi_vrow (ns69_h c) (ns_lband lab) dPsi dv x` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PFWI_VROW_SHIFT THEN
      EXISTS_TAC `ns_ldom (ns69_h c)` THEN ASM_SIMP_TAC[NS_PF_CLASSES_TSHIFT_LDOM];
      ALL_TAC] THEN
    REWRITE_TAC[ns_pfwi_f1] THEN MATCH_MP_TAC NS_PFWI_L92_TRANSFER THEN ASM_SIMP_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN
      USE_THEN "zc" (fun th -> MP_TAC(CONJUNCT1(MATCH_MP th (CONJ (ASSUME `1 <= k`) (ASSUME `k <= 3`))))) THEN
      REWRITE_TAC[ns_zper] THEN ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`ns69_h c`; `ns_lband lab`;
                     `ns_vamp c g us (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i`;
                     `p:real^(3,2)finite_sum`; `a:real^2`] NS_PF_COV_OPS_ZPER) THEN
      USE_THEN "zc" (fun th -> MP_TAC(CONJUNCT1(MATCH_MP th (CONJ (ASSUME `1 <= i`) (ASSUME `i <= 3`))))) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`ns69_h c`; `ns_lband lab`;
                     `ns_vamp c g us (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i`;
                     `p:real^(3,2)finite_sum`; `a:real^2`] NS_PF_COV_OPS_ZPER) THEN
      USE_THEN "zc" (fun th -> MP_TAC(CONJUNCT1(MATCH_MP th (CONJ (ASSUME `1 <= i`) (ASSUME `i <= 3`))))) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`ns69_h c`; `ns_lband lab`; `ns_ldom (ns69_h c)`;
                     `\x. lift(ns_pfwi_vrow (ns69_h c) (ns_lband lab) dPsi dv x$i)`;
                     `a:real^2`; `p:real^(3,2)finite_sum`] NS_PFWI_SHIFT_COPS) THEN
      ASM_SIMP_TAC[NS_PF_CLASSES_TSHIFT_LDOM];
      MP_TAC(ISPECL [`ns69_h c`; `ns_lband lab`; `ns_ldom (ns69_h c)`;
                     `\x. lift(ns_pfwi_vrow (ns69_h c) (ns_lband lab) dPsi dv x$i)`;
                     `a:real^2`; `p:real^(3,2)finite_sum`] NS_PFWI_SHIFT_COPS) THEN
      ASM_SIMP_TAC[NS_PF_CLASSES_TSHIFT_LDOM];
      ASM_SIMP_TAC[NS_PF_COV_LNORM_SHIFT];
      REWRITE_TAC[ns_tshift; FSTCART_PASTECART]];
    (* vanishing off the cut domain *)
    X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN
    ASM_CASES_TAC `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THENL
     [USE_THEN "van" (MP_TAC o SPEC `p:real^(3,2)finite_sum`) THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      DISCH_THEN(X_CHOOSE_THEN `V:real^(3,2)finite_sum->bool` STRIP_ASSUME_TAC) THEN ASM_SIMP_TAC[];
      ASM_REWRITE_TAC[ns_pfwi_f1x; COMPLEX_VEC_0]];
    (* descent *)
    REWRITE_TAC[ns_cdesc] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `p:real^(3,2)finite_sum`; `k:real^2`] THEN STRIP_TAC THEN
    REWRITE_TAC[ns_pfwi_f1x; NS_PF_CLASSES_TSHIFT_LDOM] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o check (fun th -> is_conj(concl th) &&
       can (find_term ((=) `ns_ldom (ns69_h c)`)) (concl th))) THEN
    ABBREV_TAC `s = ns_Jipow (ns_clev (ns69_h c) n - ns_clev (ns69_h c) (ns_lband lab)) k` THEN
    ABBREV_TAC `O = ns_ldom (ns69_h c) INTER
                    {q:real^(3,2)finite_sum | ns_chart (ns69_h c) n (ns_unchart (ns69_h c) (ns_lband lab) (fstcart q))
                                              IN ns_cdom (ns69_h c)}` THEN
    SUBGOAL_THEN `open (O:real^(3,2)finite_sum->bool) /\ (p:real^(3,2)finite_sum) IN O /\
                  (!x. x IN O ==> ns_tshift s x IN O)` STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "O" THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC OPEN_INTER THEN ASM_SIMP_TAC[NS_PF_COV_CDESC_OPEN];
        ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM];
        REWRITE_TAC[IN_INTER; IN_ELIM_THM; NS_PF_CLASSES_TSHIFT_LDOM] THEN
        REWRITE_TAC[ns_tshift; FSTCART_PASTECART]];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN O
                      ==> ns_view (ns69_h c) (ns_lband lab) (ns_aexp (ns69_h c) - &1 / &2) (dPsi:real^(3,2)finite_sum->real^1) (ns_tshift s x) =
                          ns_view (ns69_h c) (ns_lband lab) (ns_aexp (ns69_h c) - &1 / &2) dPsi x /\
                          ns_view (ns69_h c) (ns_lband lab) (ns_aexp (ns69_h c)) (dv:real^(3,2)finite_sum->real^1) (ns_tshift s x) =
                          ns_view (ns69_h c) (ns_lband lab) (ns_aexp (ns69_h c)) dv x`
    ASSUME_TAC THENL
     [X_GEN_TAC `x:real^(3,2)finite_sum` THEN EXPAND_TAC "O" THEN EXPAND_TAC "s" THEN
      REWRITE_TAC[IN_INTER; IN_ELIM_THM] THEN STRIP_TAC THEN CONJ_TAC THEN
      MATCH_MP_TAC NS_PFWI_VIEW_DECK THENL
       [MAP_EVERY EXISTS_TAC [`ns69g_n0 g`; `mu0:real`]; MAP_EVERY EXISTS_TAC [`ns69g_n0 g`; `mu:real`]] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `!x. x IN O
                      ==> ns_pfwi_vrow (ns69_h c) (ns_lband lab) dPsi dv (ns_tshift s x) =
                          ns_pfwi_vrow (ns69_h c) (ns_lband lab) dPsi dv x` ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PFWI_VROW_SHIFT THEN
      EXISTS_TAC `O:real^(3,2)finite_sum->bool` THEN ASM_SIMP_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[ns_pfwi_f1] THEN MATCH_MP_TAC NS_PFWI_L92_TRANSFER THEN ASM_SIMP_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN REWRITE_TAC[] THEN EXPAND_TAC "s" THEN
      USE_THEN "zc" (fun th -> MP_TAC(CONJUNCT2(MATCH_MP th (CONJ (ASSUME `1 <= k'`) (ASSUME `k' <= 3`))))) THEN
      REWRITE_TAC[ns_cdesc] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`c:ns69ctx`; `lab:num#(int#int#int)#bool`; `ns69_h c`; `ns_lband lab`;
                     `ns_vamp c g us (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i`]
                    NS_PF_COV_OPS_CDESC) THEN
      USE_THEN "zc" (fun th -> MP_TAC(CONJUNCT2(MATCH_MP th (CONJ (ASSUME `1 <= i`) (ASSUME `i <= 3`))))) THEN
      ASM_SIMP_TAC[] THEN REWRITE_TAC[ns_cdesc] THEN
      DISCH_THEN(MP_TAC o SPECL [`n:num`; `p:real^(3,2)finite_sum`; `k:real^2`] o CONJUNCT1 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`c:ns69ctx`; `lab:num#(int#int#int)#bool`; `ns69_h c`; `ns_lband lab`;
                     `ns_vamp c g us (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m i`]
                    NS_PF_COV_OPS_CDESC) THEN
      USE_THEN "zc" (fun th -> MP_TAC(CONJUNCT2(MATCH_MP th (CONJ (ASSUME `1 <= i`) (ASSUME `i <= 3`))))) THEN
      ASM_SIMP_TAC[] THEN REWRITE_TAC[ns_cdesc] THEN
      DISCH_THEN(MP_TAC o SPECL [`n:num`; `p:real^(3,2)finite_sum`; `k:real^2`] o CONJUNCT1) THEN
      ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`ns69_h c`; `ns_lband lab`; `O:real^(3,2)finite_sum->bool`;
                     `\x. lift(ns_pfwi_vrow (ns69_h c) (ns_lband lab) dPsi dv x$i)`;
                     `s:real^2`; `p:real^(3,2)finite_sum`] NS_PFWI_SHIFT_COPS) THEN
      ASM_SIMP_TAC[];
      MP_TAC(ISPECL [`ns69_h c`; `ns_lband lab`; `O:real^(3,2)finite_sum->bool`;
                     `\x. lift(ns_pfwi_vrow (ns69_h c) (ns_lband lab) dPsi dv x$i)`;
                     `s:real^2`; `p:real^(3,2)finite_sum`] NS_PFWI_SHIFT_COPS) THEN
      ASM_SIMP_TAC[];
      EXPAND_TAC "s" THEN MATCH_MP_TAC NS_PF_COV_LNORM_DECK THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[ns_tshift; FSTCART_PASTECART]]]);;

print_string "NS_PFWI_F11A_LOADED\n";;

(* The cut class of the F1 amplitudes at a fixed geometry.                   *)
let NS_PFWI_F1_CUTCLS = prove
 (`!(c:ns69ctx) (g:ns69geo) us c0 Cl alpha mu mu0 (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1) (m:int) i.
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ 8 <= ns69g_n0 g /\
     ns_pf_cov_nctx c g us c0 /\ (!lab. lab IN ns_labels c g ==> abs(ns_lp c g us lab) <= Cl) /\
     ns_pfwi_f1hyp c g us alpha mu mu0 Hs wpot dPsi dv /\ m IN Hs /\ 1 <= i /\ i <= 3
     ==> ns_wcls_cut c g (ns_lenv c g us) (alpha + mu - &1 / &2)
           (\lab. ns_pfwi_f1x c g us Hs wpot dPsi dv lab m i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL [ASM_MESON_TAC[ns_slot_system]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_pfwi_tctx c g us c0 Cl alpha mu
      (\lab k. ns_vamp c g us (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k)
      (\n. ns_pfwi_vrow (ns69_h c) n dPsi dv)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pfwi_f1hyp c g us alpha mu mu0 Hs wpot dPsi dv` THEN
    REWRITE_TAC[ns_pfwi_f1hyp; ns_pfwi_tctx] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ns_pfwi_vrow; VECTOR_3; LIFT_DROP; ETA_AX] THEN ASM_SIMP_TAC[] THEN
    UNDISCH_TAC `ns_Mcls c (ns69g_n0 g) (ns_aexp (ns69_h c)) mu (dv:real^(3,2)finite_sum->real^1)` THEN
    REWRITE_TAC[ns_Mcls; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `c0:real`; `Cl:real`; `alpha:real`; `mu:real`; `m:int`;
                 `\lab k. ns_vamp c g us (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex) lab m k`;
                 `\n. ns_pfwi_vrow (ns69_h c) n dPsi dv`; `i:num`] NS_PFWI_L92_WCLS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o BETA_RULE) THEN
  SUBGOAL_THEN `ns_wcls c g (ns_lenv c g us) (alpha + mu - &1 / &2)
                  (\lab p. ns_pfwi_f1 c g us wpot dPsi dv lab m i p)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_pfwi_f1]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_wcls c g (ns_lenv c g us) (alpha + mu - &1 / &2)
                  (\lab. ns_pfwi_f1x c g us Hs wpot dPsi dv lab m i)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_WC_WCLS_EQ THEN
    EXISTS_TAC `\lab p. ns_pfwi_f1 c g us wpot dPsi dv lab m i p` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` ASSUME_TAC THENL
     [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_CLASSES_EDOM_LDOM) THEN
      ASM SET_TAC[];
      ASM_REWRITE_TAC[ns_pfwi_f1x]];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o BETA_RULE o MATCH_MP NS_PF_COV_WCLS_ACCESS o
    check (fun th -> can (find_term ((=) `ns_pfwi_f1 c g us wpot dPsi dv`)) (concl th))) THEN
  SUBGOAL_THEN
   `!lab. lab IN ns_labels c g
          ==> smooth_map_on (ns_ldom (ns69_h c)) (ns_pfwi_f1x c g us Hs wpot dPsi dv lab m i) /\
              ns_zper (ns_pfwi_f1x c g us Hs wpot dPsi dv lab m i) /\
              (!p. ~(p IN ns_Omcut c g lab) /\ (!k. ns_zvec k ==> ~(ns_tshift k p IN ns_Omcut c g lab))
                   ==> ns_pfwi_f1x c g us Hs wpot dPsi dv lab m i p = vec 0) /\
              ns_cdesc c lab (ns_pfwi_f1x c g us Hs wpot dPsi dv lab m i)`
  ASSUME_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN MATCH_MP_TAC NS_PFWI_F1_CUTPROPS THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `mu:real`; `mu0:real`] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_wcls_cut] THEN ASM_SIMP_TAC[]);;

print_string "NS_PFWI_F11_LOADED\n";;

(* ========================================================================= *)
(* Fragment f2: the skeleton of F1.  NS_PFWI_F1_CLASS (the amplitude class, *)
(* eventually in n0), NS_PFWI_F1_CONJ (conjugate symmetry) and              *)
(* NS_PFWI_F1_EXACT (the interaction is exactly the wave field of the       *)
(* amplitudes on the local domain) give NS_PF_WAVE_MEANINT.                 *)
(* ========================================================================= *)

(* B: the class of the amplitudes (NS_PFWI_F1_CUTCLS, with the normal       *)
(* context and the label constant bound, both eventual in n0).               *)
let NS_PFWI_F1_CLASS = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
    ns69_setup c g us
    ==> ns_eventually_g g
         (\g'. !alpha mu mu0 (Hs:int->bool)
                (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
                (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1).
                 ns_pfwi_f1hyp c g' us alpha mu mu0 Hs wpot dPsi dv
                 ==> !m i. m IN Hs /\ 1 <= i /\ i <= 3
                           ==> ns_wcls_cut c g' (ns_lenv c g' us) (alpha + mu - &1 / &2)
                                 (\lab. ns_pfwi_f1x c g' us Hs wpot dPsi dv lab m i))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_COV_NCTX_EVENTUALLY) THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_PHASE_LABEL_CONST_BOUNDS) THEN
  REWRITE_TAC[ns_eventually_g] THEN
  DISCH_THEN(X_CHOOSE_TAC `N1:num`) THEN DISCH_THEN(X_CHOOSE_TAC `N2:num`) THEN
  EXISTS_TAC `N1 + N2 + ns69g_n0 g + 8` THEN X_GEN_TAC `n1:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n1:num`) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n1:num`) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `g' = ns69g_with_n0 g n1` THEN
  DISCH_THEN(X_CHOOSE_TAC `Cl:real`) THEN DISCH_THEN(X_CHOOSE_TAC `c0:real`) THEN
  SUBGOAL_THEN `ns69_setup c g' us /\ ns69g_n0 g' = n1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "g'" THEN REWRITE_TAC[NS_PF_LABELS_WITH_N0; ns69_setup] THEN
    UNDISCH_TAC `ns69_setup c g us` THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
    REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MATCH_MP_TAC NS_PF_LABELS_GEO_BASE_MONO; MATCH_MP_TAC NS_PF_LABELS_SLOT_MONO] THEN
    CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns69_fixed c /\ ns_geo_base c g' /\ ns_slot_system c g' /\ 8 <= ns69g_n0 g'`
  STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `ns69_setup c g' us` THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PFWI_F1_CUTCLS THEN
  MAP_EVERY EXISTS_TAC [`c0:real`; `Cl:real`; `mu0:real`] THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o check (fun th -> is_forall(concl th) &&
     can (find_term ((=) `ns_lx0`)) (concl th))) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* D: the exact identity (NS_PFWI_F1REM_OFF off the axis, NS_PFWI_F1REM_AXIS *)
(* on it).                                                                    *)
let NS_PFWI_F1_EXACT = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha mu mu0 (Hs:int->bool)
    (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
    (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1).
     ns69_setup c g us /\ 8 <= ns69g_n0 g /\ ns_pfwi_f1hyp c g us alpha mu mu0 Hs wpot dPsi dv
     ==> !z. z IN ns_local_domain (ns69_h c) (ns_bQ (ns69g_n0 g) / &2)
             ==> ns_pfwi_f1rem c g us Hs wpot dPsi dv z = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  ASM_CASES_TAC `ns_rr2 (z:real^(3,1)finite_sum) = &0` THENL
   [MATCH_MP_TAC NS_PFWI_F1REM_AXIS THEN MAP_EVERY EXISTS_TAC [`alpha:real`; `mu:real`; `mu0:real`] THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ns69_setup];
    MATCH_MP_TAC NS_PFWI_F1REM_OFF THEN MAP_EVERY EXISTS_TAC [`alpha:real`; `mu:real`; `mu0:real`] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPEC `z:real^(3,1)finite_sum` NS_PF_SB_RR2_POS) THEN ASM_REAL_ARITH_TAC]);;

(* F1: NS_PF_WAVE_MEANINT.                                                   *)
let NS_PF_WAVE_MEANINT = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
    ns69_setup c g us
    ==> ns_eventually_g g
         (\g'. !alpha mu mu0 (Hs:int->bool)
                (wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex)
                (dPsi:real^(3,2)finite_sum->real^1) (dv:real^(3,2)finite_sum->real^1).
                 FINITE Hs /\ ~(&0 IN Hs) /\ (!m. m IN Hs ==> --m IN Hs) /\
                 (!m i. m IN Hs /\ 1 <= i /\ i <= 3
                        ==> ns_wcls_cut c g' (ns_lenv c g' us) (alpha + &1 / &2) (\lab. wpot lab m i) /\
                            ns_wcls_cut c g' (ns_lenv c g' us) alpha (\lab. ns_vamp c g' us wpot lab m i)) /\
                 (!lab m i p. wpot lab (--m) i p = cnj(wpot lab m i p)) /\
                 ns_Mcls c (ns69g_n0 g') (ns_aexp (ns69_h c) - &1 / &2) mu0 dPsi /\
                 ns_Mcls c (ns69g_n0 g') (ns_aexp (ns69_h c)) mu dv /\
                 ns_mcls c (ns69g_n0 g') (mu + &1)
                   (\n p. lift(--drop(ns_cop_z (ns69_h c) n
                                        (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p))) /\
                 ns_mcls c (ns69g_n0 g') mu
                   (\n p. lift(drop(ns_cop_r (ns69_h c) n
                                      (ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi) p) +
                               drop(ns_view (ns69_h c) n (ns_aexp (ns69_h c) - &1 / &2) dPsi p) /
                               (fstcart p)$1)) /\
                 (!p. (fstcart p)$1 = &0 ==> dPsi p = vec 0 /\ dv p = vec 0)
                 ==> let h = ns69_h c in
                     let W = ns_gcurl h (ns_wave_pot c g' us Hs wpot) in
                     let V = \z y. ns_gcurl h (\z y. drop(dPsi(pastecart (ns_mer z) y)) % ns_eth (fstcart z)) z y +
                                   drop(dv(pastecart (ns_mer z) y)) % ns_eth (fstcart z) in
                     ?f':num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex.
                       (!m i. m IN Hs /\ 1 <= i /\ i <= 3
                              ==> ns_wcls_cut c g' (ns_lenv c g' us) (alpha + mu - &1 / &2)
                                    (\lab. f' lab m i)) /\
                       (!lab m i p. f' lab (--m) i p = cnj(f' lab m i p)) /\
                       (!l N. ALL (\i. 1 <= i /\ i <= 4) l
                              ==> ?C. !z. z IN ns_local_domain h (ns_bQ (ns69g_n0 g') / &2)
                                          ==> norm(iterated_partial l
                                                (ns_phys h (\z y. vsum(1..3) (\j. W z y$j % ns_gpartial h j V z y) +
                                                                 vsum(1..3) (\j. V z y$j % ns_gpartial h j W z y) -
                                                                 ns_wave_field c g' us Hs (&2 * ns_aexp h + &1 / &2) f' z y))
                                                z)
                                              <= C * ns_qq h z pow N) /\
                       smooth_map_on (ns_local_domain h (ns_bQ (ns69g_n0 g') / &2))
                                     (ns_phys h (\z y. vsum(1..3) (\j. W z y$j % ns_gpartial h j V z y) +
                                                                 vsum(1..3) (\j. V z y$j % ns_gpartial h j W z y) -
                                                                 ns_wave_field c g' us Hs (&2 * ns_aexp h + &1 / &2) f' z y)))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PFWI_F1_CLASS) THEN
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
  SUBGOAL_THEN `ns_pfwi_f1hyp c g' us alpha mu mu0 Hs wpot dPsi dv` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_pfwi_f1hyp]; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  EXISTS_TAC `\lab m i p. ns_pfwi_f1x c g' us Hs wpot dPsi dv lab m i p` THEN
  REWRITE_TAC[] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g':ns69geo`; `us:real`; `alpha:real`; `mu:real`; `mu0:real`;
                `Hs:int->bool`; `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `dPsi:real^(3,2)finite_sum->real^1`; `dv:real^(3,2)finite_sum->real^1`] NS_PFWI_F1_EXACT) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_pfwi_f1rem] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns_bQ (ns69g_n0 g') / &2`;
                 `ns_phys (ns69_h c)
                    (\z y. vsum(1..3) (\j. ns_gcurl (ns69_h c) (ns_wave_pot c g' us Hs wpot) z y$j %
                                           ns_gpartial (ns69_h c) j
                                             (\z y. ns_gcurl (ns69_h c)
                                                      (\z y. drop(dPsi(pastecart (ns_mer z) y)) % ns_eth (fstcart z)) z y +
                                                    drop(dv(pastecart (ns_mer z) y)) % ns_eth (fstcart z)) z y) +
                           vsum(1..3) (\j. ((\z y. ns_gcurl (ns69_h c)
                                                      (\z y. drop(dPsi(pastecart (ns_mer z) y)) % ns_eth (fstcart z)) z y +
                                                    drop(dv(pastecart (ns_mer z) y)) % ns_eth (fstcart z)) z y)$j %
                                           ns_gpartial (ns69_h c) j (ns_gcurl (ns69_h c) (ns_wave_pot c g' us Hs wpot)) z y) -
                           ns_wave_field c g' us Hs (&2 * ns_aexp (ns69_h c) + &1 / &2)
                             (\lab m i p. ns_pfwi_f1x c g' us Hs wpot dPsi dv lab m i p) z y)`]
                NS_PFWI_ZERO_FLAT) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_SB_FIXED_H) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[];
    ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [USE_THEN "cls" (fun th -> MP_TAC(MP (SPECL [`alpha:real`; `mu:real`; `mu0:real`; `Hs:int->bool`;
                                    `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                                    `dPsi:real^(3,2)finite_sum->real^1`; `dv:real^(3,2)finite_sum->real^1`] th)
                                    (ASSUME `ns_pfwi_f1hyp c g' us alpha mu mu0 Hs wpot dPsi dv`))) THEN
    REWRITE_TAC[ETA_AX] THEN DISCH_THEN ACCEPT_TAC;
    MATCH_MP_TAC NS_PFWI_F1_CONJ THEN
    MAP_EVERY EXISTS_TAC [`alpha:real`; `mu:real`; `mu0:real`] THEN ASM_REWRITE_TAC[]]);;

