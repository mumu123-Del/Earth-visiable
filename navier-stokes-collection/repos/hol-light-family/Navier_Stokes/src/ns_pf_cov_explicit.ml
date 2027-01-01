(* ========================================================================= *)
(* File ns_pf_cov_explicit.ml: the explicit Proposition 7.5                  *)
(* (NS_PF_COV_PROP_7_5_EXPLICIT, with the hypothesis 0 < c1): for the strong *)
(* homogeneous pulses th, the covariance matrices H = [C(b+) | C(b-)]        *)
(* satisfy ns_covmat_ok and the primary amplitudes w0 satisfy ns_primary.    *)
(* The analytic core (H nondegenerate with Cramer bounds on sbox(2)) is      *)
(* NS_PF_COV_H_SBOX2 of ns_pf_cov_hsbox.ml; the envelope and bhat layers are *)
(* ns_pf_cov_env.ml and ns_pf_cov_bhat.ml.                                   *)
(*                                                                           *)
(* Fragment e0: the domain of covmat_ok lies in the sbox(2) domain D, and   *)
(* ns_pf_cov_sbox2_ok implies ns_covmat_ok.                                  *)
(* ========================================================================= *)

needs "src/ns_pf_cov_env.ml";;
needs "src/ns_pf_cov_bhat.ml";;
needs "src/ns_pf_cov_hsbox.ml";;

prioritize_real();;

type_invention_error := true;;

(* Where the slow cutoff does not vanish.                                    *)
let NS_PF_CX_LCUT_SUPPORT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (x:real^3).
     ns_geo_base c g /\ ~(ns_lcut c g lab x = &0)
     ==> x IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
         &1 / &2 <= ns_qs (ns69_h c) x /\ ns_qs (ns69_h c) x <= &2`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_lcut; REAL_ENTIRE; DE_MORGAN_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_slow_partition (ns69g_sm g) /\ ns_dyadic_profile (ns69g_chi g)` MP_TAC THENL
   [UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base]; ALL_TAC] THEN
  REWRITE_TAC[ns_slow_partition; ns_dyadic_profile] THEN STRIP_TAC THEN CONJ_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term (fun t -> t = `ns_sbox`)) (concl th))) THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> can (find_term (fun t -> t = `&1 / &2`)) (concl th) &&
                                                 can (find_term (fun t -> t = `ns69g_chi g`)) (concl th))) THEN
    ASM_REWRITE_TAC[]]);;

(* The domain of covmat_ok lies in the sbox(2) label domain.                 *)
let NS_PF_CX_DOM_D = prove
 (`!(c:ns69ctx) (g:ns69geo) n a (p:real^(3,2)finite_sum).
     ns_geo_base c g /\ ns69g_n0 g <= n /\ p IN ns_cshell c /\
     ~(ns_lcut c g (n,a,T) (fstcart p) = &0)
     ==> (n,a,T) IN ns_labels c g /\ fstcart p IN ns_sbox (&2) n a`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `(n,a,T):num#(int#int#int)#bool`;
                `fstcart(p:real^(3,2)finite_sum)`] NS_PF_CX_LCUT_SUPPORT) THEN
  ASM_REWRITE_TAC[ns_lband; ns_lbox] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_labels; IN_ELIM_THM; ns_lband; ns_lbox] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[GSYM MEMBER_NOT_EMPTY; IN_INTER] THEN EXISTS_TAC `fstcart(p:real^(3,2)finite_sum)` THEN
  ASM_REWRITE_TAC[ns_active; IN_ELIM_THM] THEN
  UNDISCH_TAC `(p:real^(3,2)finite_sum) IN ns_cshell c` THEN
  REWRITE_TAC[ns_cshell; ns_shell; ns_cdom; IN_ELIM_THM] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_REAL_ARITH_TAC);;

(* ns_pf_cov_sbox2_ok implies ns_covmat_ok.                                  *)
let NS_PF_CX_COVMAT = prove
 (`!(c:ns69ctx) (g:ns69geo) (Hm:num->int#int#int->real^(3,2)finite_sum->real^2^2).
     ns_geo_base c g /\ ns_pf_cov_sbox2_ok c g Hm ==> ns_covmat_ok c g Hm`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_cov_sbox2_ok; ns_covmat_ok] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (X_CHOOSE_TAC `U:num->int#int#int->real^(3,2)finite_sum->bool`)
    (CONJUNCTS_THEN2 (X_CHOOSE_THEN `c2:real` (X_CHOOSE_THEN `C2:real` STRIP_ASSUME_TAC))
     (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))) THEN
  SUBGOAL_THEN
   `!na (p:real^(3,2)finite_sum).
      p IN {p | ns69g_n0 g <= FST na /\ p IN ns_cshell c /\
                ~(ns_lcut c g (FST na,SND na,T) (fstcart p) = &0)}
      ==> p IN {p | (FST na,SND na,T) IN ns_labels c g /\ p IN ns_cshell c /\
                    fstcart p IN ns_sbox (&2) (FST na) (SND na)}`
  (LABEL_TAC "sub") THENL
   [REWRITE_TAC[IN_ELIM_THM] THEN
    MAP_EVERY X_GEN_TAC [`na:num#(int#int#int)`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_CX_DOM_D THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`c2:real`; `C2:real`] THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `a:int#int#int`; `p:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
    USE_THEN "sub" (MP_TAC o SPECL [`(n,a):num#(int#int#int)`; `p:real^(3,2)finite_sum`]) THEN
    REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    SUBGOAL_THEN `(p:real^(3,2)finite_sum) IN U (n:num) (a:int#int#int)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `a:int#int#int`] o
        check (fun th -> can (find_term (fun t -> t = `U:num->int#int#int->real^(3,2)finite_sum->bool`)) (concl th))) THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `a:int#int#int`] o
        check (fun th -> can (find_term (fun t -> t = `U:num->int#int#int->real^(3,2)finite_sum->bool`)) (concl th))) THEN
      ASM_MESON_TAC[];
      FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `a:int#int#int`; `p:real^(3,2)finite_sum`] o
        check (fun th -> can (find_term (fun t -> t = `c2:real`)) (concl th) && is_forall(concl th))) THEN
      ASM_SIMP_TAC[]];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_COV_WB_SUBSET THEN
    EXISTS_TAC `\na:num#(int#int#int). {p:real^(3,2)finite_sum | (FST na,SND na,T) IN ns_labels c g /\
                                          p IN ns_cshell c /\ fstcart p IN ns_sbox (&2) (FST na) (SND na)}` THEN
    ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN USE_THEN "sub" (fun th -> REWRITE_TAC[th]);
    EXISTS_TAC `c2:real` THEN ASM_REWRITE_TAC[] THEN
    MAP_EVERY X_GEN_TAC [`n:num`; `a:int#int#int`; `p:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
    USE_THEN "sub" (MP_TAC o SPECL [`(n,a):num#(int#int#int)`; `p:real^(3,2)finite_sum`]) THEN
    REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL [FIRST_ASSUM ACCEPT_TAC; DISCH_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `a:int#int#int`; `p:real^(3,2)finite_sum`] o
      check (fun th -> can (find_term (fun t -> t = `c2:real`)) (concl th) && is_forall(concl th))) THEN
    ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_PF_COV_WB_SUBSET THEN
    EXISTS_TAC `\na:num#(int#int#int). {p:real^(3,2)finite_sum | (FST na,SND na,T) IN ns_labels c g /\
                                          p IN ns_cshell c /\ fstcart p IN ns_sbox (&2) (FST na) (SND na)}` THEN
    ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN USE_THEN "sub" (fun th -> REWRITE_TAC[th])]);;

print_string "NS_PF_CX_E0_LOADED\n";;

(* ========================================================================= *)
(* Fragment e1: the primary amplitude A = sqrt(eps)/2 eta sqrt(y_s) bhat_i  *)
(* of w0 on the open shell, with y = H^-1 T0star (Cramer) and s the sign    *)
(* of the label; A is smooth on the shell: near sbox(2) the Cramer weights  *)
(* are positive (open set U of ns_pf_cov_sbox2_ok), and off sbox(2) the     *)
(* slow cutoff vanishes on an open set.                                     *)
(* ========================================================================= *)

let ns_pf_cx_y = new_definition
 `ns_pf_cx_y (c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
             (lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum) =
    ns_cramer (ns_pf_cov_H c g th (ns_lband lab) (ns_lbox lab) p)
              (ns_T0star c (fstcart p))$(if SND(SND lab) then 1 else 2)`;;

let ns_pf_cx_A = new_definition
 `ns_pf_cx_A (c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
             (lab:num#(int#int#int)#bool) i (p:real^(3,2)finite_sum) =
    sqrt(ns_beps (ns69_h c) (ns_lband lab)) / &2 *
    ns_lcut c g (ns_lband lab,ns_lbox lab,T) (fstcart p) *
    sqrt(ns_pf_cx_y c g th lab p) * ns_pf_cov_bhat c g th lab p$i`;;

let NS_PF_CX_W0_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab i.
     ns_pf_cov_w0 c g th lab (&1) i =
     (\p. if p IN ns_cshell c then Cx(ns_pf_cx_A c g th lab i p) else Cx(&0))`,
  REWRITE_TAC[FUN_EQ_THM; ns_pf_cov_w0; ns_pf_cx_A; ns_pf_cx_y]);;

(* Products and quotients of smooth real functions.                          *)
let NS_PF_CX_SM_MUL = prove
 (`!U (f:real^M->real) h.
     open U /\ smooth_map_on U (\x. lift(f x)) /\ smooth_map_on U (\x. lift(h x))
     ==> smooth_map_on U (\x. lift(f x * h x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`U:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(h x)`]
    SMOOTH_MAP_ON_LIFT_MUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_PF_CX_SM_SUB = prove
 (`!U (f:real^M->real) h.
     open U /\ smooth_map_on U (\x. lift(f x)) /\ smooth_map_on U (\x. lift(h x))
     ==> smooth_map_on U (\x. lift(f x - h x))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_SUB] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN THEN ASM_REWRITE_TAC[]);;

let NS_PF_CX_SM_DIV = prove
 (`!U (f:real^M->real) h.
     open U /\ smooth_map_on U (\x. lift(f x)) /\ smooth_map_on U (\x. lift(h x)) /\
     (!x. x IN U ==> ~(h x = &0))
     ==> smooth_map_on U (\x. lift(f x / h x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`U:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(h x)`]
    SMOOTH_MAP_ON_LIFT_DIV) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

(* The Cramer weights are smooth where the determinant does not vanish.     *)
let NS_PF_CX_CRAMER_SMOOTH = prove
 (`!U (Hf:real^M->real^2^2) (Tf:real^M->real^2) k.
     open U /\ (!i j. smooth_map_on U (\x. lift(Hf x$i$j))) /\
     (!k. smooth_map_on U (\x. lift(Tf x$k))) /\
     (!x. x IN U ==> ~(ns_det2(Hf x) = &0)) /\ (k = 1 \/ k = 2)
     ==> smooth_map_on U (\x. lift(ns_cramer (Hf x) (Tf x)$k))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))) THEN
  SUBGOAL_THEN `smooth_map_on U (\x:real^M. lift(ns_det2(Hf x)))` ASSUME_TAC THENL
   [REWRITE_TAC[ns_det2] THEN MATCH_MP_TAC NS_PF_CX_SM_SUB THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC NS_PF_CX_SM_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC) THEN REWRITE_TAC[ns_cramer; VECTOR_2] THEN
  MATCH_MP_TAC NS_PF_CX_SM_DIV THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_PF_CX_SM_SUB THEN ASM_REWRITE_TAC[] THEN
  CONJ_TAC THEN MATCH_MP_TAC NS_PF_CX_SM_MUL THEN ASM_REWRITE_TAC[]);;

(* Open sets: the preimage of an open set of the slow variable.             *)
let NS_PF_CX_OPEN_FST = prove
 (`!u:real^3->bool. open u ==> open {p:real^(3,2)finite_sum | fstcart p IN u}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  ASM_SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART]);;

(* Off sbox(2) the amplitude vanishes.                                        *)
let NS_PF_CX_A_OFF = prove
 (`!(c:ns69ctx) (g:ns69geo) th lab i (p:real^(3,2)finite_sum).
     ns_geo_base c g /\ ~(fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab))
     ==> ns_pf_cx_A c g th lab i p = &0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_cx_A] THEN
  SUBGOAL_THEN `ns_lcut c g (ns_lband lab,ns_lbox lab,T) (fstcart(p:real^(3,2)finite_sum)) = &0`
    (fun th -> REWRITE_TAC[th; REAL_MUL_LZERO; REAL_MUL_RZERO]) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `(ns_lband lab,ns_lbox lab,T):num#(int#int#int)#bool`;
                `fstcart(p:real^(3,2)finite_sum)`] NS_PF_CX_LCUT_SUPPORT) THEN
  ASM_REWRITE_TAC[ns_lband; ns_lbox] THEN
  UNDISCH_TAC `~(fstcart(p:real^(3,2)finite_sum) IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab))` THEN
  REWRITE_TAC[ns_lband; ns_lbox] THEN MESON_TAC[]);;

(* Off the closed rectangle the amplitude vanishes.                           *)
let NS_PF_CX_A_OFF_RECT = prove
 (`!(c:ns69ctx) (g:ns69geo) th lab i (p:real^(3,2)finite_sum).
     ~(sndcart p IN ns_rect c g (ns69g_r0 g) lab) ==> ns_pf_cx_A c g th lab i p = &0`,
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ns_pf_cx_A; ns_pf_cov_bhat; VEC_COMPONENT; REAL_MUL_RZERO]);;

(* The data of ns_pf_cov_sbox2_ok that the amplitude needs, label form.      *)
let ns_pf_cx_hok = new_definition
 `ns_pf_cx_hok (c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
               (U:num->int#int#int->real^(3,2)finite_sum->bool) <=>
    (!n a i j. smooth_map_on (ns_cshell c) (\p. lift(ns_pf_cov_H c g th n a p$i$j))) /\
    (!n a. open (U n a) /\
           {p | (n,a,T) IN ns_labels c g /\ p IN ns_cshell c /\ fstcart p IN ns_sbox (&2) n a}
             SUBSET U n a /\ U n a SUBSET ns_cshell c /\
           !p. p IN U n a ==> ~(ns_det2 (ns_pf_cov_H c g th n a p) = &0) /\
                              ns_strict_cone (ns_pf_cov_H c g th n a p) (ns_T0star c (fstcart p)))`;;

(* The amplitude is smooth on the open shell.                                *)
let NS_PF_CX_A_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    U lab i.
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us C c1 th /\ ns_pf_cx_hok c g th U /\
     lab IN ns_labels c g
     ==> smooth_map_on (ns_cshell c) (\p. lift(ns_pf_cx_A c g th lab i p))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns69_setup; ns_pf_cx_hok] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_COV_OPEN_CSHELL) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_COV_T0_SHELL_FACTS) THEN
  SUBGOAL_THEN `(ns_lband lab,ns_lbox lab,T) IN ns_labels c g` ASSUME_TAC THENL
   [UNDISCH_TAC `lab IN ns_labels c g` THEN REWRITE_TAC[ns_labels; IN_ELIM_THM; ns_lband; ns_lbox];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_ldom (ns69_h c)) (ns_pf_cov_bhat c g th lab)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CE_BHAT_SMOOTH THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ns_pf_cov_hpulse c g us C c1 th` THEN REWRITE_TAC[ns_pf_cov_hpulse] THEN
    DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o CONJUNCT1) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CE_SMOOTH_LOCAL THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:real^(3,2)finite_sum` THEN DISCH_TAC THEN
  ASM_CASES_TAC `fstcart(x:real^(3,2)finite_sum) IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab)` THENL
   [EXISTS_TAC `(U:num->int#int#int->real^(3,2)finite_sum->bool) (ns_lband lab) (ns_lbox lab)` THEN
    FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPECL [`ns_lband lab`; `ns_lbox lab`] o
      check (fun th -> can (find_term (fun t -> t = `U:num->int#int#int->real^(3,2)finite_sum->bool`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
        check (fun th -> can (find_term (fun t -> t = `ns_sbox`)) (concl th) && is_forall (concl th) = false)) THEN
      ASM_REWRITE_TAC[IN_ELIM_THM];
      ALL_TAC] THEN
    SUBGOAL_THEN `(U:num->int#int#int->real^(3,2)finite_sum->bool) (ns_lband lab) (ns_lbox lab) SUBSET
                  ns_ldom (ns69_h c)` ASSUME_TAC THENL
     [TRANS_TAC SUBSET_TRANS `ns_cshell c` THEN ASM_REWRITE_TAC[NS_PF_CLASSES_CSHELL_LDOM]; ALL_TAC] THEN
    REWRITE_TAC[ns_pf_cx_A] THEN
    MATCH_MP_TAC NS_PF_CX_SM_MUL THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
    MATCH_MP_TAC NS_PF_CX_SM_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
      ASM_SIMP_TAC[NS_PF_COV_LCUT_PSMOOTH];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_CX_SM_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_COV_SM_SQRT THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[ns_pf_cx_y] THEN MATCH_MP_TAC NS_PF_CX_CRAMER_SMOOTH THEN ASM_REWRITE_TAC[] THEN
        REPEAT CONJ_TAC THENL
         [REPEAT GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_cshell c` THEN
          ASM_REWRITE_TAC[];
          GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_cshell c` THEN
          ASM_REWRITE_TAC[];
          ASM_MESON_TAC[];
          COND_CASES_TAC THEN REWRITE_TAC[]];
        X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
        FIRST_X_ASSUM(MP_TAC o SPEC `q:real^(3,2)finite_sum` o
          check (fun th -> can (find_term (fun t -> t = `ns_strict_cone`)) (concl th))) THEN
        ASM_REWRITE_TAC[ns_strict_cone; ns_pf_cx_y] THEN COND_CASES_TAC THEN SIMP_TAC[]];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC];
    EXISTS_TAC `ns_cshell c INTER
                {q:real^(3,2)finite_sum | fstcart q IN (:real^3) DIFF ns_sbox (&2) (ns_lband lab) (ns_lbox lab)}` THEN
    SUBGOAL_THEN `open (ns_cshell c INTER
                {q:real^(3,2)finite_sum | fstcart q IN (:real^3) DIFF ns_sbox (&2) (ns_lband lab) (ns_lbox lab)})`
    ASSUME_TAC THENL
     [MATCH_MP_TAC OPEN_INTER THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_CX_OPEN_FST THEN
      REWRITE_TAC[GSYM closed; NS_PF_LABELS_SBOX_CLOSED];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [FIRST_ASSUM ACCEPT_TAC;
      ASM_REWRITE_TAC[IN_INTER; IN_ELIM_THM; IN_DIFF; IN_UNIV];
      REWRITE_TAC[INTER_SUBSET];
      ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN EXISTS_TAC `\q:real^(3,2)finite_sum. vec 0:real^1` THEN
    ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
    X_GEN_TAC `q:real^(3,2)finite_sum` THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM; IN_DIFF; IN_UNIV] THEN
    STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                  `lab:num#(int#int#int)#bool`; `i:num`; `q:real^(3,2)finite_sum`] NS_PF_CX_A_OFF) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LIFT_NUM]]);;

print_string "NS_PF_CX_E1_LOADED\n";;

(* ========================================================================= *)
(* Fragment e2: the class bound of the primary amplitude.  On the doubled   *)
(* slow box the factors have the weights 1 (eta), sqrt(zeta) (sqrt y_s,     *)
(* from ns_pf_cov_sbox2_ok) and P(v) (bhat_i, ns_pf_cov_bhat.ml), and the   *)
(* constant sqrt(eps)/2 gives alpha = 1/2; off sbox(2) all jets vanish.     *)
(* ========================================================================= *)

let NS_PF_CX_MONO_ARITH = prove
 (`!C K e a b w. abs C <= K /\ &0 <= e /\ &0 <= a /\ a <= b /\ &0 <= w
                 ==> C * e * a * w <= K * e * b * w`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC(REAL_ARITH `abs x <= y ==> x <= y`) THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_SIMP_TAC[REAL_ABS_POS; REAL_LE_MUL] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]);;

(* A family defined by cases has the common class bound.                     *)
let NS_PF_CX_WB_CASES = prove
 (`!(s:A->real^M->bool) E S lg w alpha (P:A->bool) (f1:A->real^M->real^N) f2.
     (!j x. x IN s j ==> &1 <= S j * lg j x /\ &0 <= w j x) /\ (!j. &0 < E j) /\
     ns_wbound s E S lg w alpha f1 /\ ns_wbound s E S lg w alpha f2
     ==> ns_wbound s E S lg w alpha (\j. if P j then f1 j else f2 j)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_wbound] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gr") (CONJUNCTS_THEN2 (LABEL_TAC "ep")
    (CONJUNCTS_THEN2 (LABEL_TAC "w1") (LABEL_TAC "w2")))) THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  REMOVE_THEN "w1" (MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `b1:num` (LABEL_TAC "b1"))) THEN
  REMOVE_THEN "w2" (MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C2:real` (X_CHOOSE_THEN `b2:num` (LABEL_TAC "b2"))) THEN
  MAP_EVERY EXISTS_TAC [`max (abs C1) (abs C2)`; `MAX b1 b2`] THEN
  MAP_EVERY X_GEN_TAC [`j:A`; `x:real^M`] THEN DISCH_TAC THEN
  USE_THEN "gr" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th (ASSUME `(x:real^M) IN s (j:A)`))) THEN
  SUBGOAL_THEN `&0 <= (E:A->real) j rpow alpha` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LE THEN USE_THEN "ep" (MP_TAC o SPEC `j:A`) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!b. b <= MAX b1 b2 ==> ((S:A->real) j * lg j (x:real^M)) pow b <= (S j * lg j x) pow (MAX b1 b2)`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[] THEN COND_CASES_TAC THENL
   [TRANS_TAC REAL_LE_TRANS `C1 * (E:A->real) j rpow alpha * (S j * lg j (x:real^M)) pow b1 * w j x` THEN
    CONJ_TAC THENL [USE_THEN "b1" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_CX_MONO_ARITH THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_ARITH `&1 <= x ==> &0 <= x`] THEN
    REPEAT CONJ_TAC THENL [REAL_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC];
    TRANS_TAC REAL_LE_TRANS `C2 * (E:A->real) j rpow alpha * (S j * lg j (x:real^M)) pow b2 * w j x` THEN
    CONJ_TAC THENL [USE_THEN "b2" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_CX_MONO_ARITH THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_ARITH `&1 <= x ==> &0 <= x`] THEN
    REPEAT CONJ_TAC THENL [REAL_ARITH_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC]]);;

print_string "NS_PF_CX_E2A_LOADED\n";;

let NS_PF_CX_LCUT_T = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (x:real^3).
     ns_lcut c g (ns_lband lab,ns_lbox lab,T) x = ns_lcut c g lab x`,
  REWRITE_TAC[ns_lcut; ns_lband; ns_lbox]);;

(* Membership facts on the doubled-box domain WS2 of a label.                *)
let NS_PF_CX_WS2_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) th (U:num->int#int#int->real^(3,2)finite_sum->bool) lab
    (p:real^(3,2)finite_sum).
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\ ns_pf_cx_hok c g th U /\
     lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
     fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab)
     ==> p IN U (ns_lband lab) (ns_lbox lab) /\ p IN ns_Edom c g lab /\ p IN ns_ldom (ns69_h c) /\
         (ns_lband lab,ns_lbox lab,T) IN ns_labels c g /\ 1 <= ns_lband lab`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_cx_hok] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(ns_lband lab,ns_lbox lab,T) IN ns_labels c g` ASSUME_TAC THENL
   [UNDISCH_TAC `lab IN ns_labels c g` THEN REWRITE_TAC[ns_labels; IN_ELIM_THM; ns_lband; ns_lbox];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`ns_lband lab`; `ns_lbox lab`] o
      check (fun th -> can (find_term (fun t -> t = `U:num->int#int#int->real^(3,2)finite_sum->bool`)) (concl th))) THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `&1`; `lab:num#(int#int#int)#bool`;
                  `p:real^(3,2)finite_sum`] NS_PF_COV_WDOM_FACTS) THEN ASM_SIMP_TAC[];
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `&1`; `lab:num#(int#int#int)#bool`;
                  `p:real^(3,2)finite_sum`] NS_PF_COV_WDOM_FACTS) THEN ASM_SIMP_TAC[];
    UNDISCH_TAC `lab IN ns_labels c g` THEN REWRITE_TAC[ns_labels; IN_ELIM_THM] THEN
    UNDISCH_TAC `ns_geo_base c g` THEN REWRITE_TAC[ns_geo_base] THEN ARITH_TAC]);;

(* The class bound of sqrt(y_s) on WS2, from ns_pf_cov_sbox2_ok.            *)
let NS_PF_CX_SQRTY_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) th.
     ns69_fixed c /\ ns_geo_base c g /\ ns_pf_cov_sbox2_ok c g (ns_pf_cov_H c g th)
     ==> ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                               fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab)})
                   (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                   (\lab. ns_shelld c) (\lab p. sqrt(ns_shellw c p)) (&0)
                   (\lab p. lift(sqrt(ns_pf_cx_y c g th lab p)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_cov_sbox2_ok] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(MP_TAC o last o CONJUNCTS) THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!k. k = 1 \/ k = 2
        ==> ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                                  fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab)})
                      (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                      (\lab. ns_shelld c) (\lab p. sqrt(ns_shellw c p)) (&0)
                      (\lab p. lift(sqrt(ns_cramer (ns_pf_cov_H c g th (ns_lband lab) (ns_lbox lab) p)
                                                   (ns_T0star c (fstcart p))$k)))`
  ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `k:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o ISPECL
      [`\lab:num#(int#int#int)#bool. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\
                                       p IN ns_cshell c /\ fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab)}`;
       `\lab:num#(int#int#int)#bool. (ns_lband lab,ns_lbox lab)`] o
      MATCH_MP (REWRITE_RULE[IMP_CONJ] NS_PF_CLASSES_WB_REINDEX)) THEN
    REWRITE_TAC[FST; SND] THEN ANTS_TAC THENL
     [REWRITE_TAC[IN_ELIM_THM] THEN MAP_EVERY X_GEN_TAC [`j:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN
      STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `(j:num#(int#int#int)#bool) IN ns_labels c g` THEN
      REWRITE_TAC[ns_labels; IN_ELIM_THM; ns_lband; ns_lbox];
      REWRITE_TAC[ETA_AX]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\lab p. lift(sqrt(ns_pf_cx_y c g th lab p))) =
    (\lab. if SND(SND lab)
           then (\p. lift(sqrt(ns_cramer (ns_pf_cov_H c g th (ns_lband lab) (ns_lbox lab) p)
                                         (ns_T0star c (fstcart p))$1)))
           else (\p. lift(sqrt(ns_cramer (ns_pf_cov_H c g th (ns_lband lab) (ns_lbox lab) p)
                                         (ns_T0star c (fstcart p))$2))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_pf_cx_y] THEN REPEAT GEN_TAC THEN COND_CASES_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CX_WB_CASES THEN ASM_SIMP_TAC[] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_CLASSES_GROWTH THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `lab IN ns_labels c g` THEN REWRITE_TAC[ns_labels; IN_ELIM_THM] THEN
      UNDISCH_TAC `ns_geo_base c g` THEN REWRITE_TAC[ns_geo_base] THEN ARITH_TAC;
      MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC];
    GEN_TAC THEN ASM_SIMP_TAC[NS_PF_CLASSES_BEPS]]);;

print_string "NS_PF_CX_E2B_LOADED\n";;

(* sqrt(y_s) is smooth on the open set U of the label's slow box.            *)
let NS_PF_CX_SQRTY_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) th U lab.
     ns69_fixed c /\ ns_pf_cx_hok c g th U
     ==> smooth_map_on (U (ns_lband lab) (ns_lbox lab)) (\p. lift(sqrt(ns_pf_cx_y c g th lab p)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_cx_hok] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_COV_T0_SHELL_FACTS) THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o SPECL [`ns_lband lab`; `ns_lbox lab`] o
    check (fun th -> can (find_term (fun t -> t = `U:num->int#int#int->real^(3,2)finite_sum->bool`)) (concl th))) THEN
  MATCH_MP_TAC NS_PF_COV_SM_SQRT THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[ns_pf_cx_y] THEN MATCH_MP_TAC NS_PF_CX_CRAMER_SMOOTH THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [REPEAT GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_cshell c` THEN
      ASM_REWRITE_TAC[];
      GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_cshell c` THEN
      ASM_REWRITE_TAC[];
      ASM_MESON_TAC[];
      COND_CASES_TAC THEN REWRITE_TAC[]];
    X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `q:real^(3,2)finite_sum` o
      check (fun th -> can (find_term (fun t -> t = `ns_strict_cone`)) (concl th))) THEN
    ASM_REWRITE_TAC[ns_strict_cone; ns_pf_cx_y] THEN COND_CASES_TAC THEN SIMP_TAC[]]);;

(* The class bound of the amplitude on the doubled-box domain WS2.           *)
let NS_PF_CX_A_WB2 = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) U i.
     ns69_setup c g us /\ 6 <= ns69g_n0 g /\ ns_pf_cov_hpulse c g us C c1 th /\
     ns_pf_cov_sbox2_ok c g (ns_pf_cov_H c g th) /\ ns_pf_cx_hok c g th U
     ==> ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                               fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab)})
                   (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                   (\lab. ns_shelld c)
                   (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))
                   (&1 / &2) (\lab p. lift(ns_pf_cx_A c g th lab i p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns69_setup c g us`) THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_ldom (ns69_h c))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_CLASSES_OPEN_LDOM THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `s = \lab. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\
                          p IN ns_cshell c /\ fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab)}` THEN
  SUBGOAL_THEN
   `!lab (p:real^(3,2)finite_sum). p IN s lab
      ==> lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
          fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
          p IN (U:num->int#int#int->real^(3,2)finite_sum->bool) (ns_lband lab) (ns_lbox lab) /\
          p IN ns_Edom c g lab /\ p IN ns_ldom (ns69_h c) /\ 1 <= ns_lband lab /\
          &1 <= ns_bS (ns_lband lab) * ns_shelld c p /\ &0 < ns_shellw c p /\
          &0 < ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`
  (LABEL_TAC "mem") THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                  `U:num->int#int#int->real^(3,2)finite_sum->bool`; `lab:num#(int#int#int)#bool`;
                  `p:real^(3,2)finite_sum`] NS_PF_CX_WS2_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                  `p:real^(3,2)finite_sum`] NS_PF_COV_WDOM_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the open sets *)
  ABBREV_TAC `V = \lab. if lab IN ns_labels c g
                        then (U:num->int#int#int->real^(3,2)finite_sum->bool) (ns_lband lab) (ns_lbox lab)
                        else {}` THEN
  SUBGOAL_THEN
   `!lab. open ((V:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab) /\
          (s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab SUBSET V lab /\
          V lab SUBSET ns_ldom (ns69_h c) /\
          (lab IN ns_labels c g ==> V lab = U (ns_lband lab) (ns_lbox lab)) /\
          (~(lab IN ns_labels c g) ==> V lab = {})`
  (LABEL_TAC "V") THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN EXPAND_TAC "V" THEN
    UNDISCH_TAC `ns_pf_cx_hok c g th U` THEN REWRITE_TAC[ns_pf_cx_hok] THEN
    DISCH_THEN(MP_TAC o SPECL [`ns_lband lab`; `ns_lbox lab`] o CONJUNCT2) THEN STRIP_TAC THEN
    COND_CASES_TAC THEN REWRITE_TAC[OPEN_EMPTY; EMPTY_SUBSET] THEN ASM_REWRITE_TAC[] THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
        USE_THEN "mem" (fun th -> STRIP_ASSUME_TAC(MP (SPECL [`lab:num#(int#int#int)#bool`;
          `p:real^(3,2)finite_sum`] th) (ASSUME `(p:real^(3,2)finite_sum) IN s (lab:num#(int#int#int)#bool)`))) THEN
        ASM_REWRITE_TAC[];
        TRANS_TAC SUBSET_TRANS `ns_cshell c` THEN ASM_REWRITE_TAC[NS_PF_CLASSES_CSHELL_LDOM]];
      REWRITE_TAC[SUBSET; NOT_IN_EMPTY] THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
      USE_THEN "mem" (fun th -> STRIP_ASSUME_TAC(MP (SPECL [`lab:num#(int#int#int)#bool`;
        `p:real^(3,2)finite_sum`] th) (ASSUME `(p:real^(3,2)finite_sum) IN s (lab:num#(int#int#int)#bool)`))) THEN
      ASM_MESON_TAC[]];
    ALL_TAC] THEN
  (* smoothness of the factors on V *)
  SUBGOAL_THEN
   `!lab. smooth_map_on ((V:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab)
                        (\p. lift(ns_lcut c g lab (fstcart p))) /\
          smooth_map_on (V lab) (\p. lift(sqrt(ns_pf_cx_y c g th lab p))) /\
          smooth_map_on (V lab) (\p. lift(ns_pf_cov_bhat c g th lab p$i))`
  (LABEL_TAC "sm") THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
    USE_THEN "V" (STRIP_ASSUME_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN
    ASM_CASES_TAC `lab IN ns_labels c g` THENL
     [ALL_TAC;
      SUBGOAL_THEN `(V:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab = {}` SUBST1_TAC THENL
       [ASM_MESON_TAC[]; REWRITE_TAC[NS_PF_CLASSES_SMOOTH_EMPTY]]] THEN
    SUBGOAL_THEN `(V:num#(int#int#int)#bool->real^(3,2)finite_sum->bool) lab =
                  (U:num->int#int#int->real^(3,2)finite_sum->bool) (ns_lband lab) (ns_lbox lab)` ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
      ASM_SIMP_TAC[NS_PF_COV_LCUT_PSMOOTH];
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_CX_SQRTY_SMOOTH THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[ETA_AX] THEN
      MATCH_MP_TAC NS_PF_CE_BHAT_SMOOTH THEN ASM_REWRITE_TAC[] THEN
      UNDISCH_TAC `ns_pf_cov_hpulse c g us C c1 th` THEN REWRITE_TAC[ns_pf_cov_hpulse] THEN
      DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o CONJUNCT1) THEN ASM_SIMP_TAC[]];
    ALL_TAC] THEN
  (* the three factor bounds *)
  SUBGOAL_THEN `!lab. &0 < ns_beps (ns69_h c) (ns_lband lab)` ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[NS_PF_CLASSES_BEPS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_wbound s (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
              (\lab p. &1) (&0) (\lab p. lift(ns_lcut c g lab (fstcart p)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_COV_LCUT_WB THEN ASM_REWRITE_TAC[] THEN REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "mem" (fun th -> MP_TAC(MP (SPECL [`lab:num#(int#int#int)#bool`;
      `x:real^(3,2)finite_sum`] th) (ASSUME `(x:real^(3,2)finite_sum) IN s (lab:num#(int#int#int)#bool)`))) THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_wbound s (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
              (\lab p. sqrt(ns_shellw c p)) (&0) (\lab p. lift(sqrt(ns_pf_cx_y c g th lab p)))`
  ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN MATCH_MP_TAC NS_PF_CX_SQRTY_WB THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_wbound s (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab)) (\lab. ns_shelld c)
              (\lab p. ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))) (&0)
              (\lab p. lift(ns_pf_cov_bhat c g th lab p$i))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_COV_WB_COMPONENT THEN
    EXISTS_TAC `\lab:num#(int#int#int)#bool. if lab IN ns_labels c g then ns_ldom (ns69_h c) else {}` THEN
    REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
     [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN REWRITE_TAC[] THEN COND_CASES_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
          USE_THEN "mem" (fun th -> MP_TAC(MP (SPECL [`lab:num#(int#int#int)#bool`;
            `p:real^(3,2)finite_sum`] th) (ASSUME `(p:real^(3,2)finite_sum) IN s (lab:num#(int#int#int)#bool)`))) THEN
          SIMP_TAC[];
          MATCH_MP_TAC NS_PF_CE_BHAT_SMOOTH THEN ASM_REWRITE_TAC[] THEN
          UNDISCH_TAC `ns_pf_cov_hpulse c g us C c1 th` THEN REWRITE_TAC[ns_pf_cov_hpulse] THEN
          DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o CONJUNCT1) THEN ASM_SIMP_TAC[]];
        REWRITE_TAC[OPEN_EMPTY; NS_PF_CLASSES_SMOOTH_EMPTY; SUBSET; NOT_IN_EMPTY] THEN
        X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
        USE_THEN "mem" (fun th -> MP_TAC(MP (SPECL [`lab:num#(int#int#int)#bool`;
          `p:real^(3,2)finite_sum`] th) (ASSUME `(p:real^(3,2)finite_sum) IN s (lab:num#(int#int#int)#bool)`))) THEN
        ASM_REWRITE_TAC[]];
      EXPAND_TAC "s" THEN MATCH_MP_TAC NS_PF_CE_BHAT_WB THEN
      MAP_EVERY EXISTS_TAC [`C:real`; `c1:real`] THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  (* products *)
  SUBGOAL_THEN `!lab p. p IN s lab ==> &1 <= ns_bS (ns_lband lab) * ns_shelld c p /\
                                     &0 <= sqrt(ns_shellw c p) /\ &0 <= &1 /\
                                     &0 <= ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)) /\
                                     &0 <= sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`
  (LABEL_TAC "nn") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "mem" (fun th -> STRIP_ASSUME_TAC(MP (SPECL [`lab:num#(int#int#int)#bool`;
      `p:real^(3,2)finite_sum`] th) (ASSUME `(p:real^(3,2)finite_sum) IN s (lab:num#(int#int#int)#bool)`))) THEN
    ASM_REWRITE_TAC[REAL_POS] THEN
    SUBGOAL_THEN `&0 <= sqrt(ns_shellw c p)` ASSUME_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL
   [`s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
    `V:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
    `\lab:num#(int#int#int)#bool. ns_beps (ns69_h c) (ns_lband lab)`;
    `\lab:num#(int#int#int)#bool. ns_bS (ns_lband lab)`;
    `\lab:num#(int#int#int)#bool. ns_shelld c`;
    `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). sqrt(ns_shellw c p)`;
    `\lab (p:real^(3,2)finite_sum). ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`;
    `&0`; `&0`;
    `\lab (p:real^(3,2)finite_sum). lift(sqrt(ns_pf_cx_y c g th lab p))`;
    `\lab (p:real^(3,2)finite_sum). lift(ns_pf_cov_bhat c g th lab p$i)`] NS_PF_CLASSES_WB_DROPMUL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [GEN_TAC THEN USE_THEN "V" (MP_TAC o SPEC `j:num#(int#int#int)#bool`) THEN
      USE_THEN "sm" (MP_TAC o SPEC `j:num#(int#int#int)#bool`) THEN SIMP_TAC[];
      MAP_EVERY X_GEN_TAC [`j:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
      USE_THEN "nn" (fun th -> MP_TAC(MP (SPECL [`j:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] th)
        (ASSUME `(x:real^(3,2)finite_sum) IN s (j:num#(int#int#int)#bool)`))) THEN SIMP_TAC[];
      ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    REWRITE_TAC[REAL_ADD_LID; LIFT_DROP] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
    `V:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
    `\lab:num#(int#int#int)#bool. ns_beps (ns69_h c) (ns_lband lab)`;
    `\lab:num#(int#int#int)#bool. ns_bS (ns_lband lab)`;
    `\lab:num#(int#int#int)#bool. ns_shelld c`;
    `\(lab:num#(int#int#int)#bool) (p:real^(3,2)finite_sum). &1`;
    `\lab (p:real^(3,2)finite_sum). sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`;
    `&0`; `&0`;
    `\lab (p:real^(3,2)finite_sum). lift(ns_lcut c g lab (fstcart p))`;
    `\lab (p:real^(3,2)finite_sum). sqrt(ns_pf_cx_y c g th lab p) % lift(ns_pf_cov_bhat c g th lab p$i)`]
    NS_PF_CLASSES_WB_DROPMUL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [GEN_TAC THEN USE_THEN "V" (MP_TAC o SPEC `j:num#(int#int#int)#bool`) THEN
      USE_THEN "sm" (MP_TAC o SPEC `j:num#(int#int#int)#bool`) THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(\p:real^(3,2)finite_sum. sqrt(ns_pf_cx_y c g th j p) % lift(ns_pf_cov_bhat c g th j p$i)) =
                    (\p. drop(lift(sqrt(ns_pf_cx_y c g th j p))) % lift(ns_pf_cov_bhat c g th j p$i))`
      SUBST1_TAC THENL [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`j:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
      USE_THEN "nn" (fun th -> MP_TAC(MP (SPECL [`j:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] th)
        (ASSUME `(x:real^(3,2)finite_sum) IN s (j:num#(int#int#int)#bool)`))) THEN SIMP_TAC[];
      ASM_REWRITE_TAC[];
      FIRST_ASSUM ACCEPT_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    REWRITE_TAC[REAL_ADD_LID; LIFT_DROP; REAL_MUL_LID] THEN DISCH_TAC] THEN
  MP_TAC(ISPECL
   [`s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
    `V:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
    `\lab:num#(int#int#int)#bool. ns_beps (ns69_h c) (ns_lband lab)`;
    `\lab:num#(int#int#int)#bool. ns_bS (ns_lband lab)`;
    `\lab:num#(int#int#int)#bool. ns_shelld c`;
    `\lab (p:real^(3,2)finite_sum). sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`;
    `&0`; `&1 / &2`;
    `\lab:num#(int#int#int)#bool. sqrt(ns_beps (ns69_h c) (ns_lband lab)) / &2`; `&1`;
    `\lab (p:real^(3,2)finite_sum). ns_lcut c g lab (fstcart p) %
                                    (sqrt(ns_pf_cx_y c g th lab p) % lift(ns_pf_cov_bhat c g th lab p$i))`]
    NS_PF_CLASSES_WB_CMUL) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [GEN_TAC THEN USE_THEN "V" (MP_TAC o SPEC `j:num#(int#int#int)#bool`) THEN
      USE_THEN "sm" (MP_TAC o SPEC `j:num#(int#int#int)#bool`) THEN
      REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(\p:real^(3,2)finite_sum. ns_lcut c g j (fstcart p) %
                      (sqrt(ns_pf_cx_y c g th j p) % lift(ns_pf_cov_bhat c g th j p$i))) =
                    (\p. drop(lift(ns_lcut c g j (fstcart p))) %
                         (drop(lift(sqrt(ns_pf_cx_y c g th j p))) % lift(ns_pf_cov_bhat c g th j p$i)))`
      SUBST1_TAC THENL [REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[];
      MAP_EVERY X_GEN_TAC [`j:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
      USE_THEN "nn" (fun th -> MP_TAC(MP (SPECL [`j:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] th)
        (ASSUME `(x:real^(3,2)finite_sum) IN s (j:num#(int#int#int)#bool)`))) THEN SIMP_TAC[];
      ASM_REWRITE_TAC[];
      GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[REAL_MUL_LID] THEN
      SUBGOAL_THEN `&0 < ns_beps (ns69_h c) (ns_lband (j:num#(int#int#int)#bool))` ASSUME_TAC THENL
       [ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_SIMP_TAC[RPOW_SQRT; REAL_LT_IMP_LE] THEN
      SUBGOAL_THEN `&0 <= sqrt(ns_beps (ns69_h c) (ns_lband j))` MP_TAC THENL
       [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      FIRST_ASSUM ACCEPT_TAC];
    REWRITE_TAC[REAL_ADD_LID] THEN DISCH_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_LOCAL THEN
  MAP_EVERY EXISTS_TAC [`\lab:num#(int#int#int)#bool. (:real^(3,2)finite_sum)`;
    `\lab (p:real^(3,2)finite_sum). (sqrt(ns_beps (ns69_h c) (ns_lband lab)) / &2) %
        (ns_lcut c g lab (fstcart p) % (sqrt(ns_pf_cx_y c g th lab p) % lift(ns_pf_cov_bhat c g th lab p$i)))`] THEN
  ASM_REWRITE_TAC[OPEN_UNIV; SUBSET_UNIV; IN_UNIV] THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_cx_A; NS_PF_CX_LCUT_T; GSYM LIFT_CMUL; LIFT_EQ] THEN
  REAL_ARITH_TAC);;

print_string "NS_PF_CX_E2_LOADED\n";;

(* ========================================================================= *)
(* Fragment e3: the primary data w0 are in W_(1/2) with cutoff: the class   *)
(* bound on the W domain (zero extension off sbox(2)), smoothness on the     *)
(* lifted chart domain (zero extension across the shell edges), torus and   *)
(* deck invariance, and support in Omega_cut.                                *)
(* ========================================================================= *)

(* All jets of the amplitude vanish off sbox(2) and off the rectangle.        *)
let NS_PF_CX_A_JETS_OFF = prove
 (`!(c:ns69ctx) (g:ns69geo) th lab i l (p:real^(3,2)finite_sum).
     ns_geo_base c g /\
     (~(fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab)) \/
      ~(sndcart p IN ns_rect c g (ns69g_r0 g) lab))
     ==> iterated_partial l (\q. lift(ns_pf_cx_A c g th lab i q)) p = vec 0`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC DISJ_CASES_TAC) THEN
  MATCH_MP_TAC NS_PF_COV_ITERATED_ZERO_NEAR THENL
   [EXISTS_TAC `{q:real^(3,2)finite_sum | fstcart q IN (:real^3) DIFF ns_sbox (&2) (ns_lband lab) (ns_lbox lab)}` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_CX_OPEN_FST THEN REWRITE_TAC[GSYM closed; NS_PF_LABELS_SBOX_CLOSED];
      ASM_REWRITE_TAC[IN_ELIM_THM; IN_DIFF; IN_UNIV];
      X_GEN_TAC `q:real^(3,2)finite_sum` THEN REWRITE_TAC[IN_ELIM_THM; IN_DIFF; IN_UNIV] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[NS_PF_CX_A_OFF; LIFT_NUM]];
    EXISTS_TAC `{q:real^(3,2)finite_sum | sndcart q IN (:real^2) DIFF ns_rect c g (ns69g_r0 g) lab}` THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_COV_OPEN_SNDCART THEN REWRITE_TAC[GSYM closed; NS_PF_CLASSES_CLOSED_RECT];
      ASM_REWRITE_TAC[IN_ELIM_THM; IN_DIFF; IN_UNIV];
      X_GEN_TAC `q:real^(3,2)finite_sum` THEN REWRITE_TAC[IN_ELIM_THM; IN_DIFF; IN_UNIV] THEN DISCH_TAC THEN
      ASM_SIMP_TAC[NS_PF_CX_A_OFF_RECT; LIFT_NUM]]]);;

(* The class bound of the amplitude on the W_(1/2) domain.                   *)
let NS_PF_CX_A_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) U i.
     ns69_setup c g us /\ 6 <= ns69g_n0 g /\ ns_pf_cov_hpulse c g us C c1 th /\
     ns_pf_cov_sbox2_ok c g (ns_pf_cov_H c g th) /\ ns_pf_cx_hok c g th U
     ==> ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                               &0 <= ns_vcoord c g lab (sndcart p) /\
                               ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
                   (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                   (\lab. ns_shelld c)
                   (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))
                   (&1 / &2) (\lab p. lift(ns_pf_cx_A c g th lab i p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns69_setup c g us`) THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_COV_WB_EXTEND_ZERO THEN
  EXISTS_TAC `\lab. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\
                          p IN ns_cshell c /\ fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab)}` THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_CX_A_WB2 THEN
    MAP_EVERY EXISTS_TAC [`C:real`; `c1:real`; `U:num->int#int#int->real^(3,2)finite_sum->bool`] THEN
    ASM_REWRITE_TAC[];
    MAP_EVERY X_GEN_TAC [`j:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN X_GEN_TAC `l:num list` THEN
    MATCH_MP_TAC NS_PF_CX_A_JETS_OFF THEN ASM_REWRITE_TAC[] THEN DISJ1_TAC THEN ASM_MESON_TAC[];
    MAP_EVERY X_GEN_TAC [`j:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN
    REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `j:num#(int#int#int)#bool`;
                  `x:real^(3,2)finite_sum`] NS_PF_COV_WDOM_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    GEN_TAC THEN ASM_SIMP_TAC[NS_PF_CLASSES_BEPS]]);;

(* The complex amplitude has the same class bound.                           *)
let NS_PF_CX_CA_WB = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) U i.
     ns69_setup c g us /\ 6 <= ns69g_n0 g /\ ns_pf_cov_hpulse c g us C c1 th /\
     ns_pf_cov_sbox2_ok c g (ns_pf_cov_H c g th) /\ ns_pf_cx_hok c g th U
     ==> ns_wbound (\lab. {p | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\ p IN ns_cshell c /\
                               &0 <= ns_vcoord c g lab (sndcart p) /\
                               ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab})
                   (\lab. ns_beps (ns69_h c) (ns_lband lab)) (\lab. ns_bS (ns_lband lab))
                   (\lab. ns_shelld c)
                   (\lab p. sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p)))
                   (&1 / &2) (\lab p. Cx(ns_pf_cx_A c g th lab i p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns69_setup c g us`) THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  ABBREV_TAC `s = \lab. {p:real^(3,2)finite_sum | lab IN ns_labels c g /\ p IN ns_Ecl c g lab /\
                          p IN ns_cshell c /\ &0 <= ns_vcoord c g lab (sndcart p) /\
                          ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab}` THEN
  SUBGOAL_THEN
   `!lab (x:real^(3,2)finite_sum). x IN s lab
      ==> lab IN ns_labels c g /\ x IN ns_cshell c /\
          &1 <= ns_bS (ns_lband lab) * ns_shelld c x /\
          &0 <= sqrt(ns_shellw c x) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart x))`
  (LABEL_TAC "sx") THENL
   [REPEAT GEN_TAC THEN EXPAND_TAC "s" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                  `x:real^(3,2)finite_sum`] NS_PF_COV_WDOM_FACTS) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\lab p:real^(3,2)finite_sum. Cx(ns_pf_cx_A c g th lab i p)) =
    (\lab p. drop(lift(ns_pf_cx_A c g th lab i p)) % Cx(&1))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; LIFT_DROP; COMPLEX_CMUL; COMPLEX_MUL_RID]; ALL_TAC] THEN
  MP_TAC(ISPECL [`s:num#(int#int#int)#bool->real^(3,2)finite_sum->bool`;
                 `\lab:num#(int#int#int)#bool. if lab IN ns_labels c g then ns_cshell c else {}`;
                 `\lab. ns_beps (ns69_h c) (ns_lband lab)`; `\lab. ns_bS (ns_lband lab)`;
                 `\lab:num#(int#int#int)#bool. ns_shelld c`;
                 `\lab p:real^(3,2)finite_sum.
                    sqrt(ns_shellw c p) * ns_lenv c g us lab (ns_vcoord c g lab (sndcart p))`;
                 `\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. &1`; `&1 / &2`; `&0`;
                 `\lab p:real^(3,2)finite_sum. lift(ns_pf_cx_A c g th lab i p)`;
                 `\lab:num#(int#int#int)#bool p:real^(3,2)finite_sum. Cx(&1)`] NS_PF_CLASSES_WB_DROPMUL) THEN
  REWRITE_TAC[REAL_ADD_RID; REAL_MUL_RID] THEN DISCH_THEN MATCH_MP_TAC THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN
    COND_CASES_TAC THEN REWRITE_TAC[OPEN_EMPTY; NS_PF_CLASSES_SMOOTH_EMPTY] THENL
     [ASM_SIMP_TAC[NS_PF_COV_OPEN_CSHELL; SMOOTH_MAP_ON_CONST] THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:real^(3,2)finite_sum` THEN DISCH_TAC THEN
        USE_THEN "sx" (fun th -> MP_TAC(MP (SPECL [`lab:num#(int#int#int)#bool`; `y:real^(3,2)finite_sum`] th)
          (ASSUME `(y:real^(3,2)finite_sum) IN s (lab:num#(int#int#int)#bool)`))) THEN SIMP_TAC[];
        MATCH_MP_TAC NS_PF_CX_A_SMOOTH THEN
        MAP_EVERY EXISTS_TAC [`us:real`; `C:real`; `c1:real`; `U:num->int#int#int->real^(3,2)finite_sum->bool`] THEN
        ASM_REWRITE_TAC[]];
      REWRITE_TAC[SUBSET; NOT_IN_EMPTY] THEN X_GEN_TAC `y:real^(3,2)finite_sum` THEN DISCH_TAC THEN
      USE_THEN "sx" (fun th -> MP_TAC(MP (SPECL [`lab:num#(int#int#int)#bool`; `y:real^(3,2)finite_sum`] th)
        (ASSUME `(y:real^(3,2)finite_sum) IN s (lab:num#(int#int#int)#bool)`))) THEN ASM_REWRITE_TAC[]];
    MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
    USE_THEN "sx" (fun th -> MP_TAC(MP (SPECL [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] th)
      (ASSUME `(x:real^(3,2)finite_sum) IN s (lab:num#(int#int#int)#bool)`))) THEN
    SIMP_TAC[REAL_POS];
    GEN_TAC THEN ASM_SIMP_TAC[NS_PF_CLASSES_BEPS];
    EXPAND_TAC "s" THEN MATCH_MP_TAC NS_PF_CX_A_WB THEN
    MAP_EVERY EXISTS_TAC [`C:real`; `c1:real`; `U:num->int#int#int->real^(3,2)finite_sum->bool`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_COV_WB_CONST THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN
      USE_THEN "sx" (fun th -> MP_TAC(MP (SPECL [`lab:num#(int#int#int)#bool`; `x:real^(3,2)finite_sum`] th)
        (ASSUME `(x:real^(3,2)finite_sum) IN s (lab:num#(int#int#int)#bool)`))) THEN SIMP_TAC[];
      GEN_TAC THEN ASM_SIMP_TAC[NS_PF_CLASSES_BEPS]]]);;

print_string "NS_PF_CX_E3A_LOADED\n";;

(* The envelope is at most 1 on [0, L_s].                                     *)
let NS_PF_CX_LENV_LE1 = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab v.
     &0 < ns69_h c /\ &0 < ns_llam0 c g lab /\ &0 < ns_Ls c g lab /\
     &0 <= v /\ v <= ns_Ls c g lab
     ==> ns_lenv c g us lab v <= &1`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`; `v:real`]
    NS_PF_CE_LENV_GAUSS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o CONJUNCT2) THEN
  MATCH_MP_TAC(REAL_ARITH `y <= &1 ==> x <= y ==> x <= &1`) THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_EXP_0] THEN REWRITE_TAC[REAL_EXP_MONO_LE] THEN
  REWRITE_TAC[REAL_NEG_LE0] THEN
  SUBGOAL_THEN `&0 < (&1 + us pow 2) * sqrt(&1 + us pow 2)` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < &1 + us pow 2` ASSUME_TAC THENL
     [MP_TAC(SPEC `us:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[SQRT_POS_LT];
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN TRY(MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC) THEN
  TRY(ASM_SIMP_TAC[REAL_LE_POW_2; REAL_LT_IMP_LE]) THEN ASM_REAL_ARITH_TAC);;

(* The complex amplitude is smooth on the open shell.                        *)
let NS_PF_CX_CA_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) U lab i.
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us C c1 th /\ ns_pf_cx_hok c g th U /\
     lab IN ns_labels c g
     ==> smooth_map_on (ns_cshell c) (\p. Cx(ns_pf_cx_A c g th lab i p))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\p:real^(3,2)finite_sum. Cx(ns_pf_cx_A c g th lab i p)) =
                (\p. drop(lift(ns_pf_cx_A c g th lab i p)) % Cx(&1))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; LIFT_DROP; COMPLEX_CMUL; COMPLEX_MUL_RID]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_COV_OPEN_CSHELL THEN UNDISCH_TAC `ns69_setup c g us` THEN SIMP_TAC[ns69_setup];
    MATCH_MP_TAC NS_PF_CX_A_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`us:real`; `C:real`; `c1:real`; `U:num->int#int#int->real^(3,2)finite_sum->bool`] THEN
    ASM_REWRITE_TAC[]]);;

(* w0 is smooth on the lifted chart domain.                                   *)
let NS_PF_CX_W0_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) U lab i.
     ns69_setup c g us /\ 6 <= ns69g_n0 g /\ ns_pf_cov_hpulse c g us C c1 th /\
     ns_pf_cov_sbox2_ok c g (ns_pf_cov_H c g th) /\ ns_pf_cx_hok c g th U /\
     lab IN ns_labels c g /\ &0 < ns_llam0 c g lab
     ==> smooth_map_on (ns_ldom (ns69_h c)) (ns_pf_cov_w0 c g th lab (&1) i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns69_setup c g us`) THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  REWRITE_TAC[NS_PF_CX_W0_EQ; GSYM COMPLEX_VEC_0] THEN
  MATCH_MP_TAC NS_PF_COV_SHELL_FE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_CX_CA_SMOOTH THEN
    MAP_EVERY EXISTS_TAC [`us:real`; `C:real`; `c1:real`; `U:num->int#int#int->real^(3,2)finite_sum->bool`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`;
                `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                `U:num->int#int#int->real^(3,2)finite_sum->bool`; `i:num`] NS_PF_CX_CA_WB) THEN
  ASM_REWRITE_TAC[ns_wbound; NS_PF_CLASSES_DIM5] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `K:real` (X_CHOOSE_THEN `b:num` (LABEL_TAC "kb"))) THEN
  MAP_EVERY EXISTS_TAC [`abs K * ns_bS (ns_lband lab) pow b`; `b:num`] THEN
  X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `q:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_CASES_TAC `sndcart(q:real^(3,2)finite_sum) IN ns_rect c g (ns69g_r0 g) lab` THENL
   [ALL_TAC;
    SUBGOAL_THEN `iterated_partial l (\p. Cx(ns_pf_cx_A c g th lab i p)) (q:real^(3,2)finite_sum) = vec 0`
    SUBST1_TAC THENL
     [MATCH_MP_TAC NS_PF_COV_ITERATED_ZERO_NEAR THEN
      EXISTS_TAC `{p:real^(3,2)finite_sum | sndcart p IN (:real^2) DIFF ns_rect c g (ns69g_r0 g) lab}` THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_COV_OPEN_SNDCART THEN REWRITE_TAC[GSYM closed; NS_PF_CLASSES_CLOSED_RECT];
        ASM_REWRITE_TAC[IN_ELIM_THM; IN_DIFF; IN_UNIV];
        X_GEN_TAC `p:real^(3,2)finite_sum` THEN REWRITE_TAC[IN_ELIM_THM; IN_DIFF; IN_UNIV] THEN
        DISCH_TAC THEN ASM_SIMP_TAC[NS_PF_CX_A_OFF_RECT; COMPLEX_VEC_0]];
      REWRITE_TAC[NORM_0] THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN SIMP_TAC[REAL_ABS_POS; REAL_POW_LE; ns_bS; REAL_LE_POW_2];
        MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC;
          MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC]]]] THEN
  SUBGOAL_THEN `(q:real^(3,2)finite_sum) IN ns_Ecl c g lab` ASSUME_TAC THENL
   [REWRITE_TAC[ns_Ecl; IN_ELIM_THM] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `sndcart(q:real^(3,2)finite_sum)`]
    NS_PF_CLASSES_VCOORD) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "kb" (MP_TAC o SPECL [`lab:num#(int#int#int)#bool`; `q:real^(3,2)finite_sum`]) THEN
  ASM_REWRITE_TAC[IN_ELIM_THM] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  SUBGOAL_THEN `&0 < ns_Ls c g lab` ASSUME_TAC THENL
   [REWRITE_TAC[ns_Ls] THEN MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_OF_NUM_LT; ARITH] THEN
    MATCH_MP_TAC REAL_LT_DIV THEN REWRITE_TAC[NS_PF_CLASSES_CBAND_POS] THEN
    UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                `ns_vcoord c g lab (sndcart(q:real^(3,2)finite_sum))`] NS_PF_CX_LENV_LE1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                `ns_vcoord c g lab (sndcart(q:real^(3,2)finite_sum))`] NS_PF_COV_LENV_POS) THEN DISCH_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_CLASSES_BEPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_beps (ns69_h c) (ns_lband lab) rpow (&1 / &2) <= &1 /\
                &0 <= ns_beps (ns69_h c) (ns_lband lab) rpow (&1 / &2)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_1_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= sqrt(ns_shellw c q)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_bS (ns_lband lab)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bS; REAL_LE_POW_2]; ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_MUL] THEN
  ABBREV_TAC `e = ns_beps (ns69_h c) (ns_lband lab) rpow (&1 / &2)` THEN
  ABBREV_TAC `P = ns_lenv c g us lab (ns_vcoord c g lab (sndcart(q:real^(3,2)finite_sum)))` THEN
  ABBREV_TAC `Sb = ns_bS (ns_lband lab) pow b` THEN
  ABBREV_TAC `Db = ns_shelld c q pow b` THEN ABBREV_TAC `z = sqrt(ns_shellw c q)` THEN
  SUBGOAL_THEN `&0 <= Sb /\ &0 <= Db` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Sb"; "Db"] THEN CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LE THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  TRANS_TAC REAL_LE_TRANS `abs K * e * (Sb * Db) * z * P` THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `abs x <= y ==> x <= y`) THEN
    REWRITE_TAC[REAL_ABS_MUL] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`; REAL_LE_MUL; REAL_LT_IMP_LE] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs K * e * (Sb * Db) * z * P = (abs K * Sb * z * Db) * (e * P)` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(abs K * Sb) * z * Db = (abs K * Sb * z * Db) * &1` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
  ASM_REAL_ARITH_TAC);;

print_string "NS_PF_CX_E3B_LOADED\n";;

(* Torus and deck shifts of the label.                                        *)
let NS_PF_CX_W0_TSHIFT = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    lab i (p:real^(3,2)finite_sum) d.
     ns_slot_system c g /\ ns_pf_cov_hpulse c g us C c1 th /\ lab IN ns_labels c g /\
     ns_zvec(ns_Jpow (ns_pf_cov_dl c lab) d)
     ==> ns_pf_cov_w0 c g th lab (&1) i (ns_tshift d p) = ns_pf_cov_w0 c g th lab (&1) i p`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_CX_W0_EQ] THEN
  SUBGOAL_THEN `ns_tshift d p IN ns_cshell c <=> (p:real^(3,2)finite_sum) IN ns_cshell c` SUBST1_TAC THENL
   [REWRITE_TAC[ns_cshell; ns_shell; IN_ELIM_THM; NS_PF_COV_FST_TSHIFT]; ALL_TAC] THEN
  COND_CASES_TAC THEN REWRITE_TAC[CX_INJ] THEN
  REWRITE_TAC[ns_pf_cx_A; ns_pf_cx_y; NS_PF_COV_FST_TSHIFT] THEN
  SUBGOAL_THEN `ns_pf_cov_H c g th (ns_lband lab) (ns_lbox lab) (ns_tshift d p) =
                ns_pf_cov_H c g th (ns_lband lab) (ns_lbox lab) p` SUBST1_TAC THENL
   [REWRITE_TAC[ns_pf_cov_H; NS_PF_COV_FST_TSHIFT]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_pf_cov_bhat c g th lab (ns_tshift d p) = ns_pf_cov_bhat c g th lab p` SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_CE_BHAT_TSHIFT THEN MAP_EVERY EXISTS_TAC [`us:real`; `C:real`; `c1:real`] THEN
    ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REWRITE_RULE[SUBSET] NS_PF_CLASSES_CSHELL_LDOM) THEN ASM_REWRITE_TAC[];
    REFL_TAC]);;

let NS_PF_CX_W0_ZPER = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab i.
     ns_slot_system c g /\ ns_pf_cov_hpulse c g us C c1 th /\ lab IN ns_labels c g
     ==> ns_zper (ns_pf_cov_w0 c g th lab (&1) i)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_zper] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_CX_W0_TSHIFT THEN MAP_EVERY EXISTS_TAC [`us:real`; `C:real`; `c1:real`] THEN
  ASM_SIMP_TAC[NS_PF_CLASSES_ZVEC_JPOW]);;

let NS_PF_CX_W0_CDESC = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab i.
     ns69_fixed c /\ ns_slot_system c g /\ ns_pf_cov_hpulse c g us C c1 th /\ lab IN ns_labels c g /\
     8 <= ns_lband lab
     ==> ns_cdesc c lab (ns_pf_cov_w0 c g th lab (&1) i)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  REWRITE_TAC[ns_cdesc] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_CX_W0_TSHIFT THEN MAP_EVERY EXISTS_TAC [`us:real`; `C:real`; `c1:real`] THEN
  ASM_REWRITE_TAC[ns_pf_cov_dl] THEN MATCH_MP_TAC NS_PF_COV_DECK_ZVEC THEN ASM_REWRITE_TAC[] THEN
  ASM_REAL_ARITH_TAC);;

(* Where w0 does not vanish, the point lies in Omega_cut.                      *)
let NS_PF_CX_W0_OMCUT = prove
 (`!(c:ns69ctx) (g:ns69geo) th lab i (p:real^(3,2)finite_sum).
     ns69_fixed c /\ ~(ns_pf_cov_w0 c g th lab (&1) i p = vec 0)
     ==> p IN ns_Omcut c g lab`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NS_PF_CX_W0_EQ] THEN
  COND_CASES_TAC THEN REWRITE_TAC[GSYM COMPLEX_VEC_0] THEN STRIP_TAC THEN
  UNDISCH_TAC `~(Cx(ns_pf_cx_A c g th lab i p) = vec 0)` THEN
  REWRITE_TAC[COMPLEX_VEC_0; CX_INJ; ns_pf_cx_A; REAL_ENTIRE; DE_MORGAN_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(ns_pf_cov_bhat c g th lab p = vec 0)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~(ns_pf_cov_bhat c g th lab p$i = &0)` THEN
    ASM_REWRITE_TAC[VEC_COMPONENT];
    ALL_TAC] THEN
  FIRST_X_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_CE_BHAT_SUPPORT) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_Omcut; ns_Om; ns_Ecl; ns_Kstar; IN_ELIM_THM] THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC(REWRITE_RULE[SUBSET] CLOSURE_SUBSET) THEN
  REWRITE_TAC[IN_ELIM_THM; IN_IMAGE] THENL
   [UNDISCH_TAC `~(ns_lcut c g (ns_lband lab,ns_lbox lab,T) (fstcart(p:real^(3,2)finite_sum)) = &0)` THEN
    REWRITE_TAC[NS_PF_CX_LCUT_T];
    EXISTS_TAC `FST(ns_rpair c g lab (sndcart(p:real^(3,2)finite_sum)))` THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum)) / ns_Ls c g lab` THEN
    ASM_REWRITE_TAC[]]);;

(* w0 is in W_(1/2) with cutoff.                                              *)
let NS_PF_CX_W0_CUT = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) U i.
     ns69_setup c g us /\ 8 <= ns69g_n0 g /\ ns_pf_cov_hpulse c g us C c1 th /\
     ns_pf_cov_sbox2_ok c g (ns_pf_cov_H c g th) /\ ns_pf_cx_hok c g th U /\
     (!lab. lab IN ns_labels c g ==> &0 < ns_llam0 c g lab)
     ==> ns_wcls_cut c g (ns_lenv c g us) (&1 / &2) (\lab. ns_pf_cov_w0 c g th lab (&1) i)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ASSUME `ns69_setup c g us`) THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  SUBGOAL_THEN `6 <= ns69g_n0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `8 <= ns69g_n0 g` THEN ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_COV_CUT_INTRO THEN CONJ_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `8 <= ns_lband lab` ASSUME_TAC THENL
     [UNDISCH_TAC `lab IN ns_labels c g` THEN REWRITE_TAC[ns_labels; IN_ELIM_THM] THEN
      UNDISCH_TAC `8 <= ns69g_n0 g` THEN ARITH_TAC;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_CX_W0_SMOOTH THEN
      MAP_EVERY EXISTS_TAC [`us:real`; `C:real`; `c1:real`; `U:num->int#int#int->real^(3,2)finite_sum->bool`] THEN
      ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_PF_CX_W0_ZPER THEN
      MAP_EVERY EXISTS_TAC [`us:real`; `C:real`; `c1:real`] THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_CX_W0_CDESC THEN
      MAP_EVERY EXISTS_TAC [`us:real`; `C:real`; `c1:real`] THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `p:real^(3,2)finite_sum` THEN
      MATCH_MP_TAC(TAUT `(~q ==> p) ==> ~p ==> q`) THEN DISCH_TAC THEN
      MATCH_MP_TAC NS_PF_CX_W0_OMCUT THEN
      MAP_EVERY EXISTS_TAC [`th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`; `i:num`] THEN
      ASM_REWRITE_TAC[]];
    MATCH_MP_TAC NS_PF_CLASSES_WB_LOCAL THEN
    MAP_EVERY EXISTS_TAC [`\lab:num#(int#int#int)#bool. ns_cshell c`;
                          `\lab (p:real^(3,2)finite_sum). Cx(ns_pf_cx_A c g th lab i p)`] THEN
    CONJ_TAC THENL
     [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN REWRITE_TAC[] THEN
      ASM_SIMP_TAC[NS_PF_COV_OPEN_CSHELL] THEN CONJ_TAC THENL
       [REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN SIMP_TAC[];
        SIMP_TAC[NS_PF_CX_W0_EQ]];
      MATCH_MP_TAC NS_PF_CX_CA_WB THEN
      MAP_EVERY EXISTS_TAC [`C:real`; `c1:real`; `U:num->int#int#int->real^(3,2)finite_sum->bool`] THEN
      ASM_REWRITE_TAC[]]]);;

print_string "NS_PF_CX_E3_LOADED\n";;

(* ========================================================================= *)
(* Fragment e4: the covariance identity (7.26), (7.30) for w0: the          *)
(* auxiliary mean of the covariances of the two signed waves of a slow box  *)
(* is eps eta^2 (H y)_k = eps eta^2 T0star_k, y = H^-1 T0star (Cramer).     *)
(* ========================================================================= *)

(* Cramer's rule.                                                            *)
let NS_PF_CX_CRAMER_SOLVE = prove
 (`!(H:real^2^2) (Tv:real^2) k. ~(ns_det2 H = &0) /\ (k = 1 \/ k = 2)
     ==> H$k$1 * ns_cramer H Tv$1 + H$k$2 * ns_cramer H Tv$2 = Tv$k`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 MP_TAC (DISJ_CASES_THEN SUBST1_TAC)) THEN
  REWRITE_TAC[ns_cramer; ns_det2; VECTOR_2] THEN CONV_TAC REAL_FIELD);;

(* Copies of NS_PF_CORE_RTCOV_SCALE, REVEC_CX, H_FST, H_COLS of              *)
(* ns_pf_cycle_core.ml, renamed, to keep the dependencies of this file       *)
(* minimal.                                                                  *)
let NS_PF_CX_RTCOV_SCALE = prove
 (`!(A:real^3) l. ns_rtcov (l % A) (vec 0) = (l pow 2) % ns_rtcov A (vec 0)`,
  REWRITE_TAC[ns_rtcov; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_MUL_COMPONENT;
              VEC_COMPONENT] THEN REAL_ARITH_TAC);;

let NS_PF_CX_REVEC_CX = prove
 (`!(a:num->real^(3,2)finite_sum->complex) r (B:real^3) p.
     (!i. a i p = Cx(r * B$i)) ==> ns_revec a p = r % B /\ ns_imvec a p = vec 0`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_revec; ns_imvec; RE_CX; IM_CX; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3;
                  VECTOR_MUL_COMPONENT; VEC_COMPONENT]);;

let NS_PF_CX_H_FST = prove
 (`!(c:ns69ctx) (g:ns69geo) th n (a:int#int#int) (x:real^3) y.
     ns_pf_cov_H c g th n a (pastecart x y) = ns_pf_cov_H c g th n a (pastecart x (vec 0))`,
  REWRITE_TAC[ns_pf_cov_H; FSTCART_PASTECART]);;

let NS_PF_CX_H_COLS = prove
 (`!(c:ns69ctx) (g:ns69geo) th n (a:int#int#int) (p:real^(3,2)finite_sum) k.
     (n,a,T) IN ns_labels c g /\ (k = 1 \/ k = 2)
     ==> ns_pf_cov_H c g th n a p$k$1 = ns_pf_cov_col c g th (n,a,T) (fstcart p)$k /\
         ns_pf_cov_H c g th n a p$k$2 = ns_pf_cov_col c g th (n,a,F) (fstcart p)$k`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[ns_pf_cov_H] THEN
  ASM_SIMP_TAC[LAMBDA_BETA; DIMINDEX_2; ARITH]);;

(* The covariance of one signed primary wave, pointwise.                      *)
let NS_PF_CX_W0_POINT = prove
 (`!(c:ns69ctx) (g:ns69geo) th n (a:int#int#int) s (x:real^3) (y:real^2).
     x IN ns_cdom (ns69_h c) /\ ns69_Xa c < ns_Xc (ns69_h c) x /\ ns_Xc (ns69_h c) x < ns69_Xb c
     ==> ns_rtcov (&2 % ns_revec (ns_pf_cov_w0 c g th (n,a,s) (&1)) (pastecart x y))
                  (&2 % ns_imvec (ns_pf_cov_w0 c g th (n,a,s) (&1)) (pastecart x y)) =
         ((&2 * (sqrt(ns_beps (ns69_h c) n) / &2 * ns_lcut c g (n,a,T) x *
                 sqrt(ns_cramer (ns_pf_cov_H c g th n a (pastecart x (vec 0))) (ns_T0star c x)$
                      (if s then 1 else 2)))) pow 2) %
         ns_rtcov (ns_pf_cov_bhat c g th (n,a,s) (pastecart x y)) (vec 0)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_pf_cov_w0 c g th (n,a,s) (&1)`;
                 `sqrt(ns_beps (ns69_h c) n) / &2 * ns_lcut c g (n,a,T) x *
                  sqrt(ns_cramer (ns_pf_cov_H c g th n a (pastecart x (vec 0))) (ns_T0star c x)$
                       (if s then 1 else 2))`;
                 `ns_pf_cov_bhat c g th (n,a,s) (pastecart x y)`; `pastecart (x:real^3) (y:real^2)`]
    NS_PF_CX_REVEC_CX) THEN
  ANTS_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ns_pf_cov_w0; ns_cshell; ns_shell; IN_ELIM_THM; FSTCART_PASTECART] THEN
    ASM_REWRITE_TAC[ns_lband; ns_lbox] THEN AP_TERM_TAC THEN
    ONCE_REWRITE_TAC[NS_PF_CX_H_FST] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  REWRITE_TAC[VECTOR_MUL_RZERO; VECTOR_MUL_ASSOC; NS_PF_CX_RTCOV_SCALE]);;

(* The integrand of the covariance columns is integrable over the torus.      *)
let NS_PF_CX_RTCOV_INTEGRABLE = prove
 (`!(c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab (x:real^3).
     ns69_fixed c /\ ns_geo_base c g /\ ns_slot_system c g /\
     smooth_map_on (ns_Edom c g lab) (th lab) /\ x IN ns_cdom (ns69_h c)
     ==> (\y. ns_rtcov (ns_pf_cov_bhat c g th lab (pastecart x y)) (vec 0))
         integrable_on interval[vec 0,vec 1]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
  SUBGOAL_THEN `(\y:real^2. ns_pf_cov_bhat c g th lab (pastecart x y)) continuous_on interval[vec 0,vec 1]`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(\y:real^2. ns_pf_cov_bhat c g th lab (pastecart x y)) =
                  ns_pf_cov_bhat c g th lab o (\y. pastecart x y)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN MATCH_MP_TAC NS_PF_CE_BHAT_SMOOTH THEN
        ASM_REWRITE_TAC[];
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; ns_ldom; IN_ELIM_THM; FSTCART_PASTECART] THEN
        ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\y:real^2. ns_rtcov (ns_pf_cov_bhat c g th lab (pastecart x y)) (vec 0)) =
                (\y. (&1 / &2) % vector[ns_pf_cov_bhat c g th lab (pastecart x y)$1 *
                                         ns_pf_cov_bhat c g th lab (pastecart x y)$2;
                                         ns_pf_cov_bhat c g th lab (pastecart x y)$1 *
                                         ns_pf_cov_bhat c g th lab (pastecart x y)$3]:real^2)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_rtcov; VEC_COMPONENT; REAL_MUL_LZERO; REAL_ADD_RID]; ALL_TAC] THEN
  MP_TAC(ISPECL [`\y:real^2. ns_pf_cov_bhat c g th lab (pastecart x y)`;
                 `\y:real^2. ns_pf_cov_bhat c g th lab (pastecart x y)`;
                 `\(u:real^3) (v:real^3). (&1 / &2) % vector[u$1 * v$2; u$1 * v$3]:real^2`;
                 `interval[vec 0:real^2,vec 1]`] BILINEAR_CONTINUOUS_ON_COMPOSE) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[bilinear; linear; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_MUL_COMPONENT;
              VECTOR_ADD_COMPONENT] THEN
  REPEAT STRIP_TAC THEN REAL_ARITH_TAC);;

print_string "NS_PF_CX_E4A_LOADED\n";;

(* The torus mean of the k-th component of a covariance column integrand.    *)
let NS_PF_CX_COL_COMPONENT = prove
 (`!(c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab (x:real^3) k.
     (\y. ns_rtcov (ns_pf_cov_bhat c g th lab (pastecart x y)) (vec 0)) integrable_on interval[vec 0,vec 1] /\
     (k = 1 \/ k = 2)
     ==> (\y. lift(ns_rtcov (ns_pf_cov_bhat c g th lab (pastecart x y)) (vec 0)$k))
           integrable_on interval[vec 0,vec 1] /\
         integral (interval[vec 0,vec 1])
                  (\y. lift(ns_rtcov (ns_pf_cov_bhat c g th lab (pastecart x y)) (vec 0)$k)) =
         lift(ns_pf_cov_col c g th lab x$k)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC) THEN
  SUBGOAL_THEN `linear (\v:real^2. lift(v$k))` ASSUME_TAC THENL
   [MATCH_MP_TAC LINEAR_LIFT_DOLLAR_COMPONENT THEN REWRITE_TAC[DIMINDEX_2] THEN ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(\y. lift(ns_rtcov (ns_pf_cov_bhat c g th lab (pastecart x y)) (vec 0)$k)) =
                (\v:real^2. lift(v$k)) o (\y. ns_rtcov (ns_pf_cov_bhat c g th lab (pastecart x y)) (vec 0))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  ASM_SIMP_TAC[INTEGRABLE_LINEAR; INTEGRAL_LINEAR] THEN
  REWRITE_TAC[ns_pf_cov_col; ns_ymean]);;

(* The covariance identity (7.26) for w0.                                      *)
let NS_PF_CX_W0_YMEAN = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
    U n (a:int#int#int) (x:real^3) k.
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us C c1 th /\ ns_pf_cx_hok c g th U /\
     ns69g_n0 g <= n /\ x IN ns_cdom (ns69_h c) /\
     ns69_Xa c < ns_Xc (ns69_h c) x /\ ns_Xc (ns69_h c) x < ns69_Xb c /\ (k = 1 \/ k = 2)
     ==> drop(ns_ymean (\p. lift(sum {T, F}
                (\s. ns_rtcov (&2 % ns_revec (ns_pf_cov_w0 c g th (n,a,s) (&1)) p)
                              (&2 % ns_imvec (ns_pf_cov_w0 c g th (n,a,s) (&1)) p)$k))) x) =
         ns_beps (ns69_h c) n * ns_lcut c g (n,a,T) x pow 2 * ns_T0star c x$k`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC))))))) THEN
  MP_TAC(ASSUME `ns69_setup c g us`) THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CLASSES_FIXED_FACTS) THEN STRIP_TAC THEN
  REWRITE_TAC[ns_ymean] THEN
  SUBGOAL_THEN
   `(\y:real^2. lift(sum {T, F}
       (\s. ns_rtcov (&2 % ns_revec (ns_pf_cov_w0 c g th (n,a,s) (&1)) (pastecart x y))
                     (&2 % ns_imvec (ns_pf_cov_w0 c g th (n,a,s) (&1)) (pastecart x y))$k))) =
    (\y. (&2 * (sqrt(ns_beps (ns69_h c) n) / &2 * ns_lcut c g (n,a,T) x *
                sqrt(ns_cramer (ns_pf_cov_H c g th n a (pastecart x (vec 0))) (ns_T0star c x)$1))) pow 2 %
         lift(ns_rtcov (ns_pf_cov_bhat c g th (n,a,T) (pastecart x y)) (vec 0)$k) +
         (&2 * (sqrt(ns_beps (ns69_h c) n) / &2 * ns_lcut c g (n,a,T) x *
                sqrt(ns_cramer (ns_pf_cov_H c g th n a (pastecart x (vec 0))) (ns_T0star c x)$2))) pow 2 %
         lift(ns_rtcov (ns_pf_cov_bhat c g th (n,a,F) (pastecart x y)) (vec 0)$k))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:real^2` THEN REWRITE_TAC[NS_PF_COV_SUM_TF] THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                  `n:num`; `a:int#int#int`; `T`; `x:real^3`; `y:real^2`] NS_PF_CX_W0_POINT) THEN
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                  `n:num`; `a:int#int#int`; `F`; `x:real^3`; `y:real^2`] NS_PF_CX_W0_POINT) THEN
    ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
    REWRITE_TAC[VECTOR_MUL_COMPONENT; LIFT_ADD; LIFT_CMUL];
    ALL_TAC] THEN
  ASM_CASES_TAC `ns_lcut c g (n,a,T) x = &0` THENL
   [ASM_REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; REAL_POW_ZERO; ARITH_EQ; VECTOR_MUL_LZERO;
                    VECTOR_ADD_LID; INTEGRAL_0; DROP_VEC] THEN
    CONV_TAC NUM_REDUCE_CONV THEN REWRITE_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO; INTEGRAL_0; DROP_VEC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `a:int#int#int`; `pastecart (x:real^3) (vec 0:real^2)`]
    NS_PF_CX_DOM_D) THEN
  ASM_REWRITE_TAC[FSTCART_PASTECART; ns_cshell; ns_shell; IN_ELIM_THM] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!s. (n,a,s) IN ns_labels c g` ASSUME_TAC THENL
   [UNDISCH_TAC `(n,a,T) IN ns_labels c g` THEN REWRITE_TAC[ns_labels; IN_ELIM_THM; ns_lband; ns_lbox];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. (\y. ns_rtcov (ns_pf_cov_bhat c g th (n,a,s) (pastecart x y)) (vec 0))
        integrable_on interval[vec 0,vec 1]`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_CX_RTCOV_INTEGRABLE THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ns_pf_cov_hpulse c g us C c1 th` THEN REWRITE_TAC[ns_pf_cov_hpulse] THEN
    DISCH_THEN(MP_TAC o SPEC `(n,a,s):num#(int#int#int)#bool` o CONJUNCT1) THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                `(n,a,T):num#(int#int#int)#bool`; `x:real^3`; `k:num`] NS_PF_CX_COL_COMPONENT) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                `(n,a,F):num#(int#int#int)#bool`; `x:real^3`; `k:num`] NS_PF_CX_COL_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[INTEGRAL_ADD; INTEGRABLE_CMUL; INTEGRAL_CMUL; DROP_ADD; DROP_CMUL; LIFT_DROP] THEN
  UNDISCH_TAC `ns_pf_cx_hok c g th U` THEN REWRITE_TAC[ns_pf_cx_hok] THEN
  DISCH_THEN(MP_TAC o SPECL [`n:num`; `a:int#int#int`] o CONJUNCT2) THEN STRIP_TAC THEN
  SUBGOAL_THEN `pastecart (x:real^3) (vec 0:real^2) IN U (n:num) (a:int#int#int)` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MATCH_MP_TAC o REWRITE_RULE[SUBSET] o
      check (fun th -> can (find_term (fun t -> t = `ns_sbox`)) (concl th) && not(is_forall(concl th)))) THEN
    ASM_REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART; ns_cshell; ns_shell];
    ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `pastecart (x:real^3) (vec 0:real^2)` o
    check (fun th -> can (find_term (fun t -> t = `ns_strict_cone`)) (concl th))) THEN
  ASM_REWRITE_TAC[ns_strict_cone; FSTCART_PASTECART] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                `n:num`; `a:int#int#int`; `pastecart (x:real^3) (vec 0:real^2)`; `k:num`] NS_PF_CX_H_COLS) THEN
  ASM_REWRITE_TAC[FSTCART_PASTECART] THEN
  DISCH_THEN(CONJUNCTS_THEN (SUBST1_TAC o SYM)) THEN
  MP_TAC(ISPECL [`ns_pf_cov_H c g th n a (pastecart (x:real^3) (vec 0:real^2))`; `ns_T0star c x`; `k:num`]
    NS_PF_CX_CRAMER_SOLVE) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`ns69_h c`; `n:num`] NS_PF_CLASSES_BEPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `sqrt(ns_beps (ns69_h c) n) pow 2 = ns_beps (ns69_h c) n` MP_TAC THENL
   [MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(ns_cramer (ns_pf_cov_H c g th n a (pastecart (x:real^3) (vec 0:real^2))) (ns_T0star c x)$1) pow 2 =
                ns_cramer (ns_pf_cov_H c g th n a (pastecart x (vec 0))) (ns_T0star c x)$1 /\
                sqrt(ns_cramer (ns_pf_cov_H c g th n a (pastecart x (vec 0))) (ns_T0star c x)$2) pow 2 =
                ns_cramer (ns_pf_cov_H c g th n a (pastecart x (vec 0))) (ns_T0star c x)$2`
  MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`sqrt(ns_beps (ns69_h c) n)`, `se:real`) THEN
  SPEC_TAC(`sqrt(ns_cramer (ns_pf_cov_H c g th n a (pastecart (x:real^3) (vec 0:real^2))) (ns_T0star c x)$1)`,
           `s1:real`) THEN
  SPEC_TAC(`sqrt(ns_cramer (ns_pf_cov_H c g th n a (pastecart (x:real^3) (vec 0:real^2))) (ns_T0star c x)$2)`,
           `s2:real`) THEN
  SPEC_TAC(`ns_cramer (ns_pf_cov_H c g th n a (pastecart (x:real^3) (vec 0:real^2))) (ns_T0star c x)$1`,
           `y1:real`) THEN
  SPEC_TAC(`ns_cramer (ns_pf_cov_H c g th n a (pastecart (x:real^3) (vec 0:real^2))) (ns_T0star c x)$2`,
           `y2:real`) THEN
  SPEC_TAC(`ns_pf_cov_H c g th n a (pastecart (x:real^3) (vec 0:real^2))$k$1`, `h1:real`) THEN
  SPEC_TAC(`ns_pf_cov_H c g th n a (pastecart (x:real^3) (vec 0:real^2))$k$2`, `h2:real`) THEN
  SPEC_TAC(`ns_T0star c x$k`, `t:real`) THEN
  SPEC_TAC(`ns_lcut c g (n,a,T) x`, `l:real`) THEN
  SPEC_TAC(`ns_beps (ns69_h c) n`, `ep:real`) THEN
  REPEAT GEN_TAC THEN CONV_TAC REAL_RING);;

print_string "NS_PF_CX_E4_LOADED\n";;

(* ========================================================================= *)
(* Fragment e5: ns_primary for w0 and the explicit Proposition 7.5          *)
(* (NS_PF_COV_PROP_7_5_EXPLICIT, with the hypothesis 0 < c1): eventually    *)
(* in n0, for every strong homogeneous pulse th, the covariance matrices    *)
(* H th satisfy ns_covmat_ok and the amplitudes w0 th satisfy ns_primary.   *)
(* ========================================================================= *)

(* The open set U of ns_pf_cov_sbox2_ok.                                      *)
let NS_PF_CX_HOK = prove
 (`!(c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3).
     ns_pf_cov_sbox2_ok c g (ns_pf_cov_H c g th) ==> ?U. ns_pf_cx_hok c g th U`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_cov_sbox2_ok; ns_pf_cx_hok] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[FST; SND] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2
    (X_CHOOSE_TAC `U:num->int#int#int->real^(3,2)finite_sum->bool`) (K ALL_TAC))) THEN
  EXISTS_TAC `U:num->int#int#int->real^(3,2)finite_sum->bool` THEN ASM_REWRITE_TAC[]);;

(* The amplitudes w0 are primary data.                                         *)
let NS_PF_CX_PRIMARY = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3).
     ns69_setup c g us /\ 8 <= ns69g_n0 g /\ ns_pf_cov_hpulse c g us C c1 th /\
     ns_pf_cov_sbox2_ok c g (ns_pf_cov_H c g th) /\
     (!lab. lab IN ns_labels c g ==> &0 < ns_llam0 c g lab)
     ==> ns_primary c g us (ns_pf_cov_w0 c g th)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_CX_HOK) THEN
  DISCH_THEN(X_CHOOSE_TAC `U:num->int#int#int->real^(3,2)finite_sum->bool`) THEN
  REWRITE_TAC[ns_primary] THEN REPEAT CONJ_TAC THENL
   [REPEAT STRIP_TAC THEN REWRITE_TAC[FUN_EQ_THM; ns_pf_cov_w0] THEN ASM_REWRITE_TAC[];
    REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_cov_w0] THEN
    REPEAT COND_CASES_TAC THEN REWRITE_TAC[CNJ_CX] THEN ASM_MESON_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CX_W0_CUT THEN
    MAP_EVERY EXISTS_TAC [`C:real`; `c1:real`; `U:num->int#int#int->real^(3,2)finite_sum->bool`] THEN
    ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_CX_W0_YMEAN THEN
    MAP_EVERY EXISTS_TAC [`us:real`; `C:real`; `c1:real`; `U:num->int#int#int->real^(3,2)finite_sum->bool`] THEN
    ASM_REWRITE_TAC[]]);;

(* Proposition 7.5, explicit form.  The hypothesis 0 < c1 is needed: for     *)
(* c1 <= 0 <= C the zero pulse th = 0 satisfies ns_pf_cov_hpulse, but then   *)
(* H = 0 and ns_covmat_ok fails.                                             *)
let NS_PF_COV_PROP_7_5_EXPLICIT = prove
 (`!(c:ns69ctx) (g:ns69geo) us C c1.
    ns69_setup c g us /\ &0 < c1 /\ ns_eventually_g g (\g'. ns_pf_cov_ucone c g' us)
    ==> ?N. !n1 (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3).
              N <= n1 /\ ns_pf_cov_hpulse c (ns69g_with_n0 g n1) us C c1 th
              ==> ns_covmat_ok c (ns69g_with_n0 g n1) (ns_pf_cov_H c (ns69g_with_n0 g n1) th) /\
                  ns_primary c (ns69g_with_n0 g n1) us (ns_pf_cov_w0 c (ns69g_with_n0 g n1) th)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `C:real`; `c1:real`] NS_PF_COV_H_SBOX2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `N0:num` (LABEL_TAC "hs")) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`] NS_PF_PHASE_LEMMA_7_1_STRONG) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C':real` (X_CHOOSE_THEN `c1':real` STRIP_ASSUME_TAC)) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE I [ns_eventually_g] o
    check (fun th -> can (find_term (fun t -> t = `ns_llam0`)) (concl th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `N1:num` (LABEL_TAC "strong")) THEN
  MP_TAC(ASSUME `ns69_setup c g us`) THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  EXISTS_TAC `MAX N0 (MAX N1 (MAX (ns69g_n0 g) 8))` THEN
  MAP_EVERY X_GEN_TAC [`n1:num`; `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`] THEN
  REWRITE_TAC[ARITH_RULE `MAX a b <= n <=> a <= n /\ b <= n`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69_setup c (ns69g_with_n0 g n1) us` ASSUME_TAC THENL
   [REWRITE_TAC[ns69_setup] THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_LABELS_GEO_BASE_MONO THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_LABELS_SLOT_MONO THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REMOVE_THEN "hs" (MP_TAC o SPECL [`n1:num`; `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!lab. lab IN ns_labels c (ns69g_with_n0 g n1) ==> &0 < ns_llam0 c (ns69g_with_n0 g n1) lab`
  ASSUME_TAC THENL
   [X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
    REMOVE_THEN "strong" (MP_TAC o SPEC `n1:num`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(X_CHOOSE_THEN `Bf:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^3`
      (X_CHOOSE_THEN `Bl:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3^2`
      (X_CHOOSE_THEN `E:num#(int#int#int)#bool->real^(3,2)finite_sum->real^2^2`
       (MP_TAC o CONJUNCT1)))) THEN
    DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool`) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_CX_COVMAT THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_LABELS_GEO_BASE_MONO THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_CX_PRIMARY THEN
    MAP_EVERY EXISTS_TAC [`C:real`; `c1:real`] THEN ASM_REWRITE_TAC[NS_PF_LABELS_WITH_N0]]);;

print_string "NS_PF_CX_E5_LOADED\n";;

