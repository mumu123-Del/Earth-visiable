(* ========================================================================= *)
(* Unit ns_pf_cov_hscol: the covariance column                               *)
(* formula (7.27) for the homogeneous pulses th of Lemma 7.4: by the torus   *)
(* unfolding NS_PF_UNFOLD, C(b) = (1 + bg^2) (int chig^2) int Q(x,t) dt on    *)
(* [-r0, r0], with Q = (1/2) psi((t + r0)/(2 r0))^2 (th_r th_th, th_r th_z)  *)
(* at the canonical point of rectangle coordinate t (NS_PF_HS_COL_PROD).     *)
(* Also the scalar h of (7.27) and the leading direction m of (7.28), for   *)
(* the estimates of Proposition 7.5.  Base of ns_pf_cov_hsbox.ml.            *)
(*                                                                           *)
(* Fragment k0: setup facts.                                                 *)
(* ========================================================================= *)

needs "src/ns_pf_cov.ml";;
needs "src/ns_pf_pulse_l74.ml";;
needs "src/ns_pf_unfold.ml";;

prioritize_real();;

type_invention_error := true;;

let NS_PF_HS_SETUP_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
     ns69_setup c g us
     ==> ns69_fixed c /\ ns_slot_system c g /\ &0 < ns69g_r0 g /\ 1 <= ns69g_n0 g /\
         (!s. ~(ns69g_chig g s = &0) ==> abs s < ns69g_r0 g) /\
         (!s. ~(ns69g_psi g s = &0) ==> abs(s - &1 / &2) < &1 / &3) /\
         smooth_map_on (:real^1) (lift o ns69g_chig g o drop) /\
         smooth_map_on (:real^1) (lift o ns69g_psi g o drop) /\
         (?s. ~(ns69g_chig g s = &0)) /\
         (!s. &0 <= ns69g_chig g s /\ ns69g_chig g s <= &1) /\
         (!s. &0 <= ns69g_psi g s /\ ns69g_psi g s <= &1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns69_setup; ns_geo_base] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[ns_slot_system; ARITH_RULE `4 <= n ==> 1 <= n`]);;

let NS_PF_HS_CBAND_POS = prove
 (`!h n. &0 < ns_cband h n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_cband] THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[ns_Tg] THEN
    MP_TAC(SPEC `&2` SQRT_POS_LE) THEN REAL_ARITH_TAC;
    MATCH_MP_TAC RPOW_POS_LT THEN REWRITE_TAC[ns_bQ] THEN
    MATCH_MP_TAC REAL_LT_INV THEN MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC]);;

(* v / L in rectangle coordinates.                                           *)
let NS_PF_HS_VL = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2).
     &0 < ns69g_r0 g
     ==> ns_vcoord c g lab H / ns_Ls c g lab =
         (SND(ns_rpair c g lab H) + ns69g_r0 g) / (&2 * ns69g_r0 g)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_vcoord; ns_Ls] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_HS_CBAND_POS) THEN
  UNDISCH_TAC `&0 < ns69g_r0 g` THEN CONV_TAC REAL_FIELD);;

(* ========================================================================= *)
(* Fragment h1: bhat in rectangle coordinates.  For a label and a slow point *)
(* x of the chart domain, the auxiliary field y |-> bhat(x, y) is the       *)
(* unfolding (NS_PF_UNFOLD's ns_pf_unf) of its rectangle form bz(x, z):     *)
(*   bz(x, z) = chig(z1) psi((z2 + r0) / (2 r0)) th(x, yz(z))               *)
(* on the open r0-square, zero outside, where yz(z) is the canonical torus   *)
(* point of the rectangle coordinates z (th depends on y only through v).    *)
(* ========================================================================= *)

let ns_pf_hs_yz = new_definition
 `ns_pf_hs_yz (c:ns69ctx) (g:ns69geo) (lab:num#(int#int#int)#bool) (z:real^2) =
    ns_Jipow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))
             (ns69g_cen g lab + z$1 % ns_vr + z$2 % ns_vt)`;;

let ns_pf_hs_bz = new_definition
 `ns_pf_hs_bz (c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
              (lab:num#(int#int#int)#bool) (x:real^3) (z:real^2) =
    if abs(z$1) < ns69g_r0 g /\ abs(z$2) < ns69g_r0 g
    then (ns69g_chig g (z$1) * ns69g_psi g ((z$2 + ns69g_r0 g) / (&2 * ns69g_r0 g))) %
         th lab (pastecart x (ns_pf_hs_yz c g lab z))
    else vec 0`;;

let NS_PF_HS_YZ_JPOW = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (z:real^2).
     ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))
             (ns_pf_hs_yz c g lab z) =
     ns69g_cen g lab + z$1 % ns_vr + z$2 % ns_vt + vec 0`,
  REWRITE_TAC[ns_pf_hs_yz; NS_PF_CLASSES_JPOW_JIPOW; VECTOR_ADD_RID]);;

let NS_PF_HS_ZVEC_0 = prove
 (`ns_zvec (vec 0:real^2)`,
  REWRITE_TAC[ns_zvec; VEC_COMPONENT; INTEGER_CLOSED]);;

(* The canonical point has rectangle coordinates z and lies in E+.          *)
let NS_PF_HS_YZ_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (z:real^2).
     ns_slot_system c g /\ abs(z$1) < &2 * ns69g_r0 g /\ abs(z$2) < &2 * ns69g_r0 g
     ==> ns_rpair c g lab (ns_pf_hs_yz c g lab z) = (z$1,z$2) /\
         ns_pf_hs_yz c g lab z IN ns_orect c g (&2 * ns69g_r0 g) lab`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_COV_RPAIR_EQ THEN EXISTS_TAC `vec 0:real^2` THEN
    ASM_REWRITE_TAC[NS_PF_HS_YZ_JPOW; NS_PF_HS_ZVEC_0];
    REWRITE_TAC[ns_orect; IN_ELIM_THM] THEN
    MAP_EVERY EXISTS_TAC [`(z:real^2)$1`; `(z:real^2)$2`; `vec 0:real^2`] THEN
    ASM_REWRITE_TAC[NS_PF_HS_YZ_JPOW; NS_PF_HS_ZVEC_0]]);;

(* bhat at a torus point with a representation of size < r0.                 *)
let NS_PF_HS_BHAT_IN = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 th lab (x:real^3) (y:real^2) (z:real^2) (k:real^2).
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us Cp c1 th /\ lab IN ns_labels c g /\
     x IN ns_cdom (ns69_h c) /\
     abs(z$1) < ns69g_r0 g /\ abs(z$2) < ns69g_r0 g /\ ns_zvec k /\
     ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) y =
     ns69g_cen g lab + z$1 % ns_vr + z$2 % ns_vt + k
     ==> ns_pf_cov_bhat c g th lab (pastecart x y) = ns_pf_hs_bz c g th lab x z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_HS_SETUP_FACTS) THEN
  SUBGOAL_THEN `abs((z:real^2)$1) < &2 * ns69g_r0 g /\ abs(z$2) < &2 * ns69g_r0 g` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_rpair c g lab y = ((z:real^2)$1,z$2)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_COV_RPAIR_EQ THEN EXISTS_TAC `k:real^2` THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `z:real^2`] NS_PF_HS_YZ_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(y:real^2) IN ns_rect c g (ns69g_r0 g) lab /\ y IN ns_orect c g (&2 * ns69g_r0 g) lab`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_rect; ns_orect; IN_ELIM_THM] THEN CONJ_TAC THEN
    MAP_EVERY EXISTS_TAC [`(z:real^2)$1`; `(z:real^2)$2`; `k:real^2`] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab (pastecart x y) =
                th lab (pastecart x (ns_pf_hs_yz c g lab z))` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pf_cov_hpulse c g us Cp c1 th` THEN REWRITE_TAC[ns_pf_cov_hpulse] THEN
    DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    ASM_REWRITE_TAC[ns_Edom; IN_ELIM_THM; FSTCART_PASTECART; SNDCART_PASTECART; ns_ldom] THEN
    ASM_REWRITE_TAC[ns_vcoord];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_pf_cov_bhat; SNDCART_PASTECART; ns_pf_hs_bz] THEN
  ASM_SIMP_TAC[NS_PF_HS_VL]);;

(* bhat vanishes at torus points without a representation of size < r0.    *)
let NS_PF_HS_BHAT_OUT = prove
 (`!(c:ns69ctx) (g:ns69geo) us th lab (x:real^3) (y:real^2).
     ns69_setup c g us /\
     ~(?z k. abs((z:real^2)$1) < ns69g_r0 g /\ abs(z$2) < ns69g_r0 g /\ ns_zvec k /\
             ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) y =
             ns69g_cen g lab + z$1 % ns_vr + z$2 % ns_vt + k)
     ==> ns_pf_cov_bhat c g th lab (pastecart x y) = vec 0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_HS_SETUP_FACTS) THEN
  REWRITE_TAC[ns_pf_cov_bhat; SNDCART_PASTECART] THEN COND_CASES_TAC THEN REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o REWRITE_RULE[ns_rect; IN_ELIM_THM] o
                check (fun th -> can (find_term (fun t -> t = `ns_rect`)) (concl th))) THEN
  DISCH_THEN(X_CHOOSE_THEN `xi:real` (X_CHOOSE_THEN `et:real` (X_CHOOSE_THEN `k:real^2`
    STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `ns_rpair c g lab y = (xi,et)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_COV_RPAIR_EQ THEN EXISTS_TAC `k:real^2` THEN ASM_REWRITE_TAC[] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_HS_VL; VECTOR_MUL_EQ_0; REAL_ENTIRE] THEN DISJ1_TAC THEN
  SUBGOAL_THEN `abs xi = ns69g_r0 g \/ abs et = ns69g_r0 g` MP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`vector[xi; et]:real^2`; `k:real^2`] o
                  REWRITE_RULE[NOT_EXISTS_THM]) THEN
    ASM_REWRITE_TAC[VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THENL
   [DISJ1_TAC THEN ASM_MESON_TAC[REAL_LT_REFL];
    DISJ2_TAC THEN
    SUBGOAL_THEN `(et + ns69g_r0 g) / (&2 * ns69g_r0 g) = &1 \/ (et + ns69g_r0 g) / (&2 * ns69g_r0 g) = &0`
    ASSUME_TAC THENL
     [SUBGOAL_THEN `et = ns69g_r0 g \/ et = --(ns69g_r0 g)` MP_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THENL
       [DISJ1_TAC THEN UNDISCH_TAC `&0 < ns69g_r0 g` THEN CONV_TAC REAL_FIELD;
        DISJ2_TAC THEN REWRITE_TAC[REAL_ADD_LINV; real_div; REAL_MUL_LZERO]];
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term (fun t -> t = `ns69g_psi g`)) (concl th) &&
                                            can (find_term (fun t -> t = `&1 / &3`)) (concl th) &&
                                            is_forall(concl th))) THEN
    DISCH_THEN(MP_TAC o SPEC `(et + ns69g_r0 g) / (&2 * ns69g_r0 g)`) THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (fun th -> is_disj(concl th) &&
                    can (find_term (fun t -> t = `&2 * ns69g_r0 g`)) (concl th))) THEN
    REAL_ARITH_TAC]);;

(* The rtcov integrand is the unfolding of its rectangle form.              *)
let NS_PF_HS_BHAT_UNF = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 th lab (x:real^3) (y:real^2).
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us Cp c1 th /\ lab IN ns_labels c g /\
     x IN ns_cdom (ns69_h c)
     ==> ns_rtcov (ns_pf_cov_bhat c g th lab (pastecart x y)) (vec 0) =
         ns_pf_unf (\z. ns_rtcov (ns_pf_hs_bz c g th lab x z) (vec 0)) (ns69g_cen g lab) (ns69g_r0 g)
                   (ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_pf_unf] THEN COND_CASES_TAC THENL
   [FIRST_ASSUM(MP_TAC o SELECT_RULE o
      check (fun th -> is_exists(concl th))) THEN
    REWRITE_TAC[] THEN
    ABBREV_TAC `z0 = @z:real^2. ?k:real^2. abs(z$1) < ns69g_r0 g /\ abs(z$2) < ns69g_r0 g /\ ns_zvec k /\
                      ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) y =
                      ns69g_cen g lab + z$1 % ns_vr + z$2 % ns_vt + k` THEN
    DISCH_THEN(X_CHOOSE_THEN `k0:real^2` STRIP_ASSUME_TAC) THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC NS_PF_HS_BHAT_IN THEN
    MAP_EVERY EXISTS_TAC [`us:real`; `Cp:real`; `c1:real`; `k0:real^2`] THEN ASM_REWRITE_TAC[];
    MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`;
                  `lab:num#(int#int#int)#bool`; `x:real^3`; `y:real^2`] NS_PF_HS_BHAT_OUT) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[ns_rtcov; VEC_COMPONENT; REAL_MUL_LZERO; REAL_ADD_LID] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_MUL_COMPONENT; VEC_COMPONENT] THEN
    REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* Fragment h2: the column formula (7.27).  The covariance column of a      *)
(* label at a chart point x is (1 + bg^2) times the square integral of the  *)
(* rectangle form; the rectangle form is chig(z1)^2 Q(z2), so the column is *)
(* (1 + bg^2) (int chig^2) (int Q).                                          *)
(* ========================================================================= *)

let NS_PF_HS_JGINV_LINEAR = prove
 (`linear ns_Jginv`,
  REWRITE_TAC[linear; ns_Jginv; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
              VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REPEAT STRIP_TAC THEN REAL_ARITH_TAC);;

let NS_PF_HS_JIPOW_LINEAR = prove
 (`!d. linear (ns_Jipow d)`,
  INDUCT_TAC THENL
   [SUBGOAL_THEN `ns_Jipow 0 = (\y:real^2. y)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_Jipow]; REWRITE_TAC[LINEAR_ID]];
    SUBGOAL_THEN `ns_Jipow (SUC d) = ns_Jginv o ns_Jipow d` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_Jipow; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC LINEAR_COMPOSE THEN ASM_REWRITE_TAC[NS_PF_HS_JGINV_LINEAR]]);;

let NS_PF_HS_YZ_CONT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (x:real^3).
     (\z. pastecart x (ns_pf_hs_yz c g lab z)) continuous_on (:real^2)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
  REWRITE_TAC[CONTINUOUS_ON_CONST; ns_pf_hs_yz] THEN
  MATCH_MP_TAC LINEAR_CONTINUOUS_ON_COMPOSE THEN REWRITE_TAC[NS_PF_HS_JIPOW_LINEAR] THEN
  MATCH_MP_TAC CONTINUOUS_ON_ADD THEN REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
  MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN REWRITE_TAC[linear] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN VECTOR_ARITH_TAC);;

(* The cutoff factor vanishes on the boundary of the r0-square.              *)
let NS_PF_HS_CUT_EDGE = prove
 (`!(c:ns69ctx) (g:ns69geo) us (z:real^2).
     ns69_setup c g us /\ abs(z$1) <= ns69g_r0 g /\ abs(z$2) <= ns69g_r0 g /\
     ~(abs(z$1) < ns69g_r0 g /\ abs(z$2) < ns69g_r0 g)
     ==> ns69g_chig g (z$1) * ns69g_psi g ((z$2 + ns69g_r0 g) / (&2 * ns69g_r0 g)) = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_HS_SETUP_FACTS) THEN
  REWRITE_TAC[REAL_ENTIRE] THEN
  ASM_CASES_TAC `abs((z:real^2)$1) < ns69g_r0 g` THENL
   [DISJ2_TAC THEN
    SUBGOAL_THEN `abs((z:real^2)$2) = ns69g_r0 g` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `((z:real^2)$2 + ns69g_r0 g) / (&2 * ns69g_r0 g) = &1 \/
                  ((z:real^2)$2 + ns69g_r0 g) / (&2 * ns69g_r0 g) = &0` ASSUME_TAC THENL
     [SUBGOAL_THEN `(z:real^2)$2 = ns69g_r0 g \/ z$2 = --(ns69g_r0 g)` MP_TAC THENL
       [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THENL
       [DISJ1_TAC THEN UNDISCH_TAC `&0 < ns69g_r0 g` THEN CONV_TAC REAL_FIELD;
        DISJ2_TAC THEN REWRITE_TAC[REAL_ADD_LINV; real_div; REAL_MUL_LZERO]];
      ALL_TAC] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term (fun t -> t = `ns69g_psi g`)) (concl th) &&
                                            can (find_term (fun t -> t = `&1 / &3`)) (concl th) &&
                                            is_forall(concl th))) THEN
    DISCH_THEN(MP_TAC o SPEC `((z:real^2)$2 + ns69g_r0 g) / (&2 * ns69g_r0 g)`) THEN ASM_REWRITE_TAC[] THEN
    FIRST_X_ASSUM(DISJ_CASES_THEN SUBST1_TAC o check (fun th -> is_disj(concl th) &&
                    can (find_term (fun t -> t = `&2 * ns69g_r0 g`)) (concl th))) THEN
    REAL_ARITH_TAC;
    DISJ1_TAC THEN MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `(z:real^2)$1` o
                  check (fun th -> can (find_term (fun t -> t = `ns69g_chig g`)) (concl th) &&
                                   can (find_term (fun t -> t = `abs`)) (concl th) &&
                                   is_forall(concl th))) THEN
    ASM_REWRITE_TAC[]]);;

let NS_PF_HS_SQUARE_SETS = prove
 (`!r. &0 < r
       ==> {z:real^2 | abs(z$1) <= r /\ abs(z$2) <= r} = interval[--(r % vec 1),r % vec 1] /\
           {z:real^2 | abs(z$1) < r /\ abs(z$2) < r} = interval(--(r % vec 1),r % vec 1)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_INTERVAL; DIMINDEX_2; FORALL_2; VECTOR_NEG_COMPONENT;
              VECTOR_MUL_COMPONENT; VEC_COMPONENT; REAL_MUL_RID] THEN
  REAL_ARITH_TAC);;

(* Continuity of a smooth real function of a continuous real field.         *)
let NS_PF_HS_REAL_COMPOSE = prove
 (`!(f:real->real) (u:real^2->real) s.
     smooth_map_on (:real^1) (lift o f o drop) /\ (\z. lift(u z)) continuous_on s
     ==> (\z. lift(f(u z))) continuous_on s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\z. lift((f:real->real)((u:real^2->real) z))) = (lift o f o drop) o (\z. lift(u z))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_REWRITE_TAC[]);;

(* The rectangle form is continuous on the plane.                            *)
let NS_PF_HS_BZ_CONT = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 th lab (x:real^3).
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us Cp c1 th /\ lab IN ns_labels c g /\
     x IN ns_cdom (ns69_h c)
     ==> (\z. ns_pf_hs_bz c g th lab x z) continuous_on (:real^2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_HS_SETUP_FACTS) THEN
  ABBREV_TAC `G = \z:real^2. (ns69g_chig g (z$1) * ns69g_psi g ((z$2 + ns69g_r0 g) / (&2 * ns69g_r0 g))) %
                              (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab
                                (pastecart x (ns_pf_hs_yz c g lab z))` THEN
  SUBGOAL_THEN `(\z. ns_pf_hs_bz c g th lab x z) =
                (\z. if z IN interval(--(ns69g_r0 g % vec 1),ns69g_r0 g % vec 1) then (G:real^2->real^3) z else vec 0)`
  SUBST1_TAC THENL
   [MP_TAC(SPEC `ns69g_r0 g` NS_PF_HS_SQUARE_SETS) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT2) THEN EXPAND_TAC "G" THEN
    ASM_REWRITE_TAC[FUN_EQ_THM; ns_pf_hs_bz; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(:real^2) = interval[--(ns69g_r0 g % vec 1),ns69g_r0 g % vec 1] UNION
                            ((:real^2) DIFF interval(--(ns69g_r0 g % vec 1),ns69g_r0 g % vec 1))` SUBST1_TAC THENL
   [MP_TAC(ISPECL [`--(ns69g_r0 g % vec 1):real^2`; `ns69g_r0 g % vec 1:real^2`] INTERVAL_OPEN_SUBSET_CLOSED) THEN SET_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_CASES THEN REWRITE_TAC[CLOSED_INTERVAL; CONTINUOUS_ON_CONST] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[closed; SET_RULE `(:real^N) DIFF ((:real^N) DIFF s) = s`; OPEN_INTERVAL];
    ALL_TAC;
    X_GEN_TAC `z:real^2` THEN REWRITE_TAC[IN_DIFF; IN_UNIV] THEN
    ASM_CASES_TAC `(z:real^2) IN interval(--(ns69g_r0 g % vec 1),ns69g_r0 g % vec 1)` THEN
    ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
    EXPAND_TAC "G" THEN REWRITE_TAC[VECTOR_MUL_EQ_0] THEN DISJ1_TAC THEN
    MATCH_MP_TAC NS_PF_HS_CUT_EDGE THEN MAP_EVERY EXISTS_TAC [`c:ns69ctx`; `us:real`] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `ns69g_r0 g` NS_PF_HS_SQUARE_SETS) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(fun th -> UNDISCH_TAC `(z:real^2) IN interval[--(ns69g_r0 g % vec 1),ns69g_r0 g % vec 1]` THEN
                          UNDISCH_TAC `~((z:real^2) IN interval(--(ns69g_r0 g % vec 1),ns69g_r0 g % vec 1))` THEN
                          REWRITE_TAC[GSYM th; IN_ELIM_THM]) THEN
    REAL_ARITH_TAC] THEN
  EXPAND_TAC "G" THEN MATCH_MP_TAC CONTINUOUS_ON_MUL THEN CONJ_TAC THENL
   [REWRITE_TAC[o_DEF; LIFT_CMUL] THEN MATCH_MP_TAC CONTINUOUS_ON_MUL THEN CONJ_TAC THENL
     [REWRITE_TAC[o_DEF] THEN MATCH_MP_TAC NS_PF_HS_REAL_COMPOSE THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN REWRITE_TAC[LINEAR_LIFT_COMPONENT];
      MATCH_MP_TAC NS_PF_HS_REAL_COMPOSE THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(\z:real^2. lift((z$2 + ns69g_r0 g) / (&2 * ns69g_r0 g))) =
                    (\z. inv(&2 * ns69g_r0 g) % lift(z$2) + lift(ns69g_r0 g * inv(&2 * ns69g_r0 g)))`
      SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; GSYM LIFT_CMUL; GSYM LIFT_ADD] THEN GEN_TAC THEN AP_TERM_TAC THEN
        REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_ADD THEN REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
      MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN
      MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN REWRITE_TAC[LINEAR_LIFT_COMPONENT]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\z. pastecart (x:real^3) (ns_pf_hs_yz c g lab z)`;
                 `(th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab`;
                 `interval[--(ns69g_r0 g % vec 1),ns69g_r0 g % vec 1]:real^2->bool`] CONTINUOUS_ON_COMPOSE) THEN
  REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^2)` THEN
    REWRITE_TAC[SUBSET_UNIV; NS_PF_HS_YZ_CONT];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `ns_Edom c g lab` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    UNDISCH_TAC `ns_pf_cov_hpulse c g us Cp c1 th` THEN REWRITE_TAC[ns_pf_cov_hpulse] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `z:real^2` THEN
  MP_TAC(SPEC `ns69g_r0 g` NS_PF_HS_SQUARE_SETS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM o CONJUNCT1) THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `z:real^2`] NS_PF_HS_YZ_FACTS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ASM_REWRITE_TAC[ns_Edom; IN_ELIM_THM; ns_ldom; FSTCART_PASTECART; SNDCART_PASTECART]);;

let NS_PF_HS_RTCOV_0 = prove
 (`!A:real^3. ns_rtcov A (vec 0) = (&1 / &2) % vector[A$1 * A$2; A$1 * A$3]:real^2`,
  REWRITE_TAC[ns_rtcov; VEC_COMPONENT; REAL_MUL_LZERO; REAL_ADD_RID]);;

let NS_PF_HS_RTCOV_00 = prove
 (`ns_rtcov (vec 0) (vec 0) = vec 0`,
  REWRITE_TAC[NS_PF_HS_RTCOV_0; VEC_COMPONENT; REAL_MUL_LZERO] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_MUL_COMPONENT; VEC_COMPONENT] THEN
  REAL_ARITH_TAC);;

(* rtcov of a continuous field is continuous.                                *)
let NS_PF_HS_RTCOV_CONT = prove
 (`!(A:real^2->real^3) s. A continuous_on s ==> (\z. ns_rtcov (A z) (vec 0)) continuous_on s`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_PF_HS_RTCOV_0] THEN MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN
  ONCE_REWRITE_TAC[CONTINUOUS_ON_COMPONENTWISE_LIFT] THEN
  REWRITE_TAC[DIMINDEX_2; FORALL_2; VECTOR_2; LIFT_CMUL] THEN CONJ_TAC THEN
  MATCH_MP_TAC CONTINUOUS_ON_MUL THEN REWRITE_TAC[o_DEF] THEN CONJ_TAC THEN
  MATCH_MP_TAC CONTINUOUS_ON_LIFT_COMPONENT_COMPOSE THEN ASM_REWRITE_TAC[]);;

(* The column formula (7.27), square form.                                   *)
let NS_PF_HS_COL_UNF = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 th lab (x:real^3).
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us Cp c1 th /\ lab IN ns_labels c g /\
     x IN ns_cdom (ns69_h c)
     ==> ns_pf_cov_col c g th lab x =
         (&1 + ns_bg pow 2) %
         integral (interval[--(ns69g_r0 g % vec 1),ns69g_r0 g % vec 1])
                  (\z. ns_rtcov (ns_pf_hs_bz c g th lab x z) (vec 0))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_HS_SETUP_FACTS) THEN
  REWRITE_TAC[ns_pf_cov_col; ns_ymean] THEN
  SUBGOAL_THEN
   `(\y. ns_rtcov (ns_pf_cov_bhat c g th lab (pastecart x y)) (vec 0)) =
    (\y. ns_pf_unf (\z. ns_rtcov (ns_pf_hs_bz c g th lab x z) (vec 0)) (ns69g_cen g lab) (ns69g_r0 g)
           (ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) y))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `y:real^2` THEN MATCH_MP_TAC NS_PF_HS_BHAT_UNF THEN
    MAP_EVERY EXISTS_TAC [`us:real`; `Cp:real`; `c1:real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_UNFOLD THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    UNDISCH_TAC `ns_slot_system c g` THEN REWRITE_TAC[ns_slot_system] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
    EXISTS_TAC `k:real^2` THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC NS_PF_HS_RTCOV_CONT THEN MATCH_MP_TAC NS_PF_HS_BZ_CONT THEN
    MAP_EVERY EXISTS_TAC [`us:real`; `Cp:real`; `c1:real`] THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `z:real^2` THEN REWRITE_TAC[ns_pf_hs_bz] THEN COND_CASES_TAC THEN
    ASM_REWRITE_TAC[NS_PF_HS_RTCOV_00]]);;

(* ========================================================================= *)
(* Fragment h3: the product split of the column.  The rectangle form is    *)
(* chig(z1)^2 Q(z2) with Q(t) = (1/2) psi(w(t))^2 (th1 th2, th1 th3)(x, t),  *)
(* so the column is (1 + bg^2) (int chig^2) (int Q) (7.27).                  *)
(* ========================================================================= *)

let NS_PF_HS_LAMBDA_PAIR = prove
 (`!w:real^(1,1)finite_sum.
     ((lambda i. w$I i):real^2) = vector[drop(fstcart w); drop(sndcart w)]`,
  GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o ONCE_DEPTH_CONV) [GSYM PASTECART_FST_SND] THEN
  REWRITE_TAC[NS_TI_PAIR_VEC]);;

let NS_PF_HS_SQUARE_PROD = prove
 (`!(f:real->real) (Q:real->real^N) r.
     &0 < r /\ (\t. lift(f(drop t))) continuous_on interval[lift(--r),lift r] /\
     (\t. Q(drop t)) continuous_on interval[lift(--r),lift r]
     ==> integral (interval[--(r % vec 1),r % vec 1]) (\z:real^2. f(z$1) % Q(z$2)) =
         drop(integral (interval[lift(--r),lift r]) (\t. lift(f(drop t)))) %
         integral (interval[lift(--r),lift r]) (\t. Q(drop t))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "cf") (LABEL_TAC "cq"))) THEN
  SUBGOAL_THEN `(\w:real^(1,1)finite_sum. f(drop(fstcart w)) % (Q:real->real^N)(drop(sndcart w)))
                continuous_on interval[pastecart (lift(--r)) (lift(--r)),pastecart (lift r) (lift r)]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_MUL THEN CONJ_TAC THENL
     [SUBGOAL_THEN `lift o (\w:real^(1,1)finite_sum. f(drop(fstcart w))) =
                    (\t. lift(f(drop t))) o fstcart` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC];
      SUBGOAL_THEN `(\w:real^(1,1)finite_sum. (Q:real->real^N)(drop(sndcart w))) =
                    (\t. Q(drop t)) o sndcart` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC]] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
    SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_FSTCART; LINEAR_SNDCART] THENL
     [USE_THEN "cf" (MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] CONTINUOUS_ON_SUBSET));
      USE_THEN "cq" (MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] CONTINUOUS_ON_SUBSET))] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_PASTECART; FSTCART_PASTECART; SNDCART_PASTECART] THEN
    REWRITE_TAC[GSYM PCROSS_INTERVAL; PASTECART_IN_PCROSS] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\z:real^2. f(z$1) % (Q:real->real^N)(z$2)) integrable_on interval[--(r % vec 1),r % vec 1]`
  MP_TAC THENL
   [MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN MATCH_MP_TAC CONTINUOUS_ON_MUL THEN CONJ_TAC THENL
     [SUBGOAL_THEN `lift o (\z:real^2. f(z$1)) = (\t. lift(f(drop t))) o (\z. lift(z$1))` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC];
      SUBGOAL_THEN `(\z:real^2. (Q:real->real^N)(z$2)) = (\t. Q(drop t)) o (\z. lift(z$2))` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC]] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
    SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_LIFT_COMPONENT] THEN
    (USE_THEN "cf" (MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] CONTINUOUS_ON_SUBSET)) ORELSE
     USE_THEN "cq" (MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] CONTINUOUS_ON_SUBSET))) THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_INTERVAL_1; LIFT_DROP; DROP_NEG] THEN
    REWRITE_TAC[IN_INTERVAL; DIMINDEX_2; FORALL_2; VECTOR_NEG_COMPONENT; VECTOR_MUL_COMPONENT;
                VEC_COMPONENT; REAL_MUL_RID] THEN SIMP_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(SPECL [`\z:real^2. f(z$1) % (Q:real->real^N)(z$2)`; `I:num->num`;
                `pastecart (lift(--r)) (lift(--r)):real^(1,1)finite_sum`;
                `pastecart (lift r) (lift r):real^(1,1)finite_sum`]
     (INST [`integral (interval[--(r % vec 1),r % vec 1]) (\z:real^2. f(z$1) % (Q:real->real^N)(z$2))`,
            `y:real^N`]
        (INST_TYPE [`:2`,`:N`; `:N`,`:P`; `:(1,1)finite_sum`,`:M`] HAS_INTEGRAL_TWIZZLE_INTERVAL))) THEN
  REWRITE_TAC[PERMUTES_I; DIMINDEX_FINITE_SUM; DIMINDEX_1; DIMINDEX_2; ARITH] THEN
  SUBGOAL_THEN `((lambda i. (pastecart (lift(--r)) (lift(--r)):real^(1,1)finite_sum)$I i):real^2) =
                --(r % vec 1) /\
                ((lambda i. (pastecart (lift r) (lift r):real^(1,1)finite_sum)$I i):real^2) = r % vec 1`
  (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[NS_TI_PAIR_VEC; LIFT_DROP] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_NEG_COMPONENT; VECTOR_MUL_COMPONENT;
                VEC_COMPONENT; REAL_MUL_RID];
    ALL_TAC] THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[GSYM HAS_INTEGRAL_INTEGRAL]; ALL_TAC] THEN
  REWRITE_TAC[NS_PF_HS_LAMBDA_PAIR; VECTOR_2] THEN
  DISCH_THEN(SUBST1_TAC o SYM o MATCH_MP INTEGRAL_UNIQUE) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) INTEGRAL_PASTECART_CONTINUOUS o lhand o snd) THEN
  ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `!s:real^1. integral (interval[lift(--r),lift r]) (\t. f(drop s) % (Q:real->real^N)(drop t)) =
                           f(drop s) % integral (interval[lift(--r),lift r]) (\t. Q(drop t))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN MATCH_MP_TAC INTEGRAL_CMUL THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    USE_THEN "cq" ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\s:real^1. lift(f(drop s))`; `interval[lift(--r),lift r]`;
                 `\u:real^1. drop u % integral (interval[lift(--r),lift r]) (\t. (Q:real->real^N)(drop t))`]
                INTEGRAL_LINEAR) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN USE_THEN "cf" ACCEPT_TAC;
      REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN REPEAT STRIP_TAC THEN VECTOR_ARITH_TAC];
    REWRITE_TAC[o_DEF; LIFT_DROP] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]]);;

(* The pulse at the slow point x and the rectangle coordinate t (v-direction). *)
let ns_pf_hs_th = new_definition
 `ns_pf_hs_th (c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
              (lab:num#(int#int#int)#bool) (x:real^3) (t:real) =
    th lab (pastecart x (ns_pf_hs_yz c g lab (vector[&0; t])))`;;

(* The v-factor of the column integrand.                                      *)
let ns_pf_hs_q = new_definition
 `ns_pf_hs_q (c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
             (lab:num#(int#int#int)#bool) (x:real^3) (t:real) =
    ((&1 / &2) * ns69g_psi g ((t + ns69g_r0 g) / (&2 * ns69g_r0 g)) pow 2) %
    vector[ns_pf_hs_th c g th lab x t$1 * ns_pf_hs_th c g th lab x t$2;
           ns_pf_hs_th c g th lab x t$1 * ns_pf_hs_th c g th lab x t$3]:real^2`;;

(* th depends on the rectangle point only through t.                          *)
let NS_PF_HS_TH_V = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 th lab (x:real^3) (z:real^2).
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us Cp c1 th /\ lab IN ns_labels c g /\
     x IN ns_cdom (ns69_h c) /\ abs(z$1) < &2 * ns69g_r0 g /\ abs(z$2) < &2 * ns69g_r0 g
     ==> th lab (pastecart x (ns_pf_hs_yz c g lab z)) = ns_pf_hs_th c g th lab x (z$2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_HS_SETUP_FACTS) THEN
  REWRITE_TAC[ns_pf_hs_th] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `z:real^2`] NS_PF_HS_YZ_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `vector[&0; (z:real^2)$2]:real^2`]
         NS_PF_HS_YZ_FACTS) THEN
  ASM_REWRITE_TAC[VECTOR_2] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `ns_pf_cov_hpulse c g us Cp c1 th` THEN REWRITE_TAC[ns_pf_cov_hpulse] THEN
  DISCH_THEN(MP_TAC o SPEC `lab:num#(int#int#int)#bool` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MATCH_MP_TAC o CONJUNCT1 o CONJUNCT2) THEN
  ASM_REWRITE_TAC[ns_Edom; IN_ELIM_THM; FSTCART_PASTECART; SNDCART_PASTECART; ns_ldom; ns_vcoord]);;

let NS_PF_HS_HALF_SHIFT = prove
 (`!x r. &0 < r ==> (x + r) / (&2 * r) - &1 / &2 = x / (&2 * r)`,
  REPEAT STRIP_TAC THEN UNDISCH_TAC `&0 < r` THEN CONV_TAC REAL_FIELD);;

(* The rectangle form factors: rtcov(bz(z)) = chig(z1)^2 Q(z2).             *)
let NS_PF_HS_BZ_PROD = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 th lab (x:real^3) (z:real^2).
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us Cp c1 th /\ lab IN ns_labels c g /\
     x IN ns_cdom (ns69_h c)
     ==> ns_rtcov (ns_pf_hs_bz c g th lab x z) (vec 0) =
         ns69g_chig g (z$1) pow 2 % ns_pf_hs_q c g th lab x (z$2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_HS_SETUP_FACTS) THEN
  REWRITE_TAC[ns_pf_hs_bz] THEN COND_CASES_TAC THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Cp:real`; `c1:real`;
                  `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`; `lab:num#(int#int#int)#bool`;
                  `x:real^3`; `z:real^2`] NS_PF_HS_TH_V) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[NS_PF_HS_RTCOV_0; ns_pf_hs_q; VECTOR_MUL_COMPONENT] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_MUL_COMPONENT] THEN
    CONJ_TAC THEN REAL_ARITH_TAC;
    REWRITE_TAC[NS_PF_HS_RTCOV_00] THEN CONV_TAC SYM_CONV THEN REWRITE_TAC[VECTOR_MUL_EQ_0] THEN
    ASM_CASES_TAC `abs((z:real^2)$1) < ns69g_r0 g` THENL
     [DISJ2_TAC THEN REWRITE_TAC[ns_pf_hs_q; VECTOR_MUL_EQ_0] THEN DISJ1_TAC THEN
      REWRITE_TAC[REAL_ENTIRE; REAL_POW_EQ_0; ARITH] THEN DISJ2_TAC THEN
      MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o check (fun th -> can (find_term (fun t -> t = `ns69g_psi g`)) (concl th) &&
                                              can (find_term (fun t -> t = `&1 / &3`)) (concl th) &&
                                              is_forall(concl th))) THEN
      DISCH_THEN(MP_TAC o SPEC `((z:real^2)$2 + ns69g_r0 g) / (&2 * ns69g_r0 g)`) THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `ns69g_r0 g <= abs((z:real^2)$2)` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `&0 < ns69g_r0 g` THEN
      SIMP_TAC[NS_PF_HS_HALF_SHIFT] THEN
      SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < r ==> abs(&2 * r) = &2 * r`; REAL_LT_LDIV_EQ;
               REAL_ARITH `&0 < r ==> &0 < &2 * r`] THEN
      REAL_ARITH_TAC;
      DISJ1_TAC THEN REWRITE_TAC[REAL_POW_EQ_0; ARITH] THEN
      MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPEC `(z:real^2)$1` o
                    check (fun th -> can (find_term (fun t -> t = `ns69g_chig g`)) (concl th) &&
                                     can (find_term (fun t -> t = `abs`)) (concl th) &&
                                     is_forall(concl th))) THEN
      ASM_REWRITE_TAC[]]]);;

let NS_PF_HS_REAL_COMPOSE_GEN = prove
 (`!(f:real->real) (u:real^M->real) s.
     smooth_map_on (:real^1) (lift o f o drop) /\ (\z. lift(u z)) continuous_on s
     ==> (\z. lift(f(u z))) continuous_on s`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\z. lift((f:real->real)((u:real^M->real) z))) = (lift o f o drop) o (\z. lift(u z))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN REWRITE_TAC[SUBSET_UNIV] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_REWRITE_TAC[]);;

(* The pulse along t is continuous on [-r0, r0].                              *)
let NS_PF_HS_TH_CONT = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 th lab (x:real^3).
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us Cp c1 th /\ lab IN ns_labels c g /\
     x IN ns_cdom (ns69_h c)
     ==> (\t. ns_pf_hs_th c g th lab x (drop t)) continuous_on
         interval[lift(--(ns69g_r0 g)),lift(ns69g_r0 g)]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_HS_SETUP_FACTS) THEN
  REWRITE_TAC[ns_pf_hs_th] THEN
  SUBGOAL_THEN
   `(\t:real^1. (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3) lab
                  (pastecart x (ns_pf_hs_yz c g lab (vector[&0; drop t])))) =
    th lab o (\z. pastecart x (ns_pf_hs_yz c g lab z)) o (\t. vector[&0; drop t])`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN
      REWRITE_TAC[linear; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
                  VECTOR_MUL_COMPONENT; DROP_ADD; DROP_CMUL] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^2)` THEN
      REWRITE_TAC[SUBSET_UNIV; NS_PF_HS_YZ_CONT]];
    ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `ns_Edom c g lab` THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
    UNDISCH_TAC `ns_pf_cov_hpulse c g us Cp c1 th` THEN REWRITE_TAC[ns_pf_cov_hpulse] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IMAGE_o; IN_INTERVAL_1; LIFT_DROP; DROP_NEG] THEN
  X_GEN_TAC `t:real^1` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `vector[&0; drop t]:real^2`]
         NS_PF_HS_YZ_FACTS) THEN
  ASM_REWRITE_TAC[VECTOR_2] THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ASM_REWRITE_TAC[ns_Edom; IN_ELIM_THM; ns_ldom; FSTCART_PASTECART; SNDCART_PASTECART; o_THM]);;

let NS_PF_HS_Q_CONT = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 th lab (x:real^3).
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us Cp c1 th /\ lab IN ns_labels c g /\
     x IN ns_cdom (ns69_h c)
     ==> (\t. ns_pf_hs_q c g th lab x (drop t)) continuous_on
         interval[lift(--(ns69g_r0 g)),lift(ns69g_r0 g)]`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_HS_SETUP_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Cp:real`; `c1:real`;
                `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`; `lab:num#(int#int#int)#bool`;
                `x:real^3`] NS_PF_HS_TH_CONT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[ns_pf_hs_q] THEN MATCH_MP_TAC CONTINUOUS_ON_MUL THEN CONJ_TAC THENL
   [REWRITE_TAC[o_DEF; LIFT_CMUL] THEN MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN
    REWRITE_TAC[REAL_POW_2; LIFT_CMUL] THEN MATCH_MP_TAC CONTINUOUS_ON_MUL THEN REWRITE_TAC[o_DEF] THEN
    TRY(MATCH_MP_TAC(TAUT `p ==> p /\ p`)) THEN
    MATCH_MP_TAC NS_PF_HS_REAL_COMPOSE_GEN THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(\t:real^1. lift((drop t + ns69g_r0 g) / (&2 * ns69g_r0 g))) =
                  (\t. inv(&2 * ns69g_r0 g) % t + lift(ns69g_r0 g * inv(&2 * ns69g_r0 g)))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN REWRITE_TAC[GSYM DROP_EQ; LIFT_DROP; DROP_ADD; DROP_CMUL] THEN
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_ADD THEN REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
    MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN REWRITE_TAC[CONTINUOUS_ON_ID];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[CONTINUOUS_ON_COMPONENTWISE_LIFT] THEN
  REWRITE_TAC[DIMINDEX_2; FORALL_2; VECTOR_2; LIFT_CMUL] THEN CONJ_TAC THEN
  MATCH_MP_TAC CONTINUOUS_ON_MUL THEN REWRITE_TAC[o_DEF] THEN CONJ_TAC THEN
  MATCH_MP_TAC CONTINUOUS_ON_LIFT_COMPONENT_COMPOSE THEN ASM_REWRITE_TAC[]);;

(* The column formula (7.27): col = (1 + bg^2) (int chig^2) % (int Q).       *)
let NS_PF_HS_COL_PROD = prove
 (`!(c:ns69ctx) (g:ns69geo) us Cp c1 th lab (x:real^3).
     ns69_setup c g us /\ ns_pf_cov_hpulse c g us Cp c1 th /\ lab IN ns_labels c g /\
     x IN ns_cdom (ns69_h c)
     ==> ns_pf_cov_col c g th lab x =
         ((&1 + ns_bg pow 2) *
          drop(integral (interval[lift(--(ns69g_r0 g)),lift(ns69g_r0 g)])
                        (\t. lift(ns69g_chig g (drop t) pow 2)))) %
         integral (interval[lift(--(ns69g_r0 g)),lift(ns69g_r0 g)]) (\t. ns_pf_hs_q c g th lab x (drop t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_HS_SETUP_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Cp:real`; `c1:real`;
                `th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3`; `lab:num#(int#int#int)#bool`;
                `x:real^3`] NS_PF_HS_COL_UNF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `(\z. ns_rtcov (ns_pf_hs_bz c g th lab x z) (vec 0)) =
                (\z:real^2. ns69g_chig g (z$1) pow 2 % ns_pf_hs_q c g th lab x (z$2))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:real^2` THEN MATCH_MP_TAC NS_PF_HS_BZ_PROD THEN
    MAP_EVERY EXISTS_TAC [`us:real`; `Cp:real`; `c1:real`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\s. ns69g_chig g s pow 2`; `ns_pf_hs_q c g th lab x`; `ns69g_r0 g`] NS_PF_HS_SQUARE_PROD) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_POW_2; LIFT_CMUL] THEN MATCH_MP_TAC CONTINUOUS_ON_MUL THEN REWRITE_TAC[o_DEF] THEN
      TRY(MATCH_MP_TAC(TAUT `p ==> p /\ p`)) THEN MATCH_MP_TAC NS_PF_HS_REAL_COMPOSE_GEN THEN
      ASM_REWRITE_TAC[] THEN REWRITE_TAC[LIFT_DROP; ETA_AX; CONTINUOUS_ON_ID];
      MATCH_MP_TAC NS_PF_HS_Q_CONT THEN MAP_EVERY EXISTS_TAC [`us:real`; `Cp:real`; `c1:real`] THEN
      ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[VECTOR_MUL_ASSOC]]);;

(* ========================================================================= *)
(* Fragment k4: the scalar h of (7.27) and the leading direction m of (7.28): *)
(*   h = (1 + bg^2) (int chig^2) int (1/2) psi^2 th_r^2 dt,                  *)
(*   m = c0 sqrt(1 + us^2) N - sigma us K   (frame of the label).            *)
(* (7.28) reads: C(b) = h (m + e) with |e| <= C S^(-1/2), h ~ S^(-1/2).     *)
(* ========================================================================= *)

let ns_pf_hs_h = new_definition
 `ns_pf_hs_h (c:ns69ctx) (g:ns69geo) (th:num#(int#int#int)#bool->real^(3,2)finite_sum->real^3)
             (lab:num#(int#int#int)#bool) (x:real^3) =
    ((&1 + ns_bg pow 2) *
     drop(integral (interval[lift(--(ns69g_r0 g)),lift(ns69g_r0 g)]) (\t. lift(ns69g_chig g (drop t) pow 2)))) *
    drop(integral (interval[lift(--(ns69g_r0 g)),lift(ns69g_r0 g)])
                  (\t. lift((&1 / &2) * ns69g_psi g ((drop t + ns69g_r0 g) / (&2 * ns69g_r0 g)) pow 2 *
                            ns_pf_hs_th c g th lab x (drop t)$1 pow 2)))`;;

let ns_pf_hs_m = new_definition
 `ns_pf_hs_m (c:ns69ctx) (g:ns69geo) us (lab:num#(int#int#int)#bool) =
    (ns_lc0 c g lab * sqrt(&1 + us pow 2)) % ns_lN c g lab - (ns_lsign lab * us) % ns_lK c g lab`;;

print_string "NS_PF_COV_HSCOL_LOADED\n";;

