(* ========================================================================= *)
(* Unit ns_pf_radial, continued: Proposition 8.4 and Corollary 8.5           *)
(* (fragments f22-f26). Lemma 8.2, Proposition 8.3 and the class lemmas      *)
(* (fragments f0-f21) are in ns_pf_radial_l82.ml.                            *)
(* ========================================================================= *)

needs "src/ns_pf_radial_l82.ml";;
(* The physical point of a chart point.                                      *)
needs "src/ns_pf_stagebounds_l97.ml";;
(* NS_PF_RANKUPD_BCHART_SMOOTH.                                              *)
needs "src/ns_pf_rankupd_views.ml";;
(* Proposition 8.1 in the ldom form NS_PF_STATE_PROP_8_1_LDOM.               *)
needs "src/ns_pf_state_p81.ml";;

prioritize_real();;

type_invention_error := true;;

(* ========================================================================= *)
(* Fragment f22: calculus of the radial moments rmom e (Proposition 8.4):    *)
(* determination by the torus means, linearity, R-coefficients, (Z,T)       *)
(* partials of every moment, the radial integration by parts on the shell,  *)
(* admissibility of the chart operators, and the torus means / moments of   *)
(* D_r, D_z and D_t (the fast parts v . d_Y average out).                   *)
(* ========================================================================= *)

(* Radial moments are determined by the torus means on the chart domain.    *)
let NS_PF_RADIAL_RMOM_YMEAN_EQ = prove
 (`!h e (F0:real^(3,2)finite_sum->real^1) G y.
     y IN ns_ztdom h /\ (!x. x IN ns_cdom h ==> ns_ymean F0 x = ns_ymean G x)
     ==> ns_rmom e F0 y = ns_rmom e G y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_rmom] THEN
  MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `{&0}` THEN
  REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING; IN_ELIM_THM] THEN
  X_GEN_TAC `s:real` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `y:real^2`; `s:real`] NS_PF_RADIAL_ZTDOM_CDOM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

let NS_PF_RADIAL_RMOM_LDOM_EQ = prove
 (`!h e (F0:real^(3,2)finite_sum->real^1) G y.
     y IN ns_ztdom h /\ (!q. q IN ns_ldom h ==> F0 q = G q)
     ==> ns_rmom e F0 y = ns_rmom e G y`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_RMOM_YMEAN_EQ THEN
  EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN REWRITE_TAC[ns_ymean] THEN
  MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `z:real^2` THEN DISCH_TAC THEN BETA_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART]);;

let NS_PF_RADIAL_RMOM_LINE_INT = prove
 (`!h (F0:real^(3,2)finite_sum->real^1) (y:real^2) e a b.
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ldom h) F0 /\ y IN ns_ztdom h /\ &0 < a
     ==> (\s. s pow e * drop(ns_ymean F0 (vector[s; y$1; y$2]))) real_integrable_on real_interval[a,b]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
  REWRITE_TAC[REAL_CONTINUOUS_ON; IMAGE_LIFT_REAL_INTERVAL] THEN
  MP_TAC(ISPECL [`h:real`; `F0:real^(3,2)finite_sum->real^1`; `y:real^2`; `e:num`; `a:real`; `b:real`]
    NS_PF_RADIAL_YMEAN_LINE_CONT) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_CMUL; LIFT_DROP]);;

(* Linearity of the radial moments on admissible fields.                     *)
let NS_PF_RADIAL_RMOM_LIN = prove
 (`!h Xa Xb e (F0:real^(3,2)finite_sum->real^1) G u v y.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\
     ns_pfrad_adm h Xa Xb F0 /\ ns_pfrad_adm h Xa Xb G /\ y IN ns_ztdom h
     ==> ns_rmom e (\q. u % F0 q + v % G q) y = u * ns_rmom e F0 y + v * ns_rmom e G y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pfrad_adm] THEN STRIP_TAC THEN
  ABBREV_TAC `a = min (&1) (Xa / &2)` THEN ABBREV_TAC `b = &8 * Xb + &1` THEN
  SUBGOAL_THEN `&0 < a` ASSUME_TAC THENL [EXPAND_TAC "a" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `e:num`; `\q:real^(3,2)finite_sum. u % (F0:real^(3,2)finite_sum->real^1) q + v % G q`;
                 `y:real^2`] NS_PF_RADIAL_RMOM_AB) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[VECTOR_MUL_RZERO; VECTOR_ADD_LID]; ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `e:num`; `F0:real^(3,2)finite_sum->real^1`;
                 `y:real^2`] NS_PF_RADIAL_RMOM_AB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `e:num`; `G:real^(3,2)finite_sum->real^1`;
                 `y:real^2`] NS_PF_RADIAL_RMOM_AB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  TRANS_TAC EQ_TRANS
   `real_integral (real_interval[a,b])
      (\s. u * (s pow e * drop(ns_ymean (F0:real^(3,2)finite_sum->real^1) (vector[s; (y:real^2)$1; y$2]))) +
           v * (s pow e * drop(ns_ymean (G:real^(3,2)finite_sum->real^1) (vector[s; y$1; y$2]))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INTEGRAL_EQ THEN X_GEN_TAC `s:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `vector[s; (y:real^2)$1; y$2]:real^3 IN ns_cdom h` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_PF_RADIAL_ZTDOM_CDOM THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN
     `ns_ymean (\q:real^(3,2)finite_sum. u % (F0:real^(3,2)finite_sum->real^1) q +
                                          v % (G:real^(3,2)finite_sum->real^1) q)
               (vector[s; (y:real^2)$1; y$2]) =
      u % ns_ymean F0 (vector[s; y$1; y$2]) + v % ns_ymean G (vector[s; y$1; y$2])`
      SUBST1_TAC THENL
     [REWRITE_TAC[ns_ymean] THEN
      W(MP_TAC o PART_MATCH (lhand o rand) INTEGRAL_ADD o lhand o snd) THEN
      ANTS_TAC THENL
       [CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_CMUL THEN
        MATCH_MP_TAC NS_PF_RADIAL_FIBRE_INTEGRABLE THEN EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[];
        DISCH_THEN SUBST1_TAC] THEN
      BINOP_TAC THEN MATCH_MP_TAC INTEGRAL_CMUL THEN
      MATCH_MP_TAC NS_PF_RADIAL_FIBRE_INTEGRABLE THEN EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[];
      REWRITE_TAC[DROP_ADD; DROP_CMUL] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) REAL_INTEGRAL_ADD o lhand o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_INTEGRABLE_LMUL THEN
    MATCH_MP_TAC NS_PF_RADIAL_RMOM_LINE_INT THEN EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  BINOP_TAC THEN MATCH_MP_TAC REAL_INTEGRAL_LMUL THEN
  MATCH_MP_TAC NS_PF_RADIAL_RMOM_LINE_INT THEN EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[]);;

let NS_PF_RADIAL_RMOM_RPOWN = prove
 (`!h e k (F0:real^(3,2)finite_sum->real^1) y.
     smooth_map_on (ns_ldom h) F0 /\ y IN ns_ztdom h
     ==> ns_rmom e (\q. ((fstcart q)$1 pow k) % F0 q) y = ns_rmom (e + k) F0 y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_rmom] THEN
  MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `{&0}` THEN
  REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING; IN_ELIM_THM] THEN
  X_GEN_TAC `s:real` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `y:real^2`; `s:real`] NS_PF_RADIAL_ZTDOM_CDOM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`F0:real^(3,2)finite_sum->real^1`; `\x:real^3. x$1 pow k`;
                 `vector[s; (y:real^2)$1; y$2]:real^3`] NS_PF_MEANFIX_YMEAN_CMUL_FST) THEN
  ANTS_TAC THENL
   [DISJ1_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_FIBRE_INTEGRABLE THEN
    EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[VECTOR_3] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DROP_CMUL; REAL_POW_ADD] THEN REAL_ARITH_TAC);;

let NS_PF_RADIAL_RMOM_RINV = prove
 (`!h e (F0:real^(3,2)finite_sum->real^1) y.
     smooth_map_on (ns_ldom h) F0 /\ y IN ns_ztdom h
     ==> ns_rmom (e + 1) (\q. inv((fstcart q)$1) % F0 q) y = ns_rmom e F0 y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_rmom] THEN
  MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `{&0}` THEN
  REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING; IN_ELIM_THM] THEN
  X_GEN_TAC `s:real` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`h:real`; `y:real^2`; `s:real`] NS_PF_RADIAL_ZTDOM_CDOM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(ISPECL [`F0:real^(3,2)finite_sum->real^1`; `\x:real^3. inv(x$1)`;
                 `vector[s; (y:real^2)$1; y$2]:real^3`] NS_PF_MEANFIX_YMEAN_CMUL_FST) THEN
  ANTS_TAC THENL
   [DISJ1_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_FIBRE_INTEGRABLE THEN
    EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[VECTOR_3] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DROP_CMUL; REAL_POW_ADD; REAL_POW_1] THEN
  SUBGOAL_THEN `~(s = &0)` MP_TAC THENL [ASM_REWRITE_TAC[]; CONV_TAC REAL_FIELD]);;

let NS_PF_RADIAL_RPOWN_PD = prove
 (`!h e i (p:real^(3,2)finite_sum).
     &0 < h /\ h < &1 / &2 /\ p IN ns_ldom h /\ 2 <= i /\ i <= 5
     ==> partial_derivative i (\p. lift((fstcart p)$1 pow e)) p = vec 0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_ldom h)` ASSUME_TAC THENL [ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM]; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `&1`; `&e`; `i:num`; `p:real^(3,2)finite_sum`] NS_PF_RADIAL_RCOEF_PD) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `partial_derivative i (\p:real^(3,2)finite_sum. lift(&1 * (fstcart p)$1 rpow &e)) p` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_REWRITE_TAC[]] THEN
  MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `ns_ldom h` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN REWRITE_TAC[REAL_MUL_LID; RPOW_POW]);;

(* (Z,T) partials of every radial moment.                                    *)
let NS_PF_RADIAL_MOM_PD_E = prove
 (`!h Xa Xb e (G:real^(3,2)finite_sum->real^1).
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\ ns_pfrad_adm h Xa Xb G
     ==> smooth_map_on (ns_ztdom h) (\y. lift(ns_rmom e G y)) /\
         (!y i. y IN ns_ztdom h /\ 1 <= i /\ i <= 2
                ==> partial_derivative i (\y. lift(ns_rmom e G y)) y =
                    lift(ns_rmom e (partial_derivative (i + 1) G) y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_ldom h) /\ open(ns_ztdom h)` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM; NS_PF_RADIAL_OPEN_ZTDOM]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_ldom h) (G:real^(3,2)finite_sum->real^1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_pfrad_adm]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `e:num`; `G:real^(3,2)finite_sum->real^1`]
    NS_PF_RADIAL_GE_ADM) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[ns_pfrad_adm]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`;
                 `\q:real^(3,2)finite_sum. ((fstcart q)$1 pow e) % (G:real^(3,2)finite_sum->real^1) q`]
    NS_PF_RADIAL_MOM_PD) THEN
  ASM_REWRITE_TAC[ns_pfrad_adm] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "pd")) THEN
  SUBGOAL_THEN
   `!y. y IN ns_ztdom h
        ==> lift(ns_rmom e (G:real^(3,2)finite_sum->real^1) y) =
            lift(ns_rmom 0 (\q. ((fstcart q)$1 pow e) % G q) y)`
    (LABEL_TAC "eq") THENL
   [REPEAT STRIP_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`h:real`; `0`; `e:num`; `G:real^(3,2)finite_sum->real^1`; `y:real^2`]
      NS_PF_RADIAL_RMOM_RPOWN) THEN
    ASM_REWRITE_TAC[ADD_CLAUSES] THEN SIMP_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `\y. lift(ns_rmom 0 (\q. ((fstcart q)$1 pow e) % (G:real^(3,2)finite_sum->real^1) q) y)` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`y:real^2`; `i:num`] THEN STRIP_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `partial_derivative i
                (\y. lift(ns_rmom 0 (\q. ((fstcart q)$1 pow e) % (G:real^(3,2)finite_sum->real^1) q) y)) y` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `ns_ztdom h` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  USE_THEN "pd" (fun th -> ASM_SIMP_TAC[th]) THEN AP_TERM_TAC THEN
  TRANS_TAC EQ_TRANS
   `ns_rmom 0 (\q. ((fstcart q)$1 pow e) % partial_derivative (i + 1) (G:real^(3,2)finite_sum->real^1) q) y` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_RMOM_LDOM_EQ THEN EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:real`; `\q:real^(3,2)finite_sum. (fstcart q)$1 pow e`; `G:real^(3,2)finite_sum->real^1`;
                   `i + 1`; `q:real^(3,2)finite_sum`] NS_PF_RADIAL_COEF_PD2) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[NS_PF_RADIAL_RPOW_SMOOTH] THEN MATCH_MP_TAC NS_PF_RADIAL_RPOWN_PD THEN
      EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
      SIMP_TAC[]];
    MP_TAC(ISPECL [`h:real`; `0`; `e:num`; `partial_derivative (i + 1) (G:real^(3,2)finite_sum->real^1)`;
                   `y:real^2`] NS_PF_RADIAL_RMOM_RPOWN) THEN
    ASM_SIMP_TAC[ADD_CLAUSES; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]]);;

(* The radial derivative of the torus mean along a (Z,T) line.              *)
let NS_PF_RADIAL_YMEAN_LINE_DERIV = prove
 (`!h (G:real^(3,2)finite_sum->real^1) (y:real^2) s.
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ldom h) G /\ y IN ns_ztdom h /\ &0 < s
     ==> ((\t. drop(ns_ymean G (vector[t; y$1; y$2]))) has_real_derivative
          drop(ns_ymean (partial_derivative 1 G) (vector[s; y$1; y$2]))) (atreal s)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `vector[s; (y:real^2)$1; y$2]:real^3 IN ns_cdom h` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_ZTDOM_CDOM THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_cdom h`; `G:real^(3,2)finite_sum->real^1`] NS_PF_MEANFIX_YMEAN_LOCAL) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_CDOM] THEN
    SUBGOAL_THEN `{q:real^(3,2)finite_sum | fstcart q IN ns_cdom h} = ns_ldom h`
      (fun th -> ASM_REWRITE_TAC[th]) THEN REWRITE_TAC[ns_ldom];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`\x:real^3. drop(ns_ymean (G:real^(3,2)finite_sum->real^1) x)`;
                 `vector[s; (y:real^2)$1; y$2]:real^3`] NS_PF_RADIAL_LINE1_DERIV) THEN
  REWRITE_TAC[VECTOR_3; o_DEF; LIFT_DROP; ETA_AX] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_cdom h` THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_CDOM];
    ALL_TAC] THEN
  REWRITE_TAC[ns_d1; o_DEF; LIFT_DROP; ETA_AX] THEN
  ASM_SIMP_TAC[ARITH]);;

(* Integration by parts on the radial line: compact support in the shell.   *)
let NS_PF_RADIAL_RMOM_FTC = prove
 (`!h Xa Xb e (G:real^(3,2)finite_sum->real^1) y.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\ ns_pfrad_adm h Xa Xb G /\ y IN ns_ztdom h
     ==> ns_rmom e (partial_derivative 1 G) y + &e * ns_rmom (e - 1) G y = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (ns_ldom h) (G:real^(3,2)finite_sum->real^1) /\
                (!q. q IN ns_ldom h /\ ~(q IN ns_shell h Xa Xb) ==> G q = vec 0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[ns_pfrad_adm]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `1`; `G:real^(3,2)finite_sum->real^1`]
    NS_PF_RADIAL_ADM_PARTIAL) THEN
  ASM_REWRITE_TAC[ns_pfrad_adm] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `e:num`; `partial_derivative 1 (G:real^(3,2)finite_sum->real^1)`;
                 `y:real^2`] NS_PF_RADIAL_RMOM_AB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `e - 1`; `G:real^(3,2)finite_sum->real^1`;
                 `y:real^2`] NS_PF_RADIAL_RMOM_AB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC `a = min (&1) (Xa / &2)` THEN ABBREV_TAC `b = &8 * Xb + &1` THEN
  SUBGOAL_THEN `&0 < a /\ a <= b` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["a"; "b"] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `phi = \t. drop(ns_ymean (G:real^(3,2)finite_sum->real^1) (vector[t; (y:real^2)$1; y$2]))` THEN
  SUBGOAL_THEN `(phi:real->real) a = &0 /\ phi b = &0` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "phi" THEN REWRITE_TAC[] THEN CONJ_TAC THEN
    MATCH_MP_TAC(MESON[DROP_VEC] `x = vec 0 ==> drop x = &0`) THEN
    MATCH_MP_TAC NS_PF_RADIAL_YMEAN_ZERO_OFF THEN
    MAP_EVERY EXISTS_TAC [`h:real`; `Xa:real`; `Xb:real`] THEN ASM_REWRITE_TAC[VECTOR_3] THEN
    (CONJ_TAC THENL
      [MATCH_MP_TAC NS_PF_RADIAL_ZTDOM_CDOM THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
       MAP_EVERY EXPAND_TAC ["a"; "b"] THEN REAL_ARITH_TAC]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\t. t pow e * (phi:real->real) t`;
                 `\t. t pow e * drop(ns_ymean (partial_derivative 1 (G:real^(3,2)finite_sum->real^1))
                                        (vector[t; (y:real^2)$1; y$2])) +
                      &e * (t pow (e - 1) * (phi:real->real) t)`;
                 `a:real`; `b:real`] REAL_FUNDAMENTAL_THEOREM_OF_CALCULUS) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `s:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    MATCH_MP_TAC HAS_REAL_DERIVATIVE_ATREAL_WITHIN THEN
    MP_TAC(ISPECL [`\t:real. t pow e`; `&e * s pow (e - 1) * &1`; `phi:real->real`;
                   `drop(ns_ymean (partial_derivative 1 (G:real^(3,2)finite_sum->real^1))
                                  (vector[s; (y:real^2)$1; y$2]))`; `s:real`]
      HAS_REAL_DERIVATIVE_MUL_ATREAL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC HAS_REAL_DERIVATIVE_POW_ATREAL THEN REWRITE_TAC[HAS_REAL_DERIVATIVE_ID];
        EXPAND_TAC "phi" THEN MATCH_MP_TAC NS_PF_RADIAL_YMEAN_LINE_DERIV THEN
        EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC];
      REWRITE_TAC[] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[REAL_MUL_RZERO; REAL_SUB_REFL] THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  W(MP_TAC o PART_MATCH (lhand o rand) REAL_INTEGRAL_ADD o lhand o lhand o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_RADIAL_RMOM_LINE_INT THEN EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_INTEGRABLE_LMUL THEN EXPAND_TAC "phi" THEN
      MATCH_MP_TAC NS_PF_RADIAL_RMOM_LINE_INT THEN EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) REAL_INTEGRAL_LMUL o rand o lhand o lhand o snd) THEN
  ANTS_TAC THENL
   [EXPAND_TAC "phi" THEN MATCH_MP_TAC NS_PF_RADIAL_RMOM_LINE_INT THEN EXISTS_TAC `h:real` THEN
    ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  EXPAND_TAC "phi" THEN REWRITE_TAC[]);;

(* Admissibility closure for the chart operators and R-coefficients.        *)
let NS_PF_RADIAL_COPZ_ADM = prove
 (`!h n Xa Xb (u:real^(3,2)finite_sum->real^N).
     &0 < h /\ h < &1 / &2 /\ ns_pfrad_adm h Xa Xb u
     ==> ns_pfrad_adm h Xa Xb (ns_cop_z h n u)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_cop_z h n (u:real^(3,2)finite_sum->real^N) =
                (\q. ns_beps h n % partial_derivative 2 u q + &0 % partial_derivative 2 u q)`
    SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_cop_z; VECTOR_MUL_LZERO; VECTOR_ADD_RID]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_RADIAL_ADM_LINEAR THEN ASM_SIMP_TAC[NS_PF_RADIAL_ADM_PARTIAL; ETA_AX]);;

let NS_PF_RADIAL_COPT_ADM = prove
 (`!h n Xa Xb (u:real^(3,2)finite_sum->real^N).
     &0 < h /\ h < &1 / &2 /\ ns_pfrad_adm h Xa Xb u
     ==> ns_pfrad_adm h Xa Xb (ns_cop_t h n u)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_cop_t h n (u:real^(3,2)finite_sum->real^N) =
                (\q. --(ns_beps h n) % partial_derivative 3 u q + ns_cfac h n % ns_tdir ns_vt u q)`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_cop_t]; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_RADIAL_ADM_LINEAR THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_ADM_PARTIAL; NS_PF_RADIAL_ADM_TDIR; ETA_AX]);;

let NS_PF_RADIAL_ADM_MONO = prove
 (`!h Xa Xb Xa' Xb' (u:real^(3,2)finite_sum->real^N).
     Xa' <= Xa /\ Xb <= Xb' /\ ns_pfrad_adm h Xa Xb u ==> ns_pfrad_adm h Xa' Xb' u`,
  REWRITE_TAC[ns_pfrad_adm; ns_shell; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(fstcart(q:real^(3,2)finite_sum) IN ns_cdom h /\
                 Xa' < ns_Xc h (fstcart q) /\ ns_Xc h (fstcart q) < Xb')` THEN
  UNDISCH_TAC `(q:real^(3,2)finite_sum) IN ns_ldom h` THEN
  REWRITE_TAC[ns_ldom; IN_ELIM_THM] THEN SIMP_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_RADIAL_ADM_RINV = prove
 (`!h Xa Xb (u:real^(3,2)finite_sum->real^N).
     &0 < h /\ h < &1 / &2 /\ ns_pfrad_adm h Xa Xb u
     ==> ns_pfrad_adm h Xa Xb (\q. inv((fstcart q)$1) % u q)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `\q:real^(3,2)finite_sum. lift(inv((fstcart q)$1))`;
                 `u:real^(3,2)finite_sum->real^N`] NS_PF_RADIAL_ADM_MUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
  MP_TAC(SPECL [`h:real`; `1`] NS_PF_RADIAL_RINV_SMOOTH) THEN ASM_REWRITE_TAC[REAL_POW_1]);;

(* Torus means of the chart operators: the fast parts average out.          *)
let NS_PF_RADIAL_YMEAN_TDIR = prove
 (`!h (F0:real^(3,2)finite_sum->real^1) (v:real^2) x.
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ldom h) F0 /\
     (!p a. p IN ns_ldom h /\ ns_zvec a ==> F0 (ns_tshift a p) = F0 p) /\ x IN ns_cdom h
     ==> ns_ymean (\p. ns_tdir v F0 p) x = vec 0`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_ldom h)` ASSUME_TAC THENL [ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_ldom h) (ns_pfrad_cut h (F0:real^(3,2)finite_sum->real^1))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN EXISTS_TAC `F0:real^(3,2)finite_sum->real^1` THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_CUT_LDOM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `F0:real^(3,2)finite_sum->real^1`] NS_PF_RADIAL_CUT_ZPER) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `!j q. q IN ns_ldom h
                      ==> partial_derivative j (F0:real^(3,2)finite_sum->real^1) q =
                          partial_derivative j (ns_pfrad_cut h F0) q`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `ns_ldom h` THEN ASM_SIMP_TAC[NS_PF_RADIAL_CUT_LDOM];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:real^2. pastecart x y IN ns_ldom h` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_ldom; IN_ELIM_THM; FSTCART_PASTECART]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ns_ymean (\p. (v:real^2)$1 % partial_derivative (1 + 3) (ns_pfrad_cut h (F0:real^(3,2)finite_sum->real^1)) p +
                  v$2 % partial_derivative (2 + 3) (ns_pfrad_cut h F0) p) x` THEN
  CONJ_TAC THENL
   [REWRITE_TAC[ns_ymean; ns_tdir] THEN MATCH_MP_TAC INTEGRAL_EQ THEN
    X_GEN_TAC `z:real^2` THEN DISCH_TAC THEN BETA_TAC THEN CONV_TAC NUM_REDUCE_CONV THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. smooth_map_on (ns_ldom h)
                      (partial_derivative j (ns_pfrad_cut h (F0:real^(3,2)finite_sum->real^1)))`
    ASSUME_TAC THENL [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]; ALL_TAC] THEN
  REWRITE_TAC[ns_ymean] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) INTEGRAL_ADD o lhand o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_CMUL THEN
    MATCH_MP_TAC NS_PF_RADIAL_FIBRE_INTEGRABLE THEN EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) INTEGRAL_CMUL o lhand o lhand o snd) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_FIBRE_INTEGRABLE THEN EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) INTEGRAL_CMUL o rand o lhand o snd) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_FIBRE_INTEGRABLE THEN EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[GSYM ns_ymean] THEN
  MP_TAC(ISPECL [`h:real`; `ns_pfrad_cut h (F0:real^(3,2)finite_sum->real^1)`; `x:real^3`; `1`]
    NS_PF_RADIAL_YMEAN_PD_TORUS) THEN
  MP_TAC(ISPECL [`h:real`; `ns_pfrad_cut h (F0:real^(3,2)finite_sum->real^1)`; `x:real^3`; `2`]
    NS_PF_RADIAL_YMEAN_PD_TORUS) THEN
  ASM_REWRITE_TAC[ARITH] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[VECTOR_MUL_RZERO; VECTOR_ADD_RID]);;

let NS_PF_RADIAL_YMEAN_COPR = prove
 (`!h n (F0:real^(3,2)finite_sum->real^1) x.
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ldom h) F0 /\
     (!p a. p IN ns_ldom h /\ ns_zvec a ==> F0 (ns_tshift a p) = F0 p) /\ x IN ns_cdom h
     ==> ns_ymean (ns_cop_r h n F0) x = ns_ymean (partial_derivative 1 F0) x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_ldom h)` ASSUME_TAC THENL [ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_ldom h) (\p. ns_tdir ns_vr (F0:real^(3,2)finite_sum->real^1) p)`
    ASSUME_TAC THENL
   [REWRITE_TAC[ns_tdir] THEN MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `\p. ns_tdir ns_vr (F0:real^(3,2)finite_sum->real^1) p`; `x:real^3`]
    NS_PF_RADIAL_FIBRE_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `F0:real^(3,2)finite_sum->real^1`; `ns_vr`; `x:real^3`]
    NS_PF_RADIAL_YMEAN_TDIR) THEN
  ASM_REWRITE_TAC[ns_ymean] THEN DISCH_TAC THEN
  REWRITE_TAC[ns_cop_r; FSTCART_PASTECART] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) INTEGRAL_ADD o lhand o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_RADIAL_FIBRE_INTEGRABLE THEN EXISTS_TAC `h:real` THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE];
      MATCH_MP_TAC INTEGRABLE_CMUL THEN ASM_REWRITE_TAC[]];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) INTEGRAL_CMUL o rand o lhand o snd) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[VECTOR_MUL_RZERO; VECTOR_ADD_RID]);;

let NS_PF_RADIAL_YMEAN_COPT = prove
 (`!h n (F0:real^(3,2)finite_sum->real^1) x.
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ldom h) F0 /\
     (!p a. p IN ns_ldom h /\ ns_zvec a ==> F0 (ns_tshift a p) = F0 p) /\ x IN ns_cdom h
     ==> ns_ymean (ns_cop_t h n F0) x = --(ns_beps h n) % ns_ymean (partial_derivative 3 F0) x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_ldom h)` ASSUME_TAC THENL [ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_ldom h) (\p. ns_tdir ns_vt (F0:real^(3,2)finite_sum->real^1) p)`
    ASSUME_TAC THENL
   [REWRITE_TAC[ns_tdir] THEN MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `\p. ns_tdir ns_vt (F0:real^(3,2)finite_sum->real^1) p`; `x:real^3`]
    NS_PF_RADIAL_FIBRE_INTEGRABLE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `partial_derivative 3 (F0:real^(3,2)finite_sum->real^1)`; `x:real^3`]
    NS_PF_RADIAL_FIBRE_INTEGRABLE) THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `F0:real^(3,2)finite_sum->real^1`; `ns_vt`; `x:real^3`]
    NS_PF_RADIAL_YMEAN_TDIR) THEN
  ASM_REWRITE_TAC[ns_ymean] THEN DISCH_TAC THEN
  REWRITE_TAC[ns_cop_t] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) INTEGRAL_ADD o lhand o snd) THEN
  ANTS_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC INTEGRABLE_CMUL THEN ASM_REWRITE_TAC[ETA_AX];
    DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) INTEGRAL_CMUL o rand o lhand o snd) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) INTEGRAL_CMUL o lhand o lhand o snd) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[ETA_AX]; DISCH_THEN SUBST1_TAC] THEN
  ASM_REWRITE_TAC[VECTOR_MUL_RZERO; VECTOR_ADD_RID]);;

(* Radial moments of the chart operators (F admissible and periodic on ldom). *)
let NS_PF_RADIAL_RMOM_COPR = prove
 (`!h n Xa Xb e (F0:real^(3,2)finite_sum->real^1) y.
     &0 < h /\ h < &1 / &2 /\ ns_pfrad_adm h Xa Xb F0 /\
     (!p a. p IN ns_ldom h /\ ns_zvec a ==> F0 (ns_tshift a p) = F0 p) /\ y IN ns_ztdom h
     ==> ns_rmom e (ns_cop_r h n F0) y = ns_rmom e (partial_derivative 1 F0) y`,
  REWRITE_TAC[ns_pfrad_adm] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_RADIAL_RMOM_YMEAN_EQ THEN EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_YMEAN_COPR THEN ASM_REWRITE_TAC[]);;

let NS_PF_RADIAL_RMOM_COPT = prove
 (`!h n Xa Xb e (F0:real^(3,2)finite_sum->real^1) y.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\ ns_pfrad_adm h Xa Xb F0 /\
     (!p a. p IN ns_ldom h /\ ns_zvec a ==> F0 (ns_tshift a p) = F0 p) /\ y IN ns_ztdom h
     ==> ns_rmom e (ns_cop_t h n F0) y = --(ns_beps h n) * ns_rmom e (partial_derivative 3 F0) y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (ns_ldom h) (F0:real^(3,2)finite_sum->real^1)` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pfrad_adm h Xa Xb (F0:real^(3,2)finite_sum->real^1)` THEN
    REWRITE_TAC[ns_pfrad_adm] THEN SIMP_TAC[];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ns_rmom e (\q. --(ns_beps h n) % partial_derivative 3 (F0:real^(3,2)finite_sum->real^1) q +
                   &0 % partial_derivative 3 F0 q) y` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_RMOM_YMEAN_EQ THEN EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN
    REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN
    MP_TAC(ISPECL [`h:real`; `n:num`; `F0:real^(3,2)finite_sum->real^1`; `x:real^3`] NS_PF_RADIAL_YMEAN_COPT) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[ns_ymean] THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC INTEGRAL_CMUL THEN
    MATCH_MP_TAC NS_PF_RADIAL_FIBRE_INTEGRABLE THEN EXISTS_TAC `h:real` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; NS_PF_RADIAL_OPEN_LDOM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `e:num`; `partial_derivative 3 (F0:real^(3,2)finite_sum->real^1)`;
                 `partial_derivative 3 (F0:real^(3,2)finite_sum->real^1)`; `--(ns_beps h n)`; `&0`; `y:real^2`]
    NS_PF_RADIAL_RMOM_LIN) THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_ADM_PARTIAL] THEN REAL_ARITH_TAC);;

let NS_PF_RADIAL_RMOM_COPZ = prove
 (`!h n Xa Xb e (F0:real^(3,2)finite_sum->real^1) y.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\ ns_pfrad_adm h Xa Xb F0 /\ y IN ns_ztdom h
     ==> ns_rmom e (ns_cop_z h n F0) y = ns_beps h n * ns_rmom e (partial_derivative 2 F0) y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_cop_z h n (F0:real^(3,2)finite_sum->real^1) =
                (\q. ns_beps h n % partial_derivative 2 F0 q + &0 % partial_derivative 2 F0 q)`
    SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_cop_z; VECTOR_MUL_LZERO; VECTOR_ADD_RID]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `e:num`; `partial_derivative 2 (F0:real^(3,2)finite_sum->real^1)`;
                 `partial_derivative 2 (F0:real^(3,2)finite_sum->real^1)`; `ns_beps h n`; `&0`; `y:real^2`]
    NS_PF_RADIAL_RMOM_LIN) THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_ADM_PARTIAL] THEN REAL_ARITH_TAC);;

print_string "NS_PF_RADIAL_F22_LOADED\n";;

(* ========================================================================= *)
(* Fragment f23: the base stress of (8.3) on the lifted chart domain: the   *)
(* base stresses T_theta, T_z (smooth on t < 1, zero off Xa < X < Xb), the  *)
(* physical point of a chart point, and the rows of ns_bstress as fields    *)
(* admissible for the wide shell (Xa / 2, 2 Xb).                            *)
(* ========================================================================= *)

(* The base stress (8.3) at a chart point: smooth and supported in the shell. *)
let NS_PF_RADIAL_BASE_T = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns69_Tth c) /\
         smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns69_Tz c) /\
         (!z. drop(sndcart z) < &1 /\
              (ns_XX (ns69_h c) z < ns69_Xa c \/ ns69_Xb c < ns_XX (ns69_h c) z)
              ==> ns69_Tth c z = vec 0 /\ ns69_Tz c z = vec 0)`,
  GEN_TAC THEN REWRITE_TAC[ns69_fixed; ns_base_field; LET_DEF; LET_END_DEF; IN_ELIM_THM] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[]);;

let NS_PF_RADIAL_BSTRESS_EQ = prove
 (`!(c:ns69ctx) n (x:real^3).
     ns_bstress c n x =
     ns_bQ n rpow (&2 * ns_aexp (ns69_h c)) %
     vector[drop(ns69_Tth c (ns_pf_sb_ppt (ns69_h c) n x));
            drop(ns69_Tz c (ns_pf_sb_ppt (ns69_h c) n x))]:real^2`,
  REWRITE_TAC[ns_bstress; ns_pf_sb_ppt; LET_DEF; LET_END_DEF]);;

let NS_PF_RADIAL_PPT_CHART = prove
 (`!h n (x:real^3). &0 < x$1 ==> ns_chart h n (ns_mer (ns_pf_sb_ppt h n x)) = x`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[NS_PF_SB_CHART_MER; ns_pf_sb_ppt; ns_unchart; FSTCART_PASTECART; SNDCART_PASTECART;
              LIFT_DROP; VECTOR_3; ns_rr2] THEN
  MP_TAC(SPEC `n:num` NS_PF_LABELS_BQ_POS) THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < sqrt(ns_bQ n) /\ &0 < ns_bQ n rpow ns_dexp h` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; RPOW_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `sqrt((sqrt(ns_bQ n) * (x:real^3)$1) pow 2 + &0 pow 2) = sqrt(ns_bQ n) * x$1`
    SUBST1_TAC THENL
   [REWRITE_TAC[REAL_POW_2; REAL_MUL_LZERO; REAL_ADD_RID] THEN
    MATCH_MP_TAC SQRT_UNIQUE THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      REWRITE_TAC[REAL_POW_2]];
    ALL_TAC] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN
  REPEAT CONJ_TAC THEN
  REPEAT(POP_ASSUM MP_TAC) THEN CONV_TAC REAL_FIELD);;

let NS_PF_RADIAL_XX_PPT = prove
 (`!h n (x:real^3).
     &0 < h /\ h < &1 / &2 /\ x IN ns_cdom h
     ==> ns_XX h (ns_pf_sb_ppt h n x) = ns_Xc h x /\
         drop(sndcart(ns_pf_sb_ppt h n x)) < &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < (x:real^3)$1 /\ &0 < x$3` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `(x:real^3) IN ns_cdom h` THEN REWRITE_TAC[ns_cdom; IN_ELIM_THM] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `drop(sndcart(ns_pf_sb_ppt h n (x:real^3))) < &1` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_SB_PPT_T1]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`h:real`; `n:num`; `ns_pf_sb_ppt h n (x:real^3)`] NS_PF_SB_XC_CHART) THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_PPT_CHART] THEN SIMP_TAC[EQ_SYM_EQ]);;

(* The rows of the base stress on the lifted chart domain.                   *)
let NS_PF_RADIAL_SG_ADM = prove
 (`!(c:ns69ctx) n.
     ns69_fixed c
     ==> ns_pfrad_adm (ns69_h c) (ns69_Xa c / &2) (&2 * ns69_Xb c)
           (\p. lift(ns_bstress c n (fstcart p)$1)) /\
         ns_pfrad_adm (ns69_h c) (ns69_Xa c / &2) (&2 * ns69_Xb c)
           (\p. lift(ns_bstress c n (fstcart p)$2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_BASE_T) THEN
  REWRITE_TAC[NS_PF_RADIAL_BSTRESS_EQ; VECTOR_MUL_COMPONENT; VECTOR_2; LIFT_CMUL; LIFT_DROP] THEN
  SUBGOAL_THEN
   `!Tf:real^(3,1)finite_sum->real^1.
      smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} Tf /\
      (!z. drop(sndcart z) < &1 /\
           (ns_XX (ns69_h c) z < ns69_Xa c \/ ns69_Xb c < ns_XX (ns69_h c) z) ==> Tf z = vec 0)
      ==> ns_pfrad_adm (ns69_h c) (ns69_Xa c / &2) (&2 * ns69_Xb c)
            (\p. ns_bQ n rpow (&2 * ns_aexp (ns69_h c)) % Tf (ns_pf_sb_ppt (ns69_h c) n (fstcart p)))`
    (fun th -> CONJ_TAC THEN MATCH_MP_TAC th THEN ASM_SIMP_TAC[ETA_AX]) THEN
  X_GEN_TAC `Tf:real^(3,1)finite_sum->real^1` THEN STRIP_TAC THEN REWRITE_TAC[ns_pfrad_adm] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM] THEN
    MATCH_MP_TAC NS_PF_RADIAL_FST_SMOOTH THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{x:real^3 | &0 < x$3}` THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; ns_cdom; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `(\x:real^3. (Tf:real^(3,1)finite_sum->real^1) (ns_pf_sb_ppt (ns69_h c) n x)) =
                  Tf o ns_pf_sb_ppt (ns69_h c) n` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
    EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_T; NS_PF_SB_OPEN_T1; NS_PF_SB_PPT_SMOOTH] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN MESON_TAC[NS_PF_SB_PPT_T1];
    ALL_TAC] THEN
  X_GEN_TAC `q:real^(3,2)finite_sum` THEN
  REWRITE_TAC[ns_ldom; ns_shell; IN_ELIM_THM] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `n:num`; `fstcart(q:real^(3,2)finite_sum)`] NS_PF_RADIAL_XX_PPT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(Tf:real^(3,1)finite_sum->real^1) (ns_pf_sb_ppt (ns69_h c) n (fstcart(q:real^(3,2)finite_sum))) = vec 0`
    (fun th -> REWRITE_TAC[th; VECTOR_MUL_RZERO]) THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~(fstcart(q:real^(3,2)finite_sum) IN ns_cdom (ns69_h c) /\
                 ns69_Xa c / &2 < ns_Xc (ns69_h c) (fstcart q) /\
                 ns_Xc (ns69_h c) (fstcart q) < &2 * ns69_Xb c)` THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

print_string "NS_PF_RADIAL_F23_LOADED\n";;

(* ========================================================================= *)
(* Fragment f24: the integrated mean balances (Proposition 8.4): binary and *)
(* five-term linearity of rmom, the pieces (time derivative of a zero        *)
(* moment, radial divergences, the axial flux, the viscous terms) and the   *)
(* generic integrated theta row (weight R^2) and z row (weight R).           *)
(* ========================================================================= *)

(* Binary forms of linearity and admissibility.                             *)
let NS_PF_RADIAL_ADM_ADD2 = prove
 (`!h Xa Xb (F0:real^(3,2)finite_sum->real^1) G.
     &0 < h /\ h < &1 / &2 /\ ns_pfrad_adm h Xa Xb F0 /\ ns_pfrad_adm h Xa Xb G
     ==> ns_pfrad_adm h Xa Xb (\p. F0 p + G p) /\ ns_pfrad_adm h Xa Xb (\p. F0 p - G p)`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `&1`; `&1`; `F0:real^(3,2)finite_sum->real^1`;
                   `G:real^(3,2)finite_sum->real^1`] NS_PF_RADIAL_ADM_LINEAR);
    MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `&1`; `--(&1)`; `F0:real^(3,2)finite_sum->real^1`;
                   `G:real^(3,2)finite_sum->real^1`] NS_PF_RADIAL_ADM_LINEAR)] THEN
  ASM_REWRITE_TAC[VECTOR_MUL_LID; VECTOR_MUL_LNEG; GSYM VECTOR_SUB]);;

let NS_PF_RADIAL_ADM_CMUL1 = prove
 (`!h Xa Xb u (F0:real^(3,2)finite_sum->real^1).
     &0 < h /\ h < &1 / &2 /\ ns_pfrad_adm h Xa Xb F0
     ==> ns_pfrad_adm h Xa Xb (\p. u % F0 p)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `u:real`; `&0`; `F0:real^(3,2)finite_sum->real^1`;
                 `F0:real^(3,2)finite_sum->real^1`] NS_PF_RADIAL_ADM_LINEAR) THEN
  ASM_REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID]);;

let NS_PF_RADIAL_RMOM_ADD2 = prove
 (`!h Xa Xb e (F0:real^(3,2)finite_sum->real^1) G y.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\
     ns_pfrad_adm h Xa Xb F0 /\ ns_pfrad_adm h Xa Xb G /\ y IN ns_ztdom h
     ==> ns_rmom e (\p. F0 p + G p) y = ns_rmom e F0 y + ns_rmom e G y /\
         ns_rmom e (\p. F0 p - G p) y = ns_rmom e F0 y - ns_rmom e G y`,
  REPEAT STRIP_TAC THENL
   [MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `e:num`; `F0:real^(3,2)finite_sum->real^1`;
                   `G:real^(3,2)finite_sum->real^1`; `&1`; `&1`; `y:real^2`] NS_PF_RADIAL_RMOM_LIN);
    MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `e:num`; `F0:real^(3,2)finite_sum->real^1`;
                   `G:real^(3,2)finite_sum->real^1`; `&1`; `--(&1)`; `y:real^2`] NS_PF_RADIAL_RMOM_LIN)] THEN
  ASM_REWRITE_TAC[VECTOR_MUL_LID; VECTOR_MUL_LNEG; GSYM VECTOR_SUB] THEN
  DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC);;

let NS_PF_RADIAL_RMOM_CMUL1 = prove
 (`!h Xa Xb e u (F0:real^(3,2)finite_sum->real^1) y.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\ ns_pfrad_adm h Xa Xb F0 /\ y IN ns_ztdom h
     ==> ns_rmom e (\p. u % F0 p) y = u * ns_rmom e F0 y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `e:num`; `F0:real^(3,2)finite_sum->real^1`;
                 `F0:real^(3,2)finite_sum->real^1`; `u:real`; `&0`; `y:real^2`] NS_PF_RADIAL_RMOM_LIN) THEN
  ASM_REWRITE_TAC[VECTOR_MUL_LZERO; VECTOR_ADD_RID] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC);;

(* Periodicity on ldom passes to the chart operators.                        *)
let NS_PF_RADIAL_LZPER_COPR = prove
 (`!h n (F0:real^(3,2)finite_sum->real^1).
     &0 < h /\ h < &1 / &2 /\
     (!p a. p IN ns_ldom h /\ ns_zvec a ==> F0 (ns_tshift a p) = F0 p)
     ==> !p a. p IN ns_ldom h /\ ns_zvec a
               ==> ns_cop_r h n F0 (ns_tshift a p) = ns_cop_r h n F0 p`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `F0:real^(3,2)finite_sum->real^1`] NS_PF_CLASSES_LZPER_LDOM_PARTIAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REWRITE_TAC[ns_cop_r; ns_tdir; NS_PF_RADIAL_FST_TSHIFT] THEN ASM_SIMP_TAC[]);;

(* Torus means determine the torus means of the radial partials.             *)
let NS_PF_RADIAL_YMEAN_PD1_EQ = prove
 (`!h (F0:real^(3,2)finite_sum->real^1) G x.
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ldom h) F0 /\ smooth_map_on (ns_ldom h) G /\
     (!z. z IN ns_cdom h ==> ns_ymean F0 z = ns_ymean G z) /\ x IN ns_cdom h
     ==> ns_ymean (partial_derivative 1 F0) x = ns_ymean (partial_derivative 1 G) x`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{q:real^(3,2)finite_sum | fstcart q IN ns_cdom h} = ns_ldom h` ASSUME_TAC THENL
   [REWRITE_TAC[ns_ldom]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_cdom h`; `F0:real^(3,2)finite_sum->real^1`] NS_PF_MEANFIX_YMEAN_LOCAL) THEN
  MP_TAC(ISPECL [`ns_cdom h`; `G:real^(3,2)finite_sum->real^1`] NS_PF_MEANFIX_YMEAN_LOCAL) THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_CDOM] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `partial_derivative 1 (ns_ymean (F0:real^(3,2)finite_sum->real^1)) x` THEN
  CONJ_TAC THENL [CONV_TAC SYM_CONV THEN ASM_SIMP_TAC[ARITH]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `partial_derivative 1 (ns_ymean (G:real^(3,2)finite_sum->real^1)) x` THEN
  CONJ_TAC THENL [ALL_TAC; ASM_SIMP_TAC[ARITH]] THEN
  MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `ns_cdom h` THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_CDOM]);;

(* A moment vanishing on the (Z,T) domain has vanishing slow derivatives.    *)
let NS_PF_RADIAL_ZERO_MOM_PD = prove
 (`!h Xa Xb e (G:real^(3,2)finite_sum->real^1) i.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\ ns_pfrad_adm h Xa Xb G /\
     (!y. y IN ns_ztdom h ==> ns_rmom e G y = &0) /\ 1 <= i /\ i <= 2
     ==> !y. y IN ns_ztdom h ==> ns_rmom e (partial_derivative (i + 1) G) y = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `e:num`; `G:real^(3,2)finite_sum->real^1`]
    NS_PF_RADIAL_MOM_PD_E) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`y:real^2`; `i:num`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `partial_derivative i (\y. lift(ns_rmom e (G:real^(3,2)finite_sum->real^1) y)) y =
                partial_derivative i (\y:real^2. vec 0:real^1) y`
    SUBST1_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `ns_ztdom h` THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_ZTDOM; LIFT_NUM];
    REWRITE_TAC[PARTIAL_DERIVATIVE_CONST; GSYM LIFT_NUM; LIFT_EQ] THEN SIMP_TAC[EQ_SYM_EQ]]);;

let NS_PF_RADIAL_RMOM_RINV2 = prove
 (`!h e (F0:real^(3,2)finite_sum->real^1) y.
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ldom h) F0 /\ y IN ns_ztdom h
     ==> ns_rmom (e + 2) (\q. (inv((fstcart q)$1) pow 2) % F0 q) y = ns_rmom e F0 y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (ns_ldom h)
                  (\q:real^(3,2)finite_sum. inv((fstcart q)$1) % (F0:real^(3,2)finite_sum->real^1) q)`
    ASSUME_TAC THENL
   [MP_TAC(ISPECL [`ns_ldom h`; `\q:real^(3,2)finite_sum. lift(inv((fstcart q)$1))`;
                   `F0:real^(3,2)finite_sum->real^1`] SMOOTH_MAP_ON_MUL_DROP_OPEN) THEN
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM] THEN
    MP_TAC(SPECL [`h:real`; `1`] NS_PF_RADIAL_RINV_SMOOTH) THEN ASM_REWRITE_TAC[REAL_POW_1];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\q:real^(3,2)finite_sum. (inv((fstcart q)$1) pow 2) % (F0:real^(3,2)finite_sum->real^1) q) =
                (\q. inv((fstcart q)$1) % (\q. inv((fstcart q)$1) % F0 q) q)`
    SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; VECTOR_MUL_ASSOC; REAL_POW_2]; ALL_TAC] THEN
  REWRITE_TAC[ARITH_RULE `e + 2 = (e + 1) + 1`] THEN
  MP_TAC(ISPECL [`h:real`; `e + 1`;
                 `\q:real^(3,2)finite_sum. inv((fstcart q)$1) % (F0:real^(3,2)finite_sum->real^1) q`;
                 `y:real^2`] NS_PF_RADIAL_RMOM_RINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC NS_PF_RADIAL_RMOM_RINV THEN EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[]);;

(* Admissibility of the R-coefficient multiples used in the rows.            *)
let NS_PF_RADIAL_ADM_RCOEFS = prove
 (`!h Xa Xb (F0:real^(3,2)finite_sum->real^1) u.
     &0 < h /\ h < &1 / &2 /\ ns_pfrad_adm h Xa Xb F0
     ==> ns_pfrad_adm h Xa Xb (\p. (u * inv((fstcart p)$1)) % F0 p) /\
         ns_pfrad_adm h Xa Xb (\p. inv((fstcart p)$1) % F0 p) /\
         ns_pfrad_adm h Xa Xb (\p. (inv((fstcart p)$1) pow 2) % F0 p)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_pfrad_adm h Xa Xb (\p. inv((fstcart p)$1) % (F0:real^(3,2)finite_sum->real^1) p)`
    ASSUME_TAC THENL [MATCH_MP_TAC NS_PF_RADIAL_ADM_RINV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [SUBGOAL_THEN `(\p. (u * inv((fstcart p)$1)) % (F0:real^(3,2)finite_sum->real^1) p) =
                  (\p. u % (\p. inv((fstcart p)$1) % F0 p) p)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; VECTOR_MUL_ASSOC]; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_RADIAL_ADM_CMUL1 THEN ASM_REWRITE_TAC[];
    SUBGOAL_THEN `(\p. (inv((fstcart p)$1) pow 2) % (F0:real^(3,2)finite_sum->real^1) p) =
                  (\p. inv((fstcart p)$1) % (\p. inv((fstcart p)$1) % F0 p) p)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; VECTOR_MUL_ASSOC; REAL_POW_2]; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_RADIAL_ADM_RINV THEN ASM_REWRITE_TAC[]]);;

(* rmom e of u R^(-1) F.                                                      *)
let NS_PF_RADIAL_RMOM_URINV = prove
 (`!h Xa Xb e (F0:real^(3,2)finite_sum->real^1) u y.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\ ns_pfrad_adm h Xa Xb F0 /\ y IN ns_ztdom h
     ==> ns_rmom (e + 1) (\p. (u * inv((fstcart p)$1)) % F0 p) y = u * ns_rmom e F0 y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\p. (u * inv((fstcart p)$1)) % (F0:real^(3,2)finite_sum->real^1) p) =
                (\p. u % (\p. inv((fstcart p)$1) % F0 p) p)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; VECTOR_MUL_ASSOC]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `e + 1`; `u:real`;
                 `\p:real^(3,2)finite_sum. inv((fstcart p)$1) % (F0:real^(3,2)finite_sum->real^1) p`;
                 `y:real^2`] NS_PF_RADIAL_RMOM_CMUL1) THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_ADM_RINV] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC NS_PF_RADIAL_RMOM_RINV THEN EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[ns_pfrad_adm]);;

(* Linearity over the five-term shape of the mean balances.                   *)
let NS_PF_RADIAL_RMOM_LIN5 = prove
 (`!h Xa Xb e (A1:real^(3,2)finite_sum->real^1) A2 A3 A5 A6 u y.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\
     ns_pfrad_adm h Xa Xb A1 /\ ns_pfrad_adm h Xa Xb A2 /\ ns_pfrad_adm h Xa Xb A3 /\
     ns_pfrad_adm h Xa Xb A5 /\ ns_pfrad_adm h Xa Xb A6 /\ y IN ns_ztdom h
     ==> ns_rmom e (\p. ((A1 p + A2 p) + A3 p) - u % A5 p - A6 p) y =
         ((ns_rmom e A1 y + ns_rmom e A2 y) + ns_rmom e A3 y) - u * ns_rmom e A5 y - ns_rmom e A6 y`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `A1:real^(3,2)finite_sum->real^1`;
                 `A2:real^(3,2)finite_sum->real^1`] NS_PF_RADIAL_ADM_ADD2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`;
                 `\p. (A1:real^(3,2)finite_sum->real^1) p + A2 p`;
                 `A3:real^(3,2)finite_sum->real^1`] NS_PF_RADIAL_ADM_ADD2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `u:real`;
                 `A5:real^(3,2)finite_sum->real^1`] NS_PF_RADIAL_ADM_CMUL1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`;
                 `\p. ((A1:real^(3,2)finite_sum->real^1) p + A2 p) + A3 p`;
                 `\p. u % (A5:real^(3,2)finite_sum->real^1) p`] NS_PF_RADIAL_ADM_ADD2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `e:num`;
                 `\p. (((A1:real^(3,2)finite_sum->real^1) p + A2 p) + A3 p) - u % A5 p`;
                 `A6:real^(3,2)finite_sum->real^1`; `y:real^2`] NS_PF_RADIAL_RMOM_ADD2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `e:num`;
                 `\p. ((A1:real^(3,2)finite_sum->real^1) p + A2 p) + A3 p`;
                 `\p. u % (A5:real^(3,2)finite_sum->real^1) p`; `y:real^2`] NS_PF_RADIAL_RMOM_ADD2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `e:num`; `u:real`;
                 `A5:real^(3,2)finite_sum->real^1`; `y:real^2`] NS_PF_RADIAL_RMOM_CMUL1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `e:num`;
                 `\p. (A1:real^(3,2)finite_sum->real^1) p + A2 p`;
                 `A3:real^(3,2)finite_sum->real^1`; `y:real^2`] NS_PF_RADIAL_RMOM_ADD2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `e:num`;
                 `A1:real^(3,2)finite_sum->real^1`; `A2:real^(3,2)finite_sum->real^1`; `y:real^2`]
    NS_PF_RADIAL_RMOM_ADD2) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN REWRITE_TAC[]);;

(* The pieces of the integrated mean balances.                               *)
let NS_PF_RADIAL_PIECE_T = prove
 (`!h n Xa Xb e (V:real^(3,2)finite_sum->real^1) y.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\ ns_pfrad_adm h Xa Xb V /\
     (!p a. p IN ns_ldom h /\ ns_zvec a ==> V (ns_tshift a p) = V p) /\
     (!y'. y' IN ns_ztdom h ==> ns_rmom e V y' = &0) /\ y IN ns_ztdom h
     ==> ns_rmom e (ns_cop_t h n V) y = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `e:num`; `V:real^(3,2)finite_sum->real^1`;
                 `y:real^2`] NS_PF_RADIAL_RMOM_COPT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `e:num`; `V:real^(3,2)finite_sum->real^1`; `2`]
    NS_PF_RADIAL_ZERO_MOM_PD) THEN
  ASM_REWRITE_TAC[ARITH] THEN DISCH_THEN(MP_TAC o SPEC `y:real^2`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC);;

let NS_PF_RADIAL_PIECE_R = prove
 (`!h n Xa Xb k (X:real^(3,2)finite_sum->real^1) y.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\ ns_pfrad_adm h Xa Xb X /\
     (!p a. p IN ns_ldom h /\ ns_zvec a ==> X (ns_tshift a p) = X p) /\ y IN ns_ztdom h
     ==> ns_pfrad_adm h Xa Xb (\p. ns_cop_r h n X p + (&(k + 1) * inv((fstcart p)$1)) % X p) /\
         ns_rmom (k + 1) (\p. ns_cop_r h n X p + (&(k + 1) * inv((fstcart p)$1)) % X p) y = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `X:real^(3,2)finite_sum->real^1`]
    NS_PF_RADIAL_COPR_ADM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `X:real^(3,2)finite_sum->real^1`; `&(k + 1)`]
    NS_PF_RADIAL_ADM_RCOEFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `ns_cop_r h n (X:real^(3,2)finite_sum->real^1)`;
                 `\p. (&(k + 1) * inv((fstcart p)$1)) % (X:real^(3,2)finite_sum->real^1) p`]
    NS_PF_RADIAL_ADM_ADD2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `k + 1`; `ns_cop_r h n (X:real^(3,2)finite_sum->real^1)`;
                 `\p. (&(k + 1) * inv((fstcart p)$1)) % (X:real^(3,2)finite_sum->real^1) p`; `y:real^2`]
    NS_PF_RADIAL_RMOM_ADD2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `k + 1`; `X:real^(3,2)finite_sum->real^1`;
                 `y:real^2`] NS_PF_RADIAL_RMOM_COPR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `k:num`; `X:real^(3,2)finite_sum->real^1`; `&(k + 1)`;
                 `y:real^2`] NS_PF_RADIAL_RMOM_URINV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `k + 1`; `X:real^(3,2)finite_sum->real^1`; `y:real^2`]
    NS_PF_RADIAL_RMOM_FTC) THEN
  ASM_REWRITE_TAC[ARITH_RULE `(k + 1) - 1 = k`]);;

let NS_PF_RADIAL_PIECE_Z = prove
 (`!h n Xa Xb e (Z:real^(3,2)finite_sum->real^1) y.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\ ns_pfrad_adm h Xa Xb Z /\ y IN ns_ztdom h
     ==> ns_rmom e (ns_cop_z h n Z) y =
         ns_beps h n * drop(partial_derivative 1 (\y'. lift(ns_rmom e Z y')) y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `e:num`; `Z:real^(3,2)finite_sum->real^1`;
                 `y:real^2`] NS_PF_RADIAL_RMOM_COPZ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `e:num`; `Z:real^(3,2)finite_sum->real^1`]
    NS_PF_RADIAL_MOM_PD_E) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`y:real^2`; `1`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[ARITH] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[LIFT_DROP]);;

(* The second slow derivative of a zero moment.                              *)
let NS_PF_RADIAL_PIECE_ZZ = prove
 (`!h n Xa Xb e (V:real^(3,2)finite_sum->real^1) y.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\ ns_pfrad_adm h Xa Xb V /\
     (!y'. y' IN ns_ztdom h ==> ns_rmom e V y' = &0) /\ y IN ns_ztdom h
     ==> ns_pfrad_adm h Xa Xb (ns_cop_z h n (ns_cop_z h n V)) /\
         ns_rmom e (ns_cop_z h n (ns_cop_z h n V)) y = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_ldom h)` ASSUME_TAC THENL [ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `V:real^(3,2)finite_sum->real^1`]
    NS_PF_RADIAL_COPZ_ADM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `ns_cop_z h n (V:real^(3,2)finite_sum->real^1)`]
    NS_PF_RADIAL_COPZ_ADM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `e:num`; `ns_cop_z h n (V:real^(3,2)finite_sum->real^1)`;
                 `y:real^2`] NS_PF_RADIAL_RMOM_COPZ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `ns_rmom e (partial_derivative 2 (ns_cop_z h n (V:real^(3,2)finite_sum->real^1))) y =
                ns_rmom e (\q. ns_beps h n % partial_derivative 2 (partial_derivative 2 V) q) y`
    SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_RMOM_LDOM_EQ THEN EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `q:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `partial_derivative 2 (\q. ns_beps h n % partial_derivative 2 (V:real^(3,2)finite_sum->real^1) q) q` THEN
    CONJ_TAC THENL [AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM; ns_cop_z]; ALL_TAC] THEN
    MATCH_MP_TAC PARTIAL_DERIVATIVE_CMUL THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `ns_ldom h` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_MESON_TAC[ns_pfrad_adm];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `e:num`; `ns_beps h n`;
                 `partial_derivative 2 (partial_derivative 2 (V:real^(3,2)finite_sum->real^1))`; `y:real^2`]
    NS_PF_RADIAL_RMOM_CMUL1) THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_ADM_PARTIAL] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `e:num`; `V:real^(3,2)finite_sum->real^1`; `1`]
    NS_PF_RADIAL_ZERO_MOM_PD) THEN
  ASM_REWRITE_TAC[ARITH] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `e:num`; `partial_derivative 2 (V:real^(3,2)finite_sum->real^1)`; `1`]
    NS_PF_RADIAL_ZERO_MOM_PD) THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_ADM_PARTIAL; ARITH] THEN REAL_ARITH_TAC);;

let NS_PF_RADIAL_RMOM_COPR2 = prove
 (`!h n Xa Xb e (V:real^(3,2)finite_sum->real^1) y.
     &0 < h /\ h < &1 / &2 /\ ns_pfrad_adm h Xa Xb V /\
     (!p a. p IN ns_ldom h /\ ns_zvec a ==> V (ns_tshift a p) = V p) /\ y IN ns_ztdom h
     ==> ns_rmom e (ns_cop_r h n (ns_cop_r h n V)) y =
         ns_rmom e (partial_derivative 1 (partial_derivative 1 V)) y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_ldom h)` ASSUME_TAC THENL [ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_ldom h) (V:real^(3,2)finite_sum->real^1)` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pfrad_adm h Xa Xb (V:real^(3,2)finite_sum->real^1)` THEN
    REWRITE_TAC[ns_pfrad_adm] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `V:real^(3,2)finite_sum->real^1`]
    NS_PF_RADIAL_COPR_ADM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `V:real^(3,2)finite_sum->real^1`] NS_PF_RADIAL_LZPER_COPR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `e:num`; `ns_cop_r h n (V:real^(3,2)finite_sum->real^1)`;
                 `y:real^2`] NS_PF_RADIAL_RMOM_COPR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC NS_PF_RADIAL_RMOM_YMEAN_EQ THEN EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_YMEAN_PD1_EQ THEN
  EXISTS_TAC `h:real` THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE] THEN CONJ_TAC THENL
   [UNDISCH_TAC `ns_pfrad_adm h Xa Xb (ns_cop_r h n (V:real^(3,2)finite_sum->real^1))` THEN
    REWRITE_TAC[ns_pfrad_adm] THEN SIMP_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_YMEAN_COPR THEN ASM_REWRITE_TAC[]]);;

(* The viscous pieces (theta row, weight R^2; z row, weight R).              *)
let NS_PF_RADIAL_PIECE_V2 = prove
 (`!h n Xa Xb (V:real^(3,2)finite_sum->real^1) y.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\ ns_pfrad_adm h Xa Xb V /\
     (!p a. p IN ns_ldom h /\ ns_zvec a ==> V (ns_tshift a p) = V p) /\
     (!y'. y' IN ns_ztdom h ==> ns_rmom 2 V y' = &0) /\ y IN ns_ztdom h
     ==> ns_pfrad_adm h Xa Xb
           (\p. ((ns_cop_r h n (ns_cop_r h n V) p + inv((fstcart p)$1) % ns_cop_r h n V p) +
                 ns_cop_z h n (ns_cop_z h n V) p) - (inv((fstcart p)$1) pow 2) % V p) /\
         ns_rmom 2
           (\p. ((ns_cop_r h n (ns_cop_r h n V) p + inv((fstcart p)$1) % ns_cop_r h n V p) +
                 ns_cop_z h n (ns_cop_z h n V) p) - (inv((fstcart p)$1) pow 2) % V p) y = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (ns_ldom h) (V:real^(3,2)finite_sum->real^1)` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pfrad_adm h Xa Xb (V:real^(3,2)finite_sum->real^1)` THEN
    REWRITE_TAC[ns_pfrad_adm] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `V:real^(3,2)finite_sum->real^1`]
    NS_PF_RADIAL_COPR_ADM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `ns_cop_r h n (V:real^(3,2)finite_sum->real^1)`]
    NS_PF_RADIAL_COPR_ADM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `ns_cop_r h n (V:real^(3,2)finite_sum->real^1)`; `&1`]
    NS_PF_RADIAL_ADM_RCOEFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `V:real^(3,2)finite_sum->real^1`; `&1`]
    NS_PF_RADIAL_ADM_RCOEFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `2`; `V:real^(3,2)finite_sum->real^1`; `y:real^2`]
    NS_PF_RADIAL_PIECE_ZZ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `ns_cop_r h n (ns_cop_r h n (V:real^(3,2)finite_sum->real^1))`;
                 `\p. inv((fstcart p)$1) % ns_cop_r h n (V:real^(3,2)finite_sum->real^1) p`] NS_PF_RADIAL_ADM_ADD2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`;
                 `\p. ns_cop_r h n (ns_cop_r h n (V:real^(3,2)finite_sum->real^1)) p +
                      inv((fstcart p)$1) % ns_cop_r h n V p`;
                 `ns_cop_z h n (ns_cop_z h n (V:real^(3,2)finite_sum->real^1))`] NS_PF_RADIAL_ADM_ADD2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`;
                 `\p. (ns_cop_r h n (ns_cop_r h n (V:real^(3,2)finite_sum->real^1)) p +
                       inv((fstcart p)$1) % ns_cop_r h n V p) + ns_cop_z h n (ns_cop_z h n V) p`;
                 `\p. (inv((fstcart p)$1) pow 2) % (V:real^(3,2)finite_sum->real^1) p`] NS_PF_RADIAL_ADM_ADD2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `2`;
                 `\p. (ns_cop_r h n (ns_cop_r h n (V:real^(3,2)finite_sum->real^1)) p +
                       inv((fstcart p)$1) % ns_cop_r h n V p) + ns_cop_z h n (ns_cop_z h n V) p`;
                 `\p. (inv((fstcart p)$1) pow 2) % (V:real^(3,2)finite_sum->real^1) p`; `y:real^2`]
    NS_PF_RADIAL_RMOM_ADD2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `2`;
                 `\p. ns_cop_r h n (ns_cop_r h n (V:real^(3,2)finite_sum->real^1)) p +
                      inv((fstcart p)$1) % ns_cop_r h n V p`;
                 `ns_cop_z h n (ns_cop_z h n (V:real^(3,2)finite_sum->real^1))`; `y:real^2`]
    NS_PF_RADIAL_RMOM_ADD2) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `2`;
                 `ns_cop_r h n (ns_cop_r h n (V:real^(3,2)finite_sum->real^1))`;
                 `\p. inv((fstcart p)$1) % ns_cop_r h n (V:real^(3,2)finite_sum->real^1) p`; `y:real^2`]
    NS_PF_RADIAL_RMOM_ADD2) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `2`; `V:real^(3,2)finite_sum->real^1`; `y:real^2`]
    NS_PF_RADIAL_RMOM_COPR2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`h:real`; `1`; `ns_cop_r h n (V:real^(3,2)finite_sum->real^1)`; `y:real^2`]
    NS_PF_RADIAL_RMOM_RINV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `ns_pfrad_adm h Xa Xb (ns_cop_r h n (V:real^(3,2)finite_sum->real^1))` THEN
    REWRITE_TAC[ns_pfrad_adm] THEN SIMP_TAC[];
    CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `1`; `V:real^(3,2)finite_sum->real^1`; `y:real^2`]
    NS_PF_RADIAL_RMOM_COPR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`h:real`; `0`; `V:real^(3,2)finite_sum->real^1`; `y:real^2`] NS_PF_RADIAL_RMOM_RINV2) THEN
  ASM_REWRITE_TAC[ADD_CLAUSES] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `2`; `partial_derivative 1 (V:real^(3,2)finite_sum->real^1)`;
                 `y:real^2`] NS_PF_RADIAL_RMOM_FTC) THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_ADM_PARTIAL] THEN CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `1`; `V:real^(3,2)finite_sum->real^1`;
                 `y:real^2`] NS_PF_RADIAL_RMOM_FTC) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN ASM_REAL_ARITH_TAC);;

let NS_PF_RADIAL_PIECE_V1 = prove
 (`!h n Xa Xb (V:real^(3,2)finite_sum->real^1) y.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\ ns_pfrad_adm h Xa Xb V /\
     (!p a. p IN ns_ldom h /\ ns_zvec a ==> V (ns_tshift a p) = V p) /\
     (!y'. y' IN ns_ztdom h ==> ns_rmom 1 V y' = &0) /\ y IN ns_ztdom h
     ==> ns_pfrad_adm h Xa Xb
           (\p. (ns_cop_r h n (ns_cop_r h n V) p + inv((fstcart p)$1) % ns_cop_r h n V p) +
                ns_cop_z h n (ns_cop_z h n V) p) /\
         ns_rmom 1
           (\p. (ns_cop_r h n (ns_cop_r h n V) p + inv((fstcart p)$1) % ns_cop_r h n V p) +
                ns_cop_z h n (ns_cop_z h n V) p) y = &0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `smooth_map_on (ns_ldom h) (V:real^(3,2)finite_sum->real^1)` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_pfrad_adm h Xa Xb (V:real^(3,2)finite_sum->real^1)` THEN
    REWRITE_TAC[ns_pfrad_adm] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `V:real^(3,2)finite_sum->real^1`]
    NS_PF_RADIAL_COPR_ADM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `ns_cop_r h n (V:real^(3,2)finite_sum->real^1)`]
    NS_PF_RADIAL_COPR_ADM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `ns_cop_r h n (V:real^(3,2)finite_sum->real^1)`; `&1`]
    NS_PF_RADIAL_ADM_RCOEFS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `1`; `V:real^(3,2)finite_sum->real^1`; `y:real^2`]
    NS_PF_RADIAL_PIECE_ZZ) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `ns_cop_r h n (ns_cop_r h n (V:real^(3,2)finite_sum->real^1))`;
                 `\p. inv((fstcart p)$1) % ns_cop_r h n (V:real^(3,2)finite_sum->real^1) p`] NS_PF_RADIAL_ADM_ADD2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`;
                 `\p. ns_cop_r h n (ns_cop_r h n (V:real^(3,2)finite_sum->real^1)) p +
                      inv((fstcart p)$1) % ns_cop_r h n V p`;
                 `ns_cop_z h n (ns_cop_z h n (V:real^(3,2)finite_sum->real^1))`] NS_PF_RADIAL_ADM_ADD2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `1`;
                 `\p. ns_cop_r h n (ns_cop_r h n (V:real^(3,2)finite_sum->real^1)) p +
                      inv((fstcart p)$1) % ns_cop_r h n V p`;
                 `ns_cop_z h n (ns_cop_z h n (V:real^(3,2)finite_sum->real^1))`; `y:real^2`]
    NS_PF_RADIAL_RMOM_ADD2) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `1`;
                 `ns_cop_r h n (ns_cop_r h n (V:real^(3,2)finite_sum->real^1))`;
                 `\p. inv((fstcart p)$1) % ns_cop_r h n (V:real^(3,2)finite_sum->real^1) p`; `y:real^2`]
    NS_PF_RADIAL_RMOM_ADD2) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `1`; `V:real^(3,2)finite_sum->real^1`; `y:real^2`]
    NS_PF_RADIAL_RMOM_COPR2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`h:real`; `0`; `ns_cop_r h n (V:real^(3,2)finite_sum->real^1)`; `y:real^2`]
    NS_PF_RADIAL_RMOM_RINV) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN UNDISCH_TAC `ns_pfrad_adm h Xa Xb (ns_cop_r h n (V:real^(3,2)finite_sum->real^1))` THEN
    REWRITE_TAC[ns_pfrad_adm] THEN SIMP_TAC[];
    CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `0`; `V:real^(3,2)finite_sum->real^1`; `y:real^2`]
    NS_PF_RADIAL_RMOM_COPR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `1`; `partial_derivative 1 (V:real^(3,2)finite_sum->real^1)`;
                 `y:real^2`] NS_PF_RADIAL_RMOM_FTC) THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_ADM_PARTIAL] THEN CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN REAL_ARITH_TAC);;

(* The integrated theta row (weight R^2) and z row (weight R) of a mean      *)
(* balance in divergence form with a zero moment of the velocity.            *)
let NS_PF_RADIAL_ROW2 = prove
 (`!h n Xa Xb (M:real^(3,2)finite_sum->real^1) V X Z S y.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\
     ns_pfrad_adm h Xa Xb V /\ ns_pfrad_adm h Xa Xb X /\ ns_pfrad_adm h Xa Xb Z /\
     ns_pfrad_adm h Xa Xb S /\
     (!p a. p IN ns_ldom h /\ ns_zvec a
            ==> V (ns_tshift a p) = V p /\ X (ns_tshift a p) = X p /\ S (ns_tshift a p) = S p) /\
     (!y'. y' IN ns_ztdom h ==> ns_rmom 2 V y' = &0) /\
     (!p. p IN ns_ldom h
          ==> M p = ((ns_cop_t h n V p +
                      (ns_cop_r h n X p + (&2 * inv((fstcart p)$1)) % X p)) +
                     ns_cop_z h n Z p) -
                    ns_beps h n %
                    (((ns_cop_r h n (ns_cop_r h n V) p + inv((fstcart p)$1) % ns_cop_r h n V p) +
                      ns_cop_z h n (ns_cop_z h n V) p) - (inv((fstcart p)$1) pow 2) % V p) -
                    (ns_cop_r h n S p + (&2 * inv((fstcart p)$1)) % S p)) /\
     y IN ns_ztdom h
     ==> ns_rmom 2 M y = ns_beps h n * drop(partial_derivative 1 (\y'. lift(ns_rmom 2 Z y')) y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(!p a. p IN ns_ldom h /\ ns_zvec a ==> (V:real^(3,2)finite_sum->real^1) (ns_tshift a p) = V p) /\
                (!p a. p IN ns_ldom h /\ ns_zvec a ==> (X:real^(3,2)finite_sum->real^1) (ns_tshift a p) = X p) /\
                (!p a. p IN ns_ldom h /\ ns_zvec a ==> (S:real^(3,2)finite_sum->real^1) (ns_tshift a p) = S p)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `1`; `X:real^(3,2)finite_sum->real^1`; `y:real^2`]
    NS_PF_RADIAL_PIECE_R) THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `1`; `S:real^(3,2)finite_sum->real^1`; `y:real^2`]
    NS_PF_RADIAL_PIECE_R) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `V:real^(3,2)finite_sum->real^1`; `y:real^2`]
    NS_PF_RADIAL_PIECE_V2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `V:real^(3,2)finite_sum->real^1`]
    NS_PF_RADIAL_COPT_ADM) THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `Z:real^(3,2)finite_sum->real^1`]
    NS_PF_RADIAL_COPZ_ADM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `ns_rmom 2
      (\p. ((ns_cop_t h n (V:real^(3,2)finite_sum->real^1) p +
             (ns_cop_r h n (X:real^(3,2)finite_sum->real^1) p + (&2 * inv((fstcart p)$1)) % X p)) +
            ns_cop_z h n (Z:real^(3,2)finite_sum->real^1) p) -
           ns_beps h n %
           (((ns_cop_r h n (ns_cop_r h n V) p + inv((fstcart p)$1) % ns_cop_r h n V p) +
             ns_cop_z h n (ns_cop_z h n V) p) - (inv((fstcart p)$1) pow 2) % V p) -
           (ns_cop_r h n (S:real^(3,2)finite_sum->real^1) p + (&2 * inv((fstcart p)$1)) % S p)) y` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_RMOM_LDOM_EQ THEN EXISTS_TAC `h:real` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `2`; `ns_cop_t h n (V:real^(3,2)finite_sum->real^1)`;
                 `\p. ns_cop_r h n (X:real^(3,2)finite_sum->real^1) p + (&2 * inv((fstcart p)$1)) % X p`;
                 `ns_cop_z h n (Z:real^(3,2)finite_sum->real^1)`;
                 `\p. ((ns_cop_r h n (ns_cop_r h n (V:real^(3,2)finite_sum->real^1)) p +
                        inv((fstcart p)$1) % ns_cop_r h n V p) +
                       ns_cop_z h n (ns_cop_z h n V) p) - (inv((fstcart p)$1) pow 2) % V p`;
                 `\p. ns_cop_r h n (S:real^(3,2)finite_sum->real^1) p + (&2 * inv((fstcart p)$1)) % S p`;
                 `ns_beps h n`; `y:real^2`] NS_PF_RADIAL_RMOM_LIN5) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `2`; `V:real^(3,2)finite_sum->real^1`; `y:real^2`]
    NS_PF_RADIAL_PIECE_T) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `2`; `Z:real^(3,2)finite_sum->real^1`; `y:real^2`]
    NS_PF_RADIAL_PIECE_Z) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC);;

let NS_PF_RADIAL_ROW1 = prove
 (`!h n Xa Xb (M:real^(3,2)finite_sum->real^1) V X Z S y.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\
     ns_pfrad_adm h Xa Xb V /\ ns_pfrad_adm h Xa Xb X /\ ns_pfrad_adm h Xa Xb Z /\
     ns_pfrad_adm h Xa Xb S /\
     (!p a. p IN ns_ldom h /\ ns_zvec a
            ==> V (ns_tshift a p) = V p /\ X (ns_tshift a p) = X p /\ S (ns_tshift a p) = S p) /\
     (!y'. y' IN ns_ztdom h ==> ns_rmom 1 V y' = &0) /\
     (!p. p IN ns_ldom h
          ==> M p = ((ns_cop_t h n V p +
                      (ns_cop_r h n X p + (&1 * inv((fstcart p)$1)) % X p)) +
                     ns_cop_z h n Z p) -
                    ns_beps h n %
                    ((ns_cop_r h n (ns_cop_r h n V) p + inv((fstcart p)$1) % ns_cop_r h n V p) +
                     ns_cop_z h n (ns_cop_z h n V) p) -
                    (ns_cop_r h n S p + (&1 * inv((fstcart p)$1)) % S p)) /\
     y IN ns_ztdom h
     ==> ns_rmom 1 M y = ns_beps h n * drop(partial_derivative 1 (\y'. lift(ns_rmom 1 Z y')) y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(!p a. p IN ns_ldom h /\ ns_zvec a ==> (V:real^(3,2)finite_sum->real^1) (ns_tshift a p) = V p) /\
                (!p a. p IN ns_ldom h /\ ns_zvec a ==> (X:real^(3,2)finite_sum->real^1) (ns_tshift a p) = X p) /\
                (!p a. p IN ns_ldom h /\ ns_zvec a ==> (S:real^(3,2)finite_sum->real^1) (ns_tshift a p) = S p)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `0`; `X:real^(3,2)finite_sum->real^1`; `y:real^2`]
    NS_PF_RADIAL_PIECE_R) THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `0`; `S:real^(3,2)finite_sum->real^1`; `y:real^2`]
    NS_PF_RADIAL_PIECE_R) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(ONCE_DEPTH_CONV NUM_REDUCE_CONV) THEN STRIP_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `V:real^(3,2)finite_sum->real^1`; `y:real^2`]
    NS_PF_RADIAL_PIECE_V1) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `V:real^(3,2)finite_sum->real^1`]
    NS_PF_RADIAL_COPT_ADM) THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `Z:real^(3,2)finite_sum->real^1`]
    NS_PF_RADIAL_COPZ_ADM) THEN
  ASM_REWRITE_TAC[] THEN REPEAT DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `ns_rmom 1
      (\p. ((ns_cop_t h n (V:real^(3,2)finite_sum->real^1) p +
             (ns_cop_r h n (X:real^(3,2)finite_sum->real^1) p + (&1 * inv((fstcart p)$1)) % X p)) +
            ns_cop_z h n (Z:real^(3,2)finite_sum->real^1) p) -
           ns_beps h n %
           ((ns_cop_r h n (ns_cop_r h n V) p + inv((fstcart p)$1) % ns_cop_r h n V p) +
            ns_cop_z h n (ns_cop_z h n V) p) -
           (ns_cop_r h n (S:real^(3,2)finite_sum->real^1) p + (&1 * inv((fstcart p)$1)) % S p)) y` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_RMOM_LDOM_EQ THEN EXISTS_TAC `h:real` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `1`; `ns_cop_t h n (V:real^(3,2)finite_sum->real^1)`;
                 `\p. ns_cop_r h n (X:real^(3,2)finite_sum->real^1) p + (&1 * inv((fstcart p)$1)) % X p`;
                 `ns_cop_z h n (Z:real^(3,2)finite_sum->real^1)`;
                 `\p. (ns_cop_r h n (ns_cop_r h n (V:real^(3,2)finite_sum->real^1)) p +
                       inv((fstcart p)$1) % ns_cop_r h n V p) +
                      ns_cop_z h n (ns_cop_z h n V) p`;
                 `\p. ns_cop_r h n (S:real^(3,2)finite_sum->real^1) p + (&1 * inv((fstcart p)$1)) % S p`;
                 `ns_beps h n`; `y:real^2`] NS_PF_RADIAL_RMOM_LIN5) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `1`; `V:real^(3,2)finite_sum->real^1`; `y:real^2`]
    NS_PF_RADIAL_PIECE_T) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `1`; `Z:real^(3,2)finite_sum->real^1`; `y:real^2`]
    NS_PF_RADIAL_PIECE_Z) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC);;

print_string "NS_PF_RADIAL_F24_LOADED\n";;

(* ========================================================================= *)
(* Fragment f25: Proposition 8.4 (8.16): product admissibility, the generic *)
(* theta and z rows for fields with the shape of the mean balances (8.3),   *)
(* the pressure moment (8.12)-(8.13) (int R <p_m>_Y = -(1/2) int R^2 <g_r>_Y *)
(* + c_rho P), the class facts at a band, and NS_PROP_8_4.                   *)
(* ========================================================================= *)

(* Products of real fields: admissible times smooth.                         *)
let NS_PF_RADIAL_ADM_PRODL = prove
 (`!h Xa Xb (f:real^(3,2)finite_sum->real) g.
     &0 < h /\ h < &1 / &2 /\ ns_pfrad_adm h Xa Xb (\p. lift(f p)) /\
     smooth_map_on (ns_ldom h) (\p. lift(g p))
     ==> ns_pfrad_adm h Xa Xb (\p. lift(f p * g p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `\p:real^(3,2)finite_sum. lift(g p)`;
                 `\p:real^(3,2)finite_sum. lift(f p)`] NS_PF_RADIAL_ADM_MUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP; GSYM LIFT_CMUL] THEN REWRITE_TAC[REAL_MUL_SYM]);;

let NS_PF_RADIAL_ADM_PRODR = prove
 (`!h Xa Xb (f:real^(3,2)finite_sum->real) g.
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ldom h) (\p. lift(f p)) /\
     ns_pfrad_adm h Xa Xb (\p. lift(g p))
     ==> ns_pfrad_adm h Xa Xb (\p. lift(f p * g p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `\p:real^(3,2)finite_sum. lift(f p)`;
                 `\p:real^(3,2)finite_sum. lift(g p)`] NS_PF_RADIAL_ADM_MUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP; GSYM LIFT_CMUL]);;

let NS_PF_RADIAL_ADM_RADD = prove
 (`!h Xa Xb (f:real^(3,2)finite_sum->real) g.
     &0 < h /\ h < &1 / &2 /\ ns_pfrad_adm h Xa Xb (\p. lift(f p)) /\
     ns_pfrad_adm h Xa Xb (\p. lift(g p))
     ==> ns_pfrad_adm h Xa Xb (\p. lift(f p + g p))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `\p:real^(3,2)finite_sum. lift(f p)`;
                 `\p:real^(3,2)finite_sum. lift(g p)`] NS_PF_RADIAL_ADM_ADD2) THEN
  ASM_REWRITE_TAC[GSYM LIFT_ADD] THEN SIMP_TAC[]);;

let NS_PF_RADIAL_ADM_SMOOTH = prove
 (`!h Xa Xb (f:real^(3,2)finite_sum->real^N).
     ns_pfrad_adm h Xa Xb f ==> smooth_map_on (ns_ldom h) f`,
  SIMP_TAC[ns_pfrad_adm]);;

(* Proposition 8.4, theta row, for generic fields with the shape of (8.3).   *)
let NS_PF_RADIAL_P84_TH_GEN = prove
 (`!h n Xa Xb (mres:real^(3,2)finite_sum->real^3) (mc:real^(3,2)finite_sum->real^3)
    (W:num->num->real^(3,2)finite_sum->real^1) (B0:real^(3,2)finite_sum->real^3)
    (Sg:real^(3,2)finite_sum->real^2) y.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\
     (!i. 1 <= i /\ i <= 3
          ==> ns_pfrad_adm h Xa Xb (\p. lift(mc p$i)) /\
              (!p a. p IN ns_ldom h /\ ns_zvec a ==> mc (ns_tshift a p)$i = mc p$i)) /\
     (!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
            ==> ns_pfrad_adm h Xa Xb (W i j) /\
                (!p a. p IN ns_ldom h /\ ns_zvec a ==> W i j (ns_tshift a p) = W i j p)) /\
     (!i. 1 <= i /\ i <= 3 ==> smooth_map_on (ns_ldom h) (\p. lift(B0 p$i))) /\
     (!p a. B0 (ns_tshift a p) = B0 p) /\
     ns_pfrad_adm h Xa Xb (\p. lift(Sg p$1)) /\ (!p a. Sg (ns_tshift a p) = Sg p) /\
     (!y'. y' IN ns_ztdom h ==> ns_rmom 2 (\p. lift(mc p$2)) y' = &0) /\
     (!p. p IN ns_ldom h
          ==> mres p$2 =
              drop(ns_cop_t h n (\q. lift(mc q$2)) p) +
              drop(ns_cop_r h n (\q. lift(B0 q$1 * mc q$2 + mc q$1 * B0 q$2 + mc q$1 * mc q$2 +
                                          drop(W 1 2 q))) p) +
              &2 / (fstcart p)$1 * (B0 p$1 * mc p$2 + mc p$1 * B0 p$2 + mc p$1 * mc p$2 + drop(W 1 2 p)) +
              drop(ns_cop_z h n (\q. lift(B0 q$3 * mc q$2 + B0 q$2 * mc q$3 + mc q$3 * mc q$2 +
                                          drop(W 3 2 q))) p) -
              ns_beps h n *
              (drop(ns_cop_r h n (ns_cop_r h n (\q. lift(mc q$2))) p) +
               inv((fstcart p)$1) * drop(ns_cop_r h n (\q. lift(mc q$2)) p) +
               drop(ns_cop_z h n (ns_cop_z h n (\q. lift(mc q$2))) p) - mc p$2 / (fstcart p)$1 pow 2) -
              (drop(ns_cop_r h n (\q. lift(Sg q$1)) p) + &2 / (fstcart p)$1 * Sg p$1)) /\
     y IN ns_ztdom h
     ==> ns_rmom 2 (\p. lift(mres p$2)) y =
         ns_beps h n *
         drop(partial_derivative 1
               (\y'. lift(ns_rmom 2 (\q. lift(B0 q$3 * mc q$2 + B0 q$2 * mc q$3 + mc q$3 * mc q$2 +
                                              drop(W 3 2 q))) y')) y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. 1 <= i /\ i <= 3 ==> smooth_map_on (ns_ldom h) (\p. lift((mc:real^(3,2)finite_sum->real^3) p$i))`
    ASSUME_TAC THENL [ASM_MESON_TAC[NS_PF_RADIAL_ADM_SMOOTH]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_pfrad_adm h Xa Xb
      (\q. lift((B0:real^(3,2)finite_sum->real^3) q$1 * (mc:real^(3,2)finite_sum->real^3) q$2 +
                mc q$1 * B0 q$2 + mc q$1 * mc q$2 +
                drop((W:num->num->real^(3,2)finite_sum->real^1) 1 2 q))) /\
    ns_pfrad_adm h Xa Xb
      (\q. lift(B0 q$3 * mc q$2 + B0 q$2 * mc q$3 + mc q$3 * mc q$2 + drop(W 3 2 q)))`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC NS_PF_RADIAL_ADM_RADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_RADIAL_ADM_PRODR THEN ASM_SIMP_TAC[ARITH];
      MATCH_MP_TAC NS_PF_RADIAL_ADM_RADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_RADIAL_ADM_PRODL THEN ASM_SIMP_TAC[ARITH];
        MATCH_MP_TAC NS_PF_RADIAL_ADM_RADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MATCH_MP_TAC NS_PF_RADIAL_ADM_PRODL THEN ASM_SIMP_TAC[ARITH];
          ASM_SIMP_TAC[LIFT_DROP; ETA_AX; ARITH]]];
     MATCH_MP_TAC NS_PF_RADIAL_ADM_PRODR THEN ASM_SIMP_TAC[ARITH];
     MATCH_MP_TAC NS_PF_RADIAL_ADM_RADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_RADIAL_ADM_PRODR THEN ASM_SIMP_TAC[ARITH];
        MATCH_MP_TAC NS_PF_RADIAL_ADM_RADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MATCH_MP_TAC NS_PF_RADIAL_ADM_PRODL THEN ASM_SIMP_TAC[ARITH];
          ASM_SIMP_TAC[LIFT_DROP; ETA_AX; ARITH]]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`;
                 `\p:real^(3,2)finite_sum. lift((mres:real^(3,2)finite_sum->real^3) p$2)`;
                 `\q:real^(3,2)finite_sum. lift((mc:real^(3,2)finite_sum->real^3) q$2)`;
                 `\q. lift((B0:real^(3,2)finite_sum->real^3) q$1 * (mc:real^(3,2)finite_sum->real^3) q$2 +
                           mc q$1 * B0 q$2 + mc q$1 * mc q$2 +
                           drop((W:num->num->real^(3,2)finite_sum->real^1) 1 2 q))`;
                 `\q. lift((B0:real^(3,2)finite_sum->real^3) q$3 * (mc:real^(3,2)finite_sum->real^3) q$2 +
                           B0 q$2 * mc q$3 + mc q$3 * mc q$2 +
                           drop((W:num->num->real^(3,2)finite_sum->real^1) 3 2 q))`;
                 `\q:real^(3,2)finite_sum. lift((Sg:real^(3,2)finite_sum->real^2) q$1)`; `y:real^2`]
    NS_PF_RADIAL_ROW2) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ARITH] THEN
    X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[GSYM DROP_EQ] THEN
    REWRITE_TAC[DROP_ADD; DROP_SUB; DROP_CMUL; LIFT_DROP] THEN
    REWRITE_TAC[real_div; REAL_POW_INV] THEN REAL_ARITH_TAC;
    REWRITE_TAC[]]);;

(* Proposition 8.4, z row, for generic fields with the shape of (8.3).       *)
let NS_PF_RADIAL_P84_Z_GEN = prove
 (`!h n Xa Xb (mres:real^(3,2)finite_sum->real^3) (mc:real^(3,2)finite_sum->real^3)
    (W:num->num->real^(3,2)finite_sum->real^1) (B0:real^(3,2)finite_sum->real^3)
    (Sg:real^(3,2)finite_sum->real^2) (PV:real^(3,2)finite_sum->real^1) y.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\
     (!i. 1 <= i /\ i <= 3
          ==> ns_pfrad_adm h Xa Xb (\p. lift(mc p$i)) /\
              (!p a. p IN ns_ldom h /\ ns_zvec a ==> mc (ns_tshift a p)$i = mc p$i)) /\
     (!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
            ==> ns_pfrad_adm h Xa Xb (W i j) /\
                (!p a. p IN ns_ldom h /\ ns_zvec a ==> W i j (ns_tshift a p) = W i j p)) /\
     (!i. 1 <= i /\ i <= 3 ==> smooth_map_on (ns_ldom h) (\p. lift(B0 p$i))) /\
     (!p a. B0 (ns_tshift a p) = B0 p) /\
     ns_pfrad_adm h Xa Xb (\p. lift(Sg p$2)) /\ (!p a. Sg (ns_tshift a p) = Sg p) /\
     ns_pfrad_adm h Xa Xb PV /\
     (!y'. y' IN ns_ztdom h ==> ns_rmom 1 (\p. lift(mc p$3)) y' = &0) /\
     (!p. p IN ns_ldom h
          ==> mres p$3 =
              drop(ns_cop_t h n (\q. lift(mc q$3)) p) +
              drop(ns_cop_r h n (\q. lift(B0 q$1 * mc q$3 + mc q$1 * B0 q$3 + mc q$1 * mc q$3 +
                                          drop(W 1 3 q))) p) +
              inv((fstcart p)$1) * (B0 p$1 * mc p$3 + mc p$1 * B0 p$3 + mc p$1 * mc p$3 + drop(W 1 3 p)) +
              drop(ns_cop_z h n (\q. lift(&2 * B0 q$3 * mc q$3 + mc q$3 pow 2 + drop(W 3 3 q) +
                                          drop(PV q))) p) -
              ns_beps h n *
              (drop(ns_cop_r h n (ns_cop_r h n (\q. lift(mc q$3))) p) +
               inv((fstcart p)$1) * drop(ns_cop_r h n (\q. lift(mc q$3)) p) +
               drop(ns_cop_z h n (ns_cop_z h n (\q. lift(mc q$3))) p)) -
              (drop(ns_cop_r h n (\q. lift(Sg q$2)) p) + inv((fstcart p)$1) * Sg p$2)) /\
     y IN ns_ztdom h
     ==> ns_rmom 1 (\p. lift(mres p$3)) y =
         ns_beps h n *
         drop(partial_derivative 1
               (\y'. lift(ns_rmom 1 (\q. lift(&2 * B0 q$3 * mc q$3 + mc q$3 pow 2 + drop(W 3 3 q) +
                                              drop(PV q))) y')) y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. 1 <= i /\ i <= 3 ==> smooth_map_on (ns_ldom h) (\p. lift((mc:real^(3,2)finite_sum->real^3) p$i))`
    ASSUME_TAC THENL [ASM_MESON_TAC[NS_PF_RADIAL_ADM_SMOOTH]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_pfrad_adm h Xa Xb
      (\q. lift((B0:real^(3,2)finite_sum->real^3) q$1 * (mc:real^(3,2)finite_sum->real^3) q$3 +
                mc q$1 * B0 q$3 + mc q$1 * mc q$3 +
                drop((W:num->num->real^(3,2)finite_sum->real^1) 1 3 q))) /\
    ns_pfrad_adm h Xa Xb
      (\q. lift(&2 * B0 q$3 * mc q$3 + mc q$3 pow 2 + drop(W 3 3 q) +
                drop((PV:real^(3,2)finite_sum->real^1) q)))`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN
    MATCH_MP_TAC NS_PF_RADIAL_ADM_RADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_RADIAL_ADM_PRODR THEN ASM_SIMP_TAC[ARITH];
      MATCH_MP_TAC NS_PF_RADIAL_ADM_RADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_RADIAL_ADM_PRODL THEN ASM_SIMP_TAC[ARITH];
        MATCH_MP_TAC NS_PF_RADIAL_ADM_RADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MATCH_MP_TAC NS_PF_RADIAL_ADM_PRODL THEN ASM_SIMP_TAC[ARITH];
          ASM_SIMP_TAC[LIFT_DROP; ETA_AX; ARITH]]];
     MATCH_MP_TAC NS_PF_RADIAL_ADM_PRODR THEN REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
     ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_RADIAL_ADM_PRODR THEN ASM_SIMP_TAC[ARITH];
     MATCH_MP_TAC NS_PF_RADIAL_ADM_RADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[REAL_POW_2] THEN MATCH_MP_TAC NS_PF_RADIAL_ADM_PRODL THEN ASM_SIMP_TAC[ARITH];
        MATCH_MP_TAC NS_PF_RADIAL_ADM_RADD THEN ASM_REWRITE_TAC[] THEN
        ASM_SIMP_TAC[LIFT_DROP; ETA_AX; ARITH]]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`;
                 `\p:real^(3,2)finite_sum. lift((mres:real^(3,2)finite_sum->real^3) p$3)`;
                 `\q:real^(3,2)finite_sum. lift((mc:real^(3,2)finite_sum->real^3) q$3)`;
                 `\q. lift((B0:real^(3,2)finite_sum->real^3) q$1 * (mc:real^(3,2)finite_sum->real^3) q$3 +
                           mc q$1 * B0 q$3 + mc q$1 * mc q$3 +
                           drop((W:num->num->real^(3,2)finite_sum->real^1) 1 3 q))`;
                 `\q. lift(&2 * (B0:real^(3,2)finite_sum->real^3) q$3 * (mc:real^(3,2)finite_sum->real^3) q$3 +
                           mc q$3 pow 2 + drop((W:num->num->real^(3,2)finite_sum->real^1) 3 3 q) +
                           drop((PV:real^(3,2)finite_sum->real^1) q))`;
                 `\q:real^(3,2)finite_sum. lift((Sg:real^(3,2)finite_sum->real^2) q$2)`; `y:real^2`]
    NS_PF_RADIAL_ROW1) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[ARITH] THEN
    X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    ONCE_REWRITE_TAC[GSYM DROP_EQ] THEN
    REWRITE_TAC[DROP_ADD; DROP_SUB; DROP_CMUL; LIFT_DROP] THEN
    REWRITE_TAC[real_div; REAL_POW_INV] THEN REAL_ARITH_TAC;
    REWRITE_TAC[]]);;

let NS_PF_RADIAL_MCLS_ADM = prove
 (`!(c:ns69ctx) n0 a (F0:num->real^(3,2)finite_sum->real^1) n.
     ns_mcls c n0 a F0 /\ n0 <= n
     ==> ns_pfrad_adm (ns69_h c) (ns69_Xa c) (ns69_Xb c) (F0 n) /\
         (!p b. p IN ns_ldom (ns69_h c) /\ ns_zvec b ==> F0 n (ns_tshift b p) = F0 n p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_mcls; ns_pfrad_adm; GSYM ns_cshell] THEN
  STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num` o check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

let NS_PF_RADIAL_RMOM_LINE_EQ = prove
 (`!e (F0:real^(3,2)finite_sum->real^1) G (y:real^2).
     (!s. &0 < s ==> ns_ymean F0 (vector[s; y$1; y$2]) = ns_ymean G (vector[s; y$1; y$2]))
     ==> ns_rmom e F0 y = ns_rmom e G y`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_rmom] THEN
  MATCH_MP_TAC REAL_INTEGRAL_SPIKE THEN EXISTS_TAC `{&0}` THEN
  REWRITE_TAC[REAL_NEGLIGIBLE_SING; IN_DIFF; IN_SING; IN_ELIM_THM] THEN
  X_GEN_TAC `s:real` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < s` (fun th -> ASM_SIMP_TAC[th]) THEN ASM_REAL_ARITH_TAC);;

let NS_PF_RADIAL_RMOM_YMEAN_ZERO = prove
 (`!h e (F0:real^(3,2)finite_sum->real^1) y.
     y IN ns_ztdom h /\ (!x. x IN ns_cdom h ==> ns_ymean F0 x = vec 0)
     ==> ns_rmom e F0 y = &0`,
  REPEAT STRIP_TAC THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `ns_rmom e (\p:real^(3,2)finite_sum. vec 0:real^1) y` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_RMOM_YMEAN_EQ THEN EXISTS_TAC `h:real` THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[] THEN REWRITE_TAC[ns_ymean; INTEGRAL_0];
    REWRITE_TAC[ns_rmom; ns_ymean; INTEGRAL_0; DROP_VEC; REAL_MUL_RZERO; REAL_INTEGRAL_0]]);;

(* The second radial moment of the bump: c_rho = (1/2) int R^2 rho dR.        *)
let NS_PF_RADIAL_CRHO_RMOM = prove
 (`!(c:ns69ctx) (g:ns69geo) (y:real^2).
     ns_rmom 2 (\p:real^(3,2)finite_sum. lift(ns_rhoc c g (fstcart p))) y = &2 * ns_crho c g y`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_crho; ns_rmom] THEN
  SUBGOAL_THEN `!s. ns_ymean (\p:real^(3,2)finite_sum. lift(ns_rhoc c g (fstcart p))) (vector[s; (y:real^2)$1; y$2]) =
                    lift(ns_rhoc c g (vector[s; y$1; y$2]))`
    (fun th -> REWRITE_TAC[th; LIFT_DROP]) THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`\p:real^(3,2)finite_sum. lift(ns_rhoc c g (fstcart p))`;
                   `vector[s; (y:real^2)$1; y$2]:real^3`; `vec 0:real^2`] NS_PF_RADIAL_YMEAN_CONST) THEN
    REWRITE_TAC[FSTCART_PASTECART];
    MATCH_MP_TAC(REAL_ARITH `!a b:real. a = b ==> a = &2 * &1 / &2 * b`) THEN REFL_TAC]);;

let NS_PF_RADIAL_PMOM_GEN = prove
 (`!h n Xa Xb (pm:real^(3,2)finite_sum->real^1) G RP AH (rho:real^3->real) P0 y.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\
     ns_pfrad_adm h Xa Xb pm /\
     (!p a. p IN ns_ldom h /\ ns_zvec a ==> pm (ns_tshift a p) = pm p) /\
     ns_pfrad_adm h Xa Xb G /\ ns_pfrad_adm h Xa Xb RP /\ ns_pfrad_adm h Xa Xb AH /\
     ns_pfrad_adm h Xa Xb (\p. lift(rho(fstcart p))) /\
     (!p. p IN ns_ldom h ==> ns_cop_r h n pm p = (G p - RP p) - AH p) /\
     (!x. x IN ns_cdom h ==> ns_ymean AH x = vec 0) /\
     (!s. &0 < s ==> ns_ymean RP (vector[s; y$1; y$2]) = P0 % lift(rho(vector[s; y$1; y$2]))) /\
     y IN ns_ztdom h
     ==> ns_rmom 1 pm y =
         --(&1 / &2) * ns_rmom 2 G y + &1 / &2 * ns_rmom 2 (\p. lift(rho(fstcart p))) y * P0`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `2`; `pm:real^(3,2)finite_sum->real^1`; `y:real^2`]
    NS_PF_RADIAL_RMOM_FTC) THEN
  ASM_REWRITE_TAC[] THEN CONV_TAC(LAND_CONV NUM_REDUCE_CONV) THEN
  MP_TAC(ISPECL [`h:real`; `n:num`; `Xa:real`; `Xb:real`; `2`; `pm:real^(3,2)finite_sum->real^1`;
                 `y:real^2`] NS_PF_RADIAL_RMOM_COPR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `ns_rmom 2 (ns_cop_r h n (pm:real^(3,2)finite_sum->real^1)) y =
                ns_rmom 2 (\p. ((G:real^(3,2)finite_sum->real^1) p - RP p) - AH p) y`
    SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_RMOM_LDOM_EQ THEN EXISTS_TAC `h:real` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `G:real^(3,2)finite_sum->real^1`;
                 `RP:real^(3,2)finite_sum->real^1`] NS_PF_RADIAL_ADM_ADD2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `2`;
                 `\p. (G:real^(3,2)finite_sum->real^1) p - RP p`; `AH:real^(3,2)finite_sum->real^1`;
                 `y:real^2`] NS_PF_RADIAL_RMOM_ADD2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `2`; `G:real^(3,2)finite_sum->real^1`;
                 `RP:real^(3,2)finite_sum->real^1`; `y:real^2`] NS_PF_RADIAL_RMOM_ADD2) THEN
  ASM_REWRITE_TAC[ETA_AX] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
  MP_TAC(ISPECL [`h:real`; `2`; `AH:real^(3,2)finite_sum->real^1`; `y:real^2`] NS_PF_RADIAL_RMOM_YMEAN_ZERO) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `ns_rmom 2 (RP:real^(3,2)finite_sum->real^1) y =
                ns_rmom 2 (\p. P0 % lift((rho:real^3->real)(fstcart p))) y`
    SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_RMOM_LINE_EQ THEN X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(ISPECL [`\p:real^(3,2)finite_sum. P0 % lift((rho:real^3->real)(fstcart p))`;
                   `vector[s; (y:real^2)$1; y$2]:real^3`; `vec 0:real^2`] NS_PF_RADIAL_YMEAN_CONST) THEN
    REWRITE_TAC[FSTCART_PASTECART] THEN SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `2`; `P0:real`;
                 `\p:real^(3,2)finite_sum. lift((rho:real^3->real)(fstcart p))`; `y:real^2`]
    NS_PF_RADIAL_RMOM_CMUL1) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC);;

let NS_PF_RADIAL_RHO_ADM = prove
 (`!(c:ns69ctx) (g:ns69geo).
     ns69_fixed c /\ ns_geo_mean c g
     ==> ns_pfrad_adm (ns69_h c) (ns69_Xa c) (ns69_Xb c) (\p. lift(ns_rhoc c g (fstcart p)))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_M) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `1`] NS_PF_RADIAL_RHO_WB) THEN
  ASM_REWRITE_TAC[ARITH] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  ASM_REWRITE_TAC[ns_pfrad_adm] THEN X_GEN_TAC `q:real^(3,2)finite_sum` THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM LIFT_NUM; LIFT_EQ] THEN MATCH_MP_TAC NS_PF_RADIAL_RHO_ZERO THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~((q:real^(3,2)finite_sum) IN ns_shell (ns69_h c) (ns69_Xa c) (ns69_Xb c))` THEN
  UNDISCH_TAC `(q:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
  REWRITE_TAC[ns_shell; ns_ldom; IN_ELIM_THM] THEN SIMP_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_RADIAL_PMOM = prove
 (`!(c:ns69ctx) (g:ns69geo) us alpha (gr:num->real^(3,2)finite_sum->real^1) n y.
     ns69_setup c g us /\ ns_geo_mean c g /\ ns_mcls c (ns69g_n0 g) alpha gr /\
     ns69g_n0 g <= n /\ y IN ns_ztdom (ns69_h c)
     ==> ns_rmom 1 (ns_pmean c g n (gr n)) y =
         --(&1 / &2) * ns_rmom 2 (gr n) y + ns_crho c g y * ns_rmom 0 (gr n) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_SETUP_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_RADIAL_SETUP_N0) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `alpha:real`; `gr:num->real^(3,2)finite_sum->real^1`]
    NS_PF_RADIAL_P83_I) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "pmc") (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (LABEL_TAC "id") (K ALL_TAC)))) THEN
  SUBGOAL_THEN `ns_mcls c (ns69g_n0 g) alpha
                  (\n q. (gr:num->real^(3,2)finite_sum->real^1) n q -
                         (ns_rhoc c g (fstcart q) * ns_rmom 0 (gr n) (ns_zt q)) % vec 1)`
    ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_MCLS_SUB THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC NS_PF_RADIAL_RHOP_MCLS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!n y. ns69g_n0 g <= n /\ y IN ns_ztdom (ns69_h c)
                      ==> ns_rmom 0 (\q. (gr:num->real^(3,2)finite_sum->real^1) n q -
                                        (ns_rhoc c g (fstcart q) * ns_rmom 0 (gr n) (ns_zt q)) % vec 1) y =
                          &0`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_MOM_ZERO THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `ns_mcls c (ns69g_n0 g) alpha (gr:num->real^(3,2)finite_sum->real^1)` THEN
    REWRITE_TAC[ns_mcls] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `0`; `alpha:real`;
                `\n q. (gr:num->real^(3,2)finite_sum->real^1) n q -
                       (ns_rhoc c g (fstcart q) * ns_rmom 0 (gr n) (ns_zt q)) % vec 1`] NS_LEMMA_8_2) THEN
  ASM_REWRITE_TAC[ARITH_RULE `0 <= 2`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2
      (CONJUNCTS_THEN2 (LABEL_TAC "ym") (K ALL_TAC)) (K ALL_TAC))))) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `ns69g_n0 g`; `alpha:real`; `0`;
                `\n q. (gr:num->real^(3,2)finite_sum->real^1) n q -
                       (ns_rhoc c g (fstcart q) * ns_rmom 0 (gr n) (ns_zt q)) % vec 1`] NS_PF_RADIAL_AE_MCLS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `ns69g_n0 g`; `alpha:real`; `gr:num->real^(3,2)finite_sum->real^1`]
    NS_PF_RADIAL_RHOP_MCLS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `ns69g_n0 g`] NS_PF_RADIAL_RHO_WB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns69_Xa c`; `ns69_Xb c`;
                 `ns_pmean c g n ((gr:num->real^(3,2)finite_sum->real^1) n)`; `(gr:num->real^(3,2)finite_sum->real^1) n`;
                 `\q. (ns_rhoc c g (fstcart q) * ns_rmom 0 ((gr:num->real^(3,2)finite_sum->real^1) n) (ns_zt q)) % (vec 1:real^1)`;
                 `ns_Ae c g n 0 (\q. (gr:num->real^(3,2)finite_sum->real^1) n q -
                                     (ns_rhoc c g (fstcart q) * ns_rmom 0 (gr n) (ns_zt q)) % vec 1)`;
                 `ns_rhoc c g`; `ns_rmom 0 ((gr:num->real^(3,2)finite_sum->real^1) n) y`; `y:real^2`]
    NS_PF_RADIAL_PMOM_GEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `alpha:real`; `\n. ns_pmean c g n ((gr:num->real^(3,2)finite_sum->real^1) n)`;
                   `n:num`] NS_PF_RADIAL_MCLS_ADM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `alpha:real`; `gr:num->real^(3,2)finite_sum->real^1`;
                   `n:num`] NS_PF_RADIAL_MCLS_ADM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `alpha:real`;
                   `\n q. (ns_rhoc c g (fstcart q) * ns_rmom 0 ((gr:num->real^(3,2)finite_sum->real^1) n) (ns_zt q)) % (vec 1:real^1)`;
                   `n:num`] NS_PF_RADIAL_MCLS_ADM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `alpha:real`;
                   `\n. ns_Ae c g n 0 (\q. (gr:num->real^(3,2)finite_sum->real^1) n q -
                                          (ns_rhoc c g (fstcart q) * ns_rmom 0 (gr n) (ns_zt q)) % vec 1)`;
                   `n:num`] NS_PF_RADIAL_MCLS_ADM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_RADIAL_RHO_ADM THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
      USE_THEN "id" (MP_TAC o SPECL [`n:num`; `p:real^(3,2)finite_sum`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN VECTOR_ARITH_TAC;
      X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN USE_THEN "ym" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `s:real` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`\q:real^(3,2)finite_sum. (ns_rhoc c g (fstcart q) *
                       ns_rmom 0 ((gr:num->real^(3,2)finite_sum->real^1) n) (ns_zt q)) % (vec 1:real^1)`;
                     `vector[s; (y:real^2)$1; y$2]:real^3`; `vec 0:real^2`] NS_PF_RADIAL_YMEAN_CONST) THEN
      REWRITE_TAC[FSTCART_PASTECART; ns_zt; VECTOR_3; NS_PF_RADIAL_VEC2_ETA] THEN
      DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[GSYM LIFT_NUM; GSYM LIFT_CMUL; REAL_MUL_RID; REAL_MUL_SYM]];
    DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NS_PF_RADIAL_CRHO_RMOM] THEN REAL_ARITH_TAC]);;

let NS_PF_RADIAL_ADM_EQ = prove
 (`!h Xa Xb (F0:real^(3,2)finite_sum->real^1) G.
     &0 < h /\ h < &1 / &2 /\ ns_pfrad_adm h Xa Xb F0 /\ (!p. p IN ns_ldom h ==> G p = F0 p)
     ==> ns_pfrad_adm h Xa Xb G`,
  REWRITE_TAC[ns_pfrad_adm] THEN REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN EXISTS_TAC `F0:real^(3,2)finite_sum->real^1` THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM];
    ASM_SIMP_TAC[]]);;

(* The class facts of Proposition 8.4 at a band, on the wide shell.          *)
let NS_PF_RADIAL_P84_FACTS = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot (Psi:real^(3,2)finite_sum->real^1)
    (vth:real^(3,2)finite_sum->real^1) n.
    ns69_setup c g us /\
    (!i. 1 <= i /\ i <= 3
         ==> ?a. ns_mcls c (ns69g_n0 g) a (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$i))) /\
    (!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
           ==> ?a. ns_mcls c (ns69g_n0 g) a (\n. ns_st_cov c g us Hs wpot Psi vth n i j)) /\
    ns69g_n0 g <= n
    ==> (!i. 1 <= i /\ i <= 3
             ==> ns_pfrad_adm (ns69_h c) (ns69_Xa c / &2) (&2 * ns69_Xb c)
                   (\p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$i)) /\
                 (!p a. p IN ns_ldom (ns69_h c) /\ ns_zvec a
                        ==> ns_st_meanc c g us Hs wpot Psi vth n (ns_tshift a p)$i =
                            ns_st_meanc c g us Hs wpot Psi vth n p$i)) /\
        (!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
               ==> ns_pfrad_adm (ns69_h c) (ns69_Xa c / &2) (&2 * ns69_Xb c)
                     (ns_st_cov c g us Hs wpot Psi vth n i j) /\
                   (!p a. p IN ns_ldom (ns69_h c) /\ ns_zvec a
                          ==> ns_st_cov c g us Hs wpot Psi vth n i j (ns_tshift a p) =
                              ns_st_cov c g us Hs wpot Psi vth n i j p)) /\
        (!i. 1 <= i /\ i <= 3
             ==> smooth_map_on (ns_ldom (ns69_h c)) (\p. lift(ns_bchart c n (fstcart p)$i))) /\
        ns_pfrad_adm (ns69_h c) (ns69_Xa c / &2) (&2 * ns69_Xb c) (\p. lift(ns_bstress c n (fstcart p)$1)) /\
        ns_pfrad_adm (ns69_h c) (ns69_Xa c / &2) (&2 * ns69_Xb c) (\p. lift(ns_bstress c n (fstcart p)$2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_SETUP_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `n:num`] NS_PF_RADIAL_SG_ADM) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `i:num` o check (fun th -> can (find_term ((=) `ns_st_meanc`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `a:real`) THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `a:real`;
                   `\n p. lift(ns_st_meanc c g us Hs wpot (Psi:real^(3,2)finite_sum->real^1)
                                 (vth:real^(3,2)finite_sum->real^1) n p$i)`; `n:num`] NS_PF_RADIAL_MCLS_ADM) THEN
    ASM_REWRITE_TAC[LIFT_EQ] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC NS_PF_RADIAL_ADM_MONO THEN
    MAP_EVERY EXISTS_TAC [`ns69_Xa c`; `ns69_Xb c`] THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MAP_EVERY X_GEN_TAC [`i:num`; `j:num`] THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`i:num`; `j:num`] o check (fun th -> can (find_term ((=) `ns_st_cov`)) (concl th))) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `a:real`) THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `a:real`;
                   `\n. ns_st_cov c g us Hs wpot (Psi:real^(3,2)finite_sum->real^1)
                                  (vth:real^(3,2)finite_sum->real^1) n i j`; `n:num`] NS_PF_RADIAL_MCLS_ADM) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
    MATCH_MP_TAC NS_PF_RADIAL_ADM_MONO THEN
    MAP_EVERY EXISTS_TAC [`ns69_Xa c`; `ns69_Xb c`] THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM; NS_PF_RANKUPD_BCHART_SMOOTH]]);;

let NS_PROP_8_4 = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm n (y:real^2).
    ns69_setup c g us /\ ns_geo_mean c g /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
    (?a. ns_mcls c (ns69g_n0 g) a (\n p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$2))) /\
    (?a. ns_mcls c (ns69g_n0 g) a (\n p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$3))) /\
    (!i. 1 <= i /\ i <= 3
         ==> ?a. ns_mcls c (ns69g_n0 g) a (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$i))) /\
    (!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
           ==> ?a. ns_mcls c (ns69g_n0 g) a (\n. ns_st_cov c g us Hs wpot Psi vth n i j)) /\
    (?a. ns_mcls c (ns69g_n0 g) a (ns_st_gr c g us Hs wpot wpr Psi vth)) /\
    ns69g_n0 g <= n /\ y IN ns_ztdom (ns69_h c) /\
    (!y'. y' IN ns_ztdom (ns69_h c)
          ==> ns_rmom 2 (\p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$2)) y' = &0 /\
              ns_rmom 1 (\p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3)) y' = &0) /\
    (!p. p IN ns_ldom (ns69_h c)
         ==> ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) pm p =
             ns_pmean c g n (ns_st_gr c g us Hs wpot wpr Psi vth n) p)
    ==> ns_rmom 2 (\p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$2)) y =
        ns_beps (ns69_h c) n *
        drop(partial_derivative 1 (\y'. lift(ns_st_defects c g us Hs wpot wpr Psi vth n y'$2)) y) /\
        ns_rmom 1 (\p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$3)) y =
        ns_beps (ns69_h c) n *
        drop(partial_derivative 1 (\y'. lift(ns_st_defects c g us Hs wpot wpr Psi vth n y'$3 +
                                             ns_crho c g y' * ns_st_defects c g us Hs wpot wpr Psi vth n y'$1)) y)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (K ALL_TAC) (CONJUNCTS_THEN2 (K ALL_TAC)
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (X_CHOOSE_TAC `a0:real`) STRIP_ASSUME_TAC)))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_SETUP_FACTS) THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_RADIAL_SETUP_N0) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2 /\ &0 < ns69_Xa c / &2 /\ ns69_Xa c / &2 < &2 * ns69_Xb c`
    STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `n:num`]
    NS_PF_RADIAL_P84_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `(!y'. y' IN ns_ztdom (ns69_h c)
          ==> ns_rmom 2 (\p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$2)) y' = &0) /\
    (!y'. y' IN ns_ztdom (ns69_h c)
          ==> ns_rmom 1 (\p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3)) y' = &0)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns69_Xa c / &2`; `&2 * ns69_Xb c`;
                   `ns_st_mres c g us Hs wpot wpr Psi vth pm n`;
                   `ns_st_meanc c g us Hs wpot Psi vth n`;
                   `ns_st_cov c g us Hs wpot Psi vth n`;
                   `\q:real^(3,2)finite_sum. ns_bchart c n (fstcart q)`;
                   `\q:real^(3,2)finite_sum. ns_bstress c n (fstcart q)`; `y:real^2`]
      NS_PF_RADIAL_P84_TH_GEN) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[NS_PF_RADIAL_FST_TSHIFT] THEN
      X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
      MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                     `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                     `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                     `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                     `pm:real^(3,2)finite_sum->real^1`; `n:num`; `p:real^(3,2)finite_sum`]
        NS_PF_STATE_PROP_8_1_LDOM) THEN
      ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[] THEN SIMP_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    AP_TERM_TAC THEN AP_TERM_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[FUN_EQ_THM; ns_st_defects] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
    REWRITE_TAC[VECTOR_3];
    ALL_TAC] THEN
  (* the z row: the pressure view is admissible *)
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `a0:real`;
                `ns_st_gr c g us Hs wpot wpr Psi vth`] NS_PF_RADIAL_P83_I) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `a0:real`;
                 `\n. ns_pmean c g n (ns_st_gr c g us Hs wpot wpr Psi vth n)`; `n:num`]
    NS_PF_RADIAL_MCLS_ADM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_pfrad_adm (ns69_h c) (ns69_Xa c / &2) (&2 * ns69_Xb c)
                  (ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) (pm:real^(3,2)finite_sum->real^1))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_ADM_MONO THEN MAP_EVERY EXISTS_TAC [`ns69_Xa c`; `ns69_Xb c`] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_RADIAL_ADM_EQ THEN
    EXISTS_TAC `ns_pmean c g n (ns_st_gr c g us Hs wpot wpr Psi vth n)` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns69_Xa c / &2`; `&2 * ns69_Xb c`;
                 `ns_st_mres c g us Hs wpot wpr Psi vth pm n`;
                 `ns_st_meanc c g us Hs wpot Psi vth n`;
                 `ns_st_cov c g us Hs wpot Psi vth n`;
                 `\q:real^(3,2)finite_sum. ns_bchart c n (fstcart q)`;
                 `\q:real^(3,2)finite_sum. ns_bstress c n (fstcart q)`;
                 `ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) (pm:real^(3,2)finite_sum->real^1)`; `y:real^2`]
    NS_PF_RADIAL_P84_Z_GEN) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NS_PF_RADIAL_FST_TSHIFT] THEN
    X_GEN_TAC `p:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                   `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                   `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                   `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`;
                   `pm:real^(3,2)finite_sum->real^1`; `n:num`; `p:real^(3,2)finite_sum`]
      NS_PF_STATE_PROP_8_1_LDOM) THEN
    ASM_REWRITE_TAC[] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[] THEN SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN
  MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `ns_ztdom (ns69_h c)` THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_ZTDOM] THEN
  X_GEN_TAC `z:real^2` THEN DISCH_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[ns_st_defects] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[VECTOR_3] THEN
  SUBGOAL_THEN `!i. 1 <= i /\ i <= 3
                    ==> smooth_map_on (ns_ldom (ns69_h c))
                          (\p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$i))`
    ASSUME_TAC THENL [ASM_MESON_TAC[NS_PF_RADIAL_ADM_SMOOTH]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_pfrad_adm (ns69_h c) (ns69_Xa c / &2) (&2 * ns69_Xb c)
      (\p. lift(&2 * ns_bchart c n (fstcart p)$3 * ns_st_meanc c g us Hs wpot Psi vth n p$3 +
                ns_st_meanc c g us Hs wpot Psi vth n p$3 pow 2 +
                drop(ns_st_cov c g us Hs wpot Psi vth n 3 3 p)))`
    ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_ADM_RADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_RADIAL_ADM_PRODR THEN REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_RADIAL_ADM_PRODR THEN ASM_SIMP_TAC[ARITH];
      MATCH_MP_TAC NS_PF_RADIAL_ADM_RADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [REWRITE_TAC[REAL_POW_2] THEN MATCH_MP_TAC NS_PF_RADIAL_ADM_PRODL THEN
        ASM_SIMP_TAC[ARITH];
        ASM_SIMP_TAC[LIFT_DROP; ETA_AX; ARITH]]];
    ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `ns_rmom 1
      (\q. (\p. lift(&2 * ns_bchart c n (fstcart p)$3 * ns_st_meanc c g us Hs wpot Psi vth n p$3 +
                     ns_st_meanc c g us Hs wpot Psi vth n p$3 pow 2 +
                     drop(ns_st_cov c g us Hs wpot Psi vth n 3 3 p))) q +
           ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) (pm:real^(3,2)finite_sum->real^1) q) z` THEN
  CONJ_TAC THENL
   [AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    ONCE_REWRITE_TAC[GSYM DROP_EQ] THEN REWRITE_TAC[DROP_ADD; LIFT_DROP] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns69_Xa c / &2`; `&2 * ns69_Xb c`; `1`;
                 `\p. lift(&2 * ns_bchart c n (fstcart p)$3 * ns_st_meanc c g us Hs wpot Psi vth n p$3 +
                           ns_st_meanc c g us Hs wpot Psi vth n p$3 pow 2 +
                           drop(ns_st_cov c g us Hs wpot Psi vth n 3 3 p))`;
                 `ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) (pm:real^(3,2)finite_sum->real^1)`; `z:real^2`]
    NS_PF_RADIAL_RMOM_ADD2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN
  SUBGOAL_THEN `ns_rmom 1 (ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) (pm:real^(3,2)finite_sum->real^1)) z =
                ns_rmom 1 (ns_pmean c g n (ns_st_gr c g us Hs wpot wpr Psi vth n)) z`
    SUBST1_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_RMOM_LDOM_EQ THEN EXISTS_TAC `ns69_h c` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `a0:real`;
                `ns_st_gr c g us Hs wpot wpr Psi vth`; `n:num`; `z:real^2`] NS_PF_RADIAL_PMOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC);;

print_string "NS_PF_RADIAL_F25_LOADED\n";;

(* ========================================================================= *)
(* Fragment f26: Corollary 8.5 (8.17)-(8.18): the interior profiles sigma,   *)
(* bumps q^k sigma(R / sqrt q) (smoothness, support, admissibility, radial   *)
(* moments by the stretch R = sqrt(q) u), the generic row (Y-independent     *)
(* source of zero moment: T_e inverts cop_r + e/R and A_e vanishes), the     *)
(* smoothness of the differentiated defects, and NS_COR_8_5.                 *)
(* ========================================================================= *)

(* The interior profiles sigma_theta, sigma_z of Corollary 8.5.              *)
let NS_PF_RADIAL_GEO_SIG = prove
 (`!(c:ns69ctx) (g:ns69geo).
     ns_geo_mean c g
     ==> smooth_map_on (:real^1) (lift o ns69g_sgth g o drop) /\
         (!x. ~(ns69g_sgth g x = &0) ==> sqrt(&2 * ns69_m1 c) < x /\ x < sqrt(&2 * ns69_m2 c)) /\
         real_integral (real_interval[sqrt(&2 * ns69_m1 c),sqrt(&2 * ns69_m2 c)])
           (\x. x pow 2 * ns69g_sgth g x) = &1 /\
         smooth_map_on (:real^1) (lift o ns69g_sgz g o drop) /\
         (!x. ~(ns69g_sgz g x = &0) ==> sqrt(&2 * ns69_m1 c) < x /\ x < sqrt(&2 * ns69_m2 c)) /\
         real_integral (real_interval[sqrt(&2 * ns69_m1 c),sqrt(&2 * ns69_m2 c)])
           (\x. x * ns69g_sgz g x) = &1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_geo_mean] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  REWRITE_TAC[IN_INSERT; NOT_IN_EMPTY] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(fun th -> if is_forall(concl th) && can (find_term ((=) `ns69g_sgz g`)) (concl th)
                          then MP_TAC(SPEC `ns69g_sgth g` th) THEN MP_TAC(SPEC `ns69g_sgz g` th)
                          else failwith "") THEN
  REWRITE_TAC[] THEN SIMP_TAC[]);;

(* Bumps q^k sigma(R / sqrt q) on the lifted chart domain.                    *)
let NS_PF_RADIAL_BUMPK_SMOOTH = prove
 (`!h k (sg:real->real).
     smooth_map_on (:real^1) (lift o sg o drop)
     ==> smooth_map_on (ns_pfrad_W h) (\y:real^3. lift(y$3 rpow k * sg(y$1 / sqrt(y$3))))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `h:real` NS_PF_RADIAL_OPEN_W) THEN DISCH_TAC THEN
  SUBGOAL_THEN `!y:real^3. y IN ns_pfrad_W h ==> &0 < y$3` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pfrad_W; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_pfrad_W h) (\y:real^3. lift(sqrt(y$3)))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN EXISTS_TAC `\y:real^3. lift(y$3 rpow (&1 / &2))` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REPEAT STRIP_TAC THEN BETA_TAC THEN AP_TERM_TAC THEN MATCH_MP_TAC RPOW_SQRT THEN
      ASM_SIMP_TAC[REAL_LT_IMP_LE];
      MATCH_MP_TAC NS_PF_RADIAL_SL_RPOW THEN ASM_SIMP_TAC[NS_PF_RADIAL_SL_COORD]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y:real^3. y IN ns_pfrad_W h ==> ~(sqrt(y$3) = &0)` ASSUME_TAC THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC SQRT_POS_LT THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_RADIAL_SL_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_SL_RPOW THEN ASM_SIMP_TAC[NS_PF_RADIAL_SL_COORD];
    MATCH_MP_TAC NS_PF_RADIAL_SL_COMP1 THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_RADIAL_SL_DIV THEN ASM_SIMP_TAC[NS_PF_RADIAL_SL_COORD]]);;

let NS_PF_RADIAL_BUMPK_LDOM = prove
 (`!h k (sg:real->real).
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (:real^1) (lift o sg o drop)
     ==> smooth_map_on (ns_ldom h)
           (\p. lift(ns_qs h (fstcart p) rpow k * sg((fstcart p)$1 / sqrt(ns_qs h (fstcart p)))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\p:real^(3,2)finite_sum. lift(ns_qs h (fstcart p) rpow k *
                                             (sg:real->real)((fstcart p)$1 / sqrt(ns_qs h (fstcart p))))) =
                (\y:real^3. lift(y$3 rpow k * sg(y$1 / sqrt(y$3)))) o ns_pfrad_gam h`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_pfrad_gam; VECTOR_3]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_pfrad_W h` THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM; NS_PF_RADIAL_OPEN_W; NS_PF_RADIAL_GAM_LDOM;
               NS_PF_RADIAL_BUMPK_SMOOTH]);;

let NS_PF_RADIAL_BUMPK_ZERO = prove
 (`!(c:ns69ctx) k (sg:real->real) (x:real^3).
     (!u. ~(sg u = &0) ==> sqrt(&2 * ns69_m1 c) < u /\ u < sqrt(&2 * ns69_m2 c)) /\
     x IN ns_cdom (ns69_h c) /\
     (ns_Xc (ns69_h c) x <= ns69_m1 c \/ ns69_m2 c <= ns_Xc (ns69_h c) x)
     ==> ns_qs (ns69_h c) x rpow k * sg(x$1 / sqrt(ns_qs (ns69_h c) x)) = &0`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "supp") (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)) THEN
  UNDISCH_TAC `(x:real^3) IN ns_cdom (ns69_h c)` THEN
  REWRITE_TAC[ns_cdom; IN_ELIM_THM] THEN STRIP_TAC THEN
  ABBREV_TAC `q = ns_qs (ns69_h c) x` THEN
  SUBGOAL_THEN `&0 < q` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt q` ASSUME_TAC THENL [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  ABBREV_TAC `u = (x:real^3)$1 / sqrt q` THEN
  SUBGOAL_THEN `&0 < u` ASSUME_TAC THENL [EXPAND_TAC "u" THEN ASM_SIMP_TAC[REAL_LT_DIV]; ALL_TAC] THEN
  SUBGOAL_THEN `ns_Xc (ns69_h c) x = u pow 2 / &2` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN ASM_REWRITE_TAC[ns_Xc; REAL_POW_DIV] THEN
    ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE] THEN
    UNDISCH_TAC `&0 < q` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `(sg:real->real) u = &0` (fun th -> REWRITE_TAC[th; REAL_MUL_RZERO]) THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  REMOVE_THEN "supp" (MP_TAC o SPEC `u:real`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(DISJ_CASES_TAC o check (is_disj o concl)) THENL
   [MP_TAC(SPECL [`u:real`; `&2 * ns69_m1 c`] REAL_LE_RSQRT) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    MP_TAC(SPECL [`&2 * ns69_m2 c`; `u:real`] REAL_LE_LSQRT) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]]);;

let NS_PF_RADIAL_BUMPK_ADM = prove
 (`!(c:ns69ctx) k (sg:real->real).
     ns69_fixed c /\ smooth_map_on (:real^1) (lift o sg o drop) /\
     (!u. ~(sg u = &0) ==> sqrt(&2 * ns69_m1 c) < u /\ u < sqrt(&2 * ns69_m2 c))
     ==> ns_pfrad_adm (ns69_h c) (ns69_Xa c) (ns69_Xb c)
           (\p. lift(ns_qs (ns69_h c) (fstcart p) rpow k *
                     sg((fstcart p)$1 / sqrt(ns_qs (ns69_h c) (fstcart p)))))`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_M) THEN
  REWRITE_TAC[ns_pfrad_adm] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_BUMPK_LDOM THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `q:real^(3,2)finite_sum` THEN STRIP_TAC THEN
  REWRITE_TAC[GSYM LIFT_NUM; LIFT_EQ] THEN MATCH_MP_TAC NS_PF_RADIAL_BUMPK_ZERO THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `~((q:real^(3,2)finite_sum) IN ns_shell (ns69_h c) (ns69_Xa c) (ns69_Xb c))` THEN
  UNDISCH_TAC `(q:real^(3,2)finite_sum) IN ns_ldom (ns69_h c)` THEN
  REWRITE_TAC[ns_shell; ns_ldom; IN_ELIM_THM] THEN SIMP_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_RADIAL_STRETCH_INTI = prove
 (`!f r a b iv.
     &0 < r /\ a <= b /\ (f has_real_integral iv) (real_interval[a,b])
     ==> real_integral (real_interval[r * a,r * b]) (\s. inv r * f(s / r)) = iv`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real->real`; `iv:real`; `a:real`; `b:real`; `inv r`] HAS_REAL_INTEGRAL_STRETCH) THEN
  ASM_SIMP_TAC[REAL_INV_EQ_0; REAL_LT_IMP_NZ; REAL_INV_INV; IMAGE_STRETCH_REAL_INTERVAL;
               REAL_INTERVAL_EQ_EMPTY; REAL_ARITH `a <= b ==> ~(b < a)`; REAL_LT_IMP_LE] THEN
  ASM_SIMP_TAC[REAL_ABS_INV; REAL_ARITH `&0 < r ==> abs r = r`; REAL_INV_INV] THEN
  DISCH_THEN(MP_TAC o SPEC `inv r` o MATCH_MP HAS_REAL_INTEGRAL_LMUL) THEN
  ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_LT_IMP_NZ; REAL_MUL_LID] THEN
  DISCH_THEN(MP_TAC o MATCH_MP REAL_INTEGRAL_UNIQUE) THEN
  MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; real_div] THEN GEN_TAC THEN
  AP_TERM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

(* The e-th radial moment of the bump q^k sigma(R / sqrt q), 2k = -(e+1).    *)
let NS_PF_RADIAL_BUMP_RMOM = prove
 (`!(c:ns69ctx) e k (sg:real->real) iv (y:real^2).
     ns69_fixed c /\ smooth_map_on (:real^1) (lift o sg o drop) /\
     (!u. ~(sg u = &0) ==> sqrt(&2 * ns69_m1 c) < u /\ u < sqrt(&2 * ns69_m2 c)) /\
     real_integral (real_interval[sqrt(&2 * ns69_m1 c),sqrt(&2 * ns69_m2 c)])
       (\u. u pow e * sg u) = iv /\
     &2 * k = --(&(e + 1)) /\ y IN ns_ztdom (ns69_h c)
     ==> ns_rmom e (\p. lift(ns_qs (ns69_h c) (fstcart p) rpow k *
                              sg((fstcart p)$1 / sqrt(ns_qs (ns69_h c) (fstcart p))))) y = iv`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "supp") STRIP_ASSUME_TAC))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_M) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `k:real`; `sg:real->real`] NS_PF_RADIAL_BUMPK_ADM) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[ns_pfrad_adm] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns69_Xa c`; `ns69_Xb c`; `e:num`;
                 `\p:real^(3,2)finite_sum. lift(ns_qs (ns69_h c) (fstcart p) rpow k *
                              (sg:real->real)((fstcart p)$1 / sqrt(ns_qs (ns69_h c) (fstcart p))))`;
                 `y:real^2`] NS_PF_RADIAL_RMOM_AB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  ABBREV_TAC `i1 = sqrt(&2 * ns69_m1 c)` THEN ABBREV_TAC `i2 = sqrt(&2 * ns69_m2 c)` THEN
  SUBGOAL_THEN `&0 < i1 /\ i1 < i2 /\ i1 pow 2 = &2 * ns69_m1 c /\ i2 pow 2 = &2 * ns69_m2 c`
    STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["i1"; "i2"] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_MONO_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `q = ns_q (ns69_h c) ((y:real^2)$1) (y$2)` THEN
  UNDISCH_TAC `(y:real^2) IN ns_ztdom (ns69_h c)` THEN REWRITE_TAC[ns_ztdom; IN_ELIM_THM] THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `r = sqrt q` THEN
  SUBGOAL_THEN `&0 < r /\ r pow 2 = q` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "r" THEN CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC SQRT_POW_2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `q rpow k = inv(r pow (e + 1))` ASSUME_TAC THENL
   [FIRST_X_ASSUM(fun th -> GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [SYM th]) THEN
    REWRITE_TAC[GSYM RPOW_POW] THEN ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE] THEN
    ASM_REWRITE_TAC[RPOW_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!s. s pow e * drop(ns_ymean (\p:real^(3,2)finite_sum. lift(ns_qs (ns69_h c) (fstcart p) rpow k *
                              (sg:real->real)((fstcart p)$1 / sqrt(ns_qs (ns69_h c) (fstcart p)))))
                         (vector[s; (y:real^2)$1; y$2])) =
        inv r * ((s / r) pow e * sg(s / r))`
    (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`\p:real^(3,2)finite_sum. lift(ns_qs (ns69_h c) (fstcart p) rpow k *
                              (sg:real->real)((fstcart p)$1 / sqrt(ns_qs (ns69_h c) (fstcart p))))`;
                   `vector[s; (y:real^2)$1; y$2]:real^3`; `vec 0:real^2`] NS_PF_RADIAL_YMEAN_CONST) THEN
    REWRITE_TAC[FSTCART_PASTECART] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[LIFT_DROP; ns_qs; VECTOR_3] THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_POW_DIV; REAL_POW_ADD; REAL_POW_1] THEN
    SUBGOAL_THEN `~(r = &0) /\ ~(r pow e = &0)` MP_TAC THENL
     [ASM_SIMP_TAC[REAL_POW_NZ; REAL_LT_IMP_NZ]; ALL_TAC] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t. &0 < t /\ ns69_Xa c < t pow 2 / &2 /\ t pow 2 / &2 < ns69_Xb c
        ==> pastecart (vector[r * t; (y:real^2)$1; y$2]:real^3) (vec 0:real^2) IN
            ns_shell (ns69_h c) (ns69_Xa c) (ns69_Xb c)`
    ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    REWRITE_TAC[ns_shell; ns_cdom; ns_qs; ns_Xc; IN_ELIM_THM; FSTCART_PASTECART; VECTOR_3] THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `(r * t) pow 2 / (&2 * q) = t pow 2 / &2` SUBST1_TAC THENL
     [REWRITE_TAC[REAL_POW_MUL] THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `&0 < q` MP_TAC THENL [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD];
      ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LT_MUL];
    ALL_TAC] THEN
  SUBGOAL_THEN `min (&1) (ns69_Xa c / &2) < r * i1 /\ r * i2 < &8 * ns69_Xb c + &1`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`ns69_h c`; `ns69_Xa c`; `ns69_Xb c`;
                     `pastecart (vector[r * i1; (y:real^2)$1; y$2]:real^3) (vec 0:real^2)`]
        NS_PF_RADIAL_SHELL_RANGE);
      MP_TAC(ISPECL [`ns69_h c`; `ns69_Xa c`; `ns69_Xb c`;
                     `pastecart (vector[r * i2; (y:real^2)$1; y$2]:real^3) (vec 0:real^2)`]
        NS_PF_RADIAL_SHELL_RANGE)] THEN
    REWRITE_TAC[FSTCART_PASTECART; VECTOR_3] THEN
    (ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]]) THEN
    REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
    FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\s. inv r * ((s / r) pow e * (sg:real->real)(s / r))`;
                 `min (&1) (ns69_Xa c / &2)`; `&8 * ns69_Xb c + &1`;
                 `r * i1`; `r * i2`] NS_PF_RADIAL_RESTRICT_INT) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    X_GEN_TAC `s:real` THEN REWRITE_TAC[IN_REAL_INTERVAL] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(sg:real->real) (s / r) = &0` (fun th -> REWRITE_TAC[th; REAL_MUL_RZERO]) THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    REMOVE_THEN "supp" (MP_TAC o SPEC `s / r`) THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_LT_RDIV_EQ] THEN ASM_REAL_ARITH_TAC;
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`\u. u pow e * (sg:real->real) u`; `r:real`; `i1:real`; `i2:real`; `iv:real`]
    NS_PF_RADIAL_STRETCH_INTI) THEN
  REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  MATCH_MP_TAC(MESON[REAL_INTEGRABLE_INTEGRAL]
    `!f s y. real_integral s f = y /\ f real_integrable_on s ==> (f has_real_integral y) s`) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_INTEGRABLE_CONTINUOUS THEN
  MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_CONTINUOUS_ON_POW THEN REWRITE_TAC[REAL_CONTINUOUS_ON_ID];
    REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC REAL_CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real)` THEN
    REWRITE_TAC[SUBSET_UNIV; REAL_CONTINUOUS_ON; IMAGE_LIFT_UNIV] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_REWRITE_TAC[]]);;

let NS_PF_RADIAL_ZT_SMOOTH = prove
 (`!h (G:real^2->real^N).
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_ztdom h) G
     ==> smooth_map_on (ns_ldom h) (\p. G(ns_zt p))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\p:real^(3,2)finite_sum. (G:real^2->real^N)(ns_zt p)) = G o ns_zt` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `ns_ztdom h` THEN
  ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM; NS_PF_RADIAL_OPEN_ZTDOM] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; NS_PF_RADIAL_LDOM_ZTDOM];
    MATCH_MP_TAC NS_PF_RADIAL_LINEAR_SMOOTH THEN ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM] THEN
    REWRITE_TAC[linear; ns_zt; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT; FSTCART_ADD; FSTCART_CMUL]]);;

let NS_PF_RADIAL_TE_YINDEP = prove
 (`!(c:ns69ctx) (g:ns69geo) n e (f:real^(3,2)finite_sum->real^1).
     (!q a. f(ns_tshift a q) = f q)
     ==> !p a. ns_Te c g n e f (ns_tshift a p) = ns_Te c g n e f p`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_Te; ns_rIc; ns_rI; ns_rJ; NS_PF_RADIAL_RSHIFT_TSHIFT; NS_PF_RADIAL_FST_TSHIFT] THEN
  ASM_REWRITE_TAC[]);;

let NS_PF_RADIAL_COPR_NEG = prove
 (`!h n (F0:real^(3,2)finite_sum->real^N) p.
     F0 differentiable (at p)
     ==> ns_cop_r h n (\q. --(F0 q)) p = --(ns_cop_r h n F0 p)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_cop_r; ns_tdir] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_NEG] THEN VECTOR_ARITH_TAC);;

(* The identity of Corollary 8.5 for one Y-independent source of zero moment. *)
let NS_PF_RADIAL_C85_ID = prove
 (`!(c:ns69ctx) (g:ns69geo) n e (f:real^(3,2)finite_sum->real^1) p.
     &0 < ns69_h c /\ ns69_h c < &1 / &2 /\ &0 < ns69_Xa c /\ ns69_Xa c < ns69_Xb c /\
     smooth_map_on (:real^1) (lift o ns69g_chim g o drop) /\
     ns_pfrad_adm (ns69_h c) (ns69_Xa c) (ns69_Xb c) f /\
     (!q a. f(ns_tshift a q) = f q) /\
     ns_rmom e f (ns_zt p) = &0 /\ p IN ns_ldom (ns69_h c)
     ==> ns_cop_r (ns69_h c) n (\q. --(ns_Te c g n e f q)) p +
         (&e / (fstcart p)$1) % --(ns_Te c g n e f p) = --(f p)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pfrad_adm; GSYM ns_cshell] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `e:num`; `f:real^(3,2)finite_sum->real^1`]
    NS_PF_RADIAL_TE_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_Te c g n e (f:real^(3,2)finite_sum->real^1) differentiable (at p)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_ldom (ns69_h c)` THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_LDOM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns69_h c`; `n:num`; `ns_Te c g n e (f:real^(3,2)finite_sum->real^1)`;
                 `p:real^(3,2)finite_sum`] NS_PF_RADIAL_COPR_NEG) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `ns_Ae c g n e (f:real^(3,2)finite_sum->real^1) p = vec 0` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_AE_YINDEP THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `e:num`; `f:real^(3,2)finite_sum->real^1`;
                 `p:real^(3,2)finite_sum`] NS_PF_RADIAL_TE_IDENTITY) THEN
  ASM_REWRITE_TAC[] THEN VECTOR_ARITH_TAC);;

(* Moment of a source <G>_Y - B(x) D(Z,T).                                   *)
let NS_PF_RADIAL_C85_MOM = prove
 (`!h Xa Xb e (YM:real^(3,2)finite_sum->real^1) (B:real^3->real) (D:real^2->real) y.
     &0 < h /\ h < &1 / &2 /\ &0 < Xa /\ Xa < Xb /\
     ns_pfrad_adm h Xa Xb YM /\ ns_pfrad_adm h Xa Xb (\p. lift(B(fstcart p))) /\ y IN ns_ztdom h
     ==> ns_rmom e (\p. lift(drop(YM p) - B(fstcart p) * D(ns_zt p))) y =
         ns_rmom e YM y - D y * ns_rmom e (\p. lift(B(fstcart p))) y`,
  REPEAT STRIP_TAC THEN
  TRANS_TAC EQ_TRANS
   `ns_rmom e (\p. &1 % (YM:real^(3,2)finite_sum->real^1) p +
                   (--((D:real^2->real) y)) % lift((B:real^3->real)(fstcart p))) y` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_RADIAL_RMOM_LINE_EQ THEN X_GEN_TAC `s:real` THEN DISCH_TAC THEN
    REWRITE_TAC[ns_ymean] THEN AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `z:real^2` THEN
    REWRITE_TAC[ns_zt; FSTCART_PASTECART; VECTOR_3; NS_PF_RADIAL_VEC2_ETA] THEN
    REWRITE_TAC[GSYM DROP_EQ; DROP_ADD; DROP_CMUL; LIFT_DROP] THEN REAL_ARITH_TAC;
    MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `e:num`; `YM:real^(3,2)finite_sum->real^1`;
                   `\p:real^(3,2)finite_sum. lift((B:real^3->real)(fstcart p))`; `&1`;
                   `--((D:real^2->real) y)`; `y:real^2`] NS_PF_RADIAL_RMOM_LIN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REAL_ARITH_TAC]);;

let NS_PF_RADIAL_ADM_DSUB = prove
 (`!h Xa Xb (F0:real^(3,2)finite_sum->real^1) g.
     &0 < h /\ h < &1 / &2 /\ ns_pfrad_adm h Xa Xb F0 /\ ns_pfrad_adm h Xa Xb (\p. lift(g p))
     ==> ns_pfrad_adm h Xa Xb (\p. lift(drop(F0 p) - g p))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_SUB; LIFT_DROP] THEN
  MP_TAC(ISPECL [`h:real`; `Xa:real`; `Xb:real`; `F0:real^(3,2)finite_sum->real^1`;
                 `\p:real^(3,2)finite_sum. lift(g p)`] NS_PF_RADIAL_ADM_ADD2) THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[]);;

(* Corollary 8.5 for one generic row.                                        *)
let NS_PF_RADIAL_C85_CORE = prove
 (`!(c:ns69ctx) (g:ns69geo) n e k (sg:real->real) (YM:real^(3,2)finite_sum->real^1) (D:real^2->real).
     ns69_fixed c /\ smooth_map_on (:real^1) (lift o ns69g_chim g o drop) /\
     smooth_map_on (:real^1) (lift o sg o drop) /\
     (!u. ~(sg u = &0) ==> sqrt(&2 * ns69_m1 c) < u /\ u < sqrt(&2 * ns69_m2 c)) /\
     real_integral (real_interval[sqrt(&2 * ns69_m1 c),sqrt(&2 * ns69_m2 c)]) (\u. u pow e * sg u) = &1 /\
     &2 * k = --(&(e + 1)) /\
     ns_pfrad_adm (ns69_h c) (ns69_Xa c) (ns69_Xb c) YM /\ (!q a. YM(ns_tshift a q) = YM q) /\
     smooth_map_on (ns_ztdom (ns69_h c)) (\y. lift(D y)) /\
     (!y. y IN ns_ztdom (ns69_h c) ==> ns_rmom e YM y = D y)
     ==> let f = \p:real^(3,2)finite_sum.
                   lift(drop(YM p) - ns_qs (ns69_h c) (fstcart p) rpow k *
                                     sg((fstcart p)$1 / sqrt(ns_qs (ns69_h c) (fstcart p))) * D(ns_zt p)) in
         (!p a. --(ns_Te c g n e f (ns_tshift a p)) = --(ns_Te c g n e f p)) /\
         (!p. p IN ns_ldom (ns69_h c)
              ==> ns_cop_r (ns69_h c) n (\q. --(ns_Te c g n e f q)) p +
                  (&e / (fstcart p)$1) % --(ns_Te c g n e f p) = --(f p))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `f = \p:real^(3,2)finite_sum.
                   lift(drop((YM:real^(3,2)finite_sum->real^1) p) - ns_qs (ns69_h c) (fstcart p) rpow k *
                         (sg:real->real)((fstcart p)$1 / sqrt(ns_qs (ns69_h c) (fstcart p))) *
                         (D:real^2->real)(ns_zt p))` THEN
  SUBGOAL_THEN `ns_pfrad_adm (ns69_h c) (ns69_Xa c) (ns69_Xb c) (f:real^(3,2)finite_sum->real^1)`
    ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC NS_PF_RADIAL_ADM_DSUB THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_RADIAL_ADM_PRODL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_RADIAL_BUMPK_ADM THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`ns69_h c`; `\y:real^2. lift((D:real^2->real) y)`] NS_PF_RADIAL_ZT_SMOOTH) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!q a. (f:real^(3,2)finite_sum->real^1) (ns_tshift a q) = f q` ASSUME_TAC THENL
   [EXPAND_TAC "f" THEN ASM_REWRITE_TAC[ns_zt; NS_PF_RADIAL_FST_TSHIFT]; ALL_TAC] THEN
  SUBGOAL_THEN `!y. y IN ns_ztdom (ns69_h c) ==> ns_rmom e (f:real^(3,2)finite_sum->real^1) y = &0`
    ASSUME_TAC THENL
   [X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN EXPAND_TAC "f" THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN
    MP_TAC(ISPECL [`ns69_h c`; `ns69_Xa c`; `ns69_Xb c`; `e:num`; `YM:real^(3,2)finite_sum->real^1`;
                   `\x:real^3. ns_qs (ns69_h c) x rpow k * (sg:real->real)(x$1 / sqrt(ns_qs (ns69_h c) x))`;
                   `D:real^2->real`; `y:real^2`] NS_PF_RADIAL_C85_MOM) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_RADIAL_BUMPK_ADM THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`c:ns69ctx`; `e:num`; `k:real`; `sg:real->real`; `&1`; `y:real^2`]
      NS_PF_RADIAL_BUMP_RMOM) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `e:num`; `f:real^(3,2)finite_sum->real^1`]
      NS_PF_RADIAL_TE_YINDEP) THEN
    ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_C85_ID THEN
    ASM_SIMP_TAC[NS_PF_RADIAL_LDOM_ZTDOM]]);;

(* Smoothness of the defect combinations differentiated in Corollary 8.5.    *)
let NS_PF_RADIAL_DF_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth n.
    ns69_setup c g us /\ ns_geo_mean c g /\
    (!i. 1 <= i /\ i <= 3
         ==> ?a. ns_mcls c (ns69g_n0 g) a (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$i))) /\
    (!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
           ==> ?a. ns_mcls c (ns69g_n0 g) a (\n. ns_st_cov c g us Hs wpot Psi vth n i j)) /\
    (?a. ns_mcls c (ns69g_n0 g) a (ns_st_gr c g us Hs wpot wpr Psi vth)) /\
    ns69g_n0 g <= n
    ==> smooth_map_on (ns_ztdom (ns69_h c))
          (\y. lift(ns_st_defects c g us Hs wpot wpr Psi vth n y$2)) /\
        smooth_map_on (ns_ztdom (ns69_h c))
          (\y. lift(ns_st_defects c g us Hs wpot wpr Psi vth n y$3 +
                    ns_crho c g y * ns_st_defects c g us Hs wpot wpr Psi vth n y$1))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (X_CHOOSE_TAC `a0:real`) ASSUME_TAC))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_SETUP_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2 /\ &0 < ns69_Xa c / &2 /\ ns69_Xa c / &2 < &2 * ns69_Xb c`
    STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `open(ns_ztdom (ns69_h c))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_ZTDOM]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `n:num`]
    NS_PF_RADIAL_P84_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. 1 <= i /\ i <= 3
                    ==> smooth_map_on (ns_ldom (ns69_h c))
                          (\p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$i))`
    ASSUME_TAC THENL [ASM_MESON_TAC[NS_PF_RADIAL_ADM_SMOOTH]; ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_pfrad_adm (ns69_h c) (ns69_Xa c / &2) (&2 * ns69_Xb c) (ns_st_gr c g us Hs wpot wpr Psi vth n) /\
    ns_pfrad_adm (ns69_h c) (ns69_Xa c / &2) (&2 * ns69_Xb c) (\p. lift(ns_rhoc c g (fstcart p)))`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_PF_RADIAL_ADM_MONO THEN
    MAP_EVERY EXISTS_TAC [`ns69_Xa c`; `ns69_Xb c`] THEN
    (CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THENL
     [MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `a0:real`; `ns_st_gr c g us Hs wpot wpr Psi vth`; `n:num`]
        NS_PF_RADIAL_MCLS_ADM) THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_PF_RADIAL_RHO_ADM THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_pfrad_adm (ns69_h c) (ns69_Xa c / &2) (&2 * ns69_Xb c)
      (\p. lift(ns_bchart c n (fstcart p)$3 * ns_st_meanc c g us Hs wpot Psi vth n p$2 +
                ns_bchart c n (fstcart p)$2 * ns_st_meanc c g us Hs wpot Psi vth n p$3 +
                ns_st_meanc c g us Hs wpot Psi vth n p$3 * ns_st_meanc c g us Hs wpot Psi vth n p$2 +
                drop(ns_st_cov c g us Hs wpot Psi vth n 3 2 p))) /\
    ns_pfrad_adm (ns69_h c) (ns69_Xa c / &2) (&2 * ns69_Xb c)
      (\p. lift(&2 * ns_bchart c n (fstcart p)$3 * ns_st_meanc c g us Hs wpot Psi vth n p$3 +
                ns_st_meanc c g us Hs wpot Psi vth n p$3 pow 2 +
                drop(ns_st_cov c g us Hs wpot Psi vth n 3 3 p)))`
    STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_RADIAL_ADM_RADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_RADIAL_ADM_PRODR THEN ASM_SIMP_TAC[ARITH];
        MATCH_MP_TAC NS_PF_RADIAL_ADM_RADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MATCH_MP_TAC NS_PF_RADIAL_ADM_PRODR THEN ASM_SIMP_TAC[ARITH];
          MATCH_MP_TAC NS_PF_RADIAL_ADM_RADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
           [MATCH_MP_TAC NS_PF_RADIAL_ADM_PRODL THEN ASM_SIMP_TAC[ARITH];
            ASM_SIMP_TAC[LIFT_DROP; ETA_AX; ARITH]]]];
      MATCH_MP_TAC NS_PF_RADIAL_ADM_RADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_RADIAL_ADM_PRODR THEN REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
        ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_RADIAL_ADM_PRODR THEN ASM_SIMP_TAC[ARITH];
        MATCH_MP_TAC NS_PF_RADIAL_ADM_RADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [REWRITE_TAC[REAL_POW_2] THEN MATCH_MP_TAC NS_PF_RADIAL_ADM_PRODL THEN
          ASM_SIMP_TAC[ARITH];
          ASM_SIMP_TAC[LIFT_DROP; ETA_AX; ARITH]]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!e (G:real^(3,2)finite_sum->real^1).
       ns_pfrad_adm (ns69_h c) (ns69_Xa c / &2) (&2 * ns69_Xb c) G
       ==> smooth_map_on (ns_ztdom (ns69_h c)) (\y. lift(ns_rmom e G y))`
    (LABEL_TAC "mom") THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`ns69_h c`; `ns69_Xa c / &2`; `&2 * ns69_Xb c`; `e:num`;
                   `G:real^(3,2)finite_sum->real^1`] NS_PF_RADIAL_MOM_PD_E) THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!y. ns_crho c g y = &1 / &2 * ns_rmom 2 (\p. lift(ns_rhoc c g (fstcart p))) y`
    (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[NS_PF_RADIAL_CRHO_RMOM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_st_defects] THEN CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[VECTOR_3] THEN
  CONJ_TAC THENL
   [USE_THEN "mom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_RADIAL_SL_ADD THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_RADIAL_SL_SUB THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [USE_THEN "mom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC NS_PF_RADIAL_SL_MUL THEN ASM_REWRITE_TAC[NS_PF_RADIAL_SL_CONST] THEN
        USE_THEN "mom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
      MATCH_MP_TAC NS_PF_RADIAL_SL_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_RADIAL_SL_MUL THEN ASM_REWRITE_TAC[NS_PF_RADIAL_SL_CONST] THEN
        USE_THEN "mom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
        USE_THEN "mom" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]]]);;

let NS_COR_8_5 = prove
 (`!(c:ns69ctx) (g:ns69geo) us Hs wpot wpr Psi vth pm n.
    ns69_setup c g us /\ ns_geo_mean c g /\ ns_st_regular c g us Hs wpot wpr Psi vth pm /\
    (?a. ns_mcls c (ns69g_n0 g) a (\n p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$2))) /\
    (?a. ns_mcls c (ns69g_n0 g) a (\n p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$3))) /\
    (!i. 1 <= i /\ i <= 3
         ==> ?a. ns_mcls c (ns69g_n0 g) a (\n p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$i))) /\
    (!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
           ==> ?a. ns_mcls c (ns69g_n0 g) a (\n. ns_st_cov c g us Hs wpot Psi vth n i j)) /\
    (?a. ns_mcls c (ns69g_n0 g) a (ns_st_gr c g us Hs wpot wpr Psi vth)) /\
    ns69g_n0 g <= n /\
    (!y'. y' IN ns_ztdom (ns69_h c)
          ==> ns_rmom 2 (\p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$2)) y' = &0 /\
              ns_rmom 1 (\p. lift(ns_st_meanc c g us Hs wpot Psi vth n p$3)) y' = &0) /\
    (!p. p IN ns_ldom (ns69_h c)
         ==> ns_view (ns69_h c) n (&2 * ns_aexp (ns69_h c)) pm p =
             ns_pmean c g n (ns_st_gr c g us Hs wpot wpr Psi vth n) p)
    ==> let h = ns69_h c in
        let Df = ns_st_defects c g us Hs wpot wpr Psi vth n in
        let sth = \p:real^(3,2)finite_sum.
                    lift(drop(ns_ymean (\q. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n q$2)) (fstcart p)) -
                         ns_qs h (fstcart p) rpow (--(&3 / &2)) *
                         ns69g_sgth g ((fstcart p)$1 / sqrt(ns_qs h (fstcart p))) *
                         ns_beps h n * drop(partial_derivative 1 (\y. lift(Df y$2)) (ns_zt p))) in
        let szz = \p:real^(3,2)finite_sum.
                    lift(drop(ns_ymean (\q. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n q$3)) (fstcart p)) -
                         inv(ns_qs h (fstcart p)) *
                         ns69g_sgz g ((fstcart p)$1 / sqrt(ns_qs h (fstcart p))) *
                         ns_beps h n *
                         drop(partial_derivative 1 (\y. lift(Df y$3 + ns_crho c g y * Df y$1)) (ns_zt p))) in
        let Hth = \p. --(ns_Te c g n 2 sth p) and Hz = \p. --(ns_Te c g n 1 szz p) in
        (!p a. Hth (ns_tshift a p) = Hth p /\ Hz (ns_tshift a p) = Hz p) /\
        (!p. p IN ns_ldom h
             ==> ns_cop_r h n Hth p + (&2 / (fstcart p)$1) % Hth p = --(sth p) /\
                 ns_cop_r h n Hz p + inv((fstcart p)$1) % Hz p = --(szz p))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "m2") (CONJUNCTS_THEN2 (LABEL_TAC "m3")
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "mg") (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC ASSUME_TAC)))))))))) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_SETUP_FACTS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_FIXED_FACTS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `open(ns_ztdom (ns69_h c))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_RADIAL_OPEN_ZTDOM]; ALL_TAC] THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_RADIAL_GEO_CHIM) THEN DISCH_THEN(ASSUME_TAC o CONJUNCT1) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_RADIAL_GEO_SIG) THEN
  (* Proposition 8.4 at every (Z,T) point *)
  SUBGOAL_THEN
   `!y. y IN ns_ztdom (ns69_h c)
        ==> ns_rmom 2 (\p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$2)) y =
            ns_beps (ns69_h c) n *
            drop(partial_derivative 1 (\y'. lift(ns_st_defects c g us Hs wpot wpr Psi vth n y'$2)) y) /\
            ns_rmom 1 (\p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$3)) y =
            ns_beps (ns69_h c) n *
            drop(partial_derivative 1 (\y'. lift(ns_st_defects c g us Hs wpot wpr Psi vth n y'$3 +
                                                 ns_crho c g y' * ns_st_defects c g us Hs wpot wpr Psi vth n y'$1)) y)`
    (LABEL_TAC "p84") THENL
   [GEN_TAC THEN DISCH_TAC THEN MATCH_MP_TAC NS_PROP_8_4 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  (* smoothness of the differentiated defects *)
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `Hs:int->bool`;
                `wpot:num#(int#int#int)#bool->int->num->real^(3,2)finite_sum->complex`;
                `wpr:num#(int#int#int)#bool->int->real^(3,2)finite_sum->complex`;
                `Psi:real^(3,2)finite_sum->real^1`; `vth:real^(3,2)finite_sum->real^1`; `n:num`]
    NS_PF_RADIAL_DF_SMOOTH) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on (ns_ztdom (ns69_h c))
      (\y. lift(ns_beps (ns69_h c) n *
                drop(partial_derivative 1 (\y. lift(ns_st_defects c g us Hs wpot wpr Psi vth n y$2)) y))) /\
    smooth_map_on (ns_ztdom (ns69_h c))
      (\y. lift(ns_beps (ns69_h c) n *
                drop(partial_derivative 1 (\y. lift(ns_st_defects c g us Hs wpot wpr Psi vth n y$3 +
                                                    ns_crho c g y * ns_st_defects c g us Hs wpot wpr Psi vth n y$1)) y)))`
    STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[LIFT_CMUL; LIFT_DROP] THEN CONJ_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN ASM_REWRITE_TAC[ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the mean residual rows and their Y means *)
  USE_THEN "m2" (X_CHOOSE_TAC `a2:real`) THEN USE_THEN "m3" (X_CHOOSE_TAC `a3:real`) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `a2:real`;
                 `\n p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$2)`; `n:num`]
    NS_PF_RADIAL_MCLS_ADM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `ns69g_n0 g`; `a3:real`;
                 `\n p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$3)`; `n:num`]
    NS_PF_RADIAL_MCLS_ADM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns69_Xa c`; `ns69_Xb c`;
                 `\p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$2)`] NS_PF_RADIAL_YFST_ADM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ns69_h c`; `ns69_Xa c`; `ns69_Xb c`;
                 `\p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$3)`] NS_PF_RADIAL_YFST_ADM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!y. y IN ns_ztdom (ns69_h c)
        ==> ns_rmom 2 (\q. ns_ymean (\p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$2)) (fstcart q)) y =
            ns_beps (ns69_h c) n *
            drop(partial_derivative 1 (\y. lift(ns_st_defects c g us Hs wpot wpr Psi vth n y$2)) y) /\
            ns_rmom 1 (\q. ns_ymean (\p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$3)) (fstcart q)) y =
            ns_beps (ns69_h c) n *
            drop(partial_derivative 1 (\y. lift(ns_st_defects c g us Hs wpot wpr Psi vth n y$3 +
                                                ns_crho c g y * ns_st_defects c g us Hs wpot wpr Psi vth n y$1)) y)`
    (LABEL_TAC "ymom") THENL
   [X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN CONJ_TAC THENL
     [TRANS_TAC EQ_TRANS `ns_rmom 2 (\p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$2)) y`;
      TRANS_TAC EQ_TRANS `ns_rmom 1 (\p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$3)) y`] THEN
    (CONJ_TAC THENL
      [MATCH_MP_TAC NS_PF_RADIAL_RMOM_YMEAN_EQ THEN EXISTS_TAC `ns69_h c` THEN ASM_REWRITE_TAC[];
       USE_THEN "p84" (MP_TAC o C MATCH_MP (ASSUME `(y:real^2) IN ns_ztdom (ns69_h c)`)) THEN
       SIMP_TAC[]]);
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 * --(&3 / &2) = --(&(2 + 1)) /\ &2 * --(&1) = --(&(1 + 1))` STRIP_ASSUME_TAC THENL
   [CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `real_integral (real_interval[sqrt(&2 * ns69_m1 c),sqrt(&2 * ns69_m2 c)])
                  (\u. u pow 1 * ns69g_sgz g u) = &1` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_POW_1]; ALL_TAC] THEN
  (* the theta row *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `2`; `--(&3 / &2)`; `ns69g_sgth g`;
                 `\q:real^(3,2)finite_sum. ns_ymean (\p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$2)) (fstcart q)`;
                 `\y:real^2. ns_beps (ns69_h c) n *
                             drop(partial_derivative 1 (\y. lift(ns_st_defects c g us Hs wpot wpr Psi vth n y$2)) y)`]
    NS_PF_RADIAL_C85_CORE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[NS_PF_RADIAL_FST_TSHIFT]; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the z row *)
  MP_TAC(ISPECL [`c:ns69ctx`; `g:ns69geo`; `n:num`; `1`; `--(&1)`; `ns69g_sgz g`;
                 `\q:real^(3,2)finite_sum. ns_ymean (\p. lift(ns_st_mres c g us Hs wpot wpr Psi vth pm n p$3)) (fstcart q)`;
                 `\y:real^2. ns_beps (ns69_h c) n *
                             drop(partial_derivative 1 (\y. lift(ns_st_defects c g us Hs wpot wpr Psi vth n y$3 +
                                                                 ns_crho c g y * ns_st_defects c g us Hs wpot wpr Psi vth n y$1)) y)`]
    NS_PF_RADIAL_C85_CORE) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[NS_PF_RADIAL_FST_TSHIFT]; ALL_TAC] THEN
  CONV_TAC(TOP_DEPTH_CONV let_CONV) THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `!x. &1 / x = inv x` (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[real_div; REAL_MUL_LID]; ALL_TAC] THEN
  SUBGOAL_THEN `!x. inv(ns_qs (ns69_h c) x) = ns_qs (ns69_h c) x rpow --(&1)` (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[RPOW_NEG; RPOW_POW; REAL_POW_1]; ALL_TAC] THEN
  STRIP_TAC THEN ASM_SIMP_TAC[]
);;

print_string "NS_PF_RADIAL_F26_LOADED\n";;

