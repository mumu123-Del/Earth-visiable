(* ========================================================================= *)
(* Unit ns_t46_l49: the assembly of Lemma 4.9 (the outer family with outer   *)
(* edge and terminal collar; paper, Appendix A), NS_LEMMA_4_9.               *)
(*   h0: header: the shared definitions ns_t46_l49_base.ml (fragment f0) and *)
(*       the three component units:                                          *)
(*       ns_t46_l49x (A8, A9, A10, COLLAR, HEAT_EXT), ns_t46_l49h (A7),      *)
(*       ns_t46_l49r (A4 = Prop A.4 with Lemma A.5);                         *)
(*   f2: the assembly NS_T46L49_EDGE_EQ, NS_T46L49_EDGE, NS_LEMMA_4_9.       *)
(* ========================================================================= *)

needs "src/ns_t46_l49_base.ml";;
needs "src/ns_t46_l49x.ml";;
needs "src/ns_t46_l49h.ml";;
needs "src/ns_t46_l49r.ml";;

prioritize_real();;

type_invention_error := true;;

(* ========================================================================= *)
(* Fragment f2: the assembly of NS_LEMMA_4_9 from the components.          *)
(* ========================================================================= *)

(* The edge predicate is the hypothesis block implying the two conclusion   *)
(* blocks (this checks the copies in ns_t46_l49_base.ml).                    *)
let NS_T46L49_EDGE_EQ = prove
 (`!h Rstar xtail (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1).
     ns_bp_outer_edge h Rstar xtail cinf Fo Uo <=>
     !XR (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
       ns_l49_edge_hyp h Rstar xtail cinf Fo Uo XR Fp U Pi
       ==> ns_l49_edge_c1 h XR xtail Fp U Pi /\ ns_l49_edge_c23 h XR xtail Fp U Pi`,
  REWRITE_TAC[ns_bp_outer_edge; ns_l49_edge_hyp; ns_l49_edge_c1; ns_l49_edge_c23]);;

(* Lemma A.8 and Prop A.10 give the outer edge property.                     *)
let NS_T46L49_EDGE = prove
 (`!h Rstar xtail rho (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1).
     ns_l49_ext h Rstar xtail rho cinf Fo Uo ==> ns_bp_outer_edge h Rstar xtail cinf Fo Uo`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[NS_T46L49_EDGE_EQ] THEN
  MAP_EVERY X_GEN_TAC [`XR:real`; `Fp:real^2->real^1`; `U:real^2->real^1`;
                       `Pi:real^2->real^1`] THEN
  DISCH_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`h:real`; `Rstar:real`; `xtail:real`; `rho:real`; `cinf:real->real`;
                   `Fo:real->real^2->real^1`; `Uo:real->real^2->real^1`] NS_T46L49_A8);
    MP_TAC(ISPECL [`h:real`; `Rstar:real`; `xtail:real`; `rho:real`; `cinf:real->real`;
                   `Fo:real->real^2->real^1`; `Uo:real->real^2->real^1`] NS_T46L49_A10)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Lemma 4.9: the reference profile (A4), rescaled and heat-edited (A7),     *)
(* has the outer edge (A8, A10) and the terminal collar (COLLAR).           *)
(* ------------------------------------------------------------------------- *)

let NS_LEMMA_4_9 = prove
 (`?h lam Pstar Md Rstar (Pi0:real->real) xgood xv xtail (al:num->real) (be:num->real)
    (cpatch:real->real) (cinf:real->real) (Fo:real->real^2->real^1) (Uo:real->real^2->real^1).
     ns_bp_outer h lam Pstar Md Rstar Pi0 xgood xv xtail al be cpatch cinf Fo Uo /\
     ns_bp_outer_edge h Rstar xtail cinf Fo Uo /\
     ns_bp_outer_term h Rstar xtail cinf Fo`,
  MP_TAC NS_T46L49_A4 THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`h:real`; `lam:real`; `Pstar:real`; `Md:real`; `Pi0:real->real`; `xgood:real`;
    `xv:real`; `xtail:real`; `al:num->real`; `be:num->real`; `c1:real`; `cex:real`;
    `rho:real`; `xc:real`; `Fn:real^2->real^1`; `Un:real^2->real^1`] THEN
  DISCH_THEN(MP_TAC o MATCH_MP NS_T46L49_A7) THEN REWRITE_TAC[LEFT_IMP_EXISTS_THM] THEN
  MAP_EVERY X_GEN_TAC
   [`Rstar:real`; `cpatch:real->real`; `cinf:real->real`;
    `Fo:real->real^2->real^1`; `Uo:real->real^2->real^1`] THEN
  STRIP_TAC THEN
  MAP_EVERY EXISTS_TAC
   [`h:real`; `lam:real`; `Pstar:real`; `Md:real`; `Rstar:real`; `Pi0:real->real`;
    `xgood:real`; `xv:real`; `xtail:real`; `al:num->real`; `be:num->real`;
    `cpatch:real->real`; `cinf:real->real`; `Fo:real->real^2->real^1`;
    `Uo:real->real^2->real^1`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46L49_EDGE THEN EXISTS_TAC `rho:real` THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_T46L49_COLLAR THEN
    MAP_EVERY EXISTS_TAC [`rho:real`; `Uo:real->real^2->real^1`] THEN
    ASM_REWRITE_TAC[]]);;

