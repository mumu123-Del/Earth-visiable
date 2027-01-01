(* ========================================================================= *)
(* Unit ns_pf_unfold: the torus unfolding of window integrals, used for the  *)
(* column formula (7.27) of the explicit Proposition 7.5                     *)
(* (NS_PF_COV_PROP_7_5_EXPLICIT).  A continuous Phi supported in the open    *)
(* square abs z_i < r is placed on the torus around cen along the slot frame *)
(* vr = (1, -bg), vt = (bg, 1); the result ns_pf_unf Phi cen r is            *)
(* Z^2-periodic and continuous, and its Haar mean over [0,1]^2 (after any    *)
(* covering power Jg^d) is (1 + bg^2) times the integral of Phi.             *)
(*                                                                           *)
(* Route: Lemma 6.2 (ns_pf_torus) reduces to d = 0; on the unit square the   *)
(* window is the finite lattice sum of Psi(k + Y), Psi(Y) =                  *)
(* Phi(Linv(Y - cen)); the sum of the integrals of Psi over the unit cells   *)
(* [k, k + 1] is the integral of Psi over the plane (the cell boundaries     *)
(* lie on the negligible grid); translation and the linear change of         *)
(* variables z -> z1 vr + z2 vt (determinant 1 + bg^2) finish.              *)
(*                                                                           *)
(* Fragment f0: the definition ns_pf_unf, the inverse of the slot frame,     *)
(* uniqueness of window coordinates, and the companions NS_PF_UNF_EQ and     *)
(* NS_PF_UNF_PERIODIC.                                                       *)
(* ========================================================================= *)

needs "src/ns_sec69_base.ml";;
needs "src/ns_pf_torus.ml";;

prioritize_real();;

type_invention_error := true;;

let ns_pf_unf = new_definition
 `ns_pf_unf (Phi:real^2->real^N) (cen:real^2) r (Y:real^2) =
    if ?(z:real^2) (k:real^2). abs(z$1) < r /\ abs(z$2) < r /\ ns_zvec k /\ Y = cen + z$1 % ns_vr + z$2 % ns_vt + k
    then Phi(@z:real^2. ?k:real^2. abs(z$1) < r /\ abs(z$2) < r /\ ns_zvec k /\ Y = cen + z$1 % ns_vr + z$2 % ns_vt + k)
    else vec 0`;;

(* The inverse of the slot frame z -> z1 vr + z2 vt (vr, vt orthogonal, both *)
(* of squared length 1 + bg^2).                                              *)
let ns_pf_unf_inv = new_definition
 `ns_pf_unf_inv (w:real^2) =
    vector[(w dot ns_vr) / (&1 + ns_bg pow 2); (w dot ns_vt) / (&1 + ns_bg pow 2)]:real^2`;;

let NS_PF_UNF_DEN = prove
 (`&0 < &1 + ns_bg pow 2`,
  MP_TAC(SPEC `ns_bg` REAL_LE_POW_2) THEN REAL_ARITH_TAC);;

let NS_PF_UNF_LIN_COMP = prove
 (`!a b. (a % ns_vr + b % ns_vt)$1 = a + ns_bg * b /\
         (a % ns_vr + b % ns_vt)$2 = b - ns_bg * a`,
  REWRITE_TAC[ns_vr; ns_vt; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; VECTOR_2] THEN
  REAL_ARITH_TAC);;

let NS_PF_UNF_INV_COMP = prove
 (`!w:real^2. (ns_pf_unf_inv w)$1 = (w$1 - ns_bg * w$2) / (&1 + ns_bg pow 2) /\
              (ns_pf_unf_inv w)$2 = (ns_bg * w$1 + w$2) / (&1 + ns_bg pow 2)`,
  GEN_TAC THEN REWRITE_TAC[ns_pf_unf_inv; VECTOR_2; DOT_2; ns_vr; ns_vt] THEN
  CONJ_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

let NS_PF_UNF_INV_LIN = prove
 (`!z:real^2. ns_pf_unf_inv(z$1 % ns_vr + z$2 % ns_vt) = z`,
  GEN_TAC THEN MP_TAC NS_PF_UNF_DEN THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; NS_PF_UNF_INV_COMP; NS_PF_UNF_LIN_COMP] THEN
  CONV_TAC REAL_FIELD);;

let NS_PF_UNF_LIN_INV = prove
 (`!w:real^2. (ns_pf_unf_inv w)$1 % ns_vr + (ns_pf_unf_inv w)$2 % ns_vt = w`,
  GEN_TAC THEN MP_TAC NS_PF_UNF_DEN THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; NS_PF_UNF_LIN_COMP; NS_PF_UNF_INV_COMP] THEN
  CONV_TAC REAL_FIELD);;

let NS_PF_UNF_LIN_LINEAR = prove
 (`linear (\z:real^2. z$1 % ns_vr + z$2 % ns_vt)`,
  REWRITE_TAC[linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REPEAT STRIP_TAC THEN VECTOR_ARITH_TAC);;

let NS_PF_UNF_INV_LINEAR = prove
 (`linear ns_pf_unf_inv`,
  REWRITE_TAC[linear; CART_EQ; DIMINDEX_2; FORALL_2; NS_PF_UNF_INV_COMP;
              VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REPEAT STRIP_TAC THEN MP_TAC NS_PF_UNF_DEN THEN CONV_TAC REAL_FIELD);;

let NS_PF_UNF_LIN_DET = prove
 (`det(matrix(\z:real^2. z$1 % ns_vr + z$2 % ns_vt)) = &1 + ns_bg pow 2`,
  SIMP_TAC[DET_2; MATRIX_COMPONENT; DIMINDEX_2; ARITH; BASIS_COMPONENT;
           NS_PF_UNF_LIN_COMP] THEN
  CONV_TAC REAL_RING);;

print_string "NS_PF_UNFOLD_F0A_LOADED\n";;

(* Uniqueness of window coordinates under the slot injectivity hypothesis. *)
let NS_PF_UNF_UNIQ = prove
 (`!(cen:real^2) r (z:real^2) (z':real^2) (k:real^2) (k':real^2).
     (!d1 d2 k. abs d1 < &2 * r /\ abs d2 < &2 * r /\ ns_zvec k /\ d1 % ns_vr + d2 % ns_vt = k
                ==> d1 = &0 /\ d2 = &0) /\
     abs(z$1) < r /\ abs(z$2) < r /\ abs(z'$1) < r /\ abs(z'$2) < r /\
     ns_zvec k /\ ns_zvec k' /\
     cen + z$1 % ns_vr + z$2 % ns_vt + k = cen + z'$1 % ns_vr + z'$2 % ns_vt + k'
     ==> z = z' /\ k = k'`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "inj") STRIP_ASSUME_TAC) THEN
  USE_THEN "inj" (MP_TAC o SPECL [`(z:real^2)$1 - (z':real^2)$1`; `(z:real^2)$2 - (z':real^2)$2`;
                                  `(k':real^2) - k`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 NS_TI_ZVEC_CLAUSES))))) THEN
      ASM_REWRITE_TAC[];
      FIRST_X_ASSUM(MP_TAC o check (is_eq o concl)) THEN VECTOR_ARITH_TAC];
    REWRITE_TAC[REAL_SUB_0] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `z:real^2 = z'` SUBST_ALL_TAC THENL
   [ASM_REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2]; ALL_TAC] THEN
  REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) && type_of(lhs(concl th)) = `:real^2`)) THEN
  VECTOR_ARITH_TAC);;

(* Companion NS_PF_UNF_EQ: the window takes the value Phi(z) at its points. *)
let NS_PF_UNF_EQ = prove
 (`!(Phi:real^2->real^N) (cen:real^2) r z1 z2 (k:real^2) (Y:real^2).
     (!d1 d2 k. abs d1 < &2 * r /\ abs d2 < &2 * r /\ ns_zvec k /\ d1 % ns_vr + d2 % ns_vt = k
                ==> d1 = &0 /\ d2 = &0) /\
     abs z1 < r /\ abs z2 < r /\ ns_zvec k /\ Y = cen + z1 % ns_vr + z2 % ns_vt + k
     ==> ns_pf_unf Phi cen r Y = Phi(vector[z1; z2])`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "inj") STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `!z:real^2. (?k:real^2. abs(z$1) < r /\ abs(z$2) < r /\ ns_zvec k /\
                           Y = cen + z$1 % ns_vr + z$2 % ns_vt + k) <=>
               z = vector[z1; z2]`
  (fun th -> REWRITE_TAC[ns_pf_unf; th; EXISTS_REFL; SELECT_REFL]) THEN
  X_GEN_TAC `z:real^2` THEN EQ_TAC THENL
   [DISCH_THEN(X_CHOOSE_THEN `k':real^2` STRIP_ASSUME_TAC) THEN
    MP_TAC(ISPECL [`cen:real^2`; `r:real`; `z:real^2`; `vector[z1; z2]:real^2`;
                   `k':real^2`; `k:real^2`] NS_PF_UNF_UNIQ) THEN
    ASM_REWRITE_TAC[VECTOR_2] THEN ANTS_TAC THENL
     [ASM_MESON_TAC[]; SIMP_TAC[]];
    DISCH_THEN SUBST1_TAC THEN EXISTS_TAC `k:real^2` THEN ASM_REWRITE_TAC[VECTOR_2]]);;

(* Companion NS_PF_UNF_PERIODIC: the window is Z^2-periodic (no hypotheses). *)
let NS_PF_UNF_PERIODIC = prove
 (`!(Phi:real^2->real^N) (cen:real^2) r (Y:real^2) (a:real^2).
     ns_zvec a ==> ns_pf_unf Phi cen r (Y + a) = ns_pf_unf Phi cen r Y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `!z:real^2. (?k:real^2. abs(z$1) < r /\ abs(z$2) < r /\ ns_zvec k /\
                           Y + a = cen + z$1 % ns_vr + z$2 % ns_vt + k) <=>
               (?k:real^2. abs(z$1) < r /\ abs(z$2) < r /\ ns_zvec k /\
                           Y = cen + z$1 % ns_vr + z$2 % ns_vt + k)`
  (fun th -> REWRITE_TAC[ns_pf_unf; th]) THEN
  X_GEN_TAC `z:real^2` THEN EQ_TAC THEN
  DISCH_THEN(X_CHOOSE_THEN `k:real^2` STRIP_ASSUME_TAC) THENL
   [EXISTS_TAC `k - a:real^2`; EXISTS_TAC `k + a:real^2`] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 NS_TI_ZVEC_CLAUSES))))) THEN
    ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(MP_TAC o check (fun th -> is_eq(concl th) && type_of(lhs(concl th)) = `:real^2`)) THEN
    VECTOR_ARITH_TAC;
    MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 NS_TI_ZVEC_CLAUSES)))) THEN
    ASM_REWRITE_TAC[];
    VECTOR_ARITH_TAC]);;

print_string "NS_PF_UNFOLD_F0_LOADED\n";;

(* ========================================================================= *)
(* Fragment f1: the window as a finite lattice sum of Psi(k + Y), with       *)
(* Psi(Y) = Phi(Linv(Y - cen)) (NS_PF_UNF_REP, and NS_PF_UNF_REP_BOX on the  *)
(* box abs Y_i <= R), the bounded support of Psi, and the companion          *)
(* NS_PF_UNF_CONT (continuity on the whole plane).                           *)
(* ========================================================================= *)

let NS_PF_UNF_REP = prove
 (`!(Phi:real^2->real^N) (cen:real^2) r (K:real^2->bool) (Y:real^2).
     (!d1 d2 k. abs d1 < &2 * r /\ abs d2 < &2 * r /\ ns_zvec k /\ d1 % ns_vr + d2 % ns_vt = k
                ==> d1 = &0 /\ d2 = &0) /\
     (!z. ~(Phi z = vec 0) ==> abs(z$1) < r /\ abs(z$2) < r) /\
     FINITE K /\ (!k. k IN K ==> ns_zvec k) /\
     (!k. ns_zvec k /\ ~(Phi(ns_pf_unf_inv((k + Y) - cen)) = vec 0) ==> k IN K)
     ==> ns_pf_unf Phi cen r Y = vsum K (\k. Phi(ns_pf_unf_inv((k + Y) - cen)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "inj") (CONJUNCTS_THEN2 (LABEL_TAC "supp")
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "kz") (LABEL_TAC "kin"))))) THEN
  ASM_CASES_TAC
   `?(z:real^2) (k:real^2). abs(z$1) < r /\ abs(z$2) < r /\ ns_zvec k /\
                            Y = cen + z$1 % ns_vr + z$2 % ns_vt + k` THENL
   [FIRST_X_ASSUM(X_CHOOSE_THEN `z:real^2` (X_CHOOSE_THEN `k0:real^2` STRIP_ASSUME_TAC)) THEN
    SUBGOAL_THEN `ns_pf_unf (Phi:real^2->real^N) cen r Y = Phi z` SUBST1_TAC THENL
     [MP_TAC(ISPECL [`Phi:real^2->real^N`; `cen:real^2`; `r:real`; `(z:real^2)$1`; `(z:real^2)$2`;
                     `k0:real^2`; `Y:real^2`] NS_PF_UNF_EQ) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `!k:real^2. k IN K
                 ==> (Phi:real^2->real^N)(ns_pf_unf_inv((k + Y) - cen)) =
                     if k = --k0 then Phi z else vec 0`
    (LABEL_TAC "term") THENL
     [X_GEN_TAC `k:real^2` THEN DISCH_TAC THEN COND_CASES_TAC THENL
       [AP_TERM_TAC THEN
        SUBGOAL_THEN `(k + Y) - cen:real^2 = (z:real^2)$1 % ns_vr + z$2 % ns_vt` SUBST1_TAC THENL
         [ASM_REWRITE_TAC[] THEN VECTOR_ARITH_TAC; REWRITE_TAC[NS_PF_UNF_INV_LIN]];
        ALL_TAC] THEN
      MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      ABBREV_TAC `w = ns_pf_unf_inv((k + Y) - cen)` THEN
      SUBGOAL_THEN `abs((w:real^2)$1) < r /\ abs(w$2) < r` STRIP_ASSUME_TAC THENL
       [USE_THEN "supp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      SUBGOAL_THEN `(w:real^2)$1 % ns_vr + w$2 % ns_vt = (k + Y) - cen` ASSUME_TAC THENL
       [EXPAND_TAC "w" THEN REWRITE_TAC[NS_PF_UNF_LIN_INV]; ALL_TAC] THEN
      MP_TAC(ISPECL [`cen:real^2`; `r:real`; `z:real^2`; `w:real^2`; `k0:real^2`; `--k:real^2`]
        NS_PF_UNF_UNIQ) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 NS_TI_ZVEC_CLAUSES))))) THEN
          USE_THEN "kz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
          UNDISCH_TAC `(w:real^2)$1 % ns_vr + w$2 % ns_vt = (k + Y) - cen` THEN
          UNDISCH_TAC `Y:real^2 = cen + (z:real^2)$1 % ns_vr + z$2 % ns_vt + k0` THEN
          VECTOR_ARITH_TAC];
        STRIP_TAC THEN UNDISCH_TAC `~(k:real^2 = --k0)` THEN
        ASM_REWRITE_TAC[VECTOR_NEG_NEG]];
      ALL_TAC] THEN
    MATCH_MP_TAC EQ_TRANS THEN
    EXISTS_TAC `vsum K (\k:real^2. if k = --k0 then (Phi:real^2->real^N) z else vec 0)` THEN
    CONJ_TAC THENL
     [REWRITE_TAC[VSUM_DELTA] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
      UNDISCH_TAC `~(--k0:real^2 IN K)` THEN REWRITE_TAC[] THEN
      USE_THEN "kin" MATCH_MP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 NS_TI_ZVEC_CLAUSES))))) THEN
        ASM_REWRITE_TAC[];
        SUBGOAL_THEN `(--k0 + Y) - cen:real^2 = (z:real^2)$1 % ns_vr + z$2 % ns_vt` SUBST1_TAC THENL
         [ASM_REWRITE_TAC[] THEN VECTOR_ARITH_TAC; ASM_REWRITE_TAC[NS_PF_UNF_INV_LIN]]];
      MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:real^2` THEN DISCH_TAC THEN BETA_TAC THEN
      CONV_TAC SYM_CONV THEN USE_THEN "term" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pf_unf] THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC SYM_CONV THEN MATCH_MP_TAC VSUM_EQ_0 THEN
  X_GEN_TAC `k:real^2` THEN DISCH_TAC THEN BETA_TAC THEN
  MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
  UNDISCH_TAC
   `~(?(z:real^2) (k:real^2). abs(z$1) < r /\ abs(z$2) < r /\ ns_zvec k /\
                              Y = cen + z$1 % ns_vr + z$2 % ns_vt + k)` THEN
  REWRITE_TAC[] THEN
  MAP_EVERY EXISTS_TAC [`ns_pf_unf_inv((k + Y) - cen)`; `--k:real^2`] THEN
  SUBGOAL_THEN `abs((ns_pf_unf_inv((k + Y) - cen))$1) < r /\ abs((ns_pf_unf_inv((k + Y) - cen))$2) < r`
  STRIP_ASSUME_TAC THENL
   [USE_THEN "supp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 NS_TI_ZVEC_CLAUSES))))) THEN
    USE_THEN "kz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    MP_TAC(SPEC `(k + Y) - cen:real^2` NS_PF_UNF_LIN_INV) THEN VECTOR_ARITH_TAC]);;

let NS_PF_UNF_BOX_FINITE = prove
 (`!B. FINITE {k:real^2 | ns_zvec k /\ abs(k$1) <= B /\ abs(k$2) <= B}`,
  GEN_TAC THEN MATCH_MP_TAC FINITE_SUBSET THEN
  EXISTS_TAC `{v:real^2 | !i. 1 <= i /\ i <= dimindex(:2)
                              ==> v$i IN {x | integer x /\ --B <= x /\ x <= B}}` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC FINITE_CART THEN REWRITE_TAC[IN_ELIM_THM; FINITE_INTSEG];
    REWRITE_TAC[SUBSET; IN_ELIM_THM; DIMINDEX_2; FORALL_2; ns_zvec] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

let NS_PF_UNF_PSI_BOUND = prove
 (`!(Phi:real^2->real^N) (cen:real^2) r.
     (!z. ~(Phi z = vec 0) ==> abs(z$1) < r /\ abs(z$2) < r)
     ==> ?B. !w:real^2. ~(Phi(ns_pf_unf_inv(w - cen)) = vec 0)
                        ==> abs(w$1) <= B /\ abs(w$2) <= B`,
  REPEAT STRIP_TAC THEN
  EXISTS_TAC `abs((cen:real^2)$1) + abs(cen$2) + r + abs ns_bg * r` THEN
  X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `abs((ns_pf_unf_inv(w - cen))$1) < r /\ abs((ns_pf_unf_inv(w - cen))$2) < r`
  MP_TAC THENL [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MP_TAC(SPEC `w - cen:real^2` NS_PF_UNF_LIN_INV) THEN
  ABBREV_TAC `z = ns_pf_unf_inv(w - cen)` THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; NS_PF_UNF_LIN_COMP; VECTOR_SUB_COMPONENT] THEN
  DISCH_THEN STRIP_ASSUME_TAC THEN DISCH_THEN STRIP_ASSUME_TAC THEN
  SUBGOAL_THEN `abs(ns_bg * (z:real^2)$2) <= abs ns_bg * r /\ abs(ns_bg * z$1) <= abs ns_bg * r`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN CONJ_TAC THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN
    REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC]);;

let NS_PF_UNF_REP_BOX = prove
 (`!(Phi:real^2->real^N) (cen:real^2) r B R (Y:real^2).
     (!d1 d2 k. abs d1 < &2 * r /\ abs d2 < &2 * r /\ ns_zvec k /\ d1 % ns_vr + d2 % ns_vt = k
                ==> d1 = &0 /\ d2 = &0) /\
     (!z. ~(Phi z = vec 0) ==> abs(z$1) < r /\ abs(z$2) < r) /\
     (!w. ~(Phi(ns_pf_unf_inv(w - cen)) = vec 0) ==> abs(w$1) <= B /\ abs(w$2) <= B) /\
     abs(Y$1) <= R /\ abs(Y$2) <= R
     ==> ns_pf_unf Phi cen r Y =
         vsum {k:real^2 | ns_zvec k /\ abs(k$1) <= B + R /\ abs(k$2) <= B + R}
              (\k. Phi(ns_pf_unf_inv((k + Y) - cen)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "psi") STRIP_ASSUME_TAC))) THEN
  MATCH_MP_TAC NS_PF_UNF_REP THEN ASM_REWRITE_TAC[NS_PF_UNF_BOX_FINITE] THEN
  REWRITE_TAC[IN_ELIM_THM] THEN CONJ_TAC THENL [SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `k:real^2` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `abs((k + Y:real^2)$1) <= B /\ abs((k + Y:real^2)$2) <= B` MP_TAC THENL
   [USE_THEN "psi" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[VECTOR_ADD_COMPONENT] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_UNF_PSI_CONT = prove
 (`!(Phi:real^2->real^N) (cen:real^2) (k:real^2).
     Phi continuous_on (:real^2)
     ==> (\Y. Phi(ns_pf_unf_inv((k + Y) - cen))) continuous_on (:real^2)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\Y:real^2. (Phi:real^2->real^N)(ns_pf_unf_inv((k + Y) - cen))) =
                Phi o ns_pf_unf_inv o (\Y. (k + Y) - cen)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [SIMP_TAC[CONTINUOUS_ON_SUB; CONTINUOUS_ON_ADD; CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
      MESON_TAC[LINEAR_CONTINUOUS_ON; NS_PF_UNF_INV_LINEAR]];
    ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]]);;

let NS_PF_UNF_CONT = prove
 (`!(Phi:real^2->real^N) (cen:real^2) r.
     &0 < r /\
     (!d1 d2 k. abs d1 < &2 * r /\ abs d2 < &2 * r /\ ns_zvec k /\ d1 % ns_vr + d2 % ns_vt = k
                ==> d1 = &0 /\ d2 = &0) /\
     Phi continuous_on (:real^2) /\
     (!z. ~(Phi z = vec 0) ==> abs(z$1) < r /\ abs(z$2) < r)
     ==> ns_pf_unf Phi cen r continuous_on (:real^2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Phi:real^2->real^N`; `cen:real^2`; `r:real`] NS_PF_UNF_PSI_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `B:real`)] THEN
  MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN
  X_GEN_TAC `Y0:real^2` THEN DISCH_THEN(K ALL_TAC) THEN
  ABBREV_TAC `R = abs((Y0:real^2)$1) + abs(Y0$2) + &1` THEN
  MATCH_MP_TAC CONTINUOUS_TRANSFORM_WITHIN_OPEN THEN
  MAP_EVERY EXISTS_TAC
   [`\Y:real^2. vsum {k:real^2 | ns_zvec k /\ abs(k$1) <= B + R /\ abs(k$2) <= B + R}
                     (\k. (Phi:real^2->real^N)(ns_pf_unf_inv((k + Y) - cen)))`;
    `interval(--(R % vec 1),R % vec 1):real^2->bool`] THEN
  REWRITE_TAC[OPEN_INTERVAL] THEN REPEAT CONJ_TAC THENL
   [REWRITE_TAC[IN_INTERVAL; DIMINDEX_2; FORALL_2; VECTOR_NEG_COMPONENT;
                VECTOR_MUL_COMPONENT; VEC_COMPONENT] THEN
    EXPAND_TAC "R" THEN REAL_ARITH_TAC;
    X_GEN_TAC `Y:real^2` THEN BETA_TAC THEN
    REWRITE_TAC[IN_INTERVAL; DIMINDEX_2; FORALL_2; VECTOR_NEG_COMPONENT;
                VECTOR_MUL_COMPONENT; VEC_COMPONENT; REAL_MUL_RID] THEN
    STRIP_TAC THEN CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_PF_UNF_REP_BOX THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC CONTINUOUS_VSUM THEN REWRITE_TAC[NS_PF_UNF_BOX_FINITE] THEN
    X_GEN_TAC `k:real^2` THEN DISCH_THEN(K ALL_TAC) THEN BETA_TAC THEN
    MP_TAC(ISPECL [`Phi:real^2->real^N`; `cen:real^2`; `k:real^2`] NS_PF_UNF_PSI_CONT) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV]]);;

print_string "NS_PF_UNFOLD_F1_LOADED\n";;

(* ========================================================================= *)
(* Fragment f2: periodization.  For a continuous g with support in the box   *)
(* abs w_i <= B and a finite set K of lattice vectors containing the box     *)
(* abs k_i <= B + 1, the integral over [0,1]^2 of the lattice sum of         *)
(* g(k + Y) is the integral of g over the plane (NS_PF_UNF_PERIODIZE): the   *)
(* translated cells [k, k + 1] cover the plane, and off the negligible grid  *)
(* of points with an integer coordinate each point lies in exactly one.      *)
(* ========================================================================= *)

let NS_PF_UNF_GRID_NEGLIGIBLE = prove
 (`negligible {Y:real^2 | integer(Y$1) \/ integer(Y$2)}`,
  SUBGOAL_THEN
   `{Y:real^2 | integer(Y$1) \/ integer(Y$2)} =
    UNIONS (IMAGE (\c. {Y:real^2 | Y$1 = c}) integer) UNION
    UNIONS (IMAGE (\c. {Y:real^2 | Y$2 = c}) integer)`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_UNION; IN_UNIONS; EXISTS_IN_IMAGE; IN_ELIM_THM] THEN
    REWRITE_TAC[IN] THEN MESON_TAC[];
    REWRITE_TAC[NEGLIGIBLE_UNION_EQ] THEN CONJ_TAC THEN
    MATCH_MP_TAC NEGLIGIBLE_COUNTABLE_UNIONS_GEN THEN
    SIMP_TAC[COUNTABLE_IMAGE; COUNTABLE_INTEGER; FORALL_IN_IMAGE;
             NEGLIGIBLE_STANDARD_HYPERPLANE]]);;

let NS_PF_UNF_FLOOR_CELL1 = prove
 (`!y a. integer a /\ ~integer y ==> (a <= y /\ y <= a + &1 <=> a = floor y)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(y = a + &1)` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `~integer y` THEN ASM_SIMP_TAC[INTEGER_CLOSED]; ALL_TAC] THEN
  CONV_TAC(RAND_CONV SYM_CONV) THEN REWRITE_TAC[GSYM FLOOR_UNIQUE] THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_UNF_CELL = prove
 (`!(Y:real^2) (k:real^2).
     ns_zvec k /\ ~integer(Y$1) /\ ~integer(Y$2)
     ==> (Y IN interval[k,k + vec 1] <=> k = vector[floor(Y$1); floor(Y$2)])`,
  REWRITE_TAC[ns_zvec] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[IN_INTERVAL; DIMINDEX_2; FORALL_2; VECTOR_ADD_COMPONENT; VEC_COMPONENT;
              CART_EQ; VECTOR_2] THEN
  ASM_SIMP_TAC[NS_PF_UNF_FLOOR_CELL1]);;

let NS_PF_UNF_SPIKE = prove
 (`!(g:real^2->real^N) (K:real^2->bool) B (Y:real^2).
     (!w. ~(g w = vec 0) ==> abs(w$1) <= B /\ abs(w$2) <= B) /\
     (!k. k IN K ==> ns_zvec k) /\
     (!k. ns_zvec k /\ abs(k$1) <= B + &1 /\ abs(k$2) <= B + &1 ==> k IN K) /\
     ~integer(Y$1) /\ ~integer(Y$2)
     ==> vsum K (\k. if Y IN interval[k,k + vec 1] then g Y else vec 0) = g Y`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "gsupp") (CONJUNCTS_THEN2 (LABEL_TAC "kz")
    (CONJUNCTS_THEN2 (LABEL_TAC "kin") STRIP_ASSUME_TAC))) THEN
  ASM_CASES_TAC `(g:real^2->real^N) Y = vec 0` THENL
   [ASM_REWRITE_TAC[COND_ID; VSUM_0]; ALL_TAC] THEN
  MATCH_MP_TAC EQ_TRANS THEN
  EXISTS_TAC `vsum K (\k:real^2. if k = vector[floor((Y:real^2)$1); floor(Y$2)]
                                 then (g:real^2->real^N) Y else vec 0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:real^2` THEN DISCH_TAC THEN BETA_TAC THEN
    MP_TAC(ISPECL [`Y:real^2`; `k:real^2`] NS_PF_UNF_CELL) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN USE_THEN "kz" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[]];
    REWRITE_TAC[VSUM_DELTA] THEN COND_CASES_TAC THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `~(vector[floor((Y:real^2)$1); floor(Y$2)]:real^2 IN K)` THEN
    REWRITE_TAC[] THEN USE_THEN "kin" MATCH_MP_TAC THEN
    REWRITE_TAC[ns_zvec; VECTOR_2; FLOOR] THEN
    SUBGOAL_THEN `abs((Y:real^2)$1) <= B /\ abs(Y$2) <= B` MP_TAC THENL
     [USE_THEN "gsupp" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    MP_TAC(SPEC `(Y:real^2)$1` FLOOR) THEN MP_TAC(SPEC `(Y:real^2)$2` FLOOR) THEN
    REAL_ARITH_TAC]);;

let NS_PF_UNF_PERIODIZE = prove
 (`!(g:real^2->real^N) (K:real^2->bool) B.
     g continuous_on (:real^2) /\
     (!w. ~(g w = vec 0) ==> abs(w$1) <= B /\ abs(w$2) <= B) /\
     FINITE K /\ (!k. k IN K ==> ns_zvec k) /\
     (!k. ns_zvec k /\ abs(k$1) <= B + &1 /\ abs(k$2) <= B + &1 ==> k IN K)
     ==> integral (interval[vec 0,vec 1]) (\Y. vsum K (\k. g(k + Y))) =
         integral (:real^2) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!k:real^2. (\Y. (g:real^2->real^N)(k + Y)) integrable_on interval[vec 0,vec 1]`
  ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[INTEGRABLE_TRANSLATION; GSYM INTERVAL_TRANSLATION] THEN
    MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`\(k:real^2) (Y:real^2). (g:real^2->real^N)(k + Y)`;
                           `interval[vec 0:real^2,vec 1]`; `K:real^2->bool`] INTEGRAL_VSUM)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[INTEGRAL_TRANSLATION; GSYM INTERVAL_TRANSLATION; VECTOR_ADD_RID] THEN
  TRANS_TAC EQ_TRANS
   `vsum K (\k:real^2. integral (:real^2)
              (\Y. if Y IN interval[k,k + vec 1] then (g:real^2->real^N) Y else vec 0))` THEN
  CONJ_TAC THENL [REWRITE_TAC[INTEGRAL_RESTRICT_UNIV]; ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL
   [`\(k:real^2) (Y:real^2). if Y IN interval[k,k + vec 1] then (g:real^2->real^N) Y else vec 0`;
    `(:real^2)`; `K:real^2->bool`] INTEGRAL_VSUM)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[INTEGRABLE_RESTRICT_UNIV] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
    DISCH_THEN(SUBST1_TAC o SYM)] THEN
  MATCH_MP_TAC INTEGRAL_SPIKE THEN
  EXISTS_TAC `{Y:real^2 | integer(Y$1) \/ integer(Y$2)}` THEN
  REWRITE_TAC[NS_PF_UNF_GRID_NEGLIGIBLE; IN_DIFF; IN_UNIV; IN_ELIM_THM; DE_MORGAN_THM] THEN
  X_GEN_TAC `Y:real^2` THEN STRIP_TAC THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC NS_PF_UNF_SPIKE THEN EXISTS_TAC `B:real` THEN ASM_REWRITE_TAC[]);;

print_string "NS_PF_UNFOLD_F2_LOADED\n";;

(* ========================================================================= *)
(* Fragment f3: the change of variables (translation by cen, then the        *)
(* linear map z -> z1 vr + z2 vt with determinant 1 + bg^2) and the theorem  *)
(* NS_PF_UNFOLD.                                                             *)
(* ========================================================================= *)

let NS_PF_UNF_CHANGE = prove
 (`!(Phi:real^2->real^N) (cen:real^2) r.
     Phi continuous_on (:real^2) /\
     (!z. ~(Phi z = vec 0) ==> abs(z$1) < r /\ abs(z$2) < r)
     ==> integral (:real^2) (\Y. Phi(ns_pf_unf_inv(Y - cen))) =
         (&1 + ns_bg pow 2) % integral (interval[--(r % vec 1),r % vec 1]) Phi`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "supp")) THEN
  SUBGOAL_THEN
   `(\x:real^2. if x IN interval[--(r % vec 1),r % vec 1] then (Phi:real^2->real^N) x
                else vec 0) = Phi`
  ASSUME_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^2` THEN
    COND_CASES_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC(TAUT `(~p ==> F) ==> p`) THEN DISCH_TAC THEN
    SUBGOAL_THEN `abs((x:real^2)$1) < r /\ abs(x$2) < r` MP_TAC THENL
     [USE_THEN "supp" MATCH_MP_TAC THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    UNDISCH_TAC `~(x IN interval[--(r % vec 1),r % vec 1:real^2])` THEN
    REWRITE_TAC[IN_INTERVAL; DIMINDEX_2; FORALL_2; VECTOR_NEG_COMPONENT;
                VECTOR_MUL_COMPONENT; VEC_COMPONENT; REAL_MUL_RID] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(Phi:real^2->real^N) absolutely_integrable_on (:real^2)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Phi:real^2->real^N`; `interval[--(r % vec 1),r % vec 1]:real^2->bool`]
      ABSOLUTELY_INTEGRABLE_RESTRICT_UNIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    MATCH_MP_TAC ABSOLUTELY_INTEGRABLE_CONTINUOUS THEN
    ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `integral (interval[--(r % vec 1),r % vec 1]) (Phi:real^2->real^N) = integral (:real^2) Phi`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`Phi:real^2->real^N`; `interval[--(r % vec 1),r % vec 1]:real^2->bool`]
      INTEGRAL_RESTRICT_UNIV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(ACCEPT_TAC o SYM);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `integral (:real^2) (\Y. (Phi:real^2->real^N)(ns_pf_unf_inv(Y - cen))) =
    integral (:real^2) (\Y. Phi(ns_pf_unf_inv Y))`
  SUBST1_TAC THENL
   [MP_TAC(ISPECL [`\Y:real^2. (Phi:real^2->real^N)(ns_pf_unf_inv(Y - cen))`; `(:real^2)`;
                   `cen:real^2`] INTEGRAL_TRANSLATION) THEN
    REWRITE_TAC[VECTOR_ADD_SUB] THEN
    SUBGOAL_THEN `IMAGE (\x:real^2. cen + x) (:real^2) = (:real^2)` SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN X_GEN_TAC `y:real^2` THEN
      EXISTS_TAC `y - cen:real^2` THEN VECTOR_ARITH_TAC;
      DISCH_THEN(ACCEPT_TAC o SYM)];
    ALL_TAC] THEN
  SUBGOAL_THEN `IMAGE (\z:real^2. z$1 % ns_vr + z$2 % ns_vt) (:real^2) = (:real^2)` ASSUME_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_IMAGE; IN_UNIV] THEN X_GEN_TAC `y:real^2` THEN
    EXISTS_TAC `ns_pf_unf_inv y` THEN REWRITE_TAC[NS_PF_UNF_LIN_INV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\Y:real^2. (Phi:real^2->real^N)(ns_pf_unf_inv Y)`;
                 `\z:real^2. z$1 % ns_vr + z$2 % ns_vt`; `(:real^2)`]
    INTEGRAL_CHANGE_OF_VARIABLES_LINEAR) THEN
  ASM_REWRITE_TAC[NS_PF_UNF_LIN_LINEAR; NS_PF_UNF_LIN_DET; o_DEF; NS_PF_UNF_INV_LIN; ETA_AX] THEN
  DISCH_THEN SUBST1_TAC THEN
  MP_TAC NS_PF_UNF_DEN THEN SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`]);;

(* Torus unfolding of window integrals (explicit Prop 7.5, (7.27)).         *)
let NS_PF_UNFOLD = prove
 (`!(Phi:real^2->real^N) (cen:real^2) r d.
     &0 < r /\
     (!d1 d2 k. abs d1 < &2 * r /\ abs d2 < &2 * r /\ ns_zvec k /\ d1 % ns_vr + d2 % ns_vt = k
                ==> d1 = &0 /\ d2 = &0) /\
     Phi continuous_on (:real^2) /\
     (!z. ~(Phi z = vec 0) ==> abs(z$1) < r /\ abs(z$2) < r)
     ==> integral (interval[vec 0,vec 1]) (\H. ns_pf_unf Phi cen r (ns_Jpow d H)) =
         (&1 + ns_bg pow 2) % integral (interval[--(r % vec 1),r % vec 1]) Phi`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`Phi:real^2->real^N`; `cen:real^2`; `r:real`] NS_PF_UNF_PSI_BOUND) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `B:real`)] THEN
  MP_TAC(ISPECL [`ns_pf_unf (Phi:real^2->real^N) cen r`; `d:num`] (CONJUNCT1 NS_LEMMA_6_2)) THEN
  ANTS_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_UNF_CONT THEN ASM_REWRITE_TAC[];
      MESON_TAC[NS_PF_UNF_PERIODIC]];
    DISCH_THEN SUBST1_TAC] THEN
  TRANS_TAC EQ_TRANS
   `integral (interval[vec 0,vec 1])
      (\Y:real^2. vsum {k:real^2 | ns_zvec k /\ abs(k$1) <= B + &1 /\ abs(k$2) <= B + &1}
                       (\k. (Phi:real^2->real^N)(ns_pf_unf_inv((k + Y) - cen))))` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `Y:real^2` THEN BETA_TAC THEN
    REWRITE_TAC[IN_INTERVAL; DIMINDEX_2; FORALL_2; VEC_COMPONENT] THEN STRIP_TAC THEN
    MATCH_MP_TAC NS_PF_UNF_REP_BOX THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\Y:real^2. (Phi:real^2->real^N)(ns_pf_unf_inv(Y - cen))`;
                 `{k:real^2 | ns_zvec k /\ abs(k$1) <= B + &1 /\ abs(k$2) <= B + &1}`;
                 `B:real`] NS_PF_UNF_PERIODIZE) THEN
  ANTS_TAC THENL
   [REWRITE_TAC[NS_PF_UNF_BOX_FINITE; IN_ELIM_THM] THEN ASM_REWRITE_TAC[] THEN
    SIMP_TAC[] THEN
    MP_TAC(ISPECL [`Phi:real^2->real^N`; `cen:real^2`; `vec 0:real^2`] NS_PF_UNF_PSI_CONT) THEN
    ASM_REWRITE_TAC[VECTOR_ADD_LID];
    BETA_TAC THEN DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC NS_PF_UNF_CHANGE THEN ASM_REWRITE_TAC[]);;

print_string "NS_PF_UNFOLD_LOADED\n";;

