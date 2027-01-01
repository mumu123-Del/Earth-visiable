(* ========================================================================= *)
(* File ns_t46_p410col.ml: the uniform analytic collar of the natural        *)
(* Appendix B profile, NS_T46P410B_COLLAR_REP (used through                  *)
(* ns_t46_p410colconn.ml in the proof of NS_T46P410_B3B6; paper Corollary    *)
(* B.6 and the collar part of Prop B.2).                                     *)
(*                                                                           *)
(* Route.  A class p410col_S of maps real^2 -> real^1 (an inductive         *)
(* definition) contains the reparametrised composites f(Lam g(X), eta) of   *)
(* the maps with a holomorphic collar on the Y-strip [0, 4.1], smooth       *)
(* functions of X alone, functions of eta alone with a holomorphic          *)
(* extension, and is closed under sums, products, the weighted radial       *)
(* averages int_0^1 s^k a(sX, eta) ds and equality on the open box W.       *)
(* Three rule inductions show that every member is smooth on W, has an      *)
(* order-0 extension (a jointly continuous family on [0,Xan] x O,           *)
(* holomorphic in the parameter, of the ns_p55_l51 kind p51_fcont), and     *)
(* that the class is closed under the radial derivative.  Hence every       *)
(* radial derivative of every member has such an extension (this replaces  *)
(* the explicit Faa di Bruno and Leibniz formulas), and compactness of a    *)
(* closed neighbourhood p51_cdom r of [-1,1] gives the uniform bounds.      *)
(* The profile, the transverse velocity, the pressure Pi0 + X A_X(F^2) and  *)
(* V0/X are members; the axis amplitude phi_s is extended by the complex    *)
(* ray primitive of zeta (adapted from ns_t46_p410a.ml, see fragment f3).   *)
(*                                                                           *)
(* Fragment f0: header, definitions, list identities.                       *)
(* ========================================================================= *)

needs "src/ns_t46_p410_base.ml";;
needs "src/ns_p55_l51.ml";;
needs "src/ns_t46_p410d.ml";;
needs "src/ns_jet_bounds.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* The order-j radial extension: a family on [0,B] x O (jointly continuous,  *)
(* holomorphic in z) whose real values are the j-th radial derivative.      *)
(* ------------------------------------------------------------------------- *)

let p410col_xc = new_definition
 `p410col_xc B (O:complex->bool) j (f:real^2->real^1) <=>
    ?Fm:real^1->complex->complex.
      p51_fcont B O Fm /\
      !X eta. &0 <= X /\ X <= B /\ abs eta < &1
              ==> Fm (lift X) (Cx eta) =
                  Cx(drop(iterated_partial (REPLICATE j 1) f (vector[X; eta])))`;;

(* The maps of (Y, eta) with a collar on the Y-strip [0, 4.1]: smooth on V  *)
(* and every mixed derivative has a family on [0, 4.1] x O.                  *)
let p410col_H = new_definition
 `p410col_H (V:real^2->bool) (O:complex->bool) (f:real^2->real^1) <=>
    smooth_map_on V f /\
    !l. ALL (\i. i = 1 \/ i = 2) l
        ==> ?Fm:real^1->complex->complex.
              p51_fcont (&41 / &10) O Fm /\
              !Y eta. &0 <= Y /\ Y <= &41 / &10 /\ abs eta < &1
                      ==> Fm (lift Y) (Cx eta) = Cx(drop(iterated_partial l f (vector[Y; eta])))`;;

(* The class (parameters Lam, g, V, W, O).                                   *)
let p410col_S_RULES, p410col_S_INDUCT, p410col_S_CASES = new_inductive_definition
 `(!f:real^2->real^1. p410col_H V O f
       ==> p410col_S Lam (g:real->real) V (W:real^2->bool) (O:complex->bool)
                     (\w:real^2. f(vector[Lam * g(w$1); w$2]))) /\
  (!cc:real^1->real^1. smooth_map_on (:real^1) cc
       ==> p410col_S Lam g V W O (\w:real^2. cc(lift(w$1)))) /\
  (!(p:real->real) (P:complex->complex) (Q:real^1->bool).
       P holomorphic_on O /\ (!eta. abs eta < &1 ==> P(Cx eta) = Cx(p eta)) /\
       open Q /\ (!w:real^2. w IN W ==> lift(w$2) IN Q) /\ smooth_map_on Q (lift o p o drop)
       ==> p410col_S Lam g V W O (\w:real^2. lift(p(w$2)))) /\
  (!a b:real^2->real^1. p410col_S Lam g V W O a /\ p410col_S Lam g V W O b
       ==> p410col_S Lam g V W O (\w:real^2. a w + b w)) /\
  (!a b:real^2->real^1. p410col_S Lam g V W O a /\ p410col_S Lam g V W O b
       ==> p410col_S Lam g V W O (\w:real^2. drop(a w) % b w)) /\
  (!k (a:real^2->real^1). p410col_S Lam g V W O a
       ==> p410col_S Lam g V W O
             (\w:real^2. lift(real_integral (real_interval[&0,&1])
                                (\s. s pow k * ns_pv a (s * w$1) (w$2))))) /\
  (!a b:real^2->real^1. p410col_S Lam g V W O a /\ (!w:real^2. w IN W ==> a w = b w)
       ==> p410col_S Lam g V W O b)`;;

(* The standing assumptions of the class lemmas.                             *)
let p410col_setup = new_definition
 `p410col_setup Lam (g:real->real) (V:real^2->bool) (W:real^2->bool) (O:complex->bool) Xan <=>
    open V /\ open W /\ open O /\ &0 < Xan /\
    smooth_map_on (:real^1) (lift o g o drop) /\
    (!w:real^2. w IN W ==> vector[Lam * g(w$1); w$2]:real^2 IN V) /\
    ns_bp_star W /\
    (!X eta. &0 <= X /\ X <= Xan /\ abs eta < &1 ==> vector[X; eta]:real^2 IN W) /\
    (!X. &0 <= X /\ X <= Xan ==> &0 <= Lam * g X /\ Lam * g X <= &41 / &10) /\
    (!eta. abs eta < &1 ==> Cx eta IN O)`;;

(* ------------------------------------------------------------------------- *)
(* Radial derivatives: the (j+1)-th is the j-th of the first.                *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410COL_REPLICATE_SUC = prove
 (`!j (f:real^2->real^1).
     iterated_partial (REPLICATE (SUC j) 1) f =
     iterated_partial (REPLICATE j 1) (partial_derivative 1 f)`,
  INDUCT_TAC THENL [REWRITE_TAC[REPLICATE; iterated_partial]; ALL_TAC] THEN
  GEN_TAC THEN ONCE_REWRITE_TAC[REPLICATE] THEN ONCE_REWRITE_TAC[iterated_partial] THEN
  ASM_REWRITE_TAC[]);;

let NS_T46P410COL_XC_SUC = prove
 (`!B (O:complex->bool) j (f:real^2->real^1).
     p410col_xc B O (SUC j) f <=> p410col_xc B O j (partial_derivative 1 f)`,
  REWRITE_TAC[p410col_xc; NS_T46P410COL_REPLICATE_SUC]);;

(* ========================================================================= *)
(* Fragment f1: real partial derivatives of the generators of the class:    *)
(* maps of X alone, maps of eta alone, and composites with the radial       *)
(* reparametrisation phi(X, eta) = (Lam g(X), eta).                          *)
(* ========================================================================= *)

let NS_T46P410COL_BASIS1_LIFT = prove
 (`basis 1:real^1 = lift(&1)`,
  REWRITE_TAC[GSYM DROP_EQ; LIFT_DROP; drop] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_1; ARITH]);;

(* Maps of X alone.                                                          *)
let NS_T46P410COL_PD_XONLY = prove
 (`!(cc:real^1->real^1) (w:real^2).
     cc differentiable (at (lift(w$1)))
     ==> partial_derivative 1 (\v:real^2. cc(lift(v$1))) w = partial_derivative 1 cc (lift(w$1)) /\
         partial_derivative 2 (\v:real^2. cc(lift(v$1))) w = vec 0`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\v:real^2. (cc:real^1->real^1)(lift(v$1))) = cc o (\v:real^2. lift(v$1))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. partial_derivative i ((cc:real^1->real^1) o (\v:real^2. lift(v$1))) w =
        frechet_derivative cc (at (lift(w$1))) (lift((basis i:real^2)$1))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`i:num`; `\v:real^2. lift(v$1)`; `cc:real^1->real^1`; `w:real^2`]
                  PARTIAL_DERIVATIVE_CHAIN) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[DIFFERENTIABLE_LINEAR; LINEAR_LIFT_COMPONENT]; DISCH_THEN SUBST1_TAC] THEN
    SIMP_TAC[PARTIAL_DERIVATIVE_LINEAR; LINEAR_LIFT_COMPONENT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN CONJ_TAC THENL
   [REWRITE_TAC[partial_derivative; NS_T46P410COL_BASIS1_LIFT];
    REWRITE_TAC[LIFT_NUM] THEN
    MATCH_MP_TAC(ISPEC `frechet_derivative (cc:real^1->real^1) (at (lift((w:real^2)$1)))` LINEAR_0) THEN
    MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[]]);;

(* Maps of eta alone.                                                        *)
let NS_T46P410COL_PD_EONLY = prove
 (`!(pp:real^1->real^1) (w:real^2).
     pp differentiable (at (lift(w$2)))
     ==> partial_derivative 1 (\v:real^2. pp(lift(v$2))) w = vec 0 /\
         partial_derivative 2 (\v:real^2. pp(lift(v$2))) w = partial_derivative 1 pp (lift(w$2))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\v:real^2. (pp:real^1->real^1)(lift(v$2))) = pp o (\v:real^2. lift(v$2))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. partial_derivative i ((pp:real^1->real^1) o (\v:real^2. lift(v$2))) w =
        frechet_derivative pp (at (lift(w$2))) (lift((basis i:real^2)$2))`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`i:num`; `\v:real^2. lift(v$2)`; `pp:real^1->real^1`; `w:real^2`]
                  PARTIAL_DERIVATIVE_CHAIN) THEN
    ANTS_TAC THENL
     [ASM_SIMP_TAC[DIFFERENTIABLE_LINEAR; LINEAR_LIFT_COMPONENT]; DISCH_THEN SUBST1_TAC] THEN
    SIMP_TAC[PARTIAL_DERIVATIVE_LINEAR; LINEAR_LIFT_COMPONENT];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN SIMP_TAC[BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN CONJ_TAC THENL
   [REWRITE_TAC[LIFT_NUM] THEN
    MATCH_MP_TAC(ISPEC `frechet_derivative (pp:real^1->real^1) (at (lift((w:real^2)$2)))` LINEAR_0) THEN
    MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[partial_derivative; NS_T46P410COL_BASIS1_LIFT]]);;

(* The reparametrisation phi(w) = (Lam g(w$1), w$2).                          *)
let NS_T46P410COL_PHI_SMOOTH = prove
 (`!(g:real->real) Lam. smooth_map_on (:real^1) (lift o g o drop)
     ==> smooth_map_on (:real^2) (\v:real^2. vector[Lam * g(v$1); v$2]:real^2)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`(:real^2)`; `\v:real^2. vector[Lam * g(v$1); v$2]:real^2`]
                SMOOTH_MAP_ON_COMPONENTWISE) THEN
  REWRITE_TAC[OPEN_UNIV] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIMINDEX_2; FORALL_2; VECTOR_2] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410_SL_MUL THEN REWRITE_TAC[OPEN_UNIV; NS_T46P410_SL_CONST] THEN
    MP_TAC(ISPECL [`(:real^2)`; `(:real^1)`; `\v:real^2. lift(v$1)`; `g:real->real`]
                  SMOOTH_MAP_ON_LIFT_COMPOSE_1D) THEN
    ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV; LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN
    SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE; OPEN_UNIV];
    SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE; OPEN_UNIV]]);;

let NS_T46P410COL_PHI_DIFF = prove
 (`!(g:real->real) Lam (w:real^2). smooth_map_on (:real^1) (lift o g o drop)
     ==> (\v:real^2. vector[Lam * g(v$1); v$2]:real^2) differentiable (at w)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
  EXISTS_TAC `(:real^2)` THEN ASM_SIMP_TAC[OPEN_UNIV; IN_UNIV; NS_T46P410COL_PHI_SMOOTH]);;

let NS_T46P410COL_PHI_PARTIAL = prove
 (`!(g:real->real) Lam (w:real^2).
     smooth_map_on (:real^1) (lift o g o drop)
     ==> partial_derivative 1 (\v:real^2. vector[Lam * g(v$1); v$2]:real^2) w =
         (Lam * drop(partial_derivative 1 (lift o g o drop) (lift(w$1)))) % basis 1 /\
         partial_derivative 2 (\v:real^2. vector[Lam * g(v$1); v$2]:real^2) w = basis 2`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\v:real^2. vector[Lam * g(v$1); v$2]:real^2) differentiable (at w)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410COL_PHI_DIFF THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ABBREV_TAC `gg = (lift o (g:real->real) o drop)` THEN
  SUBGOAL_THEN `(gg:real^1->real^1) differentiable (at (lift((w:real^2)$1)))` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^1)` THEN
    ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. lift((partial_derivative i (\v:real^2. vector[Lam * g(v$1); v$2]:real^2) w)$1) =
        Lam % partial_derivative i (\v:real^2. (gg:real^1->real^1)(lift(v$1))) w /\
        lift((partial_derivative i (\v:real^2. vector[Lam * g(v$1); v$2]:real^2) w)$2) =
        lift((basis i:real^2)$2)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`i:num`; `1`; `\v:real^2. vector[Lam * g(v$1); v$2]:real^2`; `w:real^2`]
                  PARTIAL_DERIVATIVE_COMPONENT) THEN
    MP_TAC(ISPECL [`i:num`; `2`; `\v:real^2. vector[Lam * g(v$1); v$2]:real^2`; `w:real^2`]
                  PARTIAL_DERIVATIVE_COMPONENT) THEN
    ASM_REWRITE_TAC[VECTOR_2] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN CONJ_TAC THENL
     [SUBGOAL_THEN `(\v:real^2. lift(Lam * (g:real->real)(v$1))) =
                    (\v. Lam % (gg:real^1->real^1)(lift(v$1)))` SUBST1_TAC THENL
       [EXPAND_TAC "gg" THEN REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP; LIFT_CMUL]; ALL_TAC] THEN
      MATCH_MP_TAC PARTIAL_DERIVATIVE_CMUL THEN
      SUBGOAL_THEN `(\v:real^2. (gg:real^1->real^1)(lift(v$1))) = gg o (\v:real^2. lift(v$1))`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN
      ASM_SIMP_TAC[DIFFERENTIABLE_LINEAR; LINEAR_LIFT_COMPONENT];
      SIMP_TAC[PARTIAL_DERIVATIVE_LINEAR; LINEAR_LIFT_COMPONENT]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`gg:real^1->real^1`; `w:real^2`] NS_T46P410COL_PD_XONLY) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2] THEN
  ONCE_REWRITE_TAC[GSYM LIFT_EQ] THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[VECTOR_MUL_COMPONENT; BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN
  REWRITE_TAC[REAL_MUL_RZERO; REAL_MUL_RID] THEN
  REWRITE_TAC[LIFT_CMUL; LIFT_DROP; LIFT_NUM; VECTOR_MUL_RZERO]);;

(* Composites with phi: the chain rule.                                      *)
let NS_T46P410COL_PD_COMP = prove
 (`!(f:real^2->real^1) (g:real->real) Lam (w:real^2).
     smooth_map_on (:real^1) (lift o g o drop) /\
     f differentiable (at (vector[Lam * g(w$1); w$2]))
     ==> partial_derivative 1 (\v:real^2. f(vector[Lam * g(v$1); v$2])) w =
         (Lam * drop(partial_derivative 1 (lift o g o drop) (lift(w$1)))) %
         partial_derivative 1 f (vector[Lam * g(w$1); w$2]) /\
         partial_derivative 2 (\v:real^2. f(vector[Lam * g(v$1); v$2])) w =
         partial_derivative 2 f (vector[Lam * g(w$1); w$2])`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(\v:real^2. (f:real^2->real^1)(vector[Lam * g(v$1); v$2])) =
                f o (\v:real^2. vector[Lam * g(v$1); v$2]:real^2)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!i. partial_derivative i ((f:real^2->real^1) o (\v:real^2. vector[Lam * g(v$1); v$2]:real^2)) w =
        frechet_derivative f (at (vector[Lam * g(w$1); w$2]))
          (partial_derivative i (\v:real^2. vector[Lam * g(v$1); v$2]:real^2) w)`
  ASSUME_TAC THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`i:num`; `\v:real^2. vector[Lam * g(v$1); v$2]:real^2`; `f:real^2->real^1`;
                   `w:real^2`] PARTIAL_DERIVATIVE_CHAIN) THEN
    ASM_SIMP_TAC[NS_T46P410COL_PHI_DIFF];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`g:real->real`; `Lam:real`; `w:real^2`] NS_T46P410COL_PHI_PARTIAL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN
  REWRITE_TAC[partial_derivative] THEN
  MATCH_MP_TAC LINEAR_CMUL THEN MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Fragment f2: the rules of the class in pointwise form, and the three rule *)
(* inductions (smoothness on W, order-0 extensions, closure under the       *)
(* radial derivative), hence extensions of every radial derivative.         *)
(* ========================================================================= *)

let NS_T46P410COL_S_RULE_EQ = prove
 (`!Lam (g:real->real) V W (O:complex->bool) (a:real^2->real^1) b.
     p410col_S Lam g V W O a /\ (!w:real^2. w IN W ==> b w = a w) ==> p410col_S Lam g V W O b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Lam:real`; `g:real->real`; `V:real^2->bool`; `W:real^2->bool`; `O:complex->bool`]
               p410col_S_RULES) THEN
  DISCH_THEN(MATCH_MP_TAC o last o CONJUNCTS) THEN
  EXISTS_TAC `a:real^2->real^1` THEN ASM_SIMP_TAC[]);;

let NS_T46P410COL_S_COMP = prove
 (`!Lam (g:real->real) V W (O:complex->bool) (f:real^2->real^1) b.
     p410col_H V O f /\ (!w:real^2. w IN W ==> b w = f(vector[Lam * g(w$1); w$2]))
     ==> p410col_S Lam g V W O b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_T46P410COL_S_RULE_EQ THEN
  EXISTS_TAC `\w:real^2. (f:real^2->real^1)(vector[Lam * g(w$1); w$2])` THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL [`Lam:real`; `g:real->real`; `V:real^2->bool`; `W:real^2->bool`; `O:complex->bool`]
               p410col_S_RULES) THEN
  DISCH_THEN(MATCH_MP_TAC o el 0 o CONJUNCTS) THEN ASM_REWRITE_TAC[]);;

let NS_T46P410COL_S_X = prove
 (`!Lam (g:real->real) V W (O:complex->bool) (cc:real^1->real^1) (b:real^2->real^1).
     smooth_map_on (:real^1) cc /\ (!w:real^2. w IN W ==> b w = cc(lift(w$1)))
     ==> p410col_S Lam g V W O b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_T46P410COL_S_RULE_EQ THEN
  EXISTS_TAC `\w:real^2. (cc:real^1->real^1)(lift(w$1))` THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL [`Lam:real`; `g:real->real`; `V:real^2->bool`; `W:real^2->bool`; `O:complex->bool`]
               p410col_S_RULES) THEN
  DISCH_THEN(MATCH_MP_TAC o el 1 o CONJUNCTS) THEN ASM_REWRITE_TAC[]);;

let NS_T46P410COL_S_E = prove
 (`!Lam (g:real->real) V W (O:complex->bool) (p:real->real) (P:complex->complex)
    (Q:real^1->bool) (b:real^2->real^1).
     P holomorphic_on O /\ (!eta. abs eta < &1 ==> P(Cx eta) = Cx(p eta)) /\
     open Q /\ (!w:real^2. w IN W ==> lift(w$2) IN Q) /\ smooth_map_on Q (lift o p o drop) /\
     (!w:real^2. w IN W ==> b w = lift(p(w$2)))
     ==> p410col_S Lam g V W O b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_T46P410COL_S_RULE_EQ THEN
  EXISTS_TAC `\w:real^2. lift((p:real->real)(w$2))` THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL [`Lam:real`; `g:real->real`; `V:real^2->bool`; `W:real^2->bool`; `O:complex->bool`]
               p410col_S_RULES) THEN
  DISCH_THEN(MATCH_MP_TAC o el 2 o CONJUNCTS) THEN
  MAP_EVERY EXISTS_TAC [`P:complex->complex`; `Q:real^1->bool`] THEN ASM_REWRITE_TAC[]);;

let NS_T46P410COL_S_ADD = prove
 (`!Lam (g:real->real) V W (O:complex->bool) (a1:real^2->real^1) a2 b.
     p410col_S Lam g V W O a1 /\ p410col_S Lam g V W O a2 /\
     (!w:real^2. w IN W ==> b w = a1 w + a2 w)
     ==> p410col_S Lam g V W O b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_T46P410COL_S_RULE_EQ THEN
  EXISTS_TAC `\w:real^2. (a1:real^2->real^1) w + a2 w` THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL [`Lam:real`; `g:real->real`; `V:real^2->bool`; `W:real^2->bool`; `O:complex->bool`]
               p410col_S_RULES) THEN
  DISCH_THEN(MATCH_MP_TAC o el 3 o CONJUNCTS) THEN ASM_REWRITE_TAC[]);;

let NS_T46P410COL_S_MUL = prove
 (`!Lam (g:real->real) V W (O:complex->bool) (a1:real^2->real^1) (a2:real^2->real^1) (b:real^2->real^1).
     p410col_S Lam g V W O a1 /\ p410col_S Lam g V W O a2 /\
     (!w:real^2. w IN W ==> b w = drop(a1 w) % a2 w)
     ==> p410col_S Lam g V W O b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_T46P410COL_S_RULE_EQ THEN
  EXISTS_TAC `\w:real^2. drop((a1:real^2->real^1) w) % (a2:real^2->real^1) w` THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL [`Lam:real`; `g:real->real`; `V:real^2->bool`; `W:real^2->bool`; `O:complex->bool`]
               p410col_S_RULES) THEN
  DISCH_THEN(MATCH_MP_TAC o el 4 o CONJUNCTS) THEN ASM_REWRITE_TAC[]);;

let NS_T46P410COL_S_AVG = prove
 (`!Lam (g:real->real) V W (O:complex->bool) k (a:real^2->real^1) b.
     p410col_S Lam g V W O a /\
     (!w:real^2. w IN W ==> b w = lift(real_integral (real_interval[&0,&1])
                                        (\s. s pow k * ns_pv a (s * w$1) (w$2))))
     ==> p410col_S Lam g V W O b`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_T46P410COL_S_RULE_EQ THEN
  EXISTS_TAC `\w:real^2. lift(real_integral (real_interval[&0,&1])
                                (\s. s pow k * ns_pv (a:real^2->real^1) (s * w$1) (w$2)))` THEN
  ASM_SIMP_TAC[] THEN
  MP_TAC(SPECL [`Lam:real`; `g:real->real`; `V:real^2->bool`; `W:real^2->bool`; `O:complex->bool`]
               p410col_S_RULES) THEN
  DISCH_THEN(MATCH_MP_TAC o el 5 o CONJUNCTS) THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* P1: every member is smooth on W.                                          *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410COL_S_SMOOTH = prove
 (`!Lam (g:real->real) V W (O:complex->bool) Xan.
     p410col_setup Lam g V W O Xan
     ==> !a:real^2->real^1. p410col_S Lam g V W O a ==> smooth_map_on W a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410col_setup; ns_bp_star] THEN STRIP_TAC THEN
  MATCH_MP_TAC p410col_S_INDUCT THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:real^2->real^1` THEN REWRITE_TAC[p410col_H] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(\w:real^2. (f:real^2->real^1)(vector[Lam * g(w$1); w$2])) =
                  f o (\w:real^2. vector[Lam * g(w$1); w$2]:real^2)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^2)` THEN
      ASM_SIMP_TAC[NS_T46P410COL_PHI_SMOOTH; SUBSET_UNIV]];
    X_GEN_TAC `cc:real^1->real^1` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(\w:real^2. (cc:real^1->real^1)(lift(w$1))) = cc o (\w:real^2. lift(w$1))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `(:real^1)` THEN
    ASM_SIMP_TAC[OPEN_UNIV; SUBSET_UNIV; SMOOTH_MAP_ON_LIFT_COORDINATE];
    MAP_EVERY X_GEN_TAC [`p:real->real`; `P:complex->complex`; `Q:real^1->bool`] THEN
    STRIP_TAC THEN
    SUBGOAL_THEN `(\w:real^2. lift((p:real->real)(w$2))) =
                  (lift o p o drop) o (\w:real^2. lift(w$2))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `Q:real^1->bool` THEN
    ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; SMOOTH_MAP_ON_LIFT_COORDINATE];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[];
    REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`W:real^2->bool`; `a:real^2->real^1`; `k:num`] NS_AVG_POW_SMOOTH) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[]; SIMP_TAC[]];
    REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `a:real^2->real^1` THEN ASM_REWRITE_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* P2: every member has an order-0 extension.                                *)
(* ------------------------------------------------------------------------- *)

(* A complex integral of real values (from NS_T46P410A_INTEGRAL_REAL of      *)
(* ns_t46_p410a.ml, renamed).                                                *)
let NS_T46P410COL_INTEGRAL_REAL = prove
 (`!(g:real^1->complex).
     g integrable_on interval[vec 0,vec 1] /\
     (!t. t IN interval[vec 0,vec 1] ==> real(g t))
     ==> integral (interval[vec 0,vec 1]) g =
         Cx(real_integral (real_interval[&0,&1]) (\s. Re(g(lift s))))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_P55L51_CINT_RE] THEN
  REWRITE_TAC[COMPLEX_EQ; RE_CX; IM_CX] THEN
  REWRITE_TAC[IM_DEF] THEN MATCH_MP_TAC(REAL_ARITH `&0 <= x /\ &0 <= --x ==> x = &0`) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC INTEGRAL_COMPONENT_POS THEN ASM_REWRITE_TAC[DIMINDEX_2; ARITH] THEN
    REPEAT STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[real; IM_DEF]) THEN
    ASM_SIMP_TAC[REAL_LE_REFL];
    REWRITE_TAC[GSYM VECTOR_NEG_COMPONENT] THEN
    ASM_SIMP_TAC[GSYM INTEGRAL_NEG] THEN
    MATCH_MP_TAC INTEGRAL_COMPONENT_POS THEN
    ASM_SIMP_TAC[DIMINDEX_2; ARITH; INTEGRABLE_NEG] THEN
    REPEAT STRIP_TAC THEN RULE_ASSUM_TAC(REWRITE_RULE[real; IM_DEF]) THEN
    ASM_SIMP_TAC[VECTOR_NEG_COMPONENT; REAL_NEG_0; REAL_LE_REFL]]);;

(* The weighted mean p51_fM k of a family with real values on [0,B].         *)
let NS_T46P410COL_FM_REAL = prove
 (`!B (O:complex->bool) k (Fa:real^1->complex->complex) (a:real^2->real^1) X eta.
     p51_fcont B O Fa /\
     (!X eta. &0 <= X /\ X <= B /\ abs eta < &1
              ==> Fa (lift X) (Cx eta) = Cx(drop(a(vector[X; eta])))) /\
     &0 <= X /\ X <= B /\ abs eta < &1 /\ Cx eta IN O
     ==> p51_fM k Fa (lift X) (Cx eta) =
         Cx(real_integral (real_interval[&0,&1]) (\s. s pow k * ns_pv a (s * X) eta))`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "val")
    STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN
   `!t. t IN interval[vec 0,vec 1]
        ==> Cx(drop t pow k) * (Fa:real^1->complex->complex) (drop t % lift X) (Cx eta) =
            Cx(drop t pow k * ns_pv (a:real^2->real^1) (drop t * X) eta)`
  ASSUME_TAC THENL
   [X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; DROP_VEC] THEN STRIP_TAC THEN
    REWRITE_TAC[GSYM LIFT_CMUL; CX_MUL; ns_pv] THEN AP_TERM_TAC THEN
    REMOVE_THEN "val" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      TRANS_TAC REAL_LE_TRANS `&1 * X` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `lift X IN interval[vec 0,lift B]` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_INTERVAL_1; DROP_VEC; LIFT_DROP]; ALL_TAC] THEN
  SUBGOAL_THEN
   `(\t:real^1. Cx(drop t pow k * ns_pv (a:real^2->real^1) (drop t * X) eta))
      integrable_on interval[vec 0,vec 1]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRABLE_EQ THEN
    EXISTS_TAC `\t:real^1. Cx(drop t pow k) * (Fa:real^1->complex->complex) (drop t % lift X) (Cx eta)` THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC NS_P55L51_FM_INTEGRABLE THEN
    MAP_EVERY EXISTS_TAC [`B:real`; `O:complex->bool`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[p51_fM] THEN
  TRANS_TAC EQ_TRANS
   `integral (interval[vec 0,vec 1])
      (\t:real^1. Cx(drop t pow k * ns_pv (a:real^2->real^1) (drop t * X) eta))` THEN
  CONJ_TAC THENL [MATCH_MP_TAC INTEGRAL_EQ THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPEC `\t:real^1. Cx(drop t pow k * ns_pv (a:real^2->real^1) (drop t * X) eta)`
               NS_T46P410COL_INTEGRAL_REAL) THEN
  ASM_REWRITE_TAC[REAL_CX] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RE_CX; LIFT_DROP]);;

(* Families of X alone.                                                       *)
let NS_T46P410COL_FCONT_XONLY = prove
 (`!B (O:complex->bool) (cc:real^1->real^1).
     smooth_map_on (:real^1) cc ==> p51_fcont B O (\X z. Cx(drop(cc X)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p51_fcont; HOLOMORPHIC_ON_CONST] THEN
  MATCH_MP_TAC CONTINUOUS_ON_CX_DROP THEN
  SUBGOAL_THEN `(\p:real^(1,2)finite_sum. (cc:real^1->real^1)(fstcart p)) = cc o fstcart`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_FSTCART] THEN
  MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON; SUBSET_UNIV]);;

(* Families of the composites: Fm(Lam g(X), z).                               *)
let NS_T46P410COL_FCONT_COMP = prove
 (`!Lam (g:real->real) Xan (O:complex->bool) (Fm:real^1->complex->complex).
     smooth_map_on (:real^1) (lift o g o drop) /\
     (!X. &0 <= X /\ X <= Xan ==> &0 <= Lam * g X /\ Lam * g X <= &41 / &10) /\
     p51_fcont (&41 / &10) O Fm
     ==> p51_fcont Xan O (\X z. Fm (lift(Lam * g(drop X))) z)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (STRIP_ASSUME_TAC o REWRITE_RULE[p51_fcont]))) THEN
  REWRITE_TAC[p51_fcont] THEN CONJ_TAC THENL
   [SUBGOAL_THEN
     `(\p:real^(1,2)finite_sum. (Fm:real^1->complex->complex) (lift(Lam * g(drop(fstcart p)))) (sndcart p)) =
      (\q:real^(1,2)finite_sum. Fm (fstcart q) (sndcart q)) o
      (\p. pastecart (lift(Lam * g(drop(fstcart p)))) (sndcart p))`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN
      SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_SNDCART] THEN
      SUBGOAL_THEN `(\p:real^(1,2)finite_sum. lift(Lam * (g:real->real)(drop(fstcart p)))) =
                    (\x. Lam % (lift o g o drop) x) o fstcart` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_CMUL]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN SIMP_TAC[LINEAR_CONTINUOUS_ON; LINEAR_FSTCART] THEN
      MATCH_MP_TAC CONTINUOUS_ON_CMUL THEN
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `(:real^1)` THEN
      REWRITE_TAC[ETA_AX; SUBSET_UNIV] THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
      EXISTS_TAC `interval[vec 0,lift(&41 / &10)] PCROSS (O:complex->bool)` THEN
      ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_PCROSS; FSTCART_PASTECART;
                      SNDCART_PASTECART; PASTECART_IN_PCROSS; IN_INTERVAL_1; DROP_VEC;
                      LIFT_DROP] THEN
      ASM_SIMP_TAC[]];
    X_GEN_TAC `X:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; DROP_VEC; LIFT_DROP] THEN STRIP_TAC THEN
    REWRITE_TAC[ETA_AX] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    REWRITE_TAC[IN_INTERVAL_1; DROP_VEC; LIFT_DROP] THEN ASM_SIMP_TAC[]]);;

let NS_T46P410COL_S_XC0 = prove
 (`!Lam (g:real->real) V W (O:complex->bool) Xan.
     p410col_setup Lam g V W O Xan
     ==> !a:real^2->real^1. p410col_S Lam g V W O a ==> p410col_xc Xan O 0 a`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410col_setup; ns_bp_star] THEN STRIP_TAC THEN
  MATCH_MP_TAC p410col_S_INDUCT THEN REWRITE_TAC[p410col_xc; REPLICATE; iterated_partial] THEN
  REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:real^2->real^1` THEN REWRITE_TAC[p410col_H] THEN
    DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (MP_TAC o SPEC `[]:num list`)) THEN
    REWRITE_TAC[ALL; iterated_partial] THEN
    DISCH_THEN(X_CHOOSE_THEN `Fm:real^1->complex->complex`
      (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "val"))) THEN
    EXISTS_TAC `\X:real^1 z:complex. (Fm:real^1->complex->complex) (lift(Lam * g(drop X))) z` THEN
    REWRITE_TAC[VECTOR_2; LIFT_DROP] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410COL_FCONT_COMP THEN ASM_REWRITE_TAC[];
      REPEAT STRIP_TAC THEN REMOVE_THEN "val" MATCH_MP_TAC THEN ASM_SIMP_TAC[]];
    X_GEN_TAC `cc:real^1->real^1` THEN DISCH_TAC THEN
    EXISTS_TAC `\X:real^1 z:complex. Cx(drop((cc:real^1->real^1) X))` THEN
    ASM_SIMP_TAC[NS_T46P410COL_FCONT_XONLY; VECTOR_2];
    MAP_EVERY X_GEN_TAC [`p:real->real`; `P:complex->complex`; `Q:real^1->bool`] THEN
    STRIP_TAC THEN EXISTS_TAC `\X:real^1 z:complex. (P:complex->complex) z` THEN
    ASM_SIMP_TAC[NS_P55L51_FCONT_CONST; VECTOR_2; LIFT_DROP];
    MAP_EVERY X_GEN_TAC [`a:real^2->real^1`; `b:real^2->real^1`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `Fa:real^1->complex->complex` STRIP_ASSUME_TAC)
      (X_CHOOSE_THEN `Fb:real^1->complex->complex` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `\X:real^1 z:complex. (Fa:real^1->complex->complex) X z +
                                     (Fb:real^1->complex->complex) X z` THEN
    ASM_SIMP_TAC[NS_P55L51_FCONT_ADD; DROP_ADD; CX_ADD];
    MAP_EVERY X_GEN_TAC [`a:real^2->real^1`; `b:real^2->real^1`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `Fa:real^1->complex->complex` STRIP_ASSUME_TAC)
      (X_CHOOSE_THEN `Fb:real^1->complex->complex` STRIP_ASSUME_TAC)) THEN
    EXISTS_TAC `\X:real^1 z:complex. (Fa:real^1->complex->complex) X z *
                                     (Fb:real^1->complex->complex) X z` THEN
    ASM_SIMP_TAC[NS_P55L51_FCONT_MUL; DROP_CMUL; CX_MUL];
    MAP_EVERY X_GEN_TAC [`k:num`; `a:real^2->real^1`] THEN
    DISCH_THEN(X_CHOOSE_THEN `Fa:real^1->complex->complex` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `p51_fM k (Fa:real^1->complex->complex)` THEN
    ASM_SIMP_TAC[NS_P55L51_FCONT_M] THEN REWRITE_TAC[VECTOR_2; LIFT_DROP] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410COL_FM_REAL THEN
    MAP_EVERY EXISTS_TAC [`Xan:real`; `O:complex->bool`] THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`a:real^2->real^1`; `b:real^2->real^1`] THEN
    DISCH_THEN(CONJUNCTS_THEN2
      (X_CHOOSE_THEN `Fa:real^1->complex->complex` STRIP_ASSUME_TAC) ASSUME_TAC) THEN
    EXISTS_TAC `Fa:real^1->complex->complex` THEN ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* P3: the class is closed under the radial derivative.                      *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410COL_H_D = prove
 (`!(V:real^2->bool) (O:complex->bool) (f:real^2->real^1) i.
     (i = 1 \/ i = 2) /\ open V /\ p410col_H V O f ==> p410col_H V O (partial_derivative i f)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410col_H] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `APPEND l [i:num]`) THEN
  ASM_REWRITE_TAC[ALL_APPEND; ALL; NS_JET_ITERATED_PARTIAL_SNOC]);;

let NS_T46P410COL_S_D1 = prove
 (`!Lam (g:real->real) V W (O:complex->bool) Xan.
     p410col_setup Lam g V W O Xan
     ==> !a:real^2->real^1. p410col_S Lam g V W O a
                            ==> p410col_S Lam g V W O a /\
                                p410col_S Lam g V W O (partial_derivative 1 a)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(fun th -> ASSUME_TAC(MATCH_MP NS_T46P410COL_S_SMOOTH th) THEN
                       STRIP_ASSUME_TAC(REWRITE_RULE[p410col_setup; ns_bp_star] th)) THEN
  MATCH_MP_TAC p410col_S_INDUCT THEN REPEAT CONJ_TAC THENL
   [X_GEN_TAC `f:real^2->real^1` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410COL_S_COMP THEN EXISTS_TAC `f:real^2->real^1` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410COL_S_MUL THEN
    MAP_EVERY EXISTS_TAC
     [`\w:real^2. (\x. Lam % partial_derivative 1 (lift o (g:real->real) o drop) x) (lift(w$1))`;
      `\w:real^2. partial_derivative 1 (f:real^2->real^1) (vector[Lam * g(w$1); w$2])`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410COL_S_X THEN
      EXISTS_TAC `\x. Lam % partial_derivative 1 (lift o (g:real->real) o drop) x` THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN
      REWRITE_TAC[ETA_AX; OPEN_UNIV] THEN
      ASM_SIMP_TAC[OPEN_UNIV; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE];
      MATCH_MP_TAC NS_T46P410COL_S_COMP THEN
      EXISTS_TAC `partial_derivative 1 (f:real^2->real^1)` THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_T46P410COL_H_D THEN ASM_REWRITE_TAC[];
      X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN REWRITE_TAC[DROP_CMUL] THEN
      MP_TAC(ISPECL [`f:real^2->real^1`; `g:real->real`; `Lam:real`; `w:real^2`]
                    NS_T46P410COL_PD_COMP) THEN
      ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `V:real^2->bool` THEN
        UNDISCH_TAC `p410col_H V O (f:real^2->real^1)` THEN REWRITE_TAC[p410col_H] THEN
        ASM_SIMP_TAC[];
        SIMP_TAC[]]];
    X_GEN_TAC `cc:real^1->real^1` THEN DISCH_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410COL_S_X THEN EXISTS_TAC `cc:real^1->real^1` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410COL_S_X THEN EXISTS_TAC `partial_derivative 1 (cc:real^1->real^1)` THEN
    ASM_SIMP_TAC[OPEN_UNIV; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE] THEN
    X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`cc:real^1->real^1`; `w:real^2`] NS_T46P410COL_PD_XONLY) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `(:real^1)` THEN
      ASM_REWRITE_TAC[OPEN_UNIV; IN_UNIV];
      SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`p:real->real`; `P:complex->complex`; `Q:real^1->bool`] THEN
    STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410COL_S_E THEN
      MAP_EVERY EXISTS_TAC [`p:real->real`; `P:complex->complex`; `Q:real^1->bool`] THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410COL_S_X THEN EXISTS_TAC `\x:real^1. vec 0:real^1` THEN
    REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    SUBGOAL_THEN `(\v:real^2. lift((p:real->real)(v$2))) = (\v. (lift o p o drop)(lift(v$2)))`
    SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
    MP_TAC(ISPECL [`lift o (p:real->real) o drop`; `w:real^2`] NS_T46P410COL_PD_EONLY) THEN
    ANTS_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `Q:real^1->bool` THEN
      ASM_SIMP_TAC[];
      SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`a:real^2->real^1`; `b:real^2->real^1`] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410COL_S_ADD THEN
      MAP_EVERY EXISTS_TAC [`a:real^2->real^1`; `b:real^2->real^1`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410COL_S_ADD THEN
    MAP_EVERY EXISTS_TAC [`partial_derivative 1 (a:real^2->real^1)`;
                          `partial_derivative 1 (b:real^2->real^1)`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC PARTIAL_DERIVATIVE_ADD THEN
    CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `W:real^2->bool` THEN ASM_SIMP_TAC[];
    MAP_EVERY X_GEN_TAC [`a:real^2->real^1`; `b:real^2->real^1`] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410COL_S_MUL THEN
      MAP_EVERY EXISTS_TAC [`a:real^2->real^1`; `b:real^2->real^1`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410COL_S_ADD THEN
    MAP_EVERY EXISTS_TAC
     [`\w:real^2. drop((a:real^2->real^1) w) % partial_derivative 1 (b:real^2->real^1) w`;
      `\w:real^2. drop(partial_derivative 1 (a:real^2->real^1) w) % (b:real^2->real^1) w`] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410COL_S_MUL THEN
      MAP_EVERY EXISTS_TAC [`a:real^2->real^1`; `partial_derivative 1 (b:real^2->real^1)`] THEN
      ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_T46P410COL_S_MUL THEN
      MAP_EVERY EXISTS_TAC [`partial_derivative 1 (a:real^2->real^1)`; `b:real^2->real^1`] THEN
      ASM_REWRITE_TAC[];
      X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_JET_PARTIAL_MUL_OPEN THEN EXISTS_TAC `W:real^2->bool` THEN
      ASM_SIMP_TAC[]];
    MAP_EVERY X_GEN_TAC [`k:num`; `a:real^2->real^1`] THEN STRIP_TAC THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410COL_S_AVG THEN
      MAP_EVERY EXISTS_TAC [`k:num`; `a:real^2->real^1`] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410COL_S_AVG THEN
    MAP_EVERY EXISTS_TAC [`k + 1`; `partial_derivative 1 (a:real^2->real^1)`] THEN
    ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`W:real^2->bool`; `a:real^2->real^1`; `k:num`] NS_AVG_POW_SMOOTH) THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[] THEN ASM_MESON_TAC[]; ALL_TAC] THEN
    DISCH_THEN(MP_TAC o SPEC `w:real^2` o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MP_TAC o CONJUNCT1) THEN REWRITE_TAC[ns_pX; ns_pv] THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[LIFT_DROP];
    MAP_EVERY X_GEN_TAC [`a:real^2->real^1`; `b:real^2->real^1`] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410COL_S_RULE_EQ THEN EXISTS_TAC `a:real^2->real^1` THEN
      ASM_SIMP_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410COL_S_RULE_EQ THEN
    EXISTS_TAC `partial_derivative 1 (a:real^2->real^1)` THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `W:real^2->bool` THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* Every radial derivative of every member has an extension.                 *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410COL_S_XC = prove
 (`!Lam (g:real->real) V W (O:complex->bool) Xan.
     p410col_setup Lam g V W O Xan
     ==> !j (a:real^2->real^1). p410col_S Lam g V W O a ==> p410col_xc Xan O j a`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THENL
   [ASM_MESON_TAC[NS_T46P410COL_S_XC0];
    REWRITE_TAC[NS_T46P410COL_XC_SUC] THEN ASM_MESON_TAC[NS_T46P410COL_S_D1]]);;

(* ========================================================================= *)
(* Fragment f3: the complex axis amplitude phi_s (the ray primitive of the   *)
(* rational function zeta, exponentiated) and the complex denominator of     *)
(* V0 / X.  Definitions and proofs adapted from fragment f1 of               *)
(* ns_t46_p410a.ml (p410a_cH, p410a_cQ, p410a_czeta, p410a_cphis,            *)
(* NS_T46P410A_CREAL, _ODOM_STAR, _OPEN_NORM_GT, _DOMAIN, _COEF_HOLO,        *)
(* _CPHIS_REAL), renamed, since this file does not load ns_t46_p410a.ml.     *)
(* ========================================================================= *)

let p410col_cH = new_definition
 `p410col_cH h j0 (z:complex) =
    Cx(&1 / &2 - h) * z + (Cx(&1) - z pow 2) * (Cx(&4) * z + Cx j0)`;;

let p410col_cQ = new_definition
 `p410col_cQ h j0 sg (z:complex) = p410col_cH h j0 z pow 2 + Cx(sg pow 2)`;;

let p410col_cL = new_definition
 `p410col_cL h (z:complex) = Cx(&1) - Cx(&2 * h) * z pow 2`;;

let p410col_czeta = new_definition
 `p410col_czeta h j0 sg (z:complex) =
    --(p410col_cL h z * p410col_cH h j0 z) / p410col_cQ h j0 sg z`;;

let p410col_cphis = new_definition
 `p410col_cphis h j0 sg Lam (z:complex) =
    cexp(Cx Lam * z *
         integral (interval[vec 0,vec 1]) (\t. p410col_czeta h j0 sg (Cx(drop t) * z)))`;;

let NS_T46P410COL_CREAL = prove
 (`!h j0 sg t.
     p410col_cH h j0 (Cx t) = Cx(p410_Hs h j0 t) /\
     p410col_cQ h j0 sg (Cx t) = Cx(p410_Hs h j0 t pow 2 + sg pow 2) /\
     p410col_cL h (Cx t) = Cx(ns_Lh h t) /\
     p410col_czeta h j0 sg (Cx t) = Cx(p410_zeta h j0 sg t)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[p410col_cH; p410col_cQ; p410col_cL; p410col_czeta;
              p410_Us; ns_dd; ns_Lh; p410_Hs; p410_zeta] THEN
  REWRITE_TAC[CX_ADD; CX_SUB; CX_MUL; CX_POW; CX_DIV; CX_NEG; GSYM COMPLEX_MUL_ASSOC]);;

let NS_T46P410COL_HOLO_TAC =
  REPEAT((MATCH_MP_TAC HOLOMORPHIC_ON_ADD ORELSE MATCH_MP_TAC HOLOMORPHIC_ON_SUB ORELSE
          MATCH_MP_TAC HOLOMORPHIC_ON_MUL ORELSE MATCH_MP_TAC HOLOMORPHIC_ON_NEG ORELSE
          MATCH_MP_TAC HOLOMORPHIC_ON_POW ORELSE MATCH_MP_TAC HOLOMORPHIC_ON_DIV ORELSE
          MATCH_MP_TAC HOLOMORPHIC_ON_INV) THEN REPEAT CONJ_TAC) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ETA_AX]) THEN
  ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST; HOLOMORPHIC_ON_ID; ETA_AX];;

let NS_T46P410COL_POLY_HOLO = prove
 (`!h j0 sg s. (\z. p410col_cH h j0 z) holomorphic_on s /\
               (\z. p410col_cQ h j0 sg z) holomorphic_on s /\
               (\z. p410col_cL h z) holomorphic_on s`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410col_cH; p410col_cQ; p410col_cL] THEN
  REPEAT CONJ_TAC THEN NS_T46P410COL_HOLO_TAC);;

let NS_T46P410COL_CQ_CONT = prove
 (`!h j0 sg z. (\z. p410col_cQ h j0 sg z) continuous at z`,
  REPEAT GEN_TAC THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `(:complex)`] NS_T46P410COL_POLY_HOLO) THEN
  DISCH_THEN(MP_TAC o MATCH_MP HOLOMORPHIC_ON_IMP_CONTINUOUS_ON o CONJUNCT1 o CONJUNCT2) THEN
  SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV]);;

(* The open neighbourhoods p51_odom r of [-1,1] are star-shaped about 0.     *)
let NS_T46P410COL_ODOM_STAR = prove
 (`!r z s. z IN p51_odom r /\ &0 <= s /\ s <= &1 ==> Cx s * z IN p51_odom r`,
  REWRITE_TAC[p51_odom; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  EXISTS_TAC `s * t:real` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN
    MATCH_MP_TAC(REAL_ARITH `x * y <= &1 * &1 ==> x * y <= &1`) THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[CX_MUL; GSYM COMPLEX_SUB_LDISTRIB; COMPLEX_NORM_MUL; COMPLEX_NORM_CX] THEN
    ASM_CASES_TAC `s = &0` THENL
     [ASM_REWRITE_TAC[REAL_ABS_0; REAL_MUL_LZERO] THEN
      MP_TAC(ISPEC `z - Cx t` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LET_TRANS THEN EXISTS_TAC `&1 * norm(z - Cx t)` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[NORM_POS_LE] THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC]]]);;

let NS_T46P410COL_OPEN_NORM_GT = prove
 (`!(f:complex->complex) a. (!z. f continuous at z) ==> open {z | a < norm(f z)}`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`\z. lift(norm((f:complex->complex) z))`; `{x:real^1 | x$1 > a}`]
                CONTINUOUS_OPEN_PREIMAGE_UNIV) THEN
  REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT] THEN ANTS_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC CONTINUOUS_LIFT_NORM_COMPOSE THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC EQ_IMP THEN AP_TERM_TAC THEN
    REWRITE_TAC[EXTENSION; IN_ELIM_THM; GSYM drop; LIFT_DROP; real_gt]]);;

(* A closed neighbourhood of [-1,1] on which |H_s^2 + sigma^2| > sigma^2/2.  *)
let NS_T46P410COL_CQ_DOMAIN = prove
 (`!h j0 sg. &0 < sg
     ==> ?r. &0 < r /\ !z. z IN p51_cdom r ==> sg pow 2 / &2 < norm(p410col_cQ h j0 sg z)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `S = {z | sg pow 2 / &2 < norm(p410col_cQ h j0 sg z)}` THEN
  SUBGOAL_THEN `open(S:complex->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN MATCH_MP_TAC NS_T46P410COL_OPEN_NORM_GT THEN
    REWRITE_TAC[NS_T46P410COL_CQ_CONT];
    ALL_TAC] THEN
  SUBGOAL_THEN `p51_cdom (&0) SUBSET S` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[SUBSET; p51_cdom; IN_ELIM_THM] THEN
    X_GEN_TAC `z:complex` THEN DISCH_THEN(X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THEN
    SUBGOAL_THEN `z = Cx t` SUBST1_TAC THENL
     [REWRITE_TAC[GSYM COMPLEX_SUB_0; GSYM COMPLEX_NORM_ZERO] THEN
      MP_TAC(ISPEC `z - Cx t` NORM_POS_LE) THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[NS_T46P410COL_CREAL; COMPLEX_NORM_CX] THEN
    MP_TAC(SPEC `p410_Hs h j0 t` REAL_LE_POW_2) THEN
    MP_TAC(SPECL [`sg:real`; `2`] REAL_POW_LT) THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`p51_cdom (&0)`; `S:complex->bool`] NS_T46P410_THICKEN) THEN
  ASM_SIMP_TAC[NS_P55L51_CDOM_COMPACT; REAL_LE_REFL] THEN
  DISCH_THEN(X_CHOOSE_THEN `d:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `d / &2` THEN ASM_REWRITE_TAC[REAL_HALF] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(z:complex) IN S` MP_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN
    UNDISCH_TAC `(z:complex) IN p51_cdom (d / &2)` THEN
    REWRITE_TAC[p51_cdom; IN_ELIM_THM] THEN
    DISCH_THEN(X_CHOOSE_THEN `t:real` STRIP_ASSUME_TAC) THEN
    EXISTS_TAC `Cx t` THEN REWRITE_TAC[dist] THEN CONJ_TAC THENL
     [EXISTS_TAC `t:real` THEN
      ASM_REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_NORM_0; REAL_LE_REFL];
      ONCE_REWRITE_TAC[NORM_SUB] THEN ASM_REAL_ARITH_TAC];
    EXPAND_TAC "S" THEN REWRITE_TAC[IN_ELIM_THM]]);;

(* Holomorphy of the complex amplitude on p51_odom r.                        *)
let NS_T46P410COL_CPHIS_HOLO = prove
 (`!h j0 sg Lam r.
     &0 < sg /\ (!z. z IN p51_cdom r ==> sg pow 2 / &2 < norm(p410col_cQ h j0 sg z))
     ==> (\z. p410col_cphis h j0 sg Lam z) holomorphic_on p51_odom r`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `S = p51_odom r` THEN
  SUBGOAL_THEN `open (S:complex->bool) /\ S SUBSET p51_cdom r` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[NS_P55L51_ODOM_OPEN; NS_P55L51_ODOM_CDOM]; ALL_TAC] THEN
  SUBGOAL_THEN `!z. z IN S ==> ~(p410col_cQ h j0 sg z = Cx(&0))` ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `z:complex` o check (fun th -> is_forall(concl th) &&
      can (find_term (aconv `p410col_cQ h j0 sg`)) (concl th))) THEN
    ANTS_TAC THENL [ASM SET_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[COMPLEX_NORM_0] THEN
    MP_TAC(SPEC `sg:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`; `S:complex->bool`] NS_T46P410COL_POLY_HOLO) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(\z. p410col_czeta h j0 sg z) holomorphic_on S` ASSUME_TAC THENL
   [REWRITE_TAC[p410col_czeta] THEN MATCH_MP_TAC HOLOMORPHIC_ON_DIV THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC HOLOMORPHIC_ON_NEG THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[p410col_cphis] THEN
  SUBGOAL_THEN
   `(\z. integral (interval[vec 0,vec 1]) (\t. p410col_czeta h j0 sg (Cx(drop t) * z)))
      holomorphic_on S`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`\t:real^1 w:complex. p410col_czeta h j0 sg (Cx(drop t) * w)`;
                   `vec 0:real^1`; `vec 1:real^1`; `S:complex->bool`]
                  NS_P55L51_HOLO_PARAM) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL [ALL_TAC; SIMP_TAC[]] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [SUBGOAL_THEN
       `(\p:real^(1,2)finite_sum. p410col_czeta h j0 sg (Cx(drop(fstcart p)) * sndcart p)) =
        (\z. p410col_czeta h j0 sg z) o (\p. Cx(drop(fstcart p)) * sndcart p)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
       [MATCH_MP_TAC CONTINUOUS_ON_COMPLEX_MUL THEN CONJ_TAC THENL
         [MATCH_MP_TAC CONTINUOUS_ON_CX_DROP THEN
          MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN REWRITE_TAC[LINEAR_FSTCART];
          MATCH_MP_TAC LINEAR_CONTINUOUS_ON THEN REWRITE_TAC[LINEAR_SNDCART]];
        MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `S:complex->bool` THEN
        ASM_SIMP_TAC[HOLOMORPHIC_ON_IMP_CONTINUOUS_ON] THEN
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; FORALL_IN_PCROSS; FSTCART_PASTECART;
                    SNDCART_PASTECART; IN_INTERVAL_1; DROP_VEC] THEN
        REPEAT STRIP_TAC THEN EXPAND_TAC "S" THEN MATCH_MP_TAC NS_T46P410COL_ODOM_STAR THEN
        ASM_REWRITE_TAC[] THEN ASM SET_TAC[]];
      X_GEN_TAC `t:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; DROP_VEC] THEN STRIP_TAC THEN
      SUBGOAL_THEN `(\w. p410col_czeta h j0 sg (Cx(drop t) * w)) =
                    (\z. p410col_czeta h j0 sg z) o (\w. Cx(drop t) * w)`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE_GEN THEN EXISTS_TAC `S:complex->bool` THEN
      ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
       [NS_T46P410COL_HOLO_TAC;
        REPEAT STRIP_TAC THEN EXPAND_TAC "S" THEN MATCH_MP_TAC NS_T46P410COL_ODOM_STAR THEN
        ASM_REWRITE_TAC[] THEN ASM SET_TAC[]]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\z. cexp(Cx Lam * z * integral (interval[vec 0,vec 1])
                               (\t. p410col_czeta h j0 sg (Cx(drop t) * z)))) =
    cexp o (\z. Cx Lam * z * integral (interval[vec 0,vec 1])
                               (\t. p410col_czeta h j0 sg (Cx(drop t) * z)))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_COMPOSE THEN REWRITE_TAC[HOLOMORPHIC_ON_CEXP] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN REWRITE_TAC[HOLOMORPHIC_ON_CONST] THEN
  MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[HOLOMORPHIC_ON_ID]);;

(* Real values of the complex amplitude.                                      *)
let NS_T46P410COL_CPHIS_REAL = prove
 (`!h j0 sg Lam t. &0 < sg
                   ==> p410col_cphis h j0 sg Lam (Cx t) = Cx(p410_phis h j0 sg Lam t)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[p410col_cphis; p410_phis] THEN
  SUBGOAL_THEN
   `(\u:real^1. p410col_czeta h j0 sg (Cx(drop u) * Cx t)) =
    (\u. Cx(p410_zeta h j0 sg (drop u * t)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; GSYM CX_MUL; NS_T46P410COL_CREAL]; ALL_TAC] THEN
  SUBGOAL_THEN `(\x. p410_zeta h j0 sg x) real_continuous_on (:real)` ASSUME_TAC THENL
   [REWRITE_TAC[p410_zeta; p410_Hs; p410_Us; ns_Lh; ns_dd] THEN
    MATCH_MP_TAC REAL_CONTINUOUS_ON_DIV THEN REPEAT CONJ_TAC THENL
     [REPEAT((MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD ORELSE MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB ORELSE
              MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL ORELSE MATCH_MP_TAC REAL_CONTINUOUS_ON_NEG ORELSE
              MATCH_MP_TAC REAL_CONTINUOUS_ON_POW) THEN REPEAT CONJ_TAC) THEN
      REWRITE_TAC[REAL_CONTINUOUS_ON_CONST; REAL_CONTINUOUS_ON_ID];
      REPEAT((MATCH_MP_TAC REAL_CONTINUOUS_ON_ADD ORELSE MATCH_MP_TAC REAL_CONTINUOUS_ON_SUB ORELSE
              MATCH_MP_TAC REAL_CONTINUOUS_ON_MUL ORELSE MATCH_MP_TAC REAL_CONTINUOUS_ON_NEG ORELSE
              MATCH_MP_TAC REAL_CONTINUOUS_ON_POW) THEN REPEAT CONJ_TAC) THEN
      REWRITE_TAC[REAL_CONTINUOUS_ON_CONST; REAL_CONTINUOUS_ON_ID];
      X_GEN_TAC `x:real` THEN DISCH_TAC THEN
      MATCH_MP_TAC(REAL_ARITH `&0 <= a /\ &0 < b ==> ~(a + b = &0)`) THEN
      REWRITE_TAC[REAL_LE_POW_2] THEN MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\u:real^1. Cx(p410_zeta h j0 sg (drop u * t))) integrable_on interval[vec 0,vec 1]`
  ASSUME_TAC THENL
   [MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    MATCH_MP_TAC CONTINUOUS_AT_IMP_CONTINUOUS_ON THEN X_GEN_TAC `u:real^1` THEN DISCH_TAC THEN
    REWRITE_TAC[CONTINUOUS_CX_LIFT] THEN
    SUBGOAL_THEN `(\u:real^1. lift(p410_zeta h j0 sg (drop u * t))) =
                  (lift o (\x. p410_zeta h j0 sg x) o drop) o (\u. drop u % lift t)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; DROP_CMUL; LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_AT_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN REWRITE_TAC[linear] THEN
      REWRITE_TAC[DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC;
      UNDISCH_TAC `(\x. p410_zeta h j0 sg x) real_continuous_on (:real)` THEN
      REWRITE_TAC[REAL_CONTINUOUS_ON; IMAGE_LIFT_UNIV] THEN
      SIMP_TAC[CONTINUOUS_ON_EQ_CONTINUOUS_AT; OPEN_UNIV; IN_UNIV; ETA_AX]];
    ALL_TAC] THEN
  MP_TAC(ISPEC `\u:real^1. Cx(p410_zeta h j0 sg (drop u * t))` NS_T46P410COL_INTEGRAL_REAL) THEN
  ASM_REWRITE_TAC[REAL_CX] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[RE_CX; LIFT_DROP; GSYM CX_MUL; CX_EXP] THEN
  REWRITE_TAC[REAL_MUL_SYM]);;

(* The complex denominator of V0 / X does not vanish for |z| < 2.            *)
let NS_T46P410COL_CL_NZ = prove
 (`!h z. &0 <= h /\ h < &1 / &100 /\ norm z < &2 ==> ~(p410col_cL h z = Cx(&0))`,
  REPEAT STRIP_TAC THEN
  UNDISCH_TAC `p410col_cL h z = Cx(&0)` THEN REWRITE_TAC[p410col_cL; COMPLEX_SUB_0] THEN
  DISCH_THEN(MP_TAC o AP_TERM `norm:complex->real`) THEN
  REWRITE_TAC[COMPLEX_NORM_MUL; COMPLEX_NORM_POW; COMPLEX_NORM_CX] THEN
  SUBGOAL_THEN `norm(z:complex) pow 2 <= &4` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`2`; `norm(z:complex)`; `&2`] REAL_POW_LE2) THEN
    REWRITE_TAC[NORM_POS_LE] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
    DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(&2 * h) * norm(z:complex) pow 2 <= abs(&2 * h) * &4` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_NUM] THEN ASM_REAL_ARITH_TAC);;

let NS_T46P410COL_INVL_HOLO = prove
 (`!h. &0 <= h /\ h < &1 / &100
       ==> (\z. inv(p410col_cL h z)) holomorphic_on ball(Cx(&0),&2)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC HOLOMORPHIC_ON_INV THEN
  REWRITE_TAC[ETA_AX; NS_T46P410COL_POLY_HOLO] THEN
  REWRITE_TAC[IN_BALL; dist; COMPLEX_SUB_LZERO; NORM_NEG] THEN
  X_GEN_TAC `z:complex` THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_T46P410COL_CL_NZ THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Fragment f4: the collar class p410col_H from the holomorphic collar       *)
(* p410_hcol of Prop B.2, the box W around [0,Xan] x [-1,1], and the         *)
(* membership in the class of the four maps of the uniform collar: the       *)
(* profile F, the transverse velocity U (and its eta-derivative), the        *)
(* pressure Pi0 + X A_X(F^2) and V0 / X.                                     *)
(* ========================================================================= *)

let NS_T46P410COL_H_OF_HCOL = prove
 (`!(V:real^2->bool) (f:real^2->real^1).
     smooth_map_on V f /\ p410_hcol (&0) (&41 / &10) f
     ==> ?Om. open Om /\ (!eta. abs eta <= &1 ==> Cx eta IN Om) /\
              !O. O SUBSET Om ==> p410col_H V O f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410_hcol] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `Om:complex->bool` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `Om:complex->bool` THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `O:complex->bool` THEN DISCH_TAC THEN REWRITE_TAC[p410col_H] THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `G:real->complex->complex` (X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC)) THEN
  EXISTS_TAC `\Y:real^1 z:complex. (G:real->complex->complex) (drop Y) z` THEN
  REWRITE_TAC[LIFT_DROP; p51_fcont] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `interval[lift(&0),lift(&41 / &10)] PCROSS (Om:complex->bool)` THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[LIFT_NUM] THEN
    MATCH_MP_TAC PCROSS_MONO THEN ASM_REWRITE_TAC[SUBSET_REFL];
    X_GEN_TAC `Y:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; DROP_VEC; LIFT_DROP] THEN STRIP_TAC THEN
    REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
    EXISTS_TAC `Om:complex->bool` THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]]);;

(* A box W = (-e, Xan + e) x (-1 - e, 1 + e) mapped into V by the            *)
(* reparametrisation, on which the axis datum is defined.                     *)
let NS_T46P410COL_BOX = prove
 (`!Lam (g:real->real) (V:real^2->bool) (O0:real^1->bool) Xan.
     open V /\ ns_bp_cstrip (&0) (&41 / &10) SUBSET V /\ &0 < Lam /\ &0 < Xan /\
     smooth_map_on (:real^1) (lift o g o drop) /\
     (!X. &0 <= X /\ X <= Xan ==> &0 <= g X /\ Lam * g X <= &41 / &10) /\
     open O0 /\ (!eta. abs eta <= &1 ==> lift eta IN O0)
     ==> ?e. &0 < e /\ e <= &1 /\
             !w:real^2. w IN ns_bp_box (--e) (Xan + e) (&1 + e)
                        ==> vector[Lam * g(w$1); w$2]:real^2 IN V /\ lift(w$2) IN O0`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `Q = {w:real^2 | vector[Lam * g(w$1); w$2]:real^2 IN V} INTER
                  {w:real^2 | lift(w$2) IN O0}` THEN
  SUBGOAL_THEN `open(Q:real^2->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC THEN
    MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `x:real^2` THENL
     [MATCH_MP_TAC DIFFERENTIABLE_IMP_CONTINUOUS_AT THEN
      MATCH_MP_TAC NS_T46P410COL_PHI_DIFF THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN REWRITE_TAC[LINEAR_LIFT_COMPONENT]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_bp_cstrip (&0) Xan SUBSET Q` ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN REWRITE_TAC[SUBSET; IN_INTER; IN_ELIM_THM] THEN
    X_GEN_TAC `w:real^2` THEN REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM] THEN STRIP_TAC THEN
    CONJ_TAC THENL
     [UNDISCH_TAC `ns_bp_cstrip (&0) (&41 / &10) SUBSET V` THEN
      REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
      REWRITE_TAC[NS_T46P410_IN_CSTRIP] THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`Q:real^2->bool`; `&0`; `Xan:real`] NS_T46P410_CSTRIP_BOX2) THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `e:real` THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `(w:real^2) IN Q` MP_TAC THENL
   [UNDISCH_TAC `ns_bp_box (&0 - e) (Xan + e) (&1 + e) SUBSET Q` THEN
    REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[REAL_SUB_LZERO];
    EXPAND_TAC "Q" THEN REWRITE_TAC[IN_INTER; IN_ELIM_THM]]);;

(* ------------------------------------------------------------------------- *)
(* Two generators used repeatedly.                                           *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410COL_S_CONST = prove
 (`!Lam (g:real->real) V W (O:complex->bool) c (b:real^2->real^1).
     (!w:real^2. w IN W ==> b w = lift c) ==> p410col_S Lam g V W O b`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410COL_S_X THEN
  EXISTS_TAC `\x:real^1. lift c` THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_CONST]);;

let NS_T46P410COL_S_CMUL = prove
 (`!Lam (g:real->real) V W (O:complex->bool) c (a:real^2->real^1) (b:real^2->real^1).
     p410col_S Lam g V W O a /\ (!w:real^2. w IN W ==> b w = c % a w)
     ==> p410col_S Lam g V W O b`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410COL_S_MUL THEN
  MAP_EVERY EXISTS_TAC [`\w:real^2. lift c`; `a:real^2->real^1`] THEN
  ASM_SIMP_TAC[LIFT_DROP] THEN MATCH_MP_TAC NS_T46P410COL_S_CONST THEN
  EXISTS_TAC `c:real` THEN REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* The profile F of COLLAR_REP: phi_s(eta) / C times the composite Phi.      *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410COL_MEM_F = prove
 (`!h j0 sg Lam C (Phi:real^2->real^1) (g:real->real) V W (O:complex->bool).
     &0 < sg /\ p410col_H V O Phi /\
     (\z. p410col_cphis h j0 sg Lam z) holomorphic_on O
     ==> p410col_S Lam g V W O
           (\w:real^2. p410_natF h j0 sg Lam C Phi (vector[g(w$1); w$2]))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410COL_S_MUL THEN
  MAP_EVERY EXISTS_TAC
   [`\w:real^2. lift(inv C * p410_phis h j0 sg Lam (w$2))`;
    `\w:real^2. (Phi:real^2->real^1)(vector[Lam * g(w$1); w$2])`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410COL_S_E THEN
    MAP_EVERY EXISTS_TAC [`\eta. inv C * p410_phis h j0 sg Lam eta`;
                          `\z. Cx(inv C) * p410col_cphis h j0 sg Lam z`; `(:real^1)`] THEN
    ASM_SIMP_TAC[OPEN_UNIV; IN_UNIV; NS_T46P410COL_CPHIS_REAL; CX_MUL] THEN CONJ_TAC THENL
     [MATCH_MP_TAC HOLOMORPHIC_ON_MUL THEN ASM_REWRITE_TAC[HOLOMORPHIC_ON_CONST];
      SUBGOAL_THEN `lift o (\eta. inv C * p410_phis h j0 sg Lam eta) o drop =
                    (\x. inv C % (lift o p410_phis h j0 sg Lam o drop) x)` SUBST1_TAC THENL
       [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_CMUL]; ALL_TAC] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN REWRITE_TAC[ETA_AX] THEN
      ASM_SIMP_TAC[OPEN_UNIV; NS_T46P410D_PHIS_SMOOTH]];
    MATCH_MP_TAC NS_T46P410COL_S_COMP THEN EXISTS_TAC `Phi:real^2->real^1` THEN
    ASM_REWRITE_TAC[];
    X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    REWRITE_TAC[p410_natF; VECTOR_2; GSYM DROP_EQ; DROP_CMUL; LIFT_DROP] THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

(* ------------------------------------------------------------------------- *)
(* The transverse velocity U = U_s(eta) + u(Lam g(X), eta) / Lam.            *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410COL_US_SMOOTH = prove
 (`!j0. smooth_map_on (:real^1) (lift o p410_Us j0 o drop)`,
  GEN_TAC THEN REWRITE_TAC[o_DEF; p410_Us; drop] THEN
  ASSUME_TAC(INST_TYPE [`:1`,`:N`] OPEN_UNIV) THEN
  NS_T46P410_SMOOTH_LIFT_TAC);;

let NS_T46P410COL_S_US = prove
 (`!Lam (g:real->real) V W (O:complex->bool) j0.
     p410col_S Lam g V W O (\w:real^2. lift(p410_Us j0 (w$2)))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC NS_T46P410COL_S_E THEN
  MAP_EVERY EXISTS_TAC [`p410_Us j0`; `\z. Cx(&4) * z + Cx j0`; `(:real^1)`] THEN
  REWRITE_TAC[OPEN_UNIV; IN_UNIV; NS_T46P410COL_US_SMOOTH] THEN CONJ_TAC THENL
   [NS_T46P410COL_HOLO_TAC; REWRITE_TAC[p410_Us; CX_ADD; CX_MUL]]);;

let NS_T46P410COL_MEM_U = prove
 (`!j0 Lam (u:real^2->real^1) (g:real->real) V W (O:complex->bool).
     p410col_H V O u
     ==> p410col_S Lam g V W O (\w:real^2. p410_natU j0 Lam u (vector[g(w$1); w$2]))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410COL_S_ADD THEN
  MAP_EVERY EXISTS_TAC
   [`\w:real^2. lift(p410_Us j0 (w$2))`;
    `\w:real^2. inv Lam % (u:real^2->real^1)(vector[Lam * g(w$1); w$2])`] THEN
  REWRITE_TAC[NS_T46P410COL_S_US] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410COL_S_CMUL THEN
    MAP_EVERY EXISTS_TAC [`inv Lam`; `\w:real^2. (u:real^2->real^1)(vector[Lam * g(w$1); w$2])`] THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46P410COL_S_COMP THEN
    EXISTS_TAC `u:real^2->real^1` THEN ASM_REWRITE_TAC[];
    X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    REWRITE_TAC[p410_natU; VECTOR_2; GSYM DROP_EQ; DROP_ADD; DROP_CMUL; LIFT_DROP] THEN
    REWRITE_TAC[real_div; REAL_MUL_SYM]]);;

(* The eta-derivative of U on W: 4 + (d_eta u)(Lam g(X), eta) / Lam.         *)
let NS_T46P410COL_MEM_D2U = prove
 (`!j0 Lam (u:real^2->real^1) (g:real->real) V W (O:complex->bool) Xan.
     p410col_setup Lam g V W O Xan /\ p410col_H V O u
     ==> p410col_S Lam g V W O
           (partial_derivative 2 (\w:real^2. p410_natU j0 Lam u (vector[g(w$1); w$2])))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410col_setup] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_T46P410COL_S_ADD THEN
  MAP_EVERY EXISTS_TAC
   [`\w:real^2. lift(&4)`;
    `\w:real^2. inv Lam % partial_derivative 2 (u:real^2->real^1) (vector[Lam * g(w$1); w$2])`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410COL_S_CONST THEN EXISTS_TAC `&4` THEN REWRITE_TAC[];
    MATCH_MP_TAC NS_T46P410COL_S_CMUL THEN
    MAP_EVERY EXISTS_TAC
     [`inv Lam`; `\w:real^2. partial_derivative 2 (u:real^2->real^1) (vector[Lam * g(w$1); w$2])`] THEN
    REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46P410COL_S_COMP THEN
    EXISTS_TAC `partial_derivative 2 (u:real^2->real^1)` THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46P410COL_H_D THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN BETA_TAC THEN
  SUBGOAL_THEN `(u:real^2->real^1) differentiable (at (vector[Lam * g((w:real^2)$1); w$2]))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `V:real^2->bool` THEN
    UNDISCH_TAC `p410col_H V O (u:real^2->real^1)` THEN REWRITE_TAC[p410col_H] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\w:real^2. p410_natU j0 Lam u (vector[g(w$1); w$2])) =
    (\w. (&4 % lift(w$2) + lift j0) + inv Lam % (u:real^2->real^1)(vector[Lam * g(w$1); w$2]))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; p410_natU; p410_Us; VECTOR_2; GSYM DROP_EQ; DROP_ADD; DROP_CMUL;
                LIFT_DROP] THEN
    REWRITE_TAC[real_div; REAL_MUL_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\w:real^2. (u:real^2->real^1)(vector[Lam * g(w$1); w$2])) differentiable (at w)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(\w:real^2. (u:real^2->real^1)(vector[Lam * g(w$1); w$2])) =
                  u o (\w:real^2. vector[Lam * g(w$1); w$2]:real^2)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN
    ASM_SIMP_TAC[NS_T46P410COL_PHI_DIFF];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\w:real^2. &4 % lift(w$2) + lift j0) differentiable (at w)` ASSUME_TAC THENL
   [MATCH_MP_TAC DIFFERENTIABLE_ADD THEN REWRITE_TAC[DIFFERENTIABLE_CONST] THEN
    MATCH_MP_TAC DIFFERENTIABLE_CMUL THEN
    SIMP_TAC[DIFFERENTIABLE_LINEAR; LINEAR_LIFT_COMPONENT];
    ALL_TAC] THEN
  MP_TAC(BETA_RULE(ISPECL [`2`; `\w:real^2. &4 % lift(w$2) + lift j0`;
                 `\w:real^2. inv Lam % (u:real^2->real^1)(vector[Lam * g(w$1); w$2])`;
                 `w:real^2`] PARTIAL_DERIVATIVE_ADD)) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC DIFFERENTIABLE_CMUL THEN ASM_REWRITE_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  BINOP_TAC THENL
   [MP_TAC(BETA_RULE(ISPECL [`2`; `\w:real^2. &4 % lift(w$2)`; `\w:real^2. lift j0`; `w:real^2`]
                  PARTIAL_DERIVATIVE_ADD)) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[DIFFERENTIABLE_CONST] THEN MATCH_MP_TAC DIFFERENTIABLE_CMUL THEN
      SIMP_TAC[DIFFERENTIABLE_LINEAR; LINEAR_LIFT_COMPONENT];
      DISCH_THEN SUBST1_TAC] THEN
    REWRITE_TAC[PARTIAL_DERIVATIVE_CONST; VECTOR_ADD_RID] THEN
    MP_TAC(BETA_RULE(ISPECL [`2`; `&4`; `\w:real^2. lift(w$2)`; `w:real^2`]
                            PARTIAL_DERIVATIVE_CMUL)) THEN
    ANTS_TAC THENL [SIMP_TAC[DIFFERENTIABLE_LINEAR; LINEAR_LIFT_COMPONENT]; DISCH_THEN SUBST1_TAC] THEN
    SIMP_TAC[PARTIAL_DERIVATIVE_LINEAR; LINEAR_LIFT_COMPONENT] THEN
    SIMP_TAC[BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN REWRITE_TAC[GSYM LIFT_CMUL; REAL_MUL_RID];
    MP_TAC(BETA_RULE(ISPECL [`2`; `inv Lam`;
                   `\w:real^2. (u:real^2->real^1)(vector[Lam * g(w$1); w$2])`;
                   `w:real^2`] PARTIAL_DERIVATIVE_CMUL)) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN AP_TERM_TAC THEN
    MP_TAC(ISPECL [`u:real^2->real^1`; `g:real->real`; `Lam:real`; `w:real^2`]
                  NS_T46P410COL_PD_COMP) THEN
    ASM_SIMP_TAC[]]);;

(* ------------------------------------------------------------------------- *)
(* The pressure Pi0 + X A_X(F^2).                                             *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410COL_MEM_P = prove
 (`!Lam (g:real->real) V W (O:complex->bool) (Pi0:real->real) (P:complex->complex)
    (O0:real^1->bool) (Fp:real^2->real^1).
     p410col_S Lam g V W O Fp /\
     P holomorphic_on O /\ (!eta. abs eta < &1 ==> P(Cx eta) = Cx(Pi0 eta)) /\
     open O0 /\ (!w:real^2. w IN W ==> lift(w$2) IN O0) /\
     smooth_map_on O0 (lift o Pi0 o drop)
     ==> p410col_S Lam g V W O (p410_press Pi0 Fp)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410COL_S_ADD THEN
  MAP_EVERY EXISTS_TAC
   [`\w:real^2. lift((Pi0:real->real)(w$2))`;
    `\w:real^2. drop(lift(w$1)) %
                lift(real_integral (real_interval[&0,&1])
                       (\s. s pow 0 * ns_pv (\w. drop((Fp:real^2->real^1) w) % Fp w)
                                            (s * w$1) (w$2)))`] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46P410COL_S_E THEN
    MAP_EVERY EXISTS_TAC [`Pi0:real->real`; `P:complex->complex`; `O0:real^1->bool`] THEN
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_T46P410COL_S_MUL THEN
    MAP_EVERY EXISTS_TAC
     [`\w:real^2. lift(w$1)`;
      `\w:real^2. lift(real_integral (real_interval[&0,&1])
                         (\s. s pow 0 * ns_pv (\w. drop((Fp:real^2->real^1) w) % Fp w)
                                              (s * w$1) (w$2)))`] THEN
    REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410COL_S_X THEN EXISTS_TAC `\x:real^1. x` THEN
      REWRITE_TAC[SMOOTH_MAP_ON_ID];
      MATCH_MP_TAC NS_T46P410COL_S_AVG THEN
      MAP_EVERY EXISTS_TAC [`0`; `\w:real^2. drop((Fp:real^2->real^1) w) % Fp w`] THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46P410COL_S_MUL THEN
      MAP_EVERY EXISTS_TAC [`Fp:real^2->real^1`; `Fp:real^2->real^1`] THEN
      ASM_REWRITE_TAC[]];
    X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    REWRITE_TAC[p410_press; ns_avg; p410_sq; ns_pv; real_pow; REAL_MUL_LID; DROP_CMUL;
                LIFT_DROP; REAL_POW_2] THEN
    REWRITE_TAC[GSYM DROP_EQ; DROP_ADD; DROP_CMUL; LIFT_DROP]]);;

(* ------------------------------------------------------------------------- *)
(* V0 / X = (2 eta U - 2 D eta A_X(U) - d A_X(d_eta U)) / L.                   *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410COL_S_ETA = prove
 (`!Lam (g:real->real) V W (O:complex->bool).
     p410col_S Lam g V W O (\w:real^2. lift(w$2))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC NS_T46P410COL_S_E THEN
  MAP_EVERY EXISTS_TAC [`\eta:real. eta`; `\z:complex. z`; `(:real^1)`] THEN
  REWRITE_TAC[OPEN_UNIV; IN_UNIV; HOLOMORPHIC_ON_ID] THEN
  REWRITE_TAC[o_DEF; LIFT_DROP; SMOOTH_MAP_ON_ID]);;

let NS_T46P410COL_S_DD = prove
 (`!Lam (g:real->real) V W (O:complex->bool).
     p410col_S Lam g V W O (\w:real^2. lift(ns_dd(w$2)))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC NS_T46P410COL_S_E THEN
  MAP_EVERY EXISTS_TAC [`ns_dd`; `\z:complex. Cx(&1) - z pow 2`; `(:real^1)`] THEN
  REWRITE_TAC[OPEN_UNIV; IN_UNIV] THEN REPEAT CONJ_TAC THENL
   [NS_T46P410COL_HOLO_TAC;
    REWRITE_TAC[ns_dd; CX_SUB; CX_POW];
    REWRITE_TAC[o_DEF; ns_dd; drop] THEN
    ASSUME_TAC(INST_TYPE [`:1`,`:N`] OPEN_UNIV) THEN NS_T46P410_SMOOTH_LIFT_TAC]);;

let NS_T46P410COL_S_INVL = prove
 (`!Lam (g:real->real) V W (O:complex->bool) h.
     &0 <= h /\ h < &1 / &100 /\ O SUBSET ball(Cx(&0),&2) /\
     (!w:real^2. w IN W ==> abs(w$2) < &2)
     ==> p410col_S Lam g V W O (\w:real^2. lift(inv(ns_Lh h (w$2))))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410COL_S_E THEN
  MAP_EVERY EXISTS_TAC [`\eta. inv(ns_Lh h eta)`; `\z. inv(p410col_cL h z)`;
                        `interval(lift(-- &2),lift(&2))`] THEN
  REWRITE_TAC[OPEN_INTERVAL; IN_INTERVAL_1; LIFT_DROP] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `ball(Cx(&0),&2)` THEN
    ASM_SIMP_TAC[NS_T46P410COL_INVL_HOLO];
    REWRITE_TAC[NS_T46P410COL_CREAL; CX_INV];
    X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:real^2`) THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    REWRITE_TAC[o_DEF; ns_Lh] THEN
    SUBGOAL_THEN `(\x:real^1. lift(inv(&1 - &2 * h * drop x pow 2))) =
                  (\x. lift(&1 / (&1 - &2 * h * drop x pow 2)))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; real_div; REAL_MUL_LID]; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46P410_SL_DIV THEN REWRITE_TAC[OPEN_INTERVAL] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[NS_T46P410_SL_CONST];
      REWRITE_TAC[drop] THEN
      ASSUME_TAC(ISPECL [`lift(-- &2)`; `lift(&2)`] OPEN_INTERVAL) THEN
      NS_T46P410_SMOOTH_LIFT_TAC;
      X_GEN_TAC `x:real^1` THEN REWRITE_TAC[IN_INTERVAL_1; LIFT_DROP] THEN STRIP_TAC THEN
      SUBGOAL_THEN `drop(x:real^1) pow 2 <= &4` ASSUME_TAC THENL
       [MP_TAC(ISPECL [`2`; `abs(drop(x:real^1))`; `&2`] REAL_POW_LE2) THEN
        REWRITE_TAC[REAL_POW2_ABS] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN
        DISCH_THEN MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `h * drop(x:real^1) pow 2 <= h * &4` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      ASM_REAL_ARITH_TAC]]);;

let NS_T46P410COL_S_EMUL = prove
 (`!Lam (g:real->real) V W (O:complex->bool) (p:real->real) (a:real^2->real^1)
    (b:real^2->real^1).
     p410col_S Lam g V W O (\w:real^2. lift(p(w$2))) /\ p410col_S Lam g V W O a /\
     (!w:real^2. w IN W ==> b w = p(w$2) % a w)
     ==> p410col_S Lam g V W O b`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46P410COL_S_MUL THEN
  MAP_EVERY EXISTS_TAC [`\w:real^2. lift((p:real->real)(w$2))`; `a:real^2->real^1`] THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NS_T46P410COL_MEM_V = prove
 (`!Lam (g:real->real) V W (O:complex->bool) h (U:real^2->real^1).
     &0 <= h /\ h < &1 / &100 /\ O SUBSET ball(Cx(&0),&2) /\
     (!w:real^2. w IN W ==> abs(w$2) < &2) /\
     p410col_S Lam g V W O U /\ p410col_S Lam g V W O (partial_derivative 2 U)
     ==> p410col_S Lam g V W O (\w:real^2. lift(ns_profV0X h U (w$1) (w$2)))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `A0 = \w:real^2. lift(real_integral (real_interval[&0,&1])
                                (\s. s pow 0 * ns_pv (U:real^2->real^1) (s * w$1) (w$2)))` THEN
  ABBREV_TAC `A2 = \w:real^2. lift(real_integral (real_interval[&0,&1])
                                (\s. s pow 0 * ns_pv (partial_derivative 2 (U:real^2->real^1))
                                                     (s * w$1) (w$2)))` THEN
  SUBGOAL_THEN `p410col_S Lam (g:real->real) V W (O:complex->bool) A0 /\
                p410col_S Lam g V W O A2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_T46P410COL_S_AVG THENL
     [MAP_EVERY EXISTS_TAC [`0`; `U:real^2->real^1`];
      MAP_EVERY EXISTS_TAC [`0`; `partial_derivative 2 (U:real^2->real^1)`]] THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THENL
     [EXPAND_TAC "A0" THEN REWRITE_TAC[]; EXPAND_TAC "A2" THEN REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p410col_S Lam (g:real->real) V W (O:complex->bool)
      (\w:real^2. (&2 % ((w$2) % (U:real^2->real^1) w) +
                   --(&2 * (&1 / &2 - h)) % ((w$2) % (A0:real^2->real^1) w)) +
                  --(&1) % (ns_dd(w$2) % (A2:real^2->real^1) w))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410COL_S_ADD THEN
    MAP_EVERY EXISTS_TAC
     [`\w:real^2. &2 % ((w$2) % (U:real^2->real^1) w) +
                  --(&2 * (&1 / &2 - h)) % ((w$2) % (A0:real^2->real^1) w)`;
      `\w:real^2. --(&1) % (ns_dd(w$2) % (A2:real^2->real^1) w)`] THEN
    REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410COL_S_ADD THEN
      MAP_EVERY EXISTS_TAC
       [`\w:real^2. &2 % ((w$2) % (U:real^2->real^1) w)`;
        `\w:real^2. --(&2 * (&1 / &2 - h)) % ((w$2) % (A0:real^2->real^1) w)`] THEN
      REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC NS_T46P410COL_S_CMUL THENL
       [MAP_EVERY EXISTS_TAC [`&2`; `\w:real^2. (w$2) % (U:real^2->real^1) w`];
        MAP_EVERY EXISTS_TAC [`--(&2 * (&1 / &2 - h))`;
                              `\w:real^2. (w$2) % (A0:real^2->real^1) w`]] THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46P410COL_S_EMUL THENL
       [MAP_EVERY EXISTS_TAC [`\eta:real. eta`; `U:real^2->real^1`];
        MAP_EVERY EXISTS_TAC [`\eta:real. eta`; `A0:real^2->real^1`]] THEN
      ASM_REWRITE_TAC[NS_T46P410COL_S_ETA];
      MATCH_MP_TAC NS_T46P410COL_S_CMUL THEN
      MAP_EVERY EXISTS_TAC [`--(&1)`; `\w:real^2. ns_dd(w$2) % (A2:real^2->real^1) w`] THEN
      REWRITE_TAC[] THEN MATCH_MP_TAC NS_T46P410COL_S_EMUL THEN
      MAP_EVERY EXISTS_TAC [`ns_dd`; `A2:real^2->real^1`] THEN
      ASM_REWRITE_TAC[NS_T46P410COL_S_DD]];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46P410COL_S_EMUL THEN
  MAP_EVERY EXISTS_TAC
   [`\eta. inv(ns_Lh h eta)`;
    `\w:real^2. (&2 % ((w$2) % (U:real^2->real^1) w) +
                 --(&2 * (&1 / &2 - h)) % ((w$2) % (A0:real^2->real^1) w)) +
                --(&1) % (ns_dd(w$2) % (A2:real^2->real^1) w)`] THEN
  ASM_SIMP_TAC[NS_T46P410COL_S_INVL] THEN
  X_GEN_TAC `w:real^2` THEN DISCH_TAC THEN
  MAP_EVERY EXPAND_TAC ["A0"; "A2"] THEN
  REWRITE_TAC[ns_profV0X; NS_AVG_ETA_EQ; ns_avg; real_pow; REAL_MUL_LID] THEN
  REWRITE_TAC[ns_pv; NS_T46P410_VECTOR2_ETA] THEN
  REWRITE_TAC[GSYM DROP_EQ; DROP_ADD; DROP_CMUL; LIFT_DROP] THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* From extensions of all orders to the uniform collar.                       *)
(* ------------------------------------------------------------------------- *)

let NS_T46P410COL_XC_BOUND = prove
 (`!B (O:complex->bool) r j (f:real^2->real^1).
     p410col_xc B O j f /\ &0 < r /\ p51_cdom r SUBSET O
     ==> ?(G:real->complex->complex) M.
           !X. &0 <= X /\ X <= B
               ==> G X holomorphic_on p51_odom r /\
                   (!zz. zz IN p51_odom r ==> norm(G X zz) <= M) /\
                   !eta. abs eta < &1
                         ==> G X (Cx eta) =
                             Cx(drop(iterated_partial (REPLICATE j 1) f (vector[X; eta])))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[p410col_xc] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_THEN `Fm:real^1->complex->complex` STRIP_ASSUME_TAC)
    STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `Fm:real^1->complex->complex`; `p51_cdom r`]
                NS_P55L51_FCONT_BOUNDED) THEN
  ASM_SIMP_TAC[NS_P55L51_CDOM_COMPACT; REAL_LT_IMP_LE] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:real` STRIP_ASSUME_TAC) THEN
  MAP_EVERY EXISTS_TAC [`\X:real z:complex. (Fm:real^1->complex->complex) (lift X) z`; `M:real`] THEN
  X_GEN_TAC `X:real` THEN STRIP_TAC THEN REWRITE_TAC[] THEN
  SUBGOAL_THEN `lift X IN interval[vec 0,lift B]` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[IN_INTERVAL_1; DROP_VEC; LIFT_DROP]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ETA_AX] THEN MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN
    EXISTS_TAC `O:complex->bool` THEN CONJ_TAC THENL
     [UNDISCH_TAC `p51_fcont B O (Fm:real^1->complex->complex)` THEN
      REWRITE_TAC[p51_fcont] THEN ASM_SIMP_TAC[];
      ASM_MESON_TAC[NS_P55L51_ODOM_CDOM; SUBSET_TRANS]];
    X_GEN_TAC `zz:complex` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[NS_P55L51_ODOM_CDOM; SUBSET];
    REPEAT STRIP_TAC THEN ASM_SIMP_TAC[]]);;

let NS_T46P410COL_COLLAR_OF_XC = prove
 (`!h Xan (O:complex->bool) (Fp:real^2->real^1) (U:real^2->real^1) (P:real^2->real^1).
     open O /\ (!eta. abs eta <= &1 ==> Cx eta IN O) /\
     (!j. p410col_xc Xan O j Fp) /\ (!j. p410col_xc Xan O j U) /\
     (!j. p410col_xc Xan O j P) /\
     (!j. p410col_xc Xan O j (\w:real^2. lift(ns_profV0X h U (w$1) (w$2))))
     ==> ns_p55_uniform_collar h Xan Fp U P`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPEC `O:complex->bool` NS_P55L51_CDOM_IN_OPEN) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  REWRITE_TAC[ns_p55_uniform_collar] THEN EXISTS_TAC `p51_odom r` THEN
  ASM_SIMP_TAC[NS_P55L51_ODOM_OPEN; NS_P55L51_ODOM_REAL] THEN
  MAP_EVERY X_GEN_TAC [`j:num`; `gg:real^2->real^1`] THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_T46P410COL_XC_BOUND THEN EXISTS_TAC `O:complex->bool` THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(REPEAT_TCL DISJ_CASES_THEN SUBST1_TAC) THEN ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* Fragment f5: NS_T46P410B_COLLAR_REP.  One complex neighbourhood OO        *)
(* (the collars of Phi and u, the pressure datum, the domain of the complex *)
(* amplitude, the disc of radius 2), one box W, the four maps in the class, *)
(* extensions of all radial orders, and the uniform bounds.                 *)
(* ========================================================================= *)

let NS_T46P410B_COLLAR_REP = prove
 (`!h (Pi0:real->real) j0 sg Lam C (Cf:num list->real) (Phi:real^2->real^1) (u:real^2->real^1) (g:real->real) Xan.
     &0 < h /\ h < &1 / &100 /\ &0 < sg /\ &0 < Lam /\ &0 < C /\ &0 < Xan /\
     smooth_map_on (:real^1) (lift o g o drop) /\
     (!X. &0 <= X /\ X <= Xan ==> &0 <= g X /\ Lam * g X <= &41 / &10) /\
     (?O. open O /\ (!eta. abs eta <= &1 ==> lift eta IN O) /\ smooth_map_on O (lift o Pi0 o drop)) /\
     (?Om G. open Om /\ (!eta. abs eta <= &1 ==> Cx eta IN Om) /\ G holomorphic_on Om /\
             (!eta. abs eta <= &1 ==> G(Cx eta) = Cx(Pi0 eta))) /\
     p410_natprof h Pi0 j0 sg Lam C Cf Phi u
     ==> ns_p55_uniform_collar h Xan
           (\w:real^2. p410_natF h j0 sg Lam C Phi (vector[g(w$1); w$2]))
           (\w:real^2. p410_natU j0 Lam u (vector[g(w$1); w$2]))
           (p410_press Pi0 (\w:real^2. p410_natF h j0 sg Lam C Phi (vector[g(w$1); w$2])))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  UNDISCH_TAC `p410_natprof h (Pi0:real->real) j0 sg Lam C (Cf:num list->real)
                            (Phi:real^2->real^1) (u:real^2->real^1)` THEN
  REWRITE_TAC[p410_natprof] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `Phi:real^2->real^1`] NS_T46P410COL_H_OF_HCOL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `Om1:complex->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`V:real^2->bool`; `u:real^2->real^1`] NS_T46P410COL_H_OF_HCOL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `Om2:complex->bool` STRIP_ASSUME_TAC) THEN
  MP_TAC(SPECL [`h:real`; `j0:real`; `sg:real`] NS_T46P410COL_CQ_DOMAIN) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `r0:real` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN
   `open (Om1 INTER Om2 INTER (Om:complex->bool) INTER p51_odom r0 INTER ball(Cx(&0),&2)) /\
    (!eta. abs eta <= &1
           ==> Cx eta IN Om1 INTER Om2 INTER (Om:complex->bool) INTER p51_odom r0 INTER
                         ball(Cx(&0),&2))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
      ASM_REWRITE_TAC[OPEN_BALL; NS_P55L51_ODOM_OPEN];
      X_GEN_TAC `eta:real` THEN DISCH_TAC THEN
      ASM_SIMP_TAC[IN_INTER; NS_P55L51_ODOM_REAL; IN_BALL; dist; COMPLEX_SUB_LZERO; NORM_NEG;
                   COMPLEX_NORM_CX] THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `OO = Om1 INTER Om2 INTER (Om:complex->bool) INTER p51_odom r0 INTER
                   ball(Cx(&0),&2)` THEN
  SUBGOAL_THEN `OO SUBSET (Om1:complex->bool) /\ OO SUBSET (Om2:complex->bool) /\
                OO SUBSET (Om:complex->bool) /\ OO SUBSET p51_odom r0 /\
                OO SUBSET ball(Cx(&0),&2)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "OO" THEN SET_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `p410col_H V OO (Phi:real^2->real^1) /\ p410col_H V OO (u:real^2->real^1)`
  STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`Lam:real`; `g:real->real`; `V:real^2->bool`; `O:real^1->bool`; `Xan:real`]
                NS_T46P410COL_BOX) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `W = ns_bp_box (--e) (Xan + e) (&1 + e)` THEN
  SUBGOAL_THEN `p410col_setup Lam (g:real->real) V W OO Xan` ASSUME_TAC THENL
   [REWRITE_TAC[p410col_setup] THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
     [EXPAND_TAC "W" THEN REWRITE_TAC[NS_T46P410_BOX_OPEN];
      ASM_SIMP_TAC[];
      EXPAND_TAC "W" THEN MATCH_MP_TAC NS_T46P410_BOX_STAR THEN ASM_REAL_ARITH_TAC;
      EXPAND_TAC "W" THEN REWRITE_TAC[ns_bp_box; IN_ELIM_THM; VECTOR_2] THEN
      ASM_REAL_ARITH_TAC;
      X_GEN_TAC `X:real` THEN STRIP_TAC THEN ASM_SIMP_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE];
      REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `Fg = \w:real^2. p410_natF h j0 sg Lam C Phi (vector[g(w$1); w$2])` THEN
  ABBREV_TAC `Ug = \w:real^2. p410_natU j0 Lam u (vector[g(w$1); w$2])` THEN
  SUBGOAL_THEN `p410col_S Lam (g:real->real) V W OO Fg` ASSUME_TAC THENL
   [EXPAND_TAC "Fg" THEN MATCH_MP_TAC NS_T46P410COL_MEM_F THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `p51_odom r0` THEN
    ASM_SIMP_TAC[NS_T46P410COL_CPHIS_HOLO];
    ALL_TAC] THEN
  SUBGOAL_THEN `p410col_S Lam (g:real->real) V W OO Ug /\
                p410col_S Lam (g:real->real) V W OO (partial_derivative 2 Ug)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Ug" THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46P410COL_MEM_U THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_T46P410COL_MEM_D2U THEN EXISTS_TAC `Xan:real` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `p410col_S Lam (g:real->real) V W OO (p410_press Pi0 Fg)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410COL_MEM_P THEN
    MAP_EVERY EXISTS_TAC [`G:complex->complex`; `O:real^1->bool`] THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC HOLOMORPHIC_ON_SUBSET THEN EXISTS_TAC `Om:complex->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `p410col_S Lam (g:real->real) V W OO
                  (\w:real^2. lift(ns_profV0X h Ug (w$1) (w$2)))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46P410COL_MEM_V THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
    EXPAND_TAC "W" THEN REWRITE_TAC[ns_bp_box; IN_ELIM_THM] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(MATCH_MP NS_T46P410COL_S_XC
    (ASSUME `p410col_setup Lam (g:real->real) V W OO Xan`)) THEN DISCH_TAC THEN
  MATCH_MP_TAC NS_T46P410COL_COLLAR_OF_XC THEN EXISTS_TAC `OO:complex->bool` THEN
  ASM_SIMP_TAC[]);;

