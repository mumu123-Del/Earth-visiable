(* ========================================================================= *)
(* Unit ns_t46_l44: Lemma 4.4 of the paper, in the form NS_LEMMA_4_4:        *)
(*   (i)  exact joining (equal pairs beyond Xh and equal cumulative          *)
(*        integrals at Xh give equal integrals and derived quantities);     *)
(*   (ii) stability (4.17) in pointwise eta-jet form.                        *)
(* Fragments:                                                                *)
(*   f0  header and small shared lemmas;                                     *)
(*   f1  part (i);                                                           *)
(*   f2  a pointwise calculus of eta-jet bounds (one direction, at a point,  *)
(*       for maps smooth on an open set);                                    *)
(*   f3  the same calculus for families indexed by data, with constants     *)
(*       uniform over the data (bounded and small families);                 *)
(*   f4  the data of (ii), the working open set, the atomic families;        *)
(*   f5  the four differences of (4.17) and part (ii); f6 NS_LEMMA_4_4.      *)
(* ========================================================================= *)

needs "src/ns_t46_base.ml";;
needs "src/ns_jet_bounds.ml";;

prioritize_real();;

type_invention_error := true;;

(* ------------------------------------------------------------------------- *)
(* Points of real^2 and the profile value notation of ns_profiles.           *)
(* ------------------------------------------------------------------------- *)

let NS_T46L44_VECTOR2_ETA = prove
 (`!w:real^2. vector[w$1; w$2] = w`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2]);;

let NS_T46L44_PV_ETA = prove
 (`!(f:real^2->real^1) y. ns_pv f (y$1) (y$2) = drop(f y)`,
  REWRITE_TAC[ns_pv; NS_T46L44_VECTOR2_ETA]);;

let NS_T46L44_LIFT_PV = prove
 (`!(f:real^2->real^1). (\y. lift(ns_pv f (y$1) (y$2))) = f`,
  REWRITE_TAC[FUN_EQ_THM; NS_T46L44_PV_ETA; LIFT_DROP]);;

let NS_T46L44_LIFT_MMAP = prove
 (`!(m:real->real->real). (\y:real^2. lift(m (y$1) (y$2))) = ns_bp_mmap m`,
  REWRITE_TAC[ns_bp_mmap]);;

let NS_T46L44_LIFT_DETA = prove
 (`!(m:real->real->real).
     (\y:real^2. lift(ns_bp_deta m (y$1) (y$2))) = partial_derivative 2 (ns_bp_mmap m)`,
  REWRITE_TAC[FUN_EQ_THM; ns_bp_deta; NS_T46L44_VECTOR2_ETA; LIFT_DROP]);;

let NS_T46L44_PRESS_PV = prove
 (`!(Pax:real->real) (Fp:real^2->real^1) X eta.
     ns_pv (ns_bp_press Pax Fp) X eta = Pax eta + ns_momCp Fp X eta`,
  REWRITE_TAC[ns_pv; ns_bp_press; VECTOR_2; LIFT_DROP]);;

let NS_T46L44_PRESS_EQ = prove
 (`!(Pax:real->real) (Fp:real^2->real^1).
     ns_bp_press Pax Fp = (\w. (\w:real^2. lift(Pax(w$2))) w + ns_bp_mmap (ns_momCp Fp) w)`,
  REWRITE_TAC[FUN_EQ_THM; ns_bp_press; ns_bp_mmap; LIFT_ADD]);;

(* ------------------------------------------------------------------------- *)
(* Smoothness of lifted real expressions (adapted from the NS_BP_SL lemmas   *)
(* of the assembly ns_t46_asm, which this unit cannot load).                 *)
(* ------------------------------------------------------------------------- *)

let NS_T46L44_SL_ADD = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x + g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
                SMOOTH_MAP_ON_LIFT_ADD) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46L44_SL_SUB = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x - g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
                SMOOTH_MAP_ON_LIFT_SUB) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46L44_SL_MUL = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x * g x))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `\x:real^M. lift(g x)`]
                SMOOTH_MAP_ON_LIFT_MUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46L44_SL_NEG = prove
 (`!s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(--(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_NEG) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46L44_SL_INV = prove
 (`!s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> ~(f x = &0))
     ==> smooth_map_on s (\x. lift(inv(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_INV) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NS_T46L44_SL_SQRT = prove
 (`!s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> &0 < f x)
     ==> smooth_map_on s (\x. lift(sqrt(f x)))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`] SMOOTH_MAP_ON_LIFT_SQRT) THEN
  ASM_SIMP_TAC[LIFT_DROP]);;

let NS_T46L44_SL_CONST = prove
 (`!s c. smooth_map_on s (\x:real^M. lift c)`,
  REWRITE_TAC[SMOOTH_MAP_ON_CONST]);;

let NS_T46L44_SL_COORD = prove
 (`!s k. open s ==> smooth_map_on s (\x:real^M. lift(x$k))`,
  REWRITE_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE]);;

let NS_T46L44_SL_DROP = prove
 (`!s (f:real^M->real^1). smooth_map_on s f ==> smooth_map_on s (\x. lift(drop(f x)))`,
  REWRITE_TAC[LIFT_DROP; ETA_AX]);;

(* ========================================================================= *)
(* f1: part (i) of Lemma 4.4 (exact joining).  The cumulative integrals of   *)
(* two pairs that agree on [Xh, oo) and whose integrals agree at Xh agree on *)
(* [Xh, oo) (integrals split at Xh); their eta-derivatives, and the X- and   *)
(* eta-derivatives of the profiles, agree there as well, including at       *)
(* eta = +-1 and at X = Xh, because a Frechet derivative at a point of a    *)
(* closed box is determined by the values on the box                         *)
(* (FRECHET_DERIVATIVE_UNIQUE_WITHIN_CLOSED_INTERVAL).                       *)
(* ========================================================================= *)

let NS_T46L44_PD_AGREE = prove
 (`!i (f:real^2->real^1) g (x:real^2) a b.
     (!j. 1 <= j /\ j <= 2 ==> a$j < b$j) /\ x IN interval[a,b] /\
     f differentiable (at x) /\ g differentiable (at x) /\
     (!y. y IN interval[a,b] ==> f y = g y)
     ==> partial_derivative i f x = partial_derivative i g x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[partial_derivative] THEN AP_THM_TAC THEN
  MATCH_MP_TAC FRECHET_DERIVATIVE_UNIQUE_WITHIN_CLOSED_INTERVAL THEN
  MAP_EVERY EXISTS_TAC [`f:real^2->real^1`; `x:real^2`; `a:real^2`; `b:real^2`] THEN
  ASM_REWRITE_TAC[DIMINDEX_2] THEN CONJ_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_AT_WITHIN THEN ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS];
    MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_WITHIN THEN
    MAP_EVERY EXISTS_TAC [`g:real^2->real^1`; `&1`] THEN
    ASM_SIMP_TAC[REAL_LT_01] THEN
    MATCH_MP_TAC HAS_DERIVATIVE_AT_WITHIN THEN
    ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS]]);;

let NS_T46L44_I_PD = prove
 (`!i (f:real^2->real^1) g V Xh X eta.
     open V /\ smooth_map_on V f /\ smooth_map_on V g /\ vector[X; eta] IN V /\
     Xh <= X /\ abs eta <= &1 /\
     (!y:real^2. Xh <= y$1 /\ abs(y$2) <= &1 ==> f y = g y)
     ==> partial_derivative i f (vector[X; eta]) = partial_derivative i g (vector[X; eta])`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46L44_PD_AGREE THEN
  MAP_EVERY EXISTS_TAC [`vector[Xh; -- &1]:real^2`; `vector[X + &1; &1]:real^2`] THEN
  SUBGOAL_THEN `(f:real^2->real^1) differentiable (at (vector[X; eta])) /\
                (g:real^2->real^1) differentiable (at (vector[X; eta]))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[IN_INTERVAL; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
  REPEAT STRIP_TAC THEN TRY(FIRST_X_ASSUM MATCH_MP_TAC) THEN ASM_REAL_ARITH_TAC);;

let NS_T46L44_INT_AGREE = prove
 (`!(f:real->real) g Xh X.
     &0 <= Xh /\ Xh <= X /\
     f real_integrable_on real_interval[&0,X] /\ g real_integrable_on real_interval[&0,X] /\
     (!x. Xh <= x /\ x <= X ==> f x = g x) /\
     real_integral (real_interval[&0,Xh]) f = real_integral (real_interval[&0,Xh]) g
     ==> real_integral (real_interval[&0,X]) f = real_integral (real_interval[&0,X]) g`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real->real`; `&0`; `X:real`; `Xh:real`] REAL_INTEGRAL_COMBINE) THEN
  MP_TAC(ISPECL [`g:real->real`; `&0`; `X:real`; `Xh:real`] REAL_INTEGRAL_COMBINE) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  ASM_REWRITE_TAC[] THEN AP_TERM_TAC THEN
  MATCH_MP_TAC REAL_INTEGRAL_EQ THEN ASM_SIMP_TAC[IN_REAL_INTERVAL]);;

let NS_T46L44_I_MOM = prove
 (`!Xh (F1:real^2->real^1) (U1:real^2->real^1) (F2:real^2->real^1) (U2:real^2->real^1).
     &0 < Xh /\
     (!X eta. &0 <= X /\ abs eta <= &1
              ==> (\x. ns_pv U1 x eta) real_integrable_on real_interval[&0,X] /\
                  (\x. ns_profH F1 x eta) real_integrable_on real_interval[&0,X] /\
                  (\x. ns_pv U1 x eta * ns_profH F1 x eta) real_integrable_on real_interval[&0,X] /\
                  (\x. ns_pv U1 x eta pow 2 - ns_profE F1 x eta pow 2 / &2)
                    real_integrable_on real_interval[&0,X] /\
                  (\x. ns_pv F1 x eta pow 2) real_integrable_on real_interval[&0,X] /\
                  (\x. ns_pv U2 x eta) real_integrable_on real_interval[&0,X] /\
                  (\x. ns_profH F2 x eta) real_integrable_on real_interval[&0,X] /\
                  (\x. ns_pv U2 x eta * ns_profH F2 x eta) real_integrable_on real_interval[&0,X] /\
                  (\x. ns_pv U2 x eta pow 2 - ns_profE F2 x eta pow 2 / &2)
                    real_integrable_on real_interval[&0,X] /\
                  (\x. ns_pv F2 x eta pow 2) real_integrable_on real_interval[&0,X]) /\
     (!X eta. Xh <= X /\ abs eta <= &1
              ==> ns_pv F1 X eta = ns_pv F2 X eta /\ ns_pv U1 X eta = ns_pv U2 X eta) /\
     (!eta. abs eta <= &1
            ==> ns_momM U1 Xh eta = ns_momM U2 Xh eta /\
                ns_momI F1 Xh eta = ns_momI F2 Xh eta /\
                ns_momJ F1 U1 Xh eta = ns_momJ F2 U2 Xh eta /\
                ns_momS F1 U1 Xh eta = ns_momS F2 U2 Xh eta /\
                ns_momCp F1 Xh eta = ns_momCp F2 Xh eta)
     ==> !X eta. Xh <= X /\ abs eta <= &1
                 ==> ns_momM U1 X eta = ns_momM U2 X eta /\
                     ns_momI F1 X eta = ns_momI F2 X eta /\
                     ns_momJ F1 U1 X eta = ns_momJ F2 U2 X eta /\
                     ns_momS F1 U1 X eta = ns_momS F2 U2 X eta /\
                     ns_momCp F1 X eta = ns_momCp F2 X eta`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "int")
    (CONJUNCTS_THEN2 (LABEL_TAC "eq") (LABEL_TAC "at")))) THEN
  MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
  REMOVE_THEN "int" (MP_TAC o SPECL [`X:real`; `eta:real`]) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  REMOVE_THEN "at" (MP_TAC o SPEC `eta:real`) THEN
  ASM_REWRITE_TAC[ns_momM; ns_momI; ns_momJ; ns_momS; ns_momCp] THEN STRIP_TAC THEN
  SUBGOAL_THEN
   `!x. Xh <= x /\ x <= X
        ==> ns_pv (F1:real^2->real^1) x eta = ns_pv F2 x eta /\
            ns_pv (U1:real^2->real^1) x eta = ns_pv U2 x eta`
  ASSUME_TAC THENL
   [GEN_TAC THEN STRIP_TAC THEN USE_THEN "eq" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ns_momM; ns_momI; ns_momJ; ns_momS; ns_momCp] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_T46L44_INT_AGREE THEN EXISTS_TAC `Xh:real` THEN
  ASM_SIMP_TAC[REAL_LT_IMP_LE; ns_profH; ns_profE]);;

let NS_T46L44_PART_I = prove
 (`
(!h Xh (F1:real^2->real^1) (U1:real^2->real^1) (F2:real^2->real^1)
       (U2:real^2->real^1) (Pax:real->real).
     &0 < h /\ h < &1 / &2 /\ &0 < Xh /\
     (?V. open V /\ {w:real^2 | &0 < w$1 /\ abs(w$2) <= &1} SUBSET V /\
          V SUBSET {w:real^2 | &0 < w$1} /\
          smooth_map_on V F1 /\ smooth_map_on V U1 /\
          smooth_map_on V F2 /\ smooth_map_on V U2 /\
          smooth_map_on V (ns_bp_mmap (ns_momM U1)) /\
          smooth_map_on V (ns_bp_mmap (ns_momI F1)) /\
          smooth_map_on V (ns_bp_mmap (ns_momJ F1 U1)) /\
          smooth_map_on V (ns_bp_mmap (ns_momS F1 U1)) /\
          smooth_map_on V (ns_bp_mmap (ns_momCp F1)) /\
          smooth_map_on V (ns_bp_mmap (ns_momM U2)) /\
          smooth_map_on V (ns_bp_mmap (ns_momI F2)) /\
          smooth_map_on V (ns_bp_mmap (ns_momJ F2 U2)) /\
          smooth_map_on V (ns_bp_mmap (ns_momS F2 U2)) /\
          smooth_map_on V (ns_bp_mmap (ns_momCp F2)) /\
          smooth_map_on V (\w:real^2. lift(Pax(w$2)))) /\
     (!X eta. &0 < X /\ abs eta <= &1 ==> &0 < ns_pv F1 X eta /\ &0 < ns_pv F2 X eta) /\
     (!X eta. &0 <= X /\ abs eta <= &1
              ==> (\x. ns_pv U1 x eta) real_integrable_on real_interval[&0,X] /\
                  (\x. ns_profH F1 x eta) real_integrable_on real_interval[&0,X] /\
                  (\x. ns_pv U1 x eta * ns_profH F1 x eta) real_integrable_on real_interval[&0,X] /\
                  (\x. ns_pv U1 x eta pow 2 - ns_profE F1 x eta pow 2 / &2)
                    real_integrable_on real_interval[&0,X] /\
                  (\x. ns_pv F1 x eta pow 2) real_integrable_on real_interval[&0,X] /\
                  (\x. ns_pv U2 x eta) real_integrable_on real_interval[&0,X] /\
                  (\x. ns_profH F2 x eta) real_integrable_on real_interval[&0,X] /\
                  (\x. ns_pv U2 x eta * ns_profH F2 x eta) real_integrable_on real_interval[&0,X] /\
                  (\x. ns_pv U2 x eta pow 2 - ns_profE F2 x eta pow 2 / &2)
                    real_integrable_on real_interval[&0,X] /\
                  (\x. ns_pv F2 x eta pow 2) real_integrable_on real_interval[&0,X]) /\
     (!X eta. Xh <= X /\ abs eta <= &1
              ==> ns_pv F1 X eta = ns_pv F2 X eta /\ ns_pv U1 X eta = ns_pv U2 X eta) /\
     (!eta. abs eta <= &1
            ==> ns_momM U1 Xh eta = ns_momM U2 Xh eta /\
                ns_momI F1 Xh eta = ns_momI F2 Xh eta /\
                ns_momJ F1 U1 Xh eta = ns_momJ F2 U2 Xh eta /\
                ns_momS F1 U1 Xh eta = ns_momS F2 U2 Xh eta /\
                ns_momCp F1 Xh eta = ns_momCp F2 Xh eta)
     ==> !X eta. Xh <= X /\ abs eta <= &1
                 ==> ns_momM U1 X eta = ns_momM U2 X eta /\
                     ns_momI F1 X eta = ns_momI F2 X eta /\
                     ns_momJ F1 U1 X eta = ns_momJ F2 U2 X eta /\
                     ns_momS F1 U1 X eta = ns_momS F2 U2 X eta /\
                     ns_momCp F1 X eta = ns_momCp F2 X eta /\
                     ns_bp_deta (ns_momM U1) X eta = ns_bp_deta (ns_momM U2) X eta /\
                     ns_bp_deta (ns_momI F1) X eta = ns_bp_deta (ns_momI F2) X eta /\
                     ns_bp_deta (ns_momJ F1 U1) X eta = ns_bp_deta (ns_momJ F2 U2) X eta /\
                     ns_bp_deta (ns_momS F1 U1) X eta = ns_bp_deta (ns_momS F2 U2) X eta /\
                     ns_pv (ns_bp_press Pax F1) X eta = ns_pv (ns_bp_press Pax F2) X eta /\
                     ns_peta (ns_bp_press Pax F1) X eta = ns_peta (ns_bp_press Pax F2) X eta /\
                     ns_bp_V0m h U1 X eta = ns_bp_V0m h U2 X eta /\
                     ns_bp_Qm h F1 U1 X eta = ns_bp_Qm h F2 U2 X eta /\
                     ns_bp_Nm h F1 U1 (ns_bp_press Pax F1) X eta =
                     ns_bp_Nm h F2 U2 (ns_bp_press Pax F2) X eta /\
                     ns_bp_ps1m h F1 U1 X eta = ns_bp_ps1m h F2 U2 X eta /\
                     ns_bp_ps2m h F1 U1 (ns_bp_press Pax F1) X eta =
                     ns_bp_ps2m h F2 U2 (ns_bp_press Pax F2) X eta /\
                     ns_profa F1 X eta = ns_profa F2 X eta /\
                     ns_profbs F1 U1 X eta = ns_profbs F2 U2 X eta /\
                     ns_bp_T0thm h F1 U1 X eta = ns_bp_T0thm h F2 U2 X eta /\
                     ns_bp_T0zm h F1 U1 (ns_bp_press Pax F1) X eta =
                     ns_bp_T0zm h F2 U2 (ns_bp_press Pax F2) X eta)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`Xh:real`; `F1:real^2->real^1`; `U1:real^2->real^1`; `F2:real^2->real^1`;
                `U2:real^2->real^1`] NS_T46L44_I_MOM) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(LABEL_TAC "mom")] THEN
  MAP_EVERY X_GEN_TAC [`X:real`; `eta:real`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `vector[X; eta]:real^2 IN V` ASSUME_TAC THENL
   [UNDISCH_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) <= &1} SUBSET V` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[VECTOR_2] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* agreement of the profiles on [Xh,oo) x [-1,1] *)
  SUBGOAL_THEN
   `!y:real^2. Xh <= y$1 /\ abs(y$2) <= &1
               ==> (F1:real^2->real^1) y = F2 y /\ (U1:real^2->real^1) y = U2 y`
  (LABEL_TAC "pr") THENL
   [GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`(y:real^2)$1`; `(y:real^2)$2`] o check (fun th ->
      can (find_term (fun t -> t = `ns_pv (U2:real^2->real^1)`)) (concl th) &&
      not (can (find_term (fun t -> t = `(real_integrable_on)`)) (concl th)))) THEN
    ASM_REWRITE_TAC[NS_T46L44_PV_ETA; DROP_EQ];
    ALL_TAC] THEN
  (* agreement of the moment maps and of the pressures there *)
  SUBGOAL_THEN
   `!y:real^2. Xh <= y$1 /\ abs(y$2) <= &1
       ==> ns_bp_mmap (ns_momM U1) y = ns_bp_mmap (ns_momM U2) y /\
           ns_bp_mmap (ns_momI F1) y = ns_bp_mmap (ns_momI F2) y /\
           ns_bp_mmap (ns_momJ F1 U1) y = ns_bp_mmap (ns_momJ F2 U2) y /\
           ns_bp_mmap (ns_momS F1 U1) y = ns_bp_mmap (ns_momS F2 U2) y /\
           ns_bp_press Pax F1 y = ns_bp_press Pax F2 y`
  (LABEL_TAC "mm") THENL
   [GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_bp_mmap; ns_bp_press] THEN
    REMOVE_THEN "mom" (MP_TAC o SPECL [`(y:real^2)$1`; `(y:real^2)$2`]) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (ns_bp_press Pax (F1:real^2->real^1)) /\
                smooth_map_on V (ns_bp_press Pax (F2:real^2->real^1))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_T46L44_PRESS_EQ] THEN CONJ_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[ETA_AX];
    ALL_TAC] THEN
  (* the values at (X, eta) *)
  REMOVE_THEN "mom" (MP_TAC o SPECL [`X:real`; `eta:real`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  USE_THEN "pr" (MP_TAC o SPEC `vector[X; eta]:real^2`) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[VECTOR_2]; STRIP_TAC] THEN
  SUBGOAL_THEN `ns_pv (F1:real^2->real^1) X eta = ns_pv F2 X eta /\
                ns_pv (U1:real^2->real^1) X eta = ns_pv U2 X eta /\
                ns_pv (ns_bp_press Pax F1) X eta = ns_pv (ns_bp_press Pax F2) X eta`
  STRIP_ASSUME_TAC THENL
   [ASM_REWRITE_TAC[ns_pv; NS_T46L44_PRESS_PV] THEN
    ASM_REWRITE_TAC[GSYM ns_pv; NS_T46L44_PRESS_PV];
    ALL_TAC] THEN
  (* the derivatives at (X, eta), including one-sided cases *)
  SUBGOAL_THEN
   `partial_derivative 1 (F1:real^2->real^1) (vector[X; eta]:real^2) =
    partial_derivative 1 (F2:real^2->real^1) (vector[X; eta]) /\
    partial_derivative 1 (U1:real^2->real^1) (vector[X; eta]) =
    partial_derivative 1 (U2:real^2->real^1) (vector[X; eta])`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_T46L44_I_PD THEN
    MAP_EVERY EXISTS_TAC [`V:real^2->bool`; `Xh:real`] THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN USE_THEN "pr" (MP_TAC o SPEC `y:real^2`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_bp_deta (ns_momM U1) X eta = ns_bp_deta (ns_momM U2) X eta /\
    ns_bp_deta (ns_momI F1) X eta = ns_bp_deta (ns_momI F2) X eta /\
    ns_bp_deta (ns_momJ F1 U1) X eta = ns_bp_deta (ns_momJ F2 U2) X eta /\
    ns_bp_deta (ns_momS F1 U1) X eta = ns_bp_deta (ns_momS F2 U2) X eta /\
    ns_peta (ns_bp_press Pax F1) X eta = ns_peta (ns_bp_press Pax F2) X eta`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_bp_deta; ns_peta] THEN REPEAT CONJ_TAC THEN AP_TERM_TAC THEN
    MATCH_MP_TAC NS_T46L44_I_PD THEN
    MAP_EVERY EXISTS_TAC [`V:real^2->bool`; `Xh:real`] THEN ASM_REWRITE_TAC[] THEN
    REPEAT STRIP_TAC THEN USE_THEN "mm" (MP_TAC o SPEC `y:real^2`) THEN
    (ANTS_TAC THENL [ASM_REWRITE_TAC[]; SIMP_TAC[]]);
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_bp_V0m; ns_bp_Qm; ns_bp_Wm; ns_bp_Nm; ns_bp_ps1m; ns_bp_ps2m;
              ns_profa; ns_profbs; ns_bp_T0thm; ns_bp_T0zm; ns_profH; ns_profE; ns_pX] THEN
  ASM_REWRITE_TAC[]);;

(* ========================================================================= *)
(* f2: a pointwise calculus of eta-jet bounds.  For a real function f of     *)
(* w = (X, eta), ns_t46l44_jb k f w B says that the eta-derivatives of order *)
(* at most k of lift o f at the point w (iterated_partial (REPLICATE r 2))   *)
(* have norm at most B.  The closure rules hold for maps smooth on an open   *)
(* set V containing w; they are pointwise (the constant depends only on the *)
(* constants of the inputs), so closed regions like the strip of Lemma 4.4  *)
(* (ii) need no special treatment.                                           *)
(* ========================================================================= *)

let ns_t46l44_jb = new_definition
 `ns_t46l44_jb k (f:real^2->real) (w:real^2) B <=>
    !r. r <= k ==> norm(iterated_partial (REPLICATE r 2) (\y. lift(f y)) w) <= B`;;

let NS_T46L44_REPLICATE_SNOC = prove
 (`!n (x:num). REPLICATE (SUC n) x = APPEND (REPLICATE n x) [x]`,
  INDUCT_TAC THEN GEN_TAC THENL
   [REWRITE_TAC[REPLICATE; APPEND];
    GEN_REWRITE_TAC LAND_CONV [REPLICATE] THEN
    GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [REPLICATE] THEN
    ASM_REWRITE_TAC[APPEND]]);;

let NS_T46L44_IP_REPLICATE_SUC = prove
 (`!r (f:real^2->real^1).
     iterated_partial (REPLICATE (SUC r) 2) f =
     iterated_partial (REPLICATE r 2) (partial_derivative 2 f)`,
  REWRITE_TAC[NS_T46L44_REPLICATE_SNOC; NS_JET_ITERATED_PARTIAL_SNOC]);;

let NS_T46L44_JB_0 = prove
 (`!(f:real^2->real) w B. ns_t46l44_jb 0 f w B <=> abs(f w) <= B`,
  REWRITE_TAC[ns_t46l44_jb; LE; FORALL_UNWIND_THM2; REPLICATE; iterated_partial;
              NORM_LIFT]);;

let NS_T46L44_JB_SUC = prove
 (`!k (f:real^2->real) w B.
     ns_t46l44_jb (SUC k) f w B <=>
     abs(f w) <= B /\
     ns_t46l44_jb k (\y. drop(partial_derivative 2 (\y. lift(f y)) y)) w B`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_t46l44_jb; LIFT_DROP; ETA_AX] THEN
  EQ_TAC THEN REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN
    REWRITE_TAC[LE_0; REPLICATE; iterated_partial; NORM_LIFT];
    FIRST_X_ASSUM(MP_TAC o SPEC `SUC r`) THEN
    ASM_REWRITE_TAC[LE_SUC; NS_T46L44_IP_REPLICATE_SUC];
    POP_ASSUM MP_TAC THEN STRUCT_CASES_TAC(SPEC `r:num` num_CASES) THENL
     [ASM_REWRITE_TAC[REPLICATE; iterated_partial; NORM_LIFT];
      REWRITE_TAC[NS_T46L44_IP_REPLICATE_SUC; LE_SUC] THEN ASM_SIMP_TAC[]]]);;

let NS_T46L44_JB_MONO = prove
 (`!j k (f:real^2->real) w A B.
     ns_t46l44_jb k f w A /\ j <= k /\ A <= B ==> ns_t46l44_jb j f w B`,
  REWRITE_TAC[ns_t46l44_jb] THEN REPEAT STRIP_TAC THEN
  TRANS_TAC REAL_LE_TRANS `A:real` THEN ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC);;

let NS_T46L44_JB_POS = prove
 (`!k (f:real^2->real) w B. ns_t46l44_jb k f w B ==> &0 <= B`,
  REWRITE_TAC[ns_t46l44_jb] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `0`) THEN REWRITE_TAC[LE_0] THEN
  MESON_TAC[NORM_POS_LE; REAL_LE_TRANS]);;

let NS_T46L44_JB_LOCAL = prove
 (`!k V (f:real^2->real) g w B.
     open V /\ w IN V /\ (!y. y IN V ==> f y = g y)
     ==> (ns_t46l44_jb k f w B <=> ns_t46l44_jb k g w B)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_t46l44_jb] THEN
  SUBGOAL_THEN
   `!r. iterated_partial (REPLICATE r 2) (\y. lift((f:real^2->real) y)) w =
        iterated_partial (REPLICATE r 2) (\y. lift(g y)) w`
   (fun th -> REWRITE_TAC[th]) THEN
  GEN_TAC THEN MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN
  EXISTS_TAC `V:real^2->bool` THEN ASM_SIMP_TAC[]);;

(* Iterated partials of linear combinations of smooth maps on an open set.  *)
let NS_T46L44_IP_LIN = prove
 (`!l V (f:real^2->real^1) g a b.
      open V /\ smooth_map_on V f /\ smooth_map_on V g
      ==> !x. x IN V
              ==> iterated_partial l (\x. a % f x + b % g x) x =
                  a % iterated_partial l f x + b % iterated_partial l g x`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial] THEN
  MAP_EVERY X_GEN_TAC
   [`V:real^2->bool`; `f:real^2->real^1`; `g:real^2->real^1`; `a:real`; `b:real`] THEN
  STRIP_TAC THEN X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
  TRANS_TAC EQ_TRANS
   `partial_derivative h
      (\y. a % iterated_partial t (f:real^2->real^1) y + b % iterated_partial t g y)
      (x:real^2)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(iterated_partial t (f:real^2->real^1)) differentiable (at x) /\
    (iterated_partial t (g:real^2->real^1)) differentiable (at x)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `V:real^2->bool` THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:num`; `\y. a % iterated_partial t (f:real^2->real^1) y`;
                 `\y. b % iterated_partial t (g:real^2->real^1) y`; `x:real^2`]
                PARTIAL_DERIVATIVE_ADD) THEN
  ASM_SIMP_TAC[DIFFERENTIABLE_CMUL; PARTIAL_DERIVATIVE_CMUL; ETA_AX]);;

let NS_T46L44_IP_LIN_R = prove
 (`!l V (f:real^2->real) g a b x.
      open V /\ smooth_map_on V (\y. lift(f y)) /\ smooth_map_on V (\y. lift(g y)) /\
      x IN V
      ==> iterated_partial l (\y. lift(a * f y + b * g y)) x =
          a % iterated_partial l (\y. lift(f y)) x +
          b % iterated_partial l (\y. lift(g y)) x`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_ADD; LIFT_CMUL] THEN
  MP_TAC(ISPECL [`l:num list`; `V:real^2->bool`; `\y. lift((f:real^2->real) y)`;
                 `\y. lift((g:real^2->real) y)`; `a:real`; `b:real`] NS_T46L44_IP_LIN) THEN
  ASM_SIMP_TAC[]);;

let NS_T46L44_JB_LIN = prove
 (`!k V (f:real^2->real) g w a b A B.
     open V /\ smooth_map_on V (\y. lift(f y)) /\ smooth_map_on V (\y. lift(g y)) /\
     w IN V /\ ns_t46l44_jb k f w A /\ ns_t46l44_jb k g w B
     ==> ns_t46l44_jb k (\y. a * f y + b * g y) w (abs a * A + abs b * B)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_t46l44_jb] THEN STRIP_TAC THEN
  X_GEN_TAC `r:num` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`REPLICATE r 2`; `V:real^2->bool`; `f:real^2->real`; `g:real^2->real`;
                 `a:real`; `b:real`; `w:real^2`] NS_T46L44_IP_LIN_R) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC NORM_TRIANGLE_LE THEN REWRITE_TAC[NORM_MUL] THEN
  MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[REAL_ABS_POS]);;

let NS_T46L44_JB_ADD = prove
 (`!k V (f:real^2->real) g w A B.
     open V /\ smooth_map_on V (\y. lift(f y)) /\ smooth_map_on V (\y. lift(g y)) /\
     w IN V /\ ns_t46l44_jb k f w A /\ ns_t46l44_jb k g w B
     ==> ns_t46l44_jb k (\y. f y + g y) w (A + B)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num`; `V:real^2->bool`; `f:real^2->real`; `g:real^2->real`;
                 `w:real^2`; `&1`; `&1`; `A:real`; `B:real`] NS_T46L44_JB_LIN) THEN
  ASM_REWRITE_TAC[REAL_MUL_LID; REAL_ABS_1]);;

let NS_T46L44_JB_SUB = prove
 (`!k V (f:real^2->real) g w A B.
     open V /\ smooth_map_on V (\y. lift(f y)) /\ smooth_map_on V (\y. lift(g y)) /\
     w IN V /\ ns_t46l44_jb k f w A /\ ns_t46l44_jb k g w B
     ==> ns_t46l44_jb k (\y. f y - g y) w (A + B)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num`; `V:real^2->bool`; `f:real^2->real`; `g:real^2->real`;
                 `w:real^2`; `&1`; `-- &1`; `A:real`; `B:real`] NS_T46L44_JB_LIN) THEN
  ASM_REWRITE_TAC[REAL_MUL_LID; REAL_ABS_1; REAL_ABS_NEG; REAL_MUL_LNEG;
                  GSYM real_sub]);;

let NS_T46L44_JB_NEG = prove
 (`!k V (f:real^2->real) w A.
     open V /\ smooth_map_on V (\y. lift(f y)) /\ w IN V /\ ns_t46l44_jb k f w A
     ==> ns_t46l44_jb k (\y. --(f y)) w A`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`k:num`; `V:real^2->bool`; `f:real^2->real`; `f:real^2->real`;
                 `w:real^2`; `-- &1`; `&0`; `A:real`; `A:real`] NS_T46L44_JB_LIN) THEN
  ASM_REWRITE_TAC[REAL_MUL_LID; REAL_ABS_1; REAL_ABS_NEG; REAL_MUL_LNEG; REAL_ABS_0;
                  REAL_MUL_LZERO; REAL_ADD_RID]);;

(* ------------------------------------------------------------------------- *)
(* Products (Leibniz rule bound 2^k A B) and reciprocals.                    *)
(* ------------------------------------------------------------------------- *)

let NS_T46L44_PD_MUL = prove
 (`!i (f:real^2->real) g y.
     (\y. lift(f y)) differentiable (at y) /\ (\y. lift(g y)) differentiable (at y)
     ==> partial_derivative i (\y. lift(f y * g y)) y =
         lift(f y * drop(partial_derivative i (\y. lift(g y)) y) +
              drop(partial_derivative i (\y. lift(f y)) y) * g y)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`i:num`; `\y. lift((f:real^2->real) y)`; `\y. lift((g:real^2->real) y)`;
                 `y:real^2`] PARTIAL_DERIVATIVE_MUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP] THEN REWRITE_TAC[LIFT_ADD; LIFT_CMUL; LIFT_DROP]);;

let NS_T46L44_SMOOTH_DERIV = prove
 (`!V (f:real^2->real).
     open V /\ smooth_map_on V (\y. lift(f y))
     ==> smooth_map_on V (\y. lift(drop(partial_derivative 2 (\y. lift(f y)) y)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN ASM_REWRITE_TAC[]);;

let NS_T46L44_JB_MUL = prove
 (`!k V (f:real^2->real) g w A B.
     open V /\ smooth_map_on V (\y. lift(f y)) /\ smooth_map_on V (\y. lift(g y)) /\
     w IN V /\ ns_t46l44_jb k f w A /\ ns_t46l44_jb k g w B
     ==> ns_t46l44_jb k (\y. f y * g y) w (&2 pow k * A * B)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[NS_T46L44_JB_0; real_pow; REAL_MUL_LID; REAL_ABS_MUL] THEN
    REPEAT STRIP_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_t46l44_jb k (f:real^2->real) w A /\ ns_t46l44_jb k (g:real^2->real) w B`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_T46L44_JB_MONO THEN EXISTS_TAC `SUC k` THENL
     [EXISTS_TAC `A:real`; EXISTS_TAC `B:real`] THEN
    ASM_REWRITE_TAC[REAL_LE_REFL] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= A /\ &0 <= B` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_T46L44_JB_POS]; ALL_TAC] THEN
  UNDISCH_TAC `ns_t46l44_jb (SUC k) (f:real^2->real) w A` THEN
  UNDISCH_TAC `ns_t46l44_jb (SUC k) (g:real^2->real) w B` THEN
  REWRITE_TAC[NS_T46L44_JB_SUC] THEN REPEAT STRIP_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN TRANS_TAC REAL_LE_TRANS `A * B:real` THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_MUL] THEN
      MATCH_MP_TAC REAL_POW_LE_1 THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `df = \y. drop(partial_derivative 2 (\y. lift((f:real^2->real) y)) y)` THEN
  ABBREV_TAC `dg = \y. drop(partial_derivative 2 (\y. lift((g:real^2->real) y)) y)` THEN
  SUBGOAL_THEN
   `smooth_map_on V (\y. lift((df:real^2->real) y)) /\
    smooth_map_on V (\y. lift((dg:real^2->real) y))`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["df"; "dg"] THEN REWRITE_TAC[] THEN
    ASM_SIMP_TAC[NS_T46L44_SMOOTH_DERIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num`; `V:real^2->bool`;
                 `\y. drop(partial_derivative 2 (\y. lift((f:real^2->real) y * g y)) y)`;
                 `\y. (f:real^2->real) y * dg y + df y * (g:real^2->real) y`;
                 `w:real^2`; `&2 pow SUC k * A * B`] NS_T46L44_JB_LOCAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["df"; "dg"] THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(\y. lift((f:real^2->real) y)) differentiable (at y) /\
      (\y. lift((g:real^2->real) y)) differentiable (at y)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[NS_T46L44_PD_MUL; LIFT_DROP]];
    DISCH_THEN SUBST1_TAC] THEN
  SUBGOAL_THEN `&2 pow SUC k * A * B = &2 pow k * A * B + &2 pow k * A * B` SUBST1_TAC THENL
   [REWRITE_TAC[real_pow] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_T46L44_JB_ADD THEN EXISTS_TAC `V:real^2->bool` THEN
  ASM_SIMP_TAC[NS_T46L44_SL_MUL] THEN CONJ_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `V:real^2->bool` THEN
  ASM_REWRITE_TAC[]);;

let NS_T46L44_PD_INV = prove
 (`!i (f:real^2->real) y.
     (\y. lift(f y)) differentiable (at y) /\ ~(f y = &0)
     ==> partial_derivative i (\y. lift(inv(f y))) y =
         lift(--(inv(f y) * (inv(f y) * drop(partial_derivative i (\y. lift(f y)) y))))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\y. lift(inv((f:real^2->real) y))) = (lift o inv o drop) o (\y. lift(f y))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP]; ALL_TAC] THEN
  MP_TAC(ISPEC `lift((f:real^2->real) y)` HAS_DERIVATIVE_LIFT_INV) THEN
  ASM_REWRITE_TAC[LIFT_DROP] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`i:num`; `\y. lift((f:real^2->real) y)`; `lift o inv o drop`; `y:real^2`]
                PARTIAL_DERIVATIVE_CHAIN) THEN
  ANTS_TAC THENL [ASM_MESON_TAC[differentiable]; DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[] THEN
  FIRST_ASSUM(SUBST1_TAC o MATCH_MP HAS_FRECHET_DERIVATIVE_UNIQUE_AT) THEN
  REWRITE_TAC[LIFT_NEG; LIFT_CMUL; LIFT_DROP; VECTOR_MUL_ASSOC; VECTOR_MUL_LNEG;
              REAL_POW_2; REAL_INV_MUL]);;

let NS_T46L44_JB_INV = prove
 (`!k e B. &0 < e
     ==> ?R. !V (f:real^2->real) w.
               open V /\ smooth_map_on V (\y. lift(f y)) /\
               (!y. y IN V ==> ~(f y = &0)) /\
               w IN V /\ e <= abs(f w) /\ ns_t46l44_jb k f w B
               ==> ns_t46l44_jb k (\y. inv(f y)) w R`,
  INDUCT_TAC THENL
   [REPEAT STRIP_TAC THEN EXISTS_TAC `inv e` THEN
    REWRITE_TAC[NS_T46L44_JB_0; REAL_ABS_INV] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`e:real`; `B:real`]) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_TAC `R:real`) THEN
  EXISTS_TAC `max (inv e) (&2 pow k * R * (&2 pow k * R * B))` THEN
  MAP_EVERY X_GEN_TAC [`V:real^2->bool`; `f:real^2->real`; `w:real^2`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_t46l44_jb k (f:real^2->real) w B` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L44_JB_MONO THEN MAP_EVERY EXISTS_TAC [`SUC k`; `B:real`] THEN
    ASM_REWRITE_TAC[REAL_LE_REFL] THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_t46l44_jb k (\y. inv((f:real^2->real) y)) w R` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on V (\y. lift(inv((f:real^2->real) y)))` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L44_SL_INV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  UNDISCH_TAC `ns_t46l44_jb (SUC k) (f:real^2->real) w B` THEN
  REWRITE_TAC[NS_T46L44_JB_SUC] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `x <= a ==> x <= max a b`) THEN
    REWRITE_TAC[REAL_ABS_INV] THEN MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ABBREV_TAC `df = \y. drop(partial_derivative 2 (\y. lift((f:real^2->real) y)) y)` THEN
  SUBGOAL_THEN `smooth_map_on V (\y. lift((df:real^2->real) y))` ASSUME_TAC THENL
   [EXPAND_TAC "df" THEN REWRITE_TAC[] THEN ASM_SIMP_TAC[NS_T46L44_SMOOTH_DERIV];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`k:num`; `V:real^2->bool`;
                 `\y. drop(partial_derivative 2 (\y. lift(inv((f:real^2->real) y))) y)`;
                 `\y. --(inv((f:real^2->real) y) * (inv(f y) * df y))`;
                 `w:real^2`; `max (inv e) (&2 pow k * R * (&2 pow k * R * B))`]
                NS_T46L44_JB_LOCAL) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN
    EXPAND_TAC "df" THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN `(\y. lift((f:real^2->real) y)) differentiable (at y)` ASSUME_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `V:real^2->bool` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[NS_T46L44_PD_INV; LIFT_DROP]];
    DISCH_THEN SUBST1_TAC] THEN
  MATCH_MP_TAC NS_T46L44_JB_MONO THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `&2 pow k * R * (&2 pow k * R * B)`] THEN
  REWRITE_TAC[LE_REFL; REAL_ARITH `b <= max a b`] THEN
  MATCH_MP_TAC NS_T46L44_JB_NEG THEN EXISTS_TAC `V:real^2->bool` THEN
  ASM_SIMP_TAC[NS_T46L44_SL_MUL] THEN
  MATCH_MP_TAC NS_T46L44_JB_MUL THEN EXISTS_TAC `V:real^2->bool` THEN
  ASM_SIMP_TAC[NS_T46L44_SL_MUL] THEN
  MATCH_MP_TAC NS_T46L44_JB_MUL THEN EXISTS_TAC `V:real^2->bool` THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "df" THEN ASM_REWRITE_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Constants, functions of X = w$1 alone, and the coordinate eta = w$2.      *)
(* ------------------------------------------------------------------------- *)

let NS_T46L44_IP_CONST = prove
 (`!l (c:real^1). iterated_partial l (\y:real^2. c) =
                  if l = [] then (\y. c) else (\y. vec 0)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial; NOT_CONS_NIL] THEN
  GEN_TAC THEN ASM_REWRITE_TAC[] THEN COND_CASES_TAC THEN
  REWRITE_TAC[FUN_EQ_THM; PARTIAL_DERIVATIVE_CONST]);;

let NS_T46L44_JB_CONST = prove
 (`!k c (w:real^2). ns_t46l44_jb k (\y. c) w (abs c)`,
  REWRITE_TAC[ns_t46l44_jb; NS_T46L44_IP_CONST] THEN REPEAT STRIP_TAC THEN
  COND_CASES_TAC THEN REWRITE_TAC[NORM_LIFT; NORM_0; REAL_ABS_POS; REAL_LE_REFL]);;

let NS_T46L44_PD2_XFUN = prove
 (`!(g:real->real) (y:real^2).
     (\x:real^2. lift(g(x$1))) differentiable (at y)
     ==> partial_derivative 2 (\x. lift(g(x$1))) y = vec 0`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(MP_TAC o REWRITE_RULE[FRECHET_DERIVATIVE_WORKS]) THEN
  ABBREV_TAC `G' = frechet_derivative (\x:real^2. lift(g(x$1))) (at y)` THEN
  DISCH_TAC THEN
  SUBGOAL_THEN
   `(((\x:real^2. lift(g(x$1))) o (\t:real^1. y + drop t % basis 2)) has_derivative
     ((G':real^2->real^1) o (\d:real^1. drop d % basis 2))) (at (lift(&0)))`
  MP_TAC THENL
   [MATCH_MP_TAC DIFF_CHAIN_AT THEN REWRITE_TAC[HAS_DERIVATIVE_LINE_PARAM] THEN
    ASM_REWRITE_TAC[LIFT_DROP; VECTOR_MUL_LZERO; VECTOR_ADD_RID];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\x:real^2. lift(g(x$1))) o (\t:real^1. y + drop t % basis 2)) =
    (\t. lift(g((y:real^2)$1)))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
    SIMP_TAC[BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN
    REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID];
    ALL_TAC] THEN
  DISCH_TAC THEN
  MP_TAC(ISPECL [`\t:real^1. lift(g((y:real^2)$1))`;
                 `(G':real^2->real^1) o (\d:real^1. drop d % basis 2)`;
                 `\h:real^1. vec 0:real^1`; `lift(&0)`] FRECHET_DERIVATIVE_UNIQUE_AT) THEN
  ASM_REWRITE_TAC[HAS_DERIVATIVE_CONST] THEN
  DISCH_THEN(MP_TAC o C AP_THM `lift(&1)`) THEN
  REWRITE_TAC[o_THM; LIFT_DROP; VECTOR_MUL_LID] THEN
  ASM_REWRITE_TAC[partial_derivative]);;

let NS_T46L44_IP_XFUN = prove
 (`!V (g:real->real) r y.
     open V /\ smooth_map_on V (\x:real^2. lift(g(x$1))) /\ y IN V
     ==> iterated_partial (REPLICATE (SUC r) 2) (\x. lift(g(x$1))) y = vec 0`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NS_T46L44_IP_REPLICATE_SUC] THEN
  TRANS_TAC EQ_TRANS `iterated_partial (REPLICATE r 2) (\x:real^2. vec 0:real^1) y` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_JET_ITERATED_PARTIAL_LOCAL_AT THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_T46L44_PD2_XFUN THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `V:real^2->bool` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[NS_T46L44_IP_CONST] THEN COND_CASES_TAC THEN REWRITE_TAC[]]);;

let NS_T46L44_JB_XFUN = prove
 (`!k V (g:real->real) w.
     open V /\ smooth_map_on V (\x:real^2. lift(g(x$1))) /\ w IN V
     ==> ns_t46l44_jb k (\x. g(x$1)) w (abs(g(w$1)))`,
  REWRITE_TAC[ns_t46l44_jb] THEN REPEAT STRIP_TAC THEN
  STRUCT_CASES_TAC(SPEC `r:num` num_CASES) THENL
   [REWRITE_TAC[REPLICATE; iterated_partial; NORM_LIFT; REAL_LE_REFL];
    MP_TAC(ISPECL [`V:real^2->bool`; `g:real->real`; `n:num`; `w:real^2`]
                  NS_T46L44_IP_XFUN) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[NORM_0; REAL_ABS_POS]]);;

let NS_T46L44_PD2_ETA = prove
 (`partial_derivative 2 (\y:real^2. lift(y$2)) = (\y. lift(&1))`,
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `x:real^2` THEN
  MP_TAC(ISPECL [`2`; `\y:real^2. lift(y$2)`; `x:real^2`] PARTIAL_DERIVATIVE_LINEAR) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC LINEAR_LIFT_DOLLAR_COMPONENT THEN REWRITE_TAC[DIMINDEX_2] THEN ARITH_TAC;
    DISCH_THEN SUBST1_TAC THEN SIMP_TAC[BASIS_COMPONENT; DIMINDEX_2; ARITH]]);;

let NS_T46L44_JB_ETA = prove
 (`!k (w:real^2). ns_t46l44_jb k (\y. y$2) w (max (&1) (abs(w$2)))`,
  REWRITE_TAC[ns_t46l44_jb] THEN REPEAT STRIP_TAC THEN
  STRUCT_CASES_TAC(SPEC `r:num` num_CASES) THENL
   [REWRITE_TAC[REPLICATE; iterated_partial; NORM_LIFT] THEN REAL_ARITH_TAC;
    REWRITE_TAC[NS_T46L44_IP_REPLICATE_SUC; NS_T46L44_PD2_ETA; NS_T46L44_IP_CONST] THEN
    COND_CASES_TAC THEN REWRITE_TAC[NORM_LIFT; NORM_0] THEN REAL_ARITH_TAC]);;

(* ========================================================================= *)
(* f3: families of real functions f d of w, indexed by data d in a class P, *)
(* each smooth on an open set V d containing the fixed set S.               *)
(* ns_t46l44_ub: the eta-jets of order <= k are bounded on S uniformly in d. *)
(* ns_t46l44_us: they are bounded by C e(d), C uniform in d ("small").       *)
(* The closure rules turn an algebraic expression of bounded and small      *)
(* families into a bound with a constant that does not depend on the data,  *)
(* which is how the constant of (4.17) is obtained.                          *)
(* ========================================================================= *)

let ns_t46l44_ctx = new_definition
 `ns_t46l44_ctx (P:D->bool) (V:D->real^2->bool) (S:real^2->bool) <=>
    !d. P d ==> open(V d) /\ S SUBSET V d`;;

let ns_t46l44_ub = new_definition
 `ns_t46l44_ub (P:D->bool) (V:D->real^2->bool) (S:real^2->bool) k (f:D->real^2->real) <=>
    (!d. P d ==> open(V d) /\ S SUBSET V d /\ smooth_map_on (V d) (\y. lift(f d y))) /\
    (?B. !d w. P d /\ w IN S ==> ns_t46l44_jb k (f d) w B)`;;

let ns_t46l44_us = new_definition
 `ns_t46l44_us (P:D->bool) (V:D->real^2->bool) (S:real^2->bool) k (e:D->real)
               (f:D->real^2->real) <=>
    (!d. P d ==> open(V d) /\ S SUBSET V d /\ smooth_map_on (V d) (\y. lift(f d y))) /\
    (?C. !d w. P d /\ w IN S ==> ns_t46l44_jb k (f d) w (C * e d))`;;

let NS_T46L44_IN_SUBSET = prove
 (`!s t (x:real^2). s SUBSET t /\ x IN s ==> x IN t`,
  SET_TAC[]);;

let NS_T46L44_UB_CONST = prove
 (`!P V S k c. ns_t46l44_ctx P V S ==> ns_t46l44_ub P V S k (\d:D w:real^2. c)`,
  REWRITE_TAC[ns_t46l44_ctx; ns_t46l44_ub] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_CONST] THEN EXISTS_TAC `abs c` THEN
  REWRITE_TAC[NS_T46L44_JB_CONST]);;

let NS_T46L44_UB_ADD = prove
 (`!P V S k (f:D->real^2->real) g.
     ns_t46l44_ub P V S k f /\ ns_t46l44_ub P V S k g
     ==> ns_t46l44_ub P V S k (\d w. f d w + g d w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_t46l44_ub] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (LABEL_TAC "sf") (X_CHOOSE_TAC `B1:real`))
    (CONJUNCTS_THEN2 (LABEL_TAC "sg") (X_CHOOSE_TAC `B2:real`))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `d:D` THEN DISCH_TAC THEN
    REMOVE_THEN "sf" (MP_TAC o SPEC `d:D`) THEN REMOVE_THEN "sg" (MP_TAC o SPEC `d:D`) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46L44_SL_ADD THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `B1 + B2:real` THEN MAP_EVERY X_GEN_TAC [`d:D`; `w:real^2`] THEN
    STRIP_TAC THEN
    REMOVE_THEN "sf" (MP_TAC o SPEC `d:D`) THEN REMOVE_THEN "sg" (MP_TAC o SPEC `d:D`) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(w:real^2) IN (V:D->real^2->bool) d` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_T46L44_IN_SUBSET THEN EXISTS_TAC `S:real^2->bool` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_T46L44_JB_ADD THEN EXISTS_TAC `(V:D->real^2->bool) d` THEN
    ASM_SIMP_TAC[ETA_AX]]);;

let NS_T46L44_UB_SUB = prove
 (`!P V S k (f:D->real^2->real) g.
     ns_t46l44_ub P V S k f /\ ns_t46l44_ub P V S k g
     ==> ns_t46l44_ub P V S k (\d w. f d w - g d w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_t46l44_ub] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (LABEL_TAC "sf") (X_CHOOSE_TAC `B1:real`))
    (CONJUNCTS_THEN2 (LABEL_TAC "sg") (X_CHOOSE_TAC `B2:real`))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `d:D` THEN DISCH_TAC THEN
    REMOVE_THEN "sf" (MP_TAC o SPEC `d:D`) THEN REMOVE_THEN "sg" (MP_TAC o SPEC `d:D`) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46L44_SL_SUB THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `B1 + B2:real` THEN MAP_EVERY X_GEN_TAC [`d:D`; `w:real^2`] THEN
    STRIP_TAC THEN
    REMOVE_THEN "sf" (MP_TAC o SPEC `d:D`) THEN REMOVE_THEN "sg" (MP_TAC o SPEC `d:D`) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(w:real^2) IN (V:D->real^2->bool) d` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_T46L44_IN_SUBSET THEN EXISTS_TAC `S:real^2->bool` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_T46L44_JB_SUB THEN EXISTS_TAC `(V:D->real^2->bool) d` THEN
    ASM_SIMP_TAC[ETA_AX]]);;

let NS_T46L44_UB_MUL = prove
 (`!P V S k (f:D->real^2->real) g.
     ns_t46l44_ub P V S k f /\ ns_t46l44_ub P V S k g
     ==> ns_t46l44_ub P V S k (\d w. f d w * g d w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_t46l44_ub] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (LABEL_TAC "sf") (X_CHOOSE_TAC `B1:real`))
    (CONJUNCTS_THEN2 (LABEL_TAC "sg") (X_CHOOSE_TAC `B2:real`))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `d:D` THEN DISCH_TAC THEN
    REMOVE_THEN "sf" (MP_TAC o SPEC `d:D`) THEN REMOVE_THEN "sg" (MP_TAC o SPEC `d:D`) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46L44_SL_MUL THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `&2 pow k * B1 * B2` THEN MAP_EVERY X_GEN_TAC [`d:D`; `w:real^2`] THEN
    STRIP_TAC THEN
    REMOVE_THEN "sf" (MP_TAC o SPEC `d:D`) THEN REMOVE_THEN "sg" (MP_TAC o SPEC `d:D`) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(w:real^2) IN (V:D->real^2->bool) d` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_T46L44_IN_SUBSET THEN EXISTS_TAC `S:real^2->bool` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_T46L44_JB_MUL THEN EXISTS_TAC `(V:D->real^2->bool) d` THEN
    ASM_SIMP_TAC[ETA_AX]]);;

let NS_T46L44_UB_NEG = prove
 (`!P V S k (f:D->real^2->real).
     ns_t46l44_ub P V S k f ==> ns_t46l44_ub P V S k (\d w. --(f d w))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_t46l44_ub] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sf") (X_CHOOSE_TAC `B1:real`)) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `d:D` THEN DISCH_TAC THEN REMOVE_THEN "sf" (MP_TAC o SPEC `d:D`) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46L44_SL_NEG THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `B1:real` THEN MAP_EVERY X_GEN_TAC [`d:D`; `w:real^2`] THEN
    STRIP_TAC THEN REMOVE_THEN "sf" (MP_TAC o SPEC `d:D`) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(w:real^2) IN (V:D->real^2->bool) d` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_T46L44_IN_SUBSET THEN EXISTS_TAC `S:real^2->bool` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_T46L44_JB_NEG THEN EXISTS_TAC `(V:D->real^2->bool) d` THEN
    ASM_SIMP_TAC[ETA_AX]]);;

let NS_T46L44_UB_INV = prove
 (`!P V S k (f:D->real^2->real).
     ns_t46l44_ub P V S k f /\
     (!d y. P d /\ y IN V d ==> ~(f d y = &0)) /\
     (?e. &0 < e /\ !d w. P d /\ w IN S ==> e <= abs(f d w))
     ==> ns_t46l44_ub P V S k (\d w. inv(f d w))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_t46l44_ub] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (LABEL_TAC "sf") (X_CHOOSE_TAC `B:real`))
    (CONJUNCTS_THEN2 (LABEL_TAC "nz") (X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `d:D` THEN DISCH_TAC THEN REMOVE_THEN "sf" (MP_TAC o SPEC `d:D`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46L44_SL_INV THEN ASM_SIMP_TAC[];
    MP_TAC(SPECL [`k:num`; `e:real`; `B:real`] NS_T46L44_JB_INV) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `R:real`) THEN
    EXISTS_TAC `R:real` THEN MAP_EVERY X_GEN_TAC [`d:D`; `w:real^2`] THEN STRIP_TAC THEN
    REMOVE_THEN "sf" (MP_TAC o SPEC `d:D`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(w:real^2) IN (V:D->real^2->bool) d` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_T46L44_IN_SUBSET THEN EXISTS_TAC `S:real^2->bool` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    FIRST_X_ASSUM(MATCH_MP_TAC o check (fun th -> is_forall(concl th) &&
      can (find_term (fun t -> t = `R:real`)) (concl th))) THEN
    EXISTS_TAC `(V:D->real^2->bool) d` THEN ASM_SIMP_TAC[ETA_AX]]);;

let NS_T46L44_UB_EQ = prove
 (`!P V S k (f:D->real^2->real) g.
     (!d y. P d /\ y IN V d ==> f d y = g d y) /\ ns_t46l44_ub P V S k g
     ==> ns_t46l44_ub P V S k f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_t46l44_ub] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "eq")
    (CONJUNCTS_THEN2 (LABEL_TAC "sg") (X_CHOOSE_TAC `B:real`))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `d:D` THEN DISCH_TAC THEN REMOVE_THEN "sg" (MP_TAC o SPEC `d:D`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `\y. lift((g:D->real^2->real) d y)` THEN ASM_SIMP_TAC[];
    EXISTS_TAC `B:real` THEN MAP_EVERY X_GEN_TAC [`d:D`; `w:real^2`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:num`; `(V:D->real^2->bool) d`; `(f:D->real^2->real) d`;
                   `(g:D->real^2->real) d`; `w:real^2`; `B:real`] NS_T46L44_JB_LOCAL) THEN
    REMOVE_THEN "sg" (MP_TAC o SPEC `d:D`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(w:real^2) IN (V:D->real^2->bool) d` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_T46L44_IN_SUBSET THEN EXISTS_TAC `S:real^2->bool` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[]]);;

let NS_T46L44_US_ADD = prove
 (`!P V S k e (f:D->real^2->real) g.
     ns_t46l44_us P V S k e f /\ ns_t46l44_us P V S k e g
     ==> ns_t46l44_us P V S k e (\d w. f d w + g d w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_t46l44_us] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (LABEL_TAC "sf") (X_CHOOSE_TAC `C1:real`))
    (CONJUNCTS_THEN2 (LABEL_TAC "sg") (X_CHOOSE_TAC `C2:real`))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `d:D` THEN DISCH_TAC THEN
    REMOVE_THEN "sf" (MP_TAC o SPEC `d:D`) THEN REMOVE_THEN "sg" (MP_TAC o SPEC `d:D`) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46L44_SL_ADD THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `C1 + C2:real` THEN MAP_EVERY X_GEN_TAC [`d:D`; `w:real^2`] THEN
    STRIP_TAC THEN
    REMOVE_THEN "sf" (MP_TAC o SPEC `d:D`) THEN REMOVE_THEN "sg" (MP_TAC o SPEC `d:D`) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(w:real^2) IN (V:D->real^2->bool) d` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_T46L44_IN_SUBSET THEN EXISTS_TAC `S:real^2->bool` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ADD_RDISTRIB] THEN
    MATCH_MP_TAC NS_T46L44_JB_ADD THEN EXISTS_TAC `(V:D->real^2->bool) d` THEN
    ASM_SIMP_TAC[ETA_AX]]);;

let NS_T46L44_US_SUB = prove
 (`!P V S k e (f:D->real^2->real) g.
     ns_t46l44_us P V S k e f /\ ns_t46l44_us P V S k e g
     ==> ns_t46l44_us P V S k e (\d w. f d w - g d w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_t46l44_us] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (LABEL_TAC "sf") (X_CHOOSE_TAC `C1:real`))
    (CONJUNCTS_THEN2 (LABEL_TAC "sg") (X_CHOOSE_TAC `C2:real`))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `d:D` THEN DISCH_TAC THEN
    REMOVE_THEN "sf" (MP_TAC o SPEC `d:D`) THEN REMOVE_THEN "sg" (MP_TAC o SPEC `d:D`) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46L44_SL_SUB THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `C1 + C2:real` THEN MAP_EVERY X_GEN_TAC [`d:D`; `w:real^2`] THEN
    STRIP_TAC THEN
    REMOVE_THEN "sf" (MP_TAC o SPEC `d:D`) THEN REMOVE_THEN "sg" (MP_TAC o SPEC `d:D`) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(w:real^2) IN (V:D->real^2->bool) d` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_T46L44_IN_SUBSET THEN EXISTS_TAC `S:real^2->bool` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ADD_RDISTRIB] THEN
    MATCH_MP_TAC NS_T46L44_JB_SUB THEN EXISTS_TAC `(V:D->real^2->bool) d` THEN
    ASM_SIMP_TAC[ETA_AX]]);;

let NS_T46L44_US_NEG = prove
 (`!P V S k e (f:D->real^2->real).
     ns_t46l44_us P V S k e f ==> ns_t46l44_us P V S k e (\d w. --(f d w))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_t46l44_us] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "sf") (X_CHOOSE_TAC `C1:real`)) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `d:D` THEN DISCH_TAC THEN REMOVE_THEN "sf" (MP_TAC o SPEC `d:D`) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46L44_SL_NEG THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `C1:real` THEN MAP_EVERY X_GEN_TAC [`d:D`; `w:real^2`] THEN
    STRIP_TAC THEN REMOVE_THEN "sf" (MP_TAC o SPEC `d:D`) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(w:real^2) IN (V:D->real^2->bool) d` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_T46L44_IN_SUBSET THEN EXISTS_TAC `S:real^2->bool` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_T46L44_JB_NEG THEN EXISTS_TAC `(V:D->real^2->bool) d` THEN
    ASM_SIMP_TAC[ETA_AX]]);;

(* A bounded family times a small family is small. *)
let NS_T46L44_US_MUL = prove
 (`!P V S k e (f:D->real^2->real) g.
     ns_t46l44_ub P V S k f /\ ns_t46l44_us P V S k e g
     ==> ns_t46l44_us P V S k e (\d w. f d w * g d w)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_t46l44_ub; ns_t46l44_us] THEN
  DISCH_THEN(CONJUNCTS_THEN2
    (CONJUNCTS_THEN2 (LABEL_TAC "sf") (X_CHOOSE_TAC `B1:real`))
    (CONJUNCTS_THEN2 (LABEL_TAC "sg") (X_CHOOSE_TAC `C2:real`))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `d:D` THEN DISCH_TAC THEN
    REMOVE_THEN "sf" (MP_TAC o SPEC `d:D`) THEN REMOVE_THEN "sg" (MP_TAC o SPEC `d:D`) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_T46L44_SL_MUL THEN ASM_REWRITE_TAC[];
    EXISTS_TAC `&2 pow k * B1 * C2` THEN MAP_EVERY X_GEN_TAC [`d:D`; `w:real^2`] THEN
    STRIP_TAC THEN
    REMOVE_THEN "sf" (MP_TAC o SPEC `d:D`) THEN REMOVE_THEN "sg" (MP_TAC o SPEC `d:D`) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `(w:real^2) IN (V:D->real^2->bool) d` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_T46L44_IN_SUBSET THEN EXISTS_TAC `S:real^2->bool` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
    MATCH_MP_TAC NS_T46L44_JB_MUL THEN EXISTS_TAC `(V:D->real^2->bool) d` THEN
    ASM_SIMP_TAC[ETA_AX]]);;

let NS_T46L44_US_EQ = prove
 (`!P V S k e (f:D->real^2->real) g.
     (!d y. P d /\ y IN V d ==> f d y = g d y) /\ ns_t46l44_us P V S k e g
     ==> ns_t46l44_us P V S k e f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_t46l44_us] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "eq")
    (CONJUNCTS_THEN2 (LABEL_TAC "sg") (X_CHOOSE_TAC `C:real`))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `d:D` THEN DISCH_TAC THEN REMOVE_THEN "sg" (MP_TAC o SPEC `d:D`) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `\y. lift((g:D->real^2->real) d y)` THEN ASM_SIMP_TAC[];
    EXISTS_TAC `C:real` THEN MAP_EVERY X_GEN_TAC [`d:D`; `w:real^2`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`k:num`; `(V:D->real^2->bool) d`; `(f:D->real^2->real) d`;
                   `(g:D->real^2->real) d`; `w:real^2`; `C * (e:D->real) d`]
                  NS_T46L44_JB_LOCAL) THEN
    REMOVE_THEN "sg" (MP_TAC o SPEC `d:D`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `(w:real^2) IN (V:D->real^2->bool) d` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_T46L44_IN_SUBSET THEN EXISTS_TAC `S:real^2->bool` THEN
      ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[]]);;

(* Introduction of bounded and small families from pointwise bounds of a     *)
(* map G d with lift o f d = G d.                                            *)
let NS_T46L44_UB_HYP = prove
 (`!P V S k (f:D->real^2->real) (G:D->real^2->real^1) B.
     (!d. P d ==> open(V d) /\ S SUBSET V d /\ smooth_map_on (V d) (G d)) /\
     (!d. (\y. lift(f d y)) = G d) /\
     (!d r w. P d /\ r <= k /\ w IN S
              ==> norm(iterated_partial (REPLICATE r 2) (G d) w) <= B)
     ==> ns_t46l44_ub P V S k f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_t46l44_ub; ns_t46l44_jb] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN EXISTS_TAC `B:real` THEN ASM_SIMP_TAC[]);;

let NS_T46L44_US_HYP = prove
 (`!P V S k e (f:D->real^2->real) (G:D->real^2->real^1) C.
     (!d. P d ==> open(V d) /\ S SUBSET V d /\ smooth_map_on (V d) (G d)) /\
     (!d. (\y. lift(f d y)) = G d) /\
     (!d r w. P d /\ r <= k /\ w IN S
              ==> norm(iterated_partial (REPLICATE r 2) (G d) w) <= C * e d)
     ==> ns_t46l44_us P V S k e f`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_t46l44_us; ns_t46l44_jb] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[] THEN EXISTS_TAC `C:real` THEN ASM_SIMP_TAC[]);;

(* ------------------------------------------------------------------------- *)
(* Atomic families: a map G d with eta-jets of order <= k+1 bounded on S     *)
(* gives a bounded (or small) family and so does its eta-derivative.         *)
(* ------------------------------------------------------------------------- *)

let NS_T46L44_ATOM_UB = prove
 (`!P V S k (f:D->real^2->real) (f':D->real^2->real) (G:D->real^2->real^1) B.
     ns_t46l44_ctx P V S /\
     (!d. P d ==> smooth_map_on (V d) (G d) /\
                  !r w. r <= k + 1 /\ w IN S
                        ==> norm(iterated_partial (REPLICATE r 2) (G d) w) <= B) /\
     (!d. (\y. lift(f d y)) = G d) /\
     (!d. (\y. lift(f' d y)) = partial_derivative 2 (G d))
     ==> ns_t46l44_ub P V S k f /\ ns_t46l44_ub P V S k f'`,
  REWRITE_TAC[ns_t46l44_ctx] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ctx")
    (CONJUNCTS_THEN2 (LABEL_TAC "hyp") (CONJUNCTS_THEN2 (LABEL_TAC "e1") (LABEL_TAC "e2")))) THEN
  CONJ_TAC THEN MATCH_MP_TAC NS_T46L44_UB_HYP THENL
   [MAP_EVERY EXISTS_TAC [`G:D->real^2->real^1`; `B:real`];
    MAP_EVERY EXISTS_TAC [`\d. partial_derivative 2 ((G:D->real^2->real^1) d)`; `B:real`]] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN X_GEN_TAC `d:D` THENL
   [DISCH_TAC THEN USE_THEN "ctx" (MP_TAC o SPEC `d:D`) THEN
    USE_THEN "hyp" (MP_TAC o SPEC `d:D`) THEN ASM_SIMP_TAC[];
    REPEAT STRIP_TAC THEN REMOVE_THEN "hyp" (MP_TAC o SPEC `d:D`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC;
    DISCH_TAC THEN USE_THEN "ctx" (MP_TAC o SPEC `d:D`) THEN
    USE_THEN "hyp" (MP_TAC o SPEC `d:D`) THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE];
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NS_T46L44_IP_REPLICATE_SUC] THEN
    REMOVE_THEN "hyp" (MP_TAC o SPEC `d:D`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let NS_T46L44_ATOM_US = prove
 (`!P V S k e (f:D->real^2->real) (f':D->real^2->real) (G:D->real^2->real^1).
     ns_t46l44_ctx P V S /\
     (!d. P d ==> smooth_map_on (V d) (G d) /\
                  !r w. r <= k + 1 /\ w IN S
                        ==> norm(iterated_partial (REPLICATE r 2) (G d) w) <= e d) /\
     (!d. (\y. lift(f d y)) = G d) /\
     (!d y. P d /\ y IN V d ==> f' d y = drop(partial_derivative 2 (G d) y))
     ==> ns_t46l44_us P V S k e f /\ ns_t46l44_us P V S k e f'`,
  REWRITE_TAC[ns_t46l44_ctx] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ctx")
    (CONJUNCTS_THEN2 (LABEL_TAC "hyp") (CONJUNCTS_THEN2 (LABEL_TAC "e1") (LABEL_TAC "e2")))) THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46L44_US_HYP THEN
    MAP_EVERY EXISTS_TAC [`G:D->real^2->real^1`; `&1`] THEN
    ASM_REWRITE_TAC[REAL_MUL_LID] THEN CONJ_TAC THEN X_GEN_TAC `d:D` THENL
     [DISCH_TAC THEN USE_THEN "ctx" (MP_TAC o SPEC `d:D`) THEN
      USE_THEN "hyp" (MP_TAC o SPEC `d:D`) THEN ASM_SIMP_TAC[];
      REPEAT STRIP_TAC THEN REMOVE_THEN "hyp" (MP_TAC o SPEC `d:D`) THEN ASM_REWRITE_TAC[] THEN
      DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_T46L44_US_EQ THEN
  EXISTS_TAC `\d w. drop(partial_derivative 2 ((G:D->real^2->real^1) d) w)` THEN
  CONJ_TAC THENL [REMOVE_THEN "e2" (fun th -> SIMP_TAC[th]); ALL_TAC] THEN
  MATCH_MP_TAC NS_T46L44_US_HYP THEN
  MAP_EVERY EXISTS_TAC [`\d. partial_derivative 2 ((G:D->real^2->real^1) d)`; `&1`] THEN
  REWRITE_TAC[LIFT_DROP; ETA_AX; REAL_MUL_LID] THEN CONJ_TAC THEN X_GEN_TAC `d:D` THENL
   [DISCH_TAC THEN USE_THEN "ctx" (MP_TAC o SPEC `d:D`) THEN
    USE_THEN "hyp" (MP_TAC o SPEC `d:D`) THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE];
    REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM NS_T46L44_IP_REPLICATE_SUC] THEN
    REMOVE_THEN "hyp" (MP_TAC o SPEC `d:D`) THEN ASM_REWRITE_TAC[] THEN
    DISCH_THEN(MATCH_MP_TAC o CONJUNCT2) THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC]);;

let NS_T46L44_UB_XFUN = prove
 (`!P V S k (g:real->real) B.
     ns_t46l44_ctx P V S /\
     (!d. P d ==> smooth_map_on (V d) (\x:real^2. lift(g(x$1)))) /\
     (!d w. P d /\ w IN S ==> abs(g(w$1)) <= B)
     ==> ns_t46l44_ub P V S k (\d:D w. g(w$1))`,
  REWRITE_TAC[ns_t46l44_ctx; ns_t46l44_ub] THEN REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "ctx")
    (CONJUNCTS_THEN2 (LABEL_TAC "sm") (LABEL_TAC "bd"))) THEN
  CONJ_TAC THENL
   [X_GEN_TAC `d:D` THEN DISCH_TAC THEN
    REMOVE_THEN "ctx" (MP_TAC o SPEC `d:D`) THEN REMOVE_THEN "sm" (MP_TAC o SPEC `d:D`) THEN
    ASM_REWRITE_TAC[] THEN SIMP_TAC[];
    ALL_TAC] THEN
  EXISTS_TAC `B:real` THEN MAP_EVERY X_GEN_TAC [`d:D`; `w:real^2`] THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_T46L44_JB_MONO THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `abs(g((w:real^2)$1))`] THEN
  REWRITE_TAC[LE_REFL] THEN CONJ_TAC THENL
   [ALL_TAC; USE_THEN "bd" MATCH_MP_TAC THEN EXISTS_TAC `d:D` THEN ASM_REWRITE_TAC[]] THEN
  REMOVE_THEN "ctx" (MP_TAC o SPEC `d:D`) THEN REMOVE_THEN "sm" (MP_TAC o SPEC `d:D`) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NS_T46L44_JB_XFUN THEN EXISTS_TAC `(V:D->real^2->bool) d` THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC NS_T46L44_IN_SUBSET THEN EXISTS_TAC `S:real^2->bool` THEN ASM_REWRITE_TAC[]);;

let NS_T46L44_UB_ETA = prove
 (`!P V S k.
     ns_t46l44_ctx P V S /\ (!w. w IN S ==> abs(w$2) <= &1)
     ==> ns_t46l44_ub P V S k (\d:D w. w$2)`,
  REWRITE_TAC[ns_t46l44_ctx; ns_t46l44_ub] THEN REPEAT STRIP_TAC THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE] THEN EXISTS_TAC `&1` THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NS_T46L44_JB_MONO THEN
  MAP_EVERY EXISTS_TAC [`k:num`; `max (&1) (abs((w:real^2)$2))`] THEN
  REWRITE_TAC[LE_REFL; NS_T46L44_JB_ETA] THEN ASM_SIMP_TAC[REAL_ARITH `a <= &1 ==> max (&1) a <= &1`]);;

(* ========================================================================= *)
(* f4: the data of Lemma 4.4 (ii) as one tuple d = (F1,U1,F2,U2,Pax,del,V0), *)
(* the class P of data satisfying the hypotheses of (ii) (with the           *)
(* parameter conditions), and the working open set VV h d (where X > 0,      *)
(* F1, F2 > 0 and L > 0), which contains the closed strip.                   *)
(* ========================================================================= *)

new_type_abbrev("ns_t46l44_dat",
  `:(real^2->real^1)#(real^2->real^1)#(real^2->real^1)#(real^2->real^1)#
    (real->real)#real#(real^2->bool)`);;

let ns_t46l44_F1 = new_definition `ns_t46l44_F1 (d:ns_t46l44_dat) = FST d`;;
let ns_t46l44_U1 = new_definition `ns_t46l44_U1 (d:ns_t46l44_dat) = FST(SND d)`;;
let ns_t46l44_F2 = new_definition `ns_t46l44_F2 (d:ns_t46l44_dat) = FST(SND(SND d))`;;
let ns_t46l44_U2 = new_definition `ns_t46l44_U2 (d:ns_t46l44_dat) = FST(SND(SND(SND d)))`;;
let ns_t46l44_Px = new_definition
 `ns_t46l44_Px (d:ns_t46l44_dat) = FST(SND(SND(SND(SND d))))`;;
let ns_t46l44_dl = new_definition
 `ns_t46l44_dl (d:ns_t46l44_dat) = FST(SND(SND(SND(SND(SND d)))))`;;
let ns_t46l44_V0 = new_definition
 `ns_t46l44_V0 (d:ns_t46l44_dat) = SND(SND(SND(SND(SND(SND d)))))`;;

let NS_T46L44_ACCESS = prove
 (`!(F1:real^2->real^1) U1 F2 U2 (Pax:real->real) del (V:real^2->bool).
     ns_t46l44_F1 (F1,U1,F2,U2,Pax,del,V) = F1 /\
     ns_t46l44_U1 (F1,U1,F2,U2,Pax,del,V) = U1 /\
     ns_t46l44_F2 (F1,U1,F2,U2,Pax,del,V) = F2 /\
     ns_t46l44_U2 (F1,U1,F2,U2,Pax,del,V) = U2 /\
     ns_t46l44_Px (F1,U1,F2,U2,Pax,del,V) = Pax /\
     ns_t46l44_dl (F1,U1,F2,U2,Pax,del,V) = del /\
     ns_t46l44_V0 (F1,U1,F2,U2,Pax,del,V) = V`,
  REWRITE_TAC[ns_t46l44_F1; ns_t46l44_U1; ns_t46l44_F2; ns_t46l44_U2; ns_t46l44_Px;
              ns_t46l44_dl; ns_t46l44_V0; FST; SND]);;

(* The hypotheses of (ii), verbatim, for the components of d. *)
let ns_t46l44_P = new_definition
 `ns_t46l44_P h X0 X1 emin Bd k (d:ns_t46l44_dat) <=>
    &0 < h /\ h < &1 / &2 /\ &0 < X0 /\ X0 < X1 /\ &0 < emin /\
    open (ns_t46l44_V0 d) /\ ns_bp_cstrip X0 X1 SUBSET ns_t46l44_V0 d /\
    smooth_map_on (ns_t46l44_V0 d) (ns_t46l44_F1 d) /\ smooth_map_on (ns_t46l44_V0 d) (ns_t46l44_U1 d) /\
    smooth_map_on (ns_t46l44_V0 d) (ns_t46l44_F2 d) /\ smooth_map_on (ns_t46l44_V0 d) (ns_t46l44_U2 d) /\
    smooth_map_on (ns_t46l44_V0 d) (ns_bp_mmap (ns_momM (ns_t46l44_U1 d))) /\
    smooth_map_on (ns_t46l44_V0 d) (ns_bp_mmap (ns_momI (ns_t46l44_F1 d))) /\
    smooth_map_on (ns_t46l44_V0 d) (ns_bp_mmap (ns_momJ (ns_t46l44_F1 d) (ns_t46l44_U1 d))) /\
    smooth_map_on (ns_t46l44_V0 d) (ns_bp_mmap (ns_momS (ns_t46l44_F1 d) (ns_t46l44_U1 d))) /\
    smooth_map_on (ns_t46l44_V0 d) (ns_bp_mmap (ns_momCp (ns_t46l44_F1 d))) /\
    smooth_map_on (ns_t46l44_V0 d) (ns_bp_mmap (ns_momM (ns_t46l44_U2 d))) /\
    smooth_map_on (ns_t46l44_V0 d) (ns_bp_mmap (ns_momI (ns_t46l44_F2 d))) /\
    smooth_map_on (ns_t46l44_V0 d) (ns_bp_mmap (ns_momJ (ns_t46l44_F2 d) (ns_t46l44_U2 d))) /\
    smooth_map_on (ns_t46l44_V0 d) (ns_bp_mmap (ns_momS (ns_t46l44_F2 d) (ns_t46l44_U2 d))) /\
    smooth_map_on (ns_t46l44_V0 d) (ns_bp_mmap (ns_momCp (ns_t46l44_F2 d))) /\
    smooth_map_on (ns_t46l44_V0 d) (\w:real^2. lift((ns_t46l44_Px d)(w$2))) /\
    (!X eta. X0 <= X /\ X <= X1 /\ abs eta <= &1
    ==> emin <= ns_profE (ns_t46l44_F1 d) X eta /\ emin <= ns_profE (ns_t46l44_F2 d) X eta) /\
    (!r w. r <= k + 1 /\ w IN ns_bp_cstrip X0 X1
    ==> norm(iterated_partial (REPLICATE r 2)
    (ns_bp_mmap (ns_profE (ns_t46l44_F1 d))) w) <= Bd /\
    norm(iterated_partial (REPLICATE r 2)
    (ns_bp_mmap (ns_profE (ns_t46l44_F2 d))) w) <= Bd /\
    norm(iterated_partial (REPLICATE r 2) (ns_t46l44_U1 d) w) <= Bd /\
    norm(iterated_partial (REPLICATE r 2) (ns_t46l44_U2 d) w) <= Bd /\
    norm(iterated_partial (REPLICATE r 2) (ns_bp_mmap (ns_momM (ns_t46l44_U1 d))) w) <= Bd /\
    norm(iterated_partial (REPLICATE r 2) (ns_bp_mmap (ns_momI (ns_t46l44_F1 d))) w) <= Bd /\
    norm(iterated_partial (REPLICATE r 2) (ns_bp_mmap (ns_momJ (ns_t46l44_F1 d) (ns_t46l44_U1 d))) w) <= Bd /\
    norm(iterated_partial (REPLICATE r 2) (ns_bp_mmap (ns_momS (ns_t46l44_F1 d) (ns_t46l44_U1 d))) w) <= Bd /\
    norm(iterated_partial (REPLICATE r 2) (ns_bp_mmap (ns_momCp (ns_t46l44_F1 d))) w) <= Bd /\
    norm(iterated_partial (REPLICATE r 2) (ns_bp_mmap (ns_momM (ns_t46l44_U2 d))) w) <= Bd /\
    norm(iterated_partial (REPLICATE r 2) (ns_bp_mmap (ns_momI (ns_t46l44_F2 d))) w) <= Bd /\
    norm(iterated_partial (REPLICATE r 2) (ns_bp_mmap (ns_momJ (ns_t46l44_F2 d) (ns_t46l44_U2 d))) w) <= Bd /\
    norm(iterated_partial (REPLICATE r 2) (ns_bp_mmap (ns_momS (ns_t46l44_F2 d) (ns_t46l44_U2 d))) w) <= Bd /\
    norm(iterated_partial (REPLICATE r 2) (ns_bp_mmap (ns_momCp (ns_t46l44_F2 d))) w) <= Bd /\
    norm(iterated_partial (REPLICATE r 2) (\w:real^2. lift((ns_t46l44_Px d)(w$2))) w) <= Bd) /\
    (!r w. r <= k + 1 /\ w IN ns_bp_cstrip X0 X1
    ==> norm(iterated_partial (REPLICATE r 2)
    (\w:real^2. lift(ns_profE (ns_t46l44_F2 d) (w$1) (w$2) - ns_profE (ns_t46l44_F1 d) (w$1) (w$2))) w)
    <= ns_t46l44_dl d /\
    norm(iterated_partial (REPLICATE r 2) (\w:real^2. (ns_t46l44_U2 d) w - (ns_t46l44_U1 d) w) w) <= ns_t46l44_dl d /\
    norm(iterated_partial (REPLICATE r 2)
    (\w:real^2. lift(ns_momM (ns_t46l44_U2 d) (w$1) (w$2) - ns_momM (ns_t46l44_U1 d) (w$1) (w$2))) w)
    <= ns_t46l44_dl d /\
    norm(iterated_partial (REPLICATE r 2)
    (\w:real^2. lift(ns_momI (ns_t46l44_F2 d) (w$1) (w$2) - ns_momI (ns_t46l44_F1 d) (w$1) (w$2))) w)
    <= ns_t46l44_dl d /\
    norm(iterated_partial (REPLICATE r 2)
    (\w:real^2. lift(ns_momJ (ns_t46l44_F2 d) (ns_t46l44_U2 d) (w$1) (w$2) - ns_momJ (ns_t46l44_F1 d) (ns_t46l44_U1 d) (w$1) (w$2))) w)
    <= ns_t46l44_dl d /\
    norm(iterated_partial (REPLICATE r 2)
    (\w:real^2. lift(ns_momS (ns_t46l44_F2 d) (ns_t46l44_U2 d) (w$1) (w$2) - ns_momS (ns_t46l44_F1 d) (ns_t46l44_U1 d) (w$1) (w$2))) w)
    <= ns_t46l44_dl d /\
    norm(iterated_partial (REPLICATE r 2)
    (\w:real^2. lift(ns_momCp (ns_t46l44_F2 d) (w$1) (w$2) - ns_momCp (ns_t46l44_F1 d) (w$1) (w$2))) w)
    <= ns_t46l44_dl d)`;;

let ns_t46l44_VV = new_definition
 `ns_t46l44_VV h (d:ns_t46l44_dat) =
    {y:real^2 | y IN ns_t46l44_V0 d /\ &0 < y$1 /\ &0 < drop(ns_t46l44_F1 d y) /\
                &0 < drop(ns_t46l44_F2 d y) /\ &0 < ns_Lh h (y$2)}`;;

let NS_T46L44_SL_POW = prove
 (`!s (f:real^M->real) n.
     open s /\ smooth_map_on s (\x. lift(f x))
     ==> smooth_map_on s (\x. lift(f x pow n))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift(f x)`; `n:num`] SMOOTH_MAP_ON_LIFT_POW) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

let NS_T46L44_LH_SMOOTH = prove
 (`!h s. open s ==> smooth_map_on s (\y:real^2. lift(ns_Lh h (y$2)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_Lh] THEN
  MATCH_MP_TAC NS_T46L44_SL_SUB THEN ASM_REWRITE_TAC[NS_T46L44_SL_CONST] THEN
  REPEAT(MATCH_MP_TAC NS_T46L44_SL_MUL THEN ASM_REWRITE_TAC[NS_T46L44_SL_CONST]) THEN
  MATCH_MP_TAC NS_T46L44_SL_POW THEN ASM_SIMP_TAC[NS_T46L44_SL_COORD]);;

let NS_T46L44_VV_SUBSET = prove
 (`!h (d:ns_t46l44_dat). ns_t46l44_VV h d SUBSET ns_t46l44_V0 d`,
  REWRITE_TAC[ns_t46l44_VV; SUBSET; IN_ELIM_THM] THEN MESON_TAC[]);;

let NS_T46L44_VV_FACTS = prove
 (`!h (d:ns_t46l44_dat) y.
     y IN ns_t46l44_VV h d
     ==> y IN ns_t46l44_V0 d /\ &0 < y$1 /\
         &0 < ns_pv (ns_t46l44_F1 d) (y$1) (y$2) /\
         &0 < ns_pv (ns_t46l44_F2 d) (y$1) (y$2) /\
         &0 < ns_Lh h (y$2) /\ &0 < sqrt(&2 * y$1) /\ sqrt(&2 * y$1) pow 2 = &2 * y$1 /\
         &0 < ns_profE (ns_t46l44_F1 d) (y$1) (y$2) /\
         &0 < ns_profE (ns_t46l44_F2 d) (y$1) (y$2)`,
  REWRITE_TAC[ns_t46l44_VV; IN_ELIM_THM; NS_T46L44_PV_ETA; ns_profE] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < sqrt(&2 * (y:real^2)$1)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_MUL; SQRT_POW_2; REAL_LT_IMP_LE;
               REAL_ARITH `&0 < x ==> &0 <= &2 * x`]);;

let NS_T46L44_VV_OPEN = prove
 (`!h (d:ns_t46l44_dat).
     open (ns_t46l44_V0 d) /\ smooth_map_on (ns_t46l44_V0 d) (ns_t46l44_F1 d) /\
     smooth_map_on (ns_t46l44_V0 d) (ns_t46l44_F2 d)
     ==> open (ns_t46l44_VV h d)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_t46l44_VV h d =
    {y | y IN ns_t46l44_V0 d /\ ns_t46l44_F1 d y IN {z:real^1 | z$1 > &0}} INTER
    {y | y IN ns_t46l44_V0 d /\ ns_t46l44_F2 d y IN {z:real^1 | z$1 > &0}} INTER
    {y:real^2 | y$1 > &0} INTER
    {y | y IN (:real^2) /\ (\y:real^2. lift(ns_Lh h (y$2))) y IN {z:real^1 | z$1 > &0}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_t46l44_VV; EXTENSION; IN_INTER; IN_ELIM_THM; IN_UNIV; GSYM drop;
                LIFT_DROP; real_gt] THEN
    MESON_TAC[];
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
  REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
  REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; OPEN_UNIV] THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_CONTINUOUS_ON; NS_T46L44_LH_SMOOTH; OPEN_UNIV; ETA_AX]);;

let NS_T46L44_F_POS = prove
 (`!(Fp:real^2->real^1) y emin.
     &0 < emin /\ &0 < y$1 /\ emin <= ns_profE Fp (y$1) (y$2) ==> &0 < drop(Fp y)`,
  REWRITE_TAC[ns_profE; NS_T46L44_PV_ETA] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < sqrt(&2 * (y:real^2)$1)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  FIRST_ASSUM(fun th -> GEN_REWRITE_TAC I [GSYM(MATCH_MP REAL_LT_LMUL_EQ th)]) THEN
  ASM_REAL_ARITH_TAC);;

let NS_T46L44_LH_BOUND = prove
 (`!h eta. &0 < h /\ h < &1 / &2 /\ abs eta <= &1
           ==> &1 - &2 * h <= ns_Lh h eta /\ &0 < ns_Lh h eta`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_Lh] THEN
  SUBGOAL_THEN `eta pow 2 <= &1` ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[GSYM REAL_POW2_ABS] THEN MATCH_MP_TAC REAL_POW_1_LE THEN
    ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `h * eta pow 2 <= h * &1` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let NS_T46L44_CSTRIP = prove
 (`!X0 X1 (y:real^2). y IN ns_bp_cstrip X0 X1 <=> X0 <= y$1 /\ y$1 <= X1 /\ abs(y$2) <= &1`,
  REWRITE_TAC[ns_bp_cstrip; IN_ELIM_THM]);;

let NS_T46L44_CTX = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_ctx (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1)`,
  REWRITE_TAC[ns_t46l44_ctx] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_t46l44_P] THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_T46L44_VV_OPEN THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[SUBSET] THEN X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN
  SUBGOAL_THEN `X0 <= (y:real^2)$1 /\ y$1 <= X1 /\ abs(y$2) <= &1` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_T46L44_CSTRIP]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (y:real^2)$1` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_t46l44_VV; IN_ELIM_THM] THEN REPEAT CONJ_TAC THENL
   [ASM SET_TAC[];
    ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_T46L44_F_POS THEN EXISTS_TAC `emin:real` THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_T46L44_F_POS THEN EXISTS_TAC `emin:real` THEN ASM_SIMP_TAC[];
    ASM_MESON_TAC[NS_T46L44_LH_BOUND]]);;

let NS_T46L44_P_SMOOTH = prove
 (`!h X0 X1 emin Bd k (d:ns_t46l44_dat) (g:real^2->real^1).
     ns_t46l44_P h X0 X1 emin Bd k d /\ smooth_map_on (ns_t46l44_V0 d) g
     ==> smooth_map_on (ns_t46l44_VV h d) g`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
  EXISTS_TAC `ns_t46l44_V0 (d:ns_t46l44_dat)` THEN
  ASM_REWRITE_TAC[NS_T46L44_VV_SUBSET]);;

(* ========================================================================= *)
(* f4b: the atomic families of (ii) and the structural solver.               *)
(* ========================================================================= *)

let NS_T46L44_P_ALT = REWRITE_RULE[TAUT `(a ==> b /\ c) <=> (a ==> b) /\ (a ==> c)`;
                                   FORALL_AND_THM] ns_t46l44_P;;

(* Adapted from NS_BP_EMAP_SMOOTH of the assembly ns_t46_asm.                *)
let NS_T46L44_EMAP_SMOOTH = prove
 (`!V (Fp:real^2->real^1).
     open V /\ (!w:real^2. w IN V ==> &0 < w$1) /\ smooth_map_on V Fp
     ==> smooth_map_on V (ns_bp_mmap (ns_profE Fp))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_mmap; ns_profE; NS_T46L44_PV_ETA] THEN
  MATCH_MP_TAC NS_T46L44_SL_MUL THEN ASM_REWRITE_TAC[LIFT_DROP; ETA_AX] THEN
  MATCH_MP_TAC NS_T46L44_SL_SQRT THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> &0 < &2 * x`] THEN
  MATCH_MP_TAC NS_T46L44_SL_MUL THEN ASM_SIMP_TAC[NS_T46L44_SL_CONST; NS_T46L44_SL_COORD]);;

let NS_T46L44_DETA_SUB = prove
 (`!(m1:real->real->real) m2 (y:real^2).
     ns_bp_mmap m1 differentiable (at y) /\ ns_bp_mmap m2 differentiable (at y)
     ==> ns_bp_deta m2 (y$1) (y$2) - ns_bp_deta m1 (y$1) (y$2) =
         drop(partial_derivative 2 (\w:real^2. lift(m2 (w$1) (w$2) - m1 (w$1) (w$2))) y)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_bp_deta; NS_T46L44_VECTOR2_ETA; LIFT_SUB] THEN
  MP_TAC(ISPECL [`2`; `ns_bp_mmap (m2:real->real->real)`; `ns_bp_mmap (m1:real->real->real)`;
                 `y:real^2`] PARTIAL_DERIVATIVE_SUB) THEN
  ASM_REWRITE_TAC[ns_bp_mmap] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[DROP_SUB]);;

let NS_T46L44_PETA_PRESS = prove
 (`!(Pax:real->real) (Fp:real^2->real^1) (y:real^2).
     (\w:real^2. lift(Pax(w$2))) differentiable (at y) /\
     ns_bp_mmap (ns_momCp Fp) differentiable (at y)
     ==> ns_peta (ns_bp_press Pax Fp) (y$1) (y$2) =
         drop(partial_derivative 2 (\w:real^2. lift(Pax(w$2))) y) +
         ns_bp_deta (ns_momCp Fp) (y$1) (y$2)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_peta; ns_bp_deta; NS_T46L44_VECTOR2_ETA; NS_T46L44_PRESS_EQ] THEN
  MP_TAC(ISPECL [`2`; `\w:real^2. lift(Pax(w$2))`; `ns_bp_mmap (ns_momCp (Fp:real^2->real^1))`;
                 `y:real^2`] PARTIAL_DERIVATIVE_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[DROP_ADD]);;

(* The structural solver: atoms first, then the closure rules. *)
let NS_T46L44_SOLVE_TAC (ths:thm list) =
  let ats = map GEN_ALL (List.concat (map (CONJUNCTS o SPEC_ALL) ths)) in
  REPEAT(FIRST (map MATCH_ACCEPT_TAC ats @
    [MATCH_MP_TAC NS_T46L44_UB_CONST; MATCH_MP_TAC NS_T46L44_UB_ADD;
     MATCH_MP_TAC NS_T46L44_UB_SUB; MATCH_MP_TAC NS_T46L44_UB_MUL;
     MATCH_MP_TAC NS_T46L44_UB_NEG; MATCH_MP_TAC NS_T46L44_US_ADD;
     MATCH_MP_TAC NS_T46L44_US_SUB; MATCH_MP_TAC NS_T46L44_US_MUL;
     MATCH_MP_TAC NS_T46L44_US_NEG; CONJ_TAC]));;

(* Atoms given by the hypotheses: a map G d with bounded eta-jets of order   *)
(* <= k+1, smooth on V0 d, and its eta-derivative.                           *)
let NS_T46L44_AT_UB_TAC (mm:bool) (g:term) =
  REPEAT GEN_TAC THEN MATCH_MP_TAC NS_T46L44_ATOM_UB THEN
  MAP_EVERY EXISTS_TAC [g; `Bd:real`] THEN
  REWRITE_TAC[NS_T46L44_CTX; NS_T46L44_LIFT_DETA; NS_T46L44_LIFT_PV; LIFT_DROP; ETA_AX] THEN
  (if mm then REWRITE_TAC[NS_T46L44_LIFT_MMAP; ETA_AX] else ALL_TAC) THEN
  X_GEN_TAC `d:ns_t46l44_dat` THEN
  DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[NS_T46L44_P_ALT]) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_t46l44_V0 (d:ns_t46l44_dat)` THEN
    ASM_REWRITE_TAC[NS_T46L44_VV_SUBSET] THEN NO_TAC;
    MATCH_MP_TAC NS_T46L44_EMAP_SMOOTH THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46L44_VV_OPEN THEN ASM_REWRITE_TAC[];
      MESON_TAC[NS_T46L44_VV_FACTS];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_t46l44_V0 (d:ns_t46l44_dat)` THEN
      ASM_REWRITE_TAC[NS_T46L44_VV_SUBSET]]];;

let NS_T46L44_AT_U1 = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. ns_pv (ns_t46l44_U1 d) (w$1) (w$2)) /\
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. drop(partial_derivative 2 (ns_t46l44_U1 d) w))`,
  NS_T46L44_AT_UB_TAC true `ns_t46l44_U1`);;

let NS_T46L44_AT_E1 = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. ns_profE (ns_t46l44_F1 d) (w$1) (w$2)) /\
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. drop(partial_derivative 2 (ns_bp_mmap (ns_profE (ns_t46l44_F1 d))) w))`,
  NS_T46L44_AT_UB_TAC true `\d. ns_bp_mmap (ns_profE (ns_t46l44_F1 d))`);;

let NS_T46L44_AT_M1 = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. ns_momM (ns_t46l44_U1 d) (w$1) (w$2)) /\
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. ns_bp_deta (ns_momM (ns_t46l44_U1 d)) (w$1) (w$2))`,
  NS_T46L44_AT_UB_TAC true `\d. ns_bp_mmap (ns_momM (ns_t46l44_U1 d))`);;

let NS_T46L44_AT_I1 = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. ns_momI (ns_t46l44_F1 d) (w$1) (w$2)) /\
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. ns_bp_deta (ns_momI (ns_t46l44_F1 d)) (w$1) (w$2))`,
  NS_T46L44_AT_UB_TAC true `\d. ns_bp_mmap (ns_momI (ns_t46l44_F1 d))`);;

let NS_T46L44_AT_J1 = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. ns_momJ (ns_t46l44_F1 d) (ns_t46l44_U1 d) (w$1) (w$2)) /\
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. ns_bp_deta (ns_momJ (ns_t46l44_F1 d) (ns_t46l44_U1 d)) (w$1) (w$2))`,
  NS_T46L44_AT_UB_TAC true `\d. ns_bp_mmap (ns_momJ (ns_t46l44_F1 d) (ns_t46l44_U1 d))`);;

let NS_T46L44_AT_S1 = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. ns_momS (ns_t46l44_F1 d) (ns_t46l44_U1 d) (w$1) (w$2)) /\
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. ns_bp_deta (ns_momS (ns_t46l44_F1 d) (ns_t46l44_U1 d)) (w$1) (w$2))`,
  NS_T46L44_AT_UB_TAC true `\d. ns_bp_mmap (ns_momS (ns_t46l44_F1 d) (ns_t46l44_U1 d))`);;

let NS_T46L44_AT_C1 = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. ns_momCp (ns_t46l44_F1 d) (w$1) (w$2)) /\
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. ns_bp_deta (ns_momCp (ns_t46l44_F1 d)) (w$1) (w$2))`,
  NS_T46L44_AT_UB_TAC true `\d. ns_bp_mmap (ns_momCp (ns_t46l44_F1 d))`);;

let NS_T46L44_AT_U2 = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. ns_pv (ns_t46l44_U2 d) (w$1) (w$2)) /\
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. drop(partial_derivative 2 (ns_t46l44_U2 d) w))`,
  NS_T46L44_AT_UB_TAC true `ns_t46l44_U2`);;

let NS_T46L44_AT_E2 = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. ns_profE (ns_t46l44_F2 d) (w$1) (w$2)) /\
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. drop(partial_derivative 2 (ns_bp_mmap (ns_profE (ns_t46l44_F2 d))) w))`,
  NS_T46L44_AT_UB_TAC true `\d. ns_bp_mmap (ns_profE (ns_t46l44_F2 d))`);;

let NS_T46L44_AT_M2 = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. ns_momM (ns_t46l44_U2 d) (w$1) (w$2)) /\
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. ns_bp_deta (ns_momM (ns_t46l44_U2 d)) (w$1) (w$2))`,
  NS_T46L44_AT_UB_TAC true `\d. ns_bp_mmap (ns_momM (ns_t46l44_U2 d))`);;

let NS_T46L44_AT_I2 = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. ns_momI (ns_t46l44_F2 d) (w$1) (w$2)) /\
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. ns_bp_deta (ns_momI (ns_t46l44_F2 d)) (w$1) (w$2))`,
  NS_T46L44_AT_UB_TAC true `\d. ns_bp_mmap (ns_momI (ns_t46l44_F2 d))`);;

let NS_T46L44_AT_J2 = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. ns_momJ (ns_t46l44_F2 d) (ns_t46l44_U2 d) (w$1) (w$2)) /\
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. ns_bp_deta (ns_momJ (ns_t46l44_F2 d) (ns_t46l44_U2 d)) (w$1) (w$2))`,
  NS_T46L44_AT_UB_TAC true `\d. ns_bp_mmap (ns_momJ (ns_t46l44_F2 d) (ns_t46l44_U2 d))`);;

let NS_T46L44_AT_S2 = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. ns_momS (ns_t46l44_F2 d) (ns_t46l44_U2 d) (w$1) (w$2)) /\
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. ns_bp_deta (ns_momS (ns_t46l44_F2 d) (ns_t46l44_U2 d)) (w$1) (w$2))`,
  NS_T46L44_AT_UB_TAC true `\d. ns_bp_mmap (ns_momS (ns_t46l44_F2 d) (ns_t46l44_U2 d))`);;

let NS_T46L44_AT_C2 = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. ns_momCp (ns_t46l44_F2 d) (w$1) (w$2)) /\
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. ns_bp_deta (ns_momCp (ns_t46l44_F2 d)) (w$1) (w$2))`,
  NS_T46L44_AT_UB_TAC true `\d. ns_bp_mmap (ns_momCp (ns_t46l44_F2 d))`);;

let NS_T46L44_AT_PX = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. ns_t46l44_Px d (w$2)) /\
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. drop(partial_derivative 2 (\w:real^2. lift(ns_t46l44_Px d (w$2))) w))`,
  NS_T46L44_AT_UB_TAC false `\d. (\w:real^2. lift(ns_t46l44_Px d (w$2)))`);;

(* Smoothness on VV h d of a map smooth on V0 d (from P d), or of an E map. *)
let NS_T46L44_VVSM_TAC =
  FIRST
   [MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_t46l44_V0 (d:ns_t46l44_dat)` THEN
    ASM_REWRITE_TAC[NS_T46L44_VV_SUBSET] THEN NO_TAC;
    MATCH_MP_TAC NS_T46L44_EMAP_SMOOTH THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46L44_VV_OPEN THEN ASM_REWRITE_TAC[];
      MESON_TAC[NS_T46L44_VV_FACTS];
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_t46l44_V0 (d:ns_t46l44_dat)` THEN
      ASM_REWRITE_TAC[NS_T46L44_VV_SUBSET]]];;

let NS_T46L44_AT_US_TAC (kind:int) (g:term) =
  let main_tac =
    X_GEN_TAC `d:ns_t46l44_dat` THEN
    DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[NS_T46L44_P_ALT]) THEN
    ASM_REWRITE_TAC[] THEN
    (if kind = 0 then MATCH_MP_TAC SMOOTH_MAP_ON_SUB_OPEN
     else MATCH_MP_TAC NS_T46L44_SL_SUB) THEN
    REWRITE_TAC[NS_T46L44_LIFT_MMAP; ETA_AX] THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46L44_VV_OPEN THEN ASM_REWRITE_TAC[];
      NS_T46L44_VVSM_TAC; NS_T46L44_VVSM_TAC]
  and lift_tac = REWRITE_TAC[FUN_EQ_THM; LIFT_SUB; NS_T46L44_PV_ETA; LIFT_DROP]
  and deta_tac =
    MAP_EVERY X_GEN_TAC [`d:ns_t46l44_dat`; `y:real^2`] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[NS_T46L44_P_ALT])
                               ASSUME_TAC) THEN
    SUBGOAL_THEN `(y:real^2) IN ns_t46l44_V0 (d:ns_t46l44_dat)` ASSUME_TAC THENL
     [MATCH_MP_TAC NS_T46L44_IN_SUBSET THEN EXISTS_TAC `ns_t46l44_VV h (d:ns_t46l44_dat)` THEN
      ASM_REWRITE_TAC[NS_T46L44_VV_SUBSET];
      ALL_TAC] THEN
    MATCH_MP_TAC NS_T46L44_DETA_SUB THEN CONJ_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `ns_t46l44_V0 (d:ns_t46l44_dat)` THEN ASM_REWRITE_TAC[] in
  REPEAT GEN_TAC THEN MATCH_MP_TAC NS_T46L44_ATOM_US THEN EXISTS_TAC g THEN
  REWRITE_TAC[NS_T46L44_CTX] THEN REPEAT CONJ_TAC THENL
   (if kind = 0 then [main_tac; lift_tac] else if kind = 1 then [main_tac]
    else [main_tac; deta_tac]);;

let NS_T46L44_AT_DU = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_us (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k ns_t46l44_dl
       (\d w. ns_pv (ns_t46l44_U2 d) (w$1) (w$2) - ns_pv (ns_t46l44_U1 d) (w$1) (w$2)) /\
     ns_t46l44_us (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k ns_t46l44_dl
       (\d w. drop(partial_derivative 2 (\w:real^2. ns_t46l44_U2 d w - ns_t46l44_U1 d w) w))`,
  NS_T46L44_AT_US_TAC 0 `\d. (\w:real^2. ns_t46l44_U2 d w - ns_t46l44_U1 d w)`);;

let NS_T46L44_AT_DE = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_us (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k ns_t46l44_dl
       (\d w. ns_profE (ns_t46l44_F2 d) (w$1) (w$2) - ns_profE (ns_t46l44_F1 d) (w$1) (w$2)) /\
     ns_t46l44_us (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k ns_t46l44_dl
       (\d w. drop(partial_derivative 2 (\w:real^2. lift(ns_profE (ns_t46l44_F2 d) (w$1) (w$2) - ns_profE (ns_t46l44_F1 d) (w$1) (w$2))) w))`,
  NS_T46L44_AT_US_TAC 1 `\d. (\w:real^2. lift(ns_profE (ns_t46l44_F2 d) (w$1) (w$2) - ns_profE (ns_t46l44_F1 d) (w$1) (w$2)))`);;

let NS_T46L44_AT_DM = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_us (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k ns_t46l44_dl
       (\d w. ns_momM (ns_t46l44_U2 d) (w$1) (w$2) - ns_momM (ns_t46l44_U1 d) (w$1) (w$2)) /\
     ns_t46l44_us (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k ns_t46l44_dl
       (\d w. ns_bp_deta (ns_momM (ns_t46l44_U2 d)) (w$1) (w$2) - ns_bp_deta (ns_momM (ns_t46l44_U1 d)) (w$1) (w$2))`,
  NS_T46L44_AT_US_TAC 2 `\d. (\w:real^2. lift(ns_momM (ns_t46l44_U2 d) (w$1) (w$2) - ns_momM (ns_t46l44_U1 d) (w$1) (w$2)))`);;

let NS_T46L44_AT_DI = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_us (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k ns_t46l44_dl
       (\d w. ns_momI (ns_t46l44_F2 d) (w$1) (w$2) - ns_momI (ns_t46l44_F1 d) (w$1) (w$2)) /\
     ns_t46l44_us (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k ns_t46l44_dl
       (\d w. ns_bp_deta (ns_momI (ns_t46l44_F2 d)) (w$1) (w$2) - ns_bp_deta (ns_momI (ns_t46l44_F1 d)) (w$1) (w$2))`,
  NS_T46L44_AT_US_TAC 2 `\d. (\w:real^2. lift(ns_momI (ns_t46l44_F2 d) (w$1) (w$2) - ns_momI (ns_t46l44_F1 d) (w$1) (w$2)))`);;

let NS_T46L44_AT_DJ = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_us (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k ns_t46l44_dl
       (\d w. ns_momJ (ns_t46l44_F2 d) (ns_t46l44_U2 d) (w$1) (w$2) - ns_momJ (ns_t46l44_F1 d) (ns_t46l44_U1 d) (w$1) (w$2)) /\
     ns_t46l44_us (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k ns_t46l44_dl
       (\d w. ns_bp_deta (ns_momJ (ns_t46l44_F2 d) (ns_t46l44_U2 d)) (w$1) (w$2) - ns_bp_deta (ns_momJ (ns_t46l44_F1 d) (ns_t46l44_U1 d)) (w$1) (w$2))`,
  NS_T46L44_AT_US_TAC 2 `\d. (\w:real^2. lift(ns_momJ (ns_t46l44_F2 d) (ns_t46l44_U2 d) (w$1) (w$2) - ns_momJ (ns_t46l44_F1 d) (ns_t46l44_U1 d) (w$1) (w$2)))`);;

let NS_T46L44_AT_DS = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_us (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k ns_t46l44_dl
       (\d w. ns_momS (ns_t46l44_F2 d) (ns_t46l44_U2 d) (w$1) (w$2) - ns_momS (ns_t46l44_F1 d) (ns_t46l44_U1 d) (w$1) (w$2)) /\
     ns_t46l44_us (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k ns_t46l44_dl
       (\d w. ns_bp_deta (ns_momS (ns_t46l44_F2 d) (ns_t46l44_U2 d)) (w$1) (w$2) - ns_bp_deta (ns_momS (ns_t46l44_F1 d) (ns_t46l44_U1 d)) (w$1) (w$2))`,
  NS_T46L44_AT_US_TAC 2 `\d. (\w:real^2. lift(ns_momS (ns_t46l44_F2 d) (ns_t46l44_U2 d) (w$1) (w$2) - ns_momS (ns_t46l44_F1 d) (ns_t46l44_U1 d) (w$1) (w$2)))`);;

let NS_T46L44_AT_DC = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_us (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k ns_t46l44_dl
       (\d w. ns_momCp (ns_t46l44_F2 d) (w$1) (w$2) - ns_momCp (ns_t46l44_F1 d) (w$1) (w$2)) /\
     ns_t46l44_us (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k ns_t46l44_dl
       (\d w. ns_bp_deta (ns_momCp (ns_t46l44_F2 d)) (w$1) (w$2) - ns_bp_deta (ns_momCp (ns_t46l44_F1 d)) (w$1) (w$2))`,
  NS_T46L44_AT_US_TAC 2 `\d. (\w:real^2. lift(ns_momCp (ns_t46l44_F2 d) (w$1) (w$2) - ns_momCp (ns_t46l44_F1 d) (w$1) (w$2)))`);;

(* ------------------------------------------------------------------------- *)
(* f4d: pressure atoms, coefficients (functions of X or of eta alone),        *)
(* reciprocals of E and L, and the difference of the reciprocals of E.       *)
(* ------------------------------------------------------------------------- *)

let NS_T46L44_P_VV = prove
 (`!h X0 X1 emin Bd k (d:ns_t46l44_dat).
     ns_t46l44_P h X0 X1 emin Bd k d
     ==> open (ns_t46l44_VV h d) /\ ns_bp_cstrip X0 X1 SUBSET ns_t46l44_VV h d`,
  MESON_TAC[REWRITE_RULE[ns_t46l44_ctx] NS_T46L44_CTX]);;

let NS_T46L44_P_PARAMS = prove
 (`!h X0 X1 emin Bd k (d:ns_t46l44_dat).
     ns_t46l44_P h X0 X1 emin Bd k d
     ==> &0 < h /\ h < &1 / &2 /\ &0 < X0 /\ X0 < X1 /\ &0 < emin`,
  REWRITE_TAC[ns_t46l44_P] THEN MESON_TAC[]);;

let NS_T46L44_P_EMIN = prove
 (`!h X0 X1 emin Bd k (d:ns_t46l44_dat) w.
     ns_t46l44_P h X0 X1 emin Bd k d /\ w IN ns_bp_cstrip X0 X1
     ==> emin <= ns_profE (ns_t46l44_F1 d) (w$1) (w$2) /\
         emin <= ns_profE (ns_t46l44_F2 d) (w$1) (w$2)`,
  REWRITE_TAC[ns_t46l44_P; NS_T46L44_CSTRIP] THEN MESON_TAC[]);;

(* Destructure P d at a point y of VV h d. *)
let NS_T46L44_PY_TAC =
  MAP_EVERY X_GEN_TAC [`d:ns_t46l44_dat`; `y:real^2`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o REWRITE_RULE[NS_T46L44_P_ALT])
                             ASSUME_TAC) THEN
  SUBGOAL_THEN `(y:real^2) IN ns_t46l44_V0 (d:ns_t46l44_dat)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_T46L44_IN_SUBSET THEN EXISTS_TAC `ns_t46l44_VV h (d:ns_t46l44_dat)` THEN
    ASM_REWRITE_TAC[NS_T46L44_VV_SUBSET];
    ALL_TAC];;

let NS_T46L44_AT_P1 = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. ns_pv (ns_bp_press (ns_t46l44_Px d) (ns_t46l44_F1 d)) (w$1) (w$2)) /\
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. ns_pv (ns_bp_press (ns_t46l44_Px d) (ns_t46l44_F2 d)) (w$1) (w$2))`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC NS_T46L44_UB_EQ THENL
   [EXISTS_TAC `\d (w:real^2). ns_t46l44_Px d (w$2) + ns_momCp (ns_t46l44_F1 d) (w$1) (w$2)`;
    EXISTS_TAC `\d (w:real^2). ns_t46l44_Px d (w$2) + ns_momCp (ns_t46l44_F2 d) (w$1) (w$2)`] THEN
  REWRITE_TAC[NS_T46L44_PRESS_PV] THEN
  NS_T46L44_SOLVE_TAC [NS_T46L44_AT_PX; NS_T46L44_AT_C1; NS_T46L44_AT_C2]);;

let NS_T46L44_AT_DP1 = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. ns_peta (ns_bp_press (ns_t46l44_Px d) (ns_t46l44_F1 d)) (w$1) (w$2)) /\
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. ns_peta (ns_bp_press (ns_t46l44_Px d) (ns_t46l44_F2 d)) (w$1) (w$2))`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC NS_T46L44_UB_EQ THENL
   [EXISTS_TAC `\d (w:real^2). drop(partial_derivative 2 (\w:real^2. lift(ns_t46l44_Px d (w$2))) w) +
                      ns_bp_deta (ns_momCp (ns_t46l44_F1 d)) (w$1) (w$2)`;
    EXISTS_TAC `\d (w:real^2). drop(partial_derivative 2 (\w:real^2. lift(ns_t46l44_Px d (w$2))) w) +
                      ns_bp_deta (ns_momCp (ns_t46l44_F2 d)) (w$1) (w$2)`] THEN
  (CONJ_TAC THENL
    [NS_T46L44_PY_TAC THEN REWRITE_TAC[] THEN
     MATCH_MP_TAC NS_T46L44_PETA_PRESS THEN CONJ_TAC THEN
     MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
     EXISTS_TAC `ns_t46l44_V0 (d:ns_t46l44_dat)` THEN ASM_REWRITE_TAC[];
     NS_T46L44_SOLVE_TAC [NS_T46L44_AT_PX; NS_T46L44_AT_C1; NS_T46L44_AT_C2]]));;

let NS_T46L44_AT_DPI = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_us (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       ns_t46l44_dl
       (\d w. ns_pv (ns_bp_press (ns_t46l44_Px d) (ns_t46l44_F2 d)) (w$1) (w$2) -
              ns_pv (ns_bp_press (ns_t46l44_Px d) (ns_t46l44_F1 d)) (w$1) (w$2)) /\
     ns_t46l44_us (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       ns_t46l44_dl
       (\d w. ns_peta (ns_bp_press (ns_t46l44_Px d) (ns_t46l44_F2 d)) (w$1) (w$2) -
              ns_peta (ns_bp_press (ns_t46l44_Px d) (ns_t46l44_F1 d)) (w$1) (w$2))`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC NS_T46L44_US_EQ THENL
   [EXISTS_TAC `\d (w:real^2). ns_momCp (ns_t46l44_F2 d) (w$1) (w$2) -
                      ns_momCp (ns_t46l44_F1 d) (w$1) (w$2)` THEN
    REWRITE_TAC[NS_T46L44_PRESS_PV; NS_T46L44_AT_DC;
                REAL_ARITH `(p + a) - (p + b) = a - b:real`];
    EXISTS_TAC `\d (w:real^2). ns_bp_deta (ns_momCp (ns_t46l44_F2 d)) (w$1) (w$2) -
                      ns_bp_deta (ns_momCp (ns_t46l44_F1 d)) (w$1) (w$2)` THEN
    REWRITE_TAC[NS_T46L44_AT_DC] THEN NS_T46L44_PY_TAC THEN REWRITE_TAC[] THEN
    SUBGOAL_THEN
     `(\w:real^2. lift(ns_t46l44_Px d (w$2))) differentiable (at y) /\
      ns_bp_mmap (ns_momCp (ns_t46l44_F1 d)) differentiable (at y) /\
      ns_bp_mmap (ns_momCp (ns_t46l44_F2 d)) differentiable (at y)`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `ns_t46l44_V0 (d:ns_t46l44_dat)` THEN ASM_REWRITE_TAC[];
      ASM_SIMP_TAC[NS_T46L44_PETA_PRESS] THEN REAL_ARITH_TAC]]);;

(* Coefficients that depend on X = w$1 alone. *)
let NS_T46L44_AT_X = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. w$1)`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`ns_t46l44_P h X0 X1 emin Bd k`; `ns_t46l44_VV h`; `ns_bp_cstrip X0 X1`;
                 `k:num`; `\t:real. t`; `X1:real`] NS_T46L44_UB_XFUN) THEN
  REWRITE_TAC[NS_T46L44_CTX] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN
  X_GEN_TAC `d:ns_t46l44_dat` THENL
   [DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP NS_T46L44_P_VV) THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE];
    X_GEN_TAC `w:real^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP NS_T46L44_P_PARAMS)
                               (STRIP_ASSUME_TAC o REWRITE_RULE[NS_T46L44_CSTRIP])) THEN
    ASM_REAL_ARITH_TAC]);;

let NS_T46L44_AT_IX = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. inv(w$1))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`ns_t46l44_P h X0 X1 emin Bd k`; `ns_t46l44_VV h`; `ns_bp_cstrip X0 X1`;
                 `k:num`; `inv:real->real`; `inv X0`] NS_T46L44_UB_XFUN) THEN
  REWRITE_TAC[NS_T46L44_CTX] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN
  X_GEN_TAC `d:ns_t46l44_dat` THENL
   [DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP NS_T46L44_P_VV) THEN
    MATCH_MP_TAC NS_T46L44_SL_INV THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE] THEN
    MESON_TAC[NS_T46L44_VV_FACTS; REAL_LT_IMP_NZ];
    X_GEN_TAC `w:real^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP NS_T46L44_P_PARAMS)
                               (STRIP_ASSUME_TAC o REWRITE_RULE[NS_T46L44_CSTRIP])) THEN
    REWRITE_TAC[REAL_ABS_INV] THEN MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC]);;

let NS_T46L44_AT_CC = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. inv(w$1 * sqrt(&2 * w$1)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`ns_t46l44_P h X0 X1 emin Bd k`; `ns_t46l44_VV h`; `ns_bp_cstrip X0 X1`;
                 `k:num`; `\t:real. inv(t * sqrt(&2 * t))`; `inv(X0 * sqrt(&2 * X0))`]
                NS_T46L44_UB_XFUN) THEN
  REWRITE_TAC[NS_T46L44_CTX] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THEN
  X_GEN_TAC `d:ns_t46l44_dat` THENL
   [DISCH_THEN(STRIP_ASSUME_TAC o MATCH_MP NS_T46L44_P_VV) THEN
    SUBGOAL_THEN `!x:real^2. x IN ns_t46l44_VV h d ==> &0 < x$1` ASSUME_TAC THENL
     [MESON_TAC[NS_T46L44_VV_FACTS]; ALL_TAC] THEN
    MATCH_MP_TAC NS_T46L44_SL_INV THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_T46L44_SL_MUL THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE] THEN
      MATCH_MP_TAC NS_T46L44_SL_SQRT THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> &0 < &2 * x`] THEN
      MATCH_MP_TAC NS_T46L44_SL_MUL THEN
      ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE; NS_T46L44_SL_CONST];
      X_GEN_TAC `x:real^2` THEN DISCH_TAC THEN
      MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC REAL_LT_MUL THEN
      ASM_SIMP_TAC[] THEN MATCH_MP_TAC SQRT_POS_LT THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> &0 < &2 * x`]];
    X_GEN_TAC `w:real^2` THEN
    DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP NS_T46L44_P_PARAMS)
                               (STRIP_ASSUME_TAC o REWRITE_RULE[NS_T46L44_CSTRIP])) THEN
    SUBGOAL_THEN `&0 < sqrt(&2 * X0) /\ sqrt(&2 * X0) <= sqrt(&2 * (w:real^2)$1)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < X0 * sqrt(&2 * X0) /\
                  X0 * sqrt(&2 * X0) <= (w:real^2)$1 * sqrt(&2 * w$1)`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ABS_INV] THEN MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC]);;

(* Coefficients that depend on eta = w$2 alone. *)
let NS_T46L44_AT_ETA = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. w$2)`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC NS_T46L44_UB_ETA THEN
  REWRITE_TAC[NS_T46L44_CTX; NS_T46L44_CSTRIP] THEN MESON_TAC[]);;

let NS_T46L44_AT_DD = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. ns_dd (w$2))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC NS_T46L44_UB_EQ THEN
  EXISTS_TAC `\(d:ns_t46l44_dat) (w:real^2). &1 - w$2 * w$2` THEN
  REWRITE_TAC[ns_dd; REAL_POW_2] THEN
  NS_T46L44_SOLVE_TAC [NS_T46L44_AT_ETA; NS_T46L44_CTX]);;

let NS_T46L44_AT_LH = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. ns_Lh h (w$2))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC NS_T46L44_UB_EQ THEN
  EXISTS_TAC `\(d:ns_t46l44_dat) (w:real^2). &1 - &2 * h * w$2 * w$2` THEN
  REWRITE_TAC[ns_Lh; REAL_POW_2] THEN
  NS_T46L44_SOLVE_TAC [NS_T46L44_AT_ETA; NS_T46L44_CTX]);;

let NS_T46L44_AT_ILH = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. inv(ns_Lh h (w$2)))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC NS_T46L44_UB_INV THEN
  REWRITE_TAC[NS_T46L44_AT_LH] THEN CONJ_TAC THENL
   [MESON_TAC[NS_T46L44_VV_FACTS; REAL_LT_IMP_NZ]; ALL_TAC] THEN
  EXISTS_TAC `if h < &1 / &2 then &1 - &2 * h else &1` THEN CONJ_TAC THENL
   [COND_CASES_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`d:ns_t46l44_dat`; `w:real^2`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (STRIP_ASSUME_TAC o MATCH_MP NS_T46L44_P_PARAMS)
                             (STRIP_ASSUME_TAC o REWRITE_RULE[NS_T46L44_CSTRIP])) THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`h:real`; `(w:real^2)$2`] NS_T46L44_LH_BOUND) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* Reciprocals of E and their difference. *)
let NS_T46L44_AT_R = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. inv(ns_profE (ns_t46l44_F1 d) (w$1) (w$2))) /\
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. inv(ns_profE (ns_t46l44_F2 d) (w$1) (w$2)))`,
  REPEAT GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC NS_T46L44_UB_INV THEN
  REWRITE_TAC[NS_T46L44_AT_E1; NS_T46L44_AT_E2] THEN
  (CONJ_TAC THENL [MESON_TAC[NS_T46L44_VV_FACTS; REAL_LT_IMP_NZ]; ALL_TAC]) THEN
  EXISTS_TAC `if &0 < emin then emin else &1` THEN
  (CONJ_TAC THENL [COND_CASES_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
  MAP_EVERY X_GEN_TAC [`d:ns_t46l44_dat`; `w:real^2`] THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46L44_P_EMIN) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_T46L44_P_PARAMS o CONJUNCT1) THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NS_T46L44_AT_DR = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_us (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       ns_t46l44_dl
       (\d w. inv(ns_profE (ns_t46l44_F2 d) (w$1) (w$2)) -
              inv(ns_profE (ns_t46l44_F1 d) (w$1) (w$2)))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC NS_T46L44_US_EQ THEN
  EXISTS_TAC `\d (w:real^2). --(inv(ns_profE (ns_t46l44_F1 d) (w$1) (w$2)) *
                       (inv(ns_profE (ns_t46l44_F2 d) (w$1) (w$2)) *
                        (ns_profE (ns_t46l44_F2 d) (w$1) (w$2) -
                         ns_profE (ns_t46l44_F1 d) (w$1) (w$2))))` THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`d:ns_t46l44_dat`; `y:real^2`] THEN
    DISCH_THEN(MP_TAC o MATCH_MP NS_T46L44_VV_FACTS o CONJUNCT2) THEN
    REWRITE_TAC[] THEN STRIP_TAC THEN
    MATCH_MP_TAC(REAL_FIELD
     `~(a = &0) /\ ~(b = &0) ==> inv b - inv a = --(inv a * (inv b * (b - a)))`) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    NS_T46L44_SOLVE_TAC [NS_T46L44_AT_R; NS_T46L44_AT_DE]]);;

(* ========================================================================= *)
(* f5: the four differences of (4.17) as small families, and part (ii).      *)
(* Each difference is first rewritten on VV h d, by an identity of real      *)
(* algebra (the NS_T46L44_ALG lemmas), into an expression in which every summand has  *)
(* a difference (U2 - U1, E2 - E1, of a moment or of an eta-derivative of a  *)
(* moment) as its right-most factor; the solver then closes it.  This is the *)
(* product rule and reciprocal identity argument of the paper's proof.       *)
(* ========================================================================= *)

let NS_T46L44_ALG_DIV = prove
 (`!X s N Fv. ~(X = &0) /\ ~(s = &0) /\ s pow 2 = &2 * X /\ ~(Fv = &0)
              ==> N / (X * &2 * X * Fv) = inv(X * s) * (N * inv(s * Fv))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `X * &2 * X * Fv = (X * s) * (s * Fv)` SUBST1_TAC THENL
   [UNDISCH_TAC `s pow 2 = &2 * X` THEN CONV_TAC REAL_RING; ALL_TAC] THEN
  REWRITE_TAC[real_div; REAL_INV_MUL] THEN REAL_ARITH_TAC);;
let NS_T46L44_ALG_Q = prove
 (`!h X eta s dd M1 dM1 I1 dI1 J1 dJ1 F1 M2 dM2 I2 dI2 J2 dJ2 F2.
     ~(X = &0) /\ ~(s = &0) /\ s pow 2 = &2 * X /\ ~(F1 = &0) /\ ~(F2 = &0)
     ==> (--(&1 - (&2 * (&1 / &2 - h) * eta * M2 + dd * dM2) / X) +
          ((&1 - h) * I2 - (&1 / &2 - h) * eta * dI2 - dd * dJ2 +
           &2 * (h - (&1 / &2 - h)) * eta * J2) / (X * &2 * X * F2)) -
         (--(&1 - (&2 * (&1 / &2 - h) * eta * M1 + dd * dM1) / X) +
          ((&1 - h) * I1 - (&1 / &2 - h) * eta * dI1 - dd * dJ1 +
           &2 * (h - (&1 / &2 - h)) * eta * J1) / (X * &2 * X * F1)) =
         inv X * (&2 * (&1 / &2 - h) * eta * (M2 - M1) + dd * (dM2 - dM1)) +
         inv(X * s) *
         (inv(s * F2) *
          ((&1 - h) * (I2 - I1) - (&1 / &2 - h) * eta * (dI2 - dI1) - dd * (dJ2 - dJ1) +
           &2 * (h - (&1 / &2 - h)) * eta * (J2 - J1)) +
          ((&1 - h) * I1 - (&1 / &2 - h) * eta * dI1 - dd * dJ1 +
           &2 * (h - (&1 / &2 - h)) * eta * J1) *
          (inv(s * F2) - inv(s * F1)))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[NS_T46L44_ALG_DIV] THEN
  REWRITE_TAC[real_div] THEN CONV_TAC REAL_RING);;

let NS_T46L44_US_QM = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_us (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       ns_t46l44_dl
       (\d w. ns_bp_Qm h (ns_t46l44_F2 d) (ns_t46l44_U2 d) (w$1) (w$2) -
              ns_bp_Qm h (ns_t46l44_F1 d) (ns_t46l44_U1 d) (w$1) (w$2))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC NS_T46L44_US_EQ THEN
  EXISTS_TAC
   `\d (w:real^2).
      inv(w$1) *
      (&2 * (&1 / &2 - h) * w$2 *
       (ns_momM (ns_t46l44_U2 d) (w$1) (w$2) - ns_momM (ns_t46l44_U1 d) (w$1) (w$2)) +
       ns_dd (w$2) *
       (ns_bp_deta (ns_momM (ns_t46l44_U2 d)) (w$1) (w$2) -
        ns_bp_deta (ns_momM (ns_t46l44_U1 d)) (w$1) (w$2))) +
      inv(w$1 * sqrt(&2 * w$1)) *
      (inv(ns_profE (ns_t46l44_F2 d) (w$1) (w$2)) *
       ((&1 - h) *
        (ns_momI (ns_t46l44_F2 d) (w$1) (w$2) - ns_momI (ns_t46l44_F1 d) (w$1) (w$2)) -
        (&1 / &2 - h) * w$2 *
        (ns_bp_deta (ns_momI (ns_t46l44_F2 d)) (w$1) (w$2) -
         ns_bp_deta (ns_momI (ns_t46l44_F1 d)) (w$1) (w$2)) -
        ns_dd (w$2) *
        (ns_bp_deta (ns_momJ (ns_t46l44_F2 d) (ns_t46l44_U2 d)) (w$1) (w$2) -
         ns_bp_deta (ns_momJ (ns_t46l44_F1 d) (ns_t46l44_U1 d)) (w$1) (w$2)) +
        &2 * (h - (&1 / &2 - h)) * w$2 *
        (ns_momJ (ns_t46l44_F2 d) (ns_t46l44_U2 d) (w$1) (w$2) -
         ns_momJ (ns_t46l44_F1 d) (ns_t46l44_U1 d) (w$1) (w$2))) +
       ((&1 - h) * ns_momI (ns_t46l44_F1 d) (w$1) (w$2) -
        (&1 / &2 - h) * w$2 * ns_bp_deta (ns_momI (ns_t46l44_F1 d)) (w$1) (w$2) -
        ns_dd (w$2) * ns_bp_deta (ns_momJ (ns_t46l44_F1 d) (ns_t46l44_U1 d)) (w$1) (w$2) +
        &2 * (h - (&1 / &2 - h)) * w$2 *
        ns_momJ (ns_t46l44_F1 d) (ns_t46l44_U1 d) (w$1) (w$2)) *
       (inv(ns_profE (ns_t46l44_F2 d) (w$1) (w$2)) -
        inv(ns_profE (ns_t46l44_F1 d) (w$1) (w$2))))` THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`d:ns_t46l44_dat`; `y:real^2`] THEN
    DISCH_THEN(MP_TAC o MATCH_MP NS_T46L44_VV_FACTS o CONJUNCT2) THEN STRIP_TAC THEN
    REWRITE_TAC[ns_bp_Qm; ns_bp_Wm; ns_profH; ns_profE] THEN
    MATCH_MP_TAC NS_T46L44_ALG_Q THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    NS_T46L44_SOLVE_TAC
     [NS_T46L44_CTX; NS_T46L44_AT_IX; NS_T46L44_AT_CC; NS_T46L44_AT_ETA; NS_T46L44_AT_DD;
      NS_T46L44_AT_R; NS_T46L44_AT_DR; NS_T46L44_AT_DM; NS_T46L44_AT_DI; NS_T46L44_AT_DJ;
      NS_T46L44_AT_I1; NS_T46L44_AT_J1]]);;

let NS_T46L44_ALG_N = prove
 (`!h X eta dd U1 M1 dM1 S1 dS1 P1 dP1 U2 M2 dM2 S2 dS2 P2 dP2.
     ~(X = &0)
     ==> (--((&1 - (&2 * (&1 / &2 - h) * eta * M2 + dd * dM2) / X) * U2) +
          ((&1 / &2 - h) * (M2 - eta * dM2) + &4 * h * eta * S2 - dd * dS2) / X +
          &4 * (&1 / &2 + h) * eta * P2 - dd * dP2) -
         (--((&1 - (&2 * (&1 / &2 - h) * eta * M1 + dd * dM1) / X) * U1) +
          ((&1 / &2 - h) * (M1 - eta * dM1) + &4 * h * eta * S1 - dd * dS1) / X +
          &4 * (&1 / &2 + h) * eta * P1 - dd * dP1) =
         --((&1 - inv X * (&2 * (&1 / &2 - h) * eta * M2 + dd * dM2)) * (U2 - U1) +
            U1 * --(inv X * (&2 * (&1 / &2 - h) * eta * (M2 - M1) + dd * (dM2 - dM1)))) +
         inv X * ((&1 / &2 - h) * ((M2 - M1) - eta * (dM2 - dM1)) +
                  &4 * h * eta * (S2 - S1) - dd * (dS2 - dS1)) +
         (&4 * (&1 / &2 + h) * eta * (P2 - P1) - dd * (dP2 - dP1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_div] THEN CONV_TAC REAL_RING);;

let NS_T46L44_ALG_N1 = prove
 (`!h X eta dd U1 M1 dM1 S1 dS1 P1 dP1.
     ~(X = &0)
     ==> --((&1 - (&2 * (&1 / &2 - h) * eta * M1 + dd * dM1) / X) * U1) +
         ((&1 / &2 - h) * (M1 - eta * dM1) + &4 * h * eta * S1 - dd * dS1) / X +
         &4 * (&1 / &2 + h) * eta * P1 - dd * dP1 =
         --((&1 - inv X * (&2 * (&1 / &2 - h) * eta * M1 + dd * dM1)) * U1) +
         inv X * ((&1 / &2 - h) * (M1 - eta * dM1) + &4 * h * eta * S1 - dd * dS1) +
         (&4 * (&1 / &2 + h) * eta * P1 - dd * dP1)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_div] THEN CONV_TAC REAL_RING);;

let NS_T46L44_US_NM = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_us (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       ns_t46l44_dl
       (\d w. ns_bp_Nm h (ns_t46l44_F2 d) (ns_t46l44_U2 d)
                       (ns_bp_press (ns_t46l44_Px d) (ns_t46l44_F2 d)) (w$1) (w$2) -
              ns_bp_Nm h (ns_t46l44_F1 d) (ns_t46l44_U1 d)
                       (ns_bp_press (ns_t46l44_Px d) (ns_t46l44_F1 d)) (w$1) (w$2))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC NS_T46L44_US_EQ THEN
  EXISTS_TAC
   `\d (w:real^2).
      --((&1 - inv(w$1) *
               (&2 * (&1 / &2 - h) * w$2 * ns_momM (ns_t46l44_U2 d) (w$1) (w$2) +
                ns_dd (w$2) * ns_bp_deta (ns_momM (ns_t46l44_U2 d)) (w$1) (w$2))) *
         (ns_pv (ns_t46l44_U2 d) (w$1) (w$2) - ns_pv (ns_t46l44_U1 d) (w$1) (w$2)) +
         ns_pv (ns_t46l44_U1 d) (w$1) (w$2) *
         --(inv(w$1) *
            (&2 * (&1 / &2 - h) * w$2 *
             (ns_momM (ns_t46l44_U2 d) (w$1) (w$2) - ns_momM (ns_t46l44_U1 d) (w$1) (w$2)) +
             ns_dd (w$2) *
             (ns_bp_deta (ns_momM (ns_t46l44_U2 d)) (w$1) (w$2) -
              ns_bp_deta (ns_momM (ns_t46l44_U1 d)) (w$1) (w$2))))) +
      inv(w$1) *
      ((&1 / &2 - h) *
       ((ns_momM (ns_t46l44_U2 d) (w$1) (w$2) - ns_momM (ns_t46l44_U1 d) (w$1) (w$2)) -
        w$2 * (ns_bp_deta (ns_momM (ns_t46l44_U2 d)) (w$1) (w$2) -
               ns_bp_deta (ns_momM (ns_t46l44_U1 d)) (w$1) (w$2))) +
       &4 * h * w$2 *
       (ns_momS (ns_t46l44_F2 d) (ns_t46l44_U2 d) (w$1) (w$2) -
        ns_momS (ns_t46l44_F1 d) (ns_t46l44_U1 d) (w$1) (w$2)) -
       ns_dd (w$2) *
       (ns_bp_deta (ns_momS (ns_t46l44_F2 d) (ns_t46l44_U2 d)) (w$1) (w$2) -
        ns_bp_deta (ns_momS (ns_t46l44_F1 d) (ns_t46l44_U1 d)) (w$1) (w$2))) +
      (&4 * (&1 / &2 + h) * w$2 *
       (ns_pv (ns_bp_press (ns_t46l44_Px d) (ns_t46l44_F2 d)) (w$1) (w$2) -
        ns_pv (ns_bp_press (ns_t46l44_Px d) (ns_t46l44_F1 d)) (w$1) (w$2)) -
       ns_dd (w$2) *
       (ns_peta (ns_bp_press (ns_t46l44_Px d) (ns_t46l44_F2 d)) (w$1) (w$2) -
        ns_peta (ns_bp_press (ns_t46l44_Px d) (ns_t46l44_F1 d)) (w$1) (w$2)))` THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`d:ns_t46l44_dat`; `y:real^2`] THEN
    DISCH_THEN(MP_TAC o MATCH_MP NS_T46L44_VV_FACTS o CONJUNCT2) THEN STRIP_TAC THEN
    REWRITE_TAC[ns_bp_Nm; ns_bp_Wm] THEN
    MATCH_MP_TAC NS_T46L44_ALG_N THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    NS_T46L44_SOLVE_TAC
     [NS_T46L44_CTX; NS_T46L44_AT_IX; NS_T46L44_AT_ETA; NS_T46L44_AT_DD;
      NS_T46L44_AT_U1; NS_T46L44_AT_M2; NS_T46L44_AT_DU; NS_T46L44_AT_DM; NS_T46L44_AT_DS;
      NS_T46L44_AT_DPI]]);;

let NS_T46L44_UB_NM1 = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_ub (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       (\d w. ns_bp_Nm h (ns_t46l44_F1 d) (ns_t46l44_U1 d)
                       (ns_bp_press (ns_t46l44_Px d) (ns_t46l44_F1 d)) (w$1) (w$2))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC NS_T46L44_UB_EQ THEN
  EXISTS_TAC
   `\d (w:real^2).
      --((&1 - inv(w$1) *
               (&2 * (&1 / &2 - h) * w$2 * ns_momM (ns_t46l44_U1 d) (w$1) (w$2) +
                ns_dd (w$2) * ns_bp_deta (ns_momM (ns_t46l44_U1 d)) (w$1) (w$2))) *
         ns_pv (ns_t46l44_U1 d) (w$1) (w$2)) +
      inv(w$1) *
      ((&1 / &2 - h) *
       (ns_momM (ns_t46l44_U1 d) (w$1) (w$2) -
        w$2 * ns_bp_deta (ns_momM (ns_t46l44_U1 d)) (w$1) (w$2)) +
       &4 * h * w$2 * ns_momS (ns_t46l44_F1 d) (ns_t46l44_U1 d) (w$1) (w$2) -
       ns_dd (w$2) * ns_bp_deta (ns_momS (ns_t46l44_F1 d) (ns_t46l44_U1 d)) (w$1) (w$2)) +
      (&4 * (&1 / &2 + h) * w$2 *
       ns_pv (ns_bp_press (ns_t46l44_Px d) (ns_t46l44_F1 d)) (w$1) (w$2) -
       ns_dd (w$2) * ns_peta (ns_bp_press (ns_t46l44_Px d) (ns_t46l44_F1 d)) (w$1) (w$2))` THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`d:ns_t46l44_dat`; `y:real^2`] THEN
    DISCH_THEN(MP_TAC o MATCH_MP NS_T46L44_VV_FACTS o CONJUNCT2) THEN STRIP_TAC THEN
    REWRITE_TAC[ns_bp_Nm; ns_bp_Wm] THEN
    MATCH_MP_TAC NS_T46L44_ALG_N1 THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    NS_T46L44_SOLVE_TAC
     [NS_T46L44_CTX; NS_T46L44_AT_IX; NS_T46L44_AT_ETA; NS_T46L44_AT_DD;
      NS_T46L44_AT_U1; NS_T46L44_AT_M1; NS_T46L44_AT_S1; NS_T46L44_AT_P1;
      NS_T46L44_AT_DP1]]);;

let NS_T46L44_ALG_PS1 = prove
 (`!X Q1 Q2 L. ~(L = &0) ==> X * Q2 / L - X * Q1 / L = X * (inv L * (Q2 - Q1))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_div] THEN CONV_TAC REAL_RING);;

let NS_T46L44_ALG_PS2 = prove
 (`!X N1 N2 L E1 E2.
     ~(L = &0) /\ ~(E1 = &0) /\ ~(E2 = &0)
     ==> X * N2 / (L * E2) - X * N1 / (L * E1) =
         X * (inv L * (inv E2 * (N2 - N1) + N1 * (inv E2 - inv E1)))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[real_div; REAL_INV_MUL] THEN CONV_TAC REAL_RING);;

let NS_T46L44_US_PS1 = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_us (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       ns_t46l44_dl
       (\d w. ns_bp_ps1m h (ns_t46l44_F2 d) (ns_t46l44_U2 d) (w$1) (w$2) -
              ns_bp_ps1m h (ns_t46l44_F1 d) (ns_t46l44_U1 d) (w$1) (w$2))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC NS_T46L44_US_EQ THEN
  EXISTS_TAC
   `\d (w:real^2).
      w$1 * (inv(ns_Lh h (w$2)) *
             (ns_bp_Qm h (ns_t46l44_F2 d) (ns_t46l44_U2 d) (w$1) (w$2) -
              ns_bp_Qm h (ns_t46l44_F1 d) (ns_t46l44_U1 d) (w$1) (w$2)))` THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`d:ns_t46l44_dat`; `y:real^2`] THEN
    DISCH_THEN(MP_TAC o MATCH_MP NS_T46L44_VV_FACTS o CONJUNCT2) THEN STRIP_TAC THEN
    REWRITE_TAC[ns_bp_ps1m] THEN
    MATCH_MP_TAC NS_T46L44_ALG_PS1 THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    NS_T46L44_SOLVE_TAC [NS_T46L44_AT_X; NS_T46L44_AT_ILH; NS_T46L44_US_QM]]);;

let NS_T46L44_US_PS2 = prove
 (`!h X0 X1 emin Bd k.
     ns_t46l44_us (ns_t46l44_P h X0 X1 emin Bd k) (ns_t46l44_VV h) (ns_bp_cstrip X0 X1) k
       ns_t46l44_dl
       (\d w. ns_bp_ps2m h (ns_t46l44_F2 d) (ns_t46l44_U2 d)
                         (ns_bp_press (ns_t46l44_Px d) (ns_t46l44_F2 d)) (w$1) (w$2) -
              ns_bp_ps2m h (ns_t46l44_F1 d) (ns_t46l44_U1 d)
                         (ns_bp_press (ns_t46l44_Px d) (ns_t46l44_F1 d)) (w$1) (w$2))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC NS_T46L44_US_EQ THEN
  EXISTS_TAC
   `\d (w:real^2).
      w$1 * (inv(ns_Lh h (w$2)) *
             (inv(ns_profE (ns_t46l44_F2 d) (w$1) (w$2)) *
              (ns_bp_Nm h (ns_t46l44_F2 d) (ns_t46l44_U2 d)
                        (ns_bp_press (ns_t46l44_Px d) (ns_t46l44_F2 d)) (w$1) (w$2) -
               ns_bp_Nm h (ns_t46l44_F1 d) (ns_t46l44_U1 d)
                        (ns_bp_press (ns_t46l44_Px d) (ns_t46l44_F1 d)) (w$1) (w$2)) +
              ns_bp_Nm h (ns_t46l44_F1 d) (ns_t46l44_U1 d)
                       (ns_bp_press (ns_t46l44_Px d) (ns_t46l44_F1 d)) (w$1) (w$2) *
              (inv(ns_profE (ns_t46l44_F2 d) (w$1) (w$2)) -
               inv(ns_profE (ns_t46l44_F1 d) (w$1) (w$2)))))` THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`d:ns_t46l44_dat`; `y:real^2`] THEN
    DISCH_THEN(MP_TAC o MATCH_MP NS_T46L44_VV_FACTS o CONJUNCT2) THEN STRIP_TAC THEN
    REWRITE_TAC[ns_bp_ps2m] THEN
    MATCH_MP_TAC NS_T46L44_ALG_PS2 THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    NS_T46L44_SOLVE_TAC [NS_T46L44_AT_X; NS_T46L44_AT_ILH; NS_T46L44_AT_R; NS_T46L44_AT_DR;
                         NS_T46L44_US_NM; NS_T46L44_UB_NM1]]);;


(* ------------------------------------------------------------------------- *)
(* Part (ii).                                                                *)
(* ------------------------------------------------------------------------- *)

let NS_T46L44_P_DL_POS = prove
 (`!h X0 X1 emin Bd k (d:ns_t46l44_dat).
     ns_t46l44_P h X0 X1 emin Bd k d ==> &0 <= ns_t46l44_dl d`,
  REPEAT GEN_TAC THEN DISCH_THEN(STRIP_ASSUME_TAC o REWRITE_RULE[NS_T46L44_P_ALT]) THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`0`; `vector[X0; &0]:real^2`] o check (fun th ->
    can (find_term (fun t -> t = `ns_t46l44_U2 d`)) (concl th) &&
    can (find_term (fun t -> t = `ns_t46l44_dl d`)) (concl th))) THEN
  REWRITE_TAC[NS_T46L44_CSTRIP; VECTOR_2; LE_0] THEN ANTS_TAC THENL
   [UNDISCH_TAC `X0 < X1` THEN REAL_ARITH_TAC;
    MESON_TAC[NORM_POS_LE; REAL_LE_TRANS]]);;

let NS_T46L44_PART_II_CORE = prove
 (`!h X0 X1 emin Bd k.
     ?C. &0 <= C /\
         !d w. ns_t46l44_P h X0 X1 emin Bd k d /\ w IN ns_bp_cstrip X0 X1
               ==> ns_t46l44_jb k
                     (\w. ns_bp_Qm h (ns_t46l44_F2 d) (ns_t46l44_U2 d) (w$1) (w$2) -
                          ns_bp_Qm h (ns_t46l44_F1 d) (ns_t46l44_U1 d) (w$1) (w$2))
                     w (C * ns_t46l44_dl d) /\
                   ns_t46l44_jb k
                     (\w. ns_bp_Nm h (ns_t46l44_F2 d) (ns_t46l44_U2 d)
                                   (ns_bp_press (ns_t46l44_Px d) (ns_t46l44_F2 d)) (w$1) (w$2) -
                          ns_bp_Nm h (ns_t46l44_F1 d) (ns_t46l44_U1 d)
                                   (ns_bp_press (ns_t46l44_Px d) (ns_t46l44_F1 d)) (w$1) (w$2))
                     w (C * ns_t46l44_dl d) /\
                   ns_t46l44_jb k
                     (\w. ns_bp_ps1m h (ns_t46l44_F2 d) (ns_t46l44_U2 d) (w$1) (w$2) -
                          ns_bp_ps1m h (ns_t46l44_F1 d) (ns_t46l44_U1 d) (w$1) (w$2))
                     w (C * ns_t46l44_dl d) /\
                   ns_t46l44_jb k
                     (\w. ns_bp_ps2m h (ns_t46l44_F2 d) (ns_t46l44_U2 d)
                                     (ns_bp_press (ns_t46l44_Px d) (ns_t46l44_F2 d)) (w$1) (w$2) -
                          ns_bp_ps2m h (ns_t46l44_F1 d) (ns_t46l44_U1 d)
                                     (ns_bp_press (ns_t46l44_Px d) (ns_t46l44_F1 d)) (w$1) (w$2))
                     w (C * ns_t46l44_dl d)`,
  REPEAT GEN_TAC THEN
  MAP_EVERY (fun th -> MP_TAC(CONJUNCT2(REWRITE_RULE[ns_t46l44_us]
      (SPECL [`h:real`; `X0:real`; `X1:real`; `emin:real`; `Bd:real`; `k:num`] th))))
    [NS_T46L44_US_QM; NS_T46L44_US_NM; NS_T46L44_US_PS1; NS_T46L44_US_PS2] THEN
  DISCH_THEN(X_CHOOSE_TAC `C4:real`) THEN DISCH_THEN(X_CHOOSE_TAC `C3:real`) THEN
  DISCH_THEN(X_CHOOSE_TAC `C2:real`) THEN DISCH_THEN(X_CHOOSE_TAC `C1:real`) THEN
  EXISTS_TAC `abs C1 + abs C2 + abs C3 + abs C4` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`d:ns_t46l44_dat`; `w:real^2`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= ns_t46l44_dl d` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_T46L44_P_DL_POS]; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_T46L44_JB_MONO THEN EXISTS_TAC `k:num` THEN
  REWRITE_TAC[LE_REFL] THENL
   [EXISTS_TAC `C1 * ns_t46l44_dl d`; EXISTS_TAC `C2 * ns_t46l44_dl d`;
    EXISTS_TAC `C3 * ns_t46l44_dl d`; EXISTS_TAC `C4 * ns_t46l44_dl d`] THEN
  ASM_SIMP_TAC[] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
  REAL_ARITH_TAC);;

let NS_T46L44_PART_II = prove
 (`
(!h X0 X1 emin Bd k.
     &0 < h /\ h < &1 / &2 /\ &0 < X0 /\ X0 < X1 /\ &0 < emin
     ==> ?C. &0 <= C /\
         !(F1:real^2->real^1) (U1:real^2->real^1) (F2:real^2->real^1)
          (U2:real^2->real^1) (Pax:real->real) del.
           (?V. open V /\ ns_bp_cstrip X0 X1 SUBSET V /\
                smooth_map_on V F1 /\ smooth_map_on V U1 /\
                smooth_map_on V F2 /\ smooth_map_on V U2 /\
                smooth_map_on V (ns_bp_mmap (ns_momM U1)) /\
                smooth_map_on V (ns_bp_mmap (ns_momI F1)) /\
                smooth_map_on V (ns_bp_mmap (ns_momJ F1 U1)) /\
                smooth_map_on V (ns_bp_mmap (ns_momS F1 U1)) /\
                smooth_map_on V (ns_bp_mmap (ns_momCp F1)) /\
                smooth_map_on V (ns_bp_mmap (ns_momM U2)) /\
                smooth_map_on V (ns_bp_mmap (ns_momI F2)) /\
                smooth_map_on V (ns_bp_mmap (ns_momJ F2 U2)) /\
                smooth_map_on V (ns_bp_mmap (ns_momS F2 U2)) /\
                smooth_map_on V (ns_bp_mmap (ns_momCp F2)) /\
                smooth_map_on V (\w:real^2. lift(Pax(w$2)))) /\
           (!X eta. X0 <= X /\ X <= X1 /\ abs eta <= &1
                    ==> emin <= ns_profE F1 X eta /\ emin <= ns_profE F2 X eta) /\
           (!r w. r <= k + 1 /\ w IN ns_bp_cstrip X0 X1
                  ==> norm(iterated_partial (REPLICATE r 2)
                             (ns_bp_mmap (ns_profE F1)) w) <= Bd /\
                      norm(iterated_partial (REPLICATE r 2)
                             (ns_bp_mmap (ns_profE F2)) w) <= Bd /\
                      norm(iterated_partial (REPLICATE r 2) U1 w) <= Bd /\
                      norm(iterated_partial (REPLICATE r 2) U2 w) <= Bd /\
                      norm(iterated_partial (REPLICATE r 2) (ns_bp_mmap (ns_momM U1)) w) <= Bd /\
                      norm(iterated_partial (REPLICATE r 2) (ns_bp_mmap (ns_momI F1)) w) <= Bd /\
                      norm(iterated_partial (REPLICATE r 2) (ns_bp_mmap (ns_momJ F1 U1)) w) <= Bd /\
                      norm(iterated_partial (REPLICATE r 2) (ns_bp_mmap (ns_momS F1 U1)) w) <= Bd /\
                      norm(iterated_partial (REPLICATE r 2) (ns_bp_mmap (ns_momCp F1)) w) <= Bd /\
                      norm(iterated_partial (REPLICATE r 2) (ns_bp_mmap (ns_momM U2)) w) <= Bd /\
                      norm(iterated_partial (REPLICATE r 2) (ns_bp_mmap (ns_momI F2)) w) <= Bd /\
                      norm(iterated_partial (REPLICATE r 2) (ns_bp_mmap (ns_momJ F2 U2)) w) <= Bd /\
                      norm(iterated_partial (REPLICATE r 2) (ns_bp_mmap (ns_momS F2 U2)) w) <= Bd /\
                      norm(iterated_partial (REPLICATE r 2) (ns_bp_mmap (ns_momCp F2)) w) <= Bd /\
                      norm(iterated_partial (REPLICATE r 2) (\w:real^2. lift(Pax(w$2))) w) <= Bd) /\
           (!r w. r <= k + 1 /\ w IN ns_bp_cstrip X0 X1
                  ==> norm(iterated_partial (REPLICATE r 2)
                             (\w:real^2. lift(ns_profE F2 (w$1) (w$2) - ns_profE F1 (w$1) (w$2))) w)
                      <= del /\
                      norm(iterated_partial (REPLICATE r 2) (\w:real^2. U2 w - U1 w) w) <= del /\
                      norm(iterated_partial (REPLICATE r 2)
                             (\w:real^2. lift(ns_momM U2 (w$1) (w$2) - ns_momM U1 (w$1) (w$2))) w)
                      <= del /\
                      norm(iterated_partial (REPLICATE r 2)
                             (\w:real^2. lift(ns_momI F2 (w$1) (w$2) - ns_momI F1 (w$1) (w$2))) w)
                      <= del /\
                      norm(iterated_partial (REPLICATE r 2)
                             (\w:real^2. lift(ns_momJ F2 U2 (w$1) (w$2) - ns_momJ F1 U1 (w$1) (w$2))) w)
                      <= del /\
                      norm(iterated_partial (REPLICATE r 2)
                             (\w:real^2. lift(ns_momS F2 U2 (w$1) (w$2) - ns_momS F1 U1 (w$1) (w$2))) w)
                      <= del /\
                      norm(iterated_partial (REPLICATE r 2)
                             (\w:real^2. lift(ns_momCp F2 (w$1) (w$2) - ns_momCp F1 (w$1) (w$2))) w)
                      <= del)
           ==> !r w. r <= k /\ w IN ns_bp_cstrip X0 X1
                     ==> norm(iterated_partial (REPLICATE r 2)
                                (\w:real^2. lift(ns_bp_Qm h F2 U2 (w$1) (w$2) -
                                                 ns_bp_Qm h F1 U1 (w$1) (w$2))) w) <= C * del /\
                         norm(iterated_partial (REPLICATE r 2)
                                (\w:real^2. lift(ns_bp_Nm h F2 U2 (ns_bp_press Pax F2) (w$1) (w$2) -
                                                 ns_bp_Nm h F1 U1 (ns_bp_press Pax F1) (w$1) (w$2))) w)
                         <= C * del /\
                         norm(iterated_partial (REPLICATE r 2)
                                (\w:real^2. lift(ns_bp_ps1m h F2 U2 (w$1) (w$2) -
                                                 ns_bp_ps1m h F1 U1 (w$1) (w$2))) w) <= C * del /\
                         norm(iterated_partial (REPLICATE r 2)
                                (\w:real^2. lift(ns_bp_ps2m h F2 U2 (ns_bp_press Pax F2) (w$1) (w$2) -
                                                 ns_bp_ps2m h F1 U1 (ns_bp_press Pax F1) (w$1) (w$2))) w)
                         <= C * del)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  X_CHOOSE_THEN `C:real` STRIP_ASSUME_TAC
   (SPECL [`h:real`; `X0:real`; `X1:real`; `emin:real`; `Bd:real`; `k:num`]
          NS_T46L44_PART_II_CORE) THEN
  EXISTS_TAC `C:real` THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`F1:real^2->real^1`; `U1:real^2->real^1`; `F2:real^2->real^1`;
                       `U2:real^2->real^1`; `Pax:real->real`; `del:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (X_CHOOSE_TAC `V:real^2->bool`) ASSUME_TAC) THEN
  SUBGOAL_THEN
   `ns_t46l44_P h X0 X1 emin Bd k
      ((F1,U1,F2,U2,Pax,del,V):ns_t46l44_dat)`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_t46l44_P; NS_T46L44_ACCESS] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`r:num`; `w:real^2`] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`(F1,U1,F2,U2,Pax,del,V):ns_t46l44_dat`; `w:real^2`] o
                check (is_forall o concl)) THEN
  ASM_REWRITE_TAC[NS_T46L44_ACCESS; ns_t46l44_jb] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[]);;

(* ========================================================================= *)
(* f6: Lemma 4.4, (i) and (ii).                                              *)
(* ========================================================================= *)

let NS_LEMMA_4_4 = prove
 (
`(!h Xh (F1:real^2->real^1) (U1:real^2->real^1) (F2:real^2->real^1)
       (U2:real^2->real^1) (Pax:real->real).
     &0 < h /\ h < &1 / &2 /\ &0 < Xh /\
     (?V. open V /\ {w:real^2 | &0 < w$1 /\ abs(w$2) <= &1} SUBSET V /\
          V SUBSET {w:real^2 | &0 < w$1} /\
          smooth_map_on V F1 /\ smooth_map_on V U1 /\
          smooth_map_on V F2 /\ smooth_map_on V U2 /\
          smooth_map_on V (ns_bp_mmap (ns_momM U1)) /\
          smooth_map_on V (ns_bp_mmap (ns_momI F1)) /\
          smooth_map_on V (ns_bp_mmap (ns_momJ F1 U1)) /\
          smooth_map_on V (ns_bp_mmap (ns_momS F1 U1)) /\
          smooth_map_on V (ns_bp_mmap (ns_momCp F1)) /\
          smooth_map_on V (ns_bp_mmap (ns_momM U2)) /\
          smooth_map_on V (ns_bp_mmap (ns_momI F2)) /\
          smooth_map_on V (ns_bp_mmap (ns_momJ F2 U2)) /\
          smooth_map_on V (ns_bp_mmap (ns_momS F2 U2)) /\
          smooth_map_on V (ns_bp_mmap (ns_momCp F2)) /\
          smooth_map_on V (\w:real^2. lift(Pax(w$2)))) /\
     (!X eta. &0 < X /\ abs eta <= &1 ==> &0 < ns_pv F1 X eta /\ &0 < ns_pv F2 X eta) /\
     (!X eta. &0 <= X /\ abs eta <= &1
              ==> (\x. ns_pv U1 x eta) real_integrable_on real_interval[&0,X] /\
                  (\x. ns_profH F1 x eta) real_integrable_on real_interval[&0,X] /\
                  (\x. ns_pv U1 x eta * ns_profH F1 x eta) real_integrable_on real_interval[&0,X] /\
                  (\x. ns_pv U1 x eta pow 2 - ns_profE F1 x eta pow 2 / &2)
                    real_integrable_on real_interval[&0,X] /\
                  (\x. ns_pv F1 x eta pow 2) real_integrable_on real_interval[&0,X] /\
                  (\x. ns_pv U2 x eta) real_integrable_on real_interval[&0,X] /\
                  (\x. ns_profH F2 x eta) real_integrable_on real_interval[&0,X] /\
                  (\x. ns_pv U2 x eta * ns_profH F2 x eta) real_integrable_on real_interval[&0,X] /\
                  (\x. ns_pv U2 x eta pow 2 - ns_profE F2 x eta pow 2 / &2)
                    real_integrable_on real_interval[&0,X] /\
                  (\x. ns_pv F2 x eta pow 2) real_integrable_on real_interval[&0,X]) /\
     (!X eta. Xh <= X /\ abs eta <= &1
              ==> ns_pv F1 X eta = ns_pv F2 X eta /\ ns_pv U1 X eta = ns_pv U2 X eta) /\
     (!eta. abs eta <= &1
            ==> ns_momM U1 Xh eta = ns_momM U2 Xh eta /\
                ns_momI F1 Xh eta = ns_momI F2 Xh eta /\
                ns_momJ F1 U1 Xh eta = ns_momJ F2 U2 Xh eta /\
                ns_momS F1 U1 Xh eta = ns_momS F2 U2 Xh eta /\
                ns_momCp F1 Xh eta = ns_momCp F2 Xh eta)
     ==> !X eta. Xh <= X /\ abs eta <= &1
                 ==> ns_momM U1 X eta = ns_momM U2 X eta /\
                     ns_momI F1 X eta = ns_momI F2 X eta /\
                     ns_momJ F1 U1 X eta = ns_momJ F2 U2 X eta /\
                     ns_momS F1 U1 X eta = ns_momS F2 U2 X eta /\
                     ns_momCp F1 X eta = ns_momCp F2 X eta /\
                     ns_bp_deta (ns_momM U1) X eta = ns_bp_deta (ns_momM U2) X eta /\
                     ns_bp_deta (ns_momI F1) X eta = ns_bp_deta (ns_momI F2) X eta /\
                     ns_bp_deta (ns_momJ F1 U1) X eta = ns_bp_deta (ns_momJ F2 U2) X eta /\
                     ns_bp_deta (ns_momS F1 U1) X eta = ns_bp_deta (ns_momS F2 U2) X eta /\
                     ns_pv (ns_bp_press Pax F1) X eta = ns_pv (ns_bp_press Pax F2) X eta /\
                     ns_peta (ns_bp_press Pax F1) X eta = ns_peta (ns_bp_press Pax F2) X eta /\
                     ns_bp_V0m h U1 X eta = ns_bp_V0m h U2 X eta /\
                     ns_bp_Qm h F1 U1 X eta = ns_bp_Qm h F2 U2 X eta /\
                     ns_bp_Nm h F1 U1 (ns_bp_press Pax F1) X eta =
                     ns_bp_Nm h F2 U2 (ns_bp_press Pax F2) X eta /\
                     ns_bp_ps1m h F1 U1 X eta = ns_bp_ps1m h F2 U2 X eta /\
                     ns_bp_ps2m h F1 U1 (ns_bp_press Pax F1) X eta =
                     ns_bp_ps2m h F2 U2 (ns_bp_press Pax F2) X eta /\
                     ns_profa F1 X eta = ns_profa F2 X eta /\
                     ns_profbs F1 U1 X eta = ns_profbs F2 U2 X eta /\
                     ns_bp_T0thm h F1 U1 X eta = ns_bp_T0thm h F2 U2 X eta /\
                     ns_bp_T0zm h F1 U1 (ns_bp_press Pax F1) X eta =
                     ns_bp_T0zm h F2 U2 (ns_bp_press Pax F2) X eta) /\
   (!h X0 X1 emin Bd k.
     &0 < h /\ h < &1 / &2 /\ &0 < X0 /\ X0 < X1 /\ &0 < emin
     ==> ?C. &0 <= C /\
         !(F1:real^2->real^1) (U1:real^2->real^1) (F2:real^2->real^1)
          (U2:real^2->real^1) (Pax:real->real) del.
           (?V. open V /\ ns_bp_cstrip X0 X1 SUBSET V /\
                smooth_map_on V F1 /\ smooth_map_on V U1 /\
                smooth_map_on V F2 /\ smooth_map_on V U2 /\
                smooth_map_on V (ns_bp_mmap (ns_momM U1)) /\
                smooth_map_on V (ns_bp_mmap (ns_momI F1)) /\
                smooth_map_on V (ns_bp_mmap (ns_momJ F1 U1)) /\
                smooth_map_on V (ns_bp_mmap (ns_momS F1 U1)) /\
                smooth_map_on V (ns_bp_mmap (ns_momCp F1)) /\
                smooth_map_on V (ns_bp_mmap (ns_momM U2)) /\
                smooth_map_on V (ns_bp_mmap (ns_momI F2)) /\
                smooth_map_on V (ns_bp_mmap (ns_momJ F2 U2)) /\
                smooth_map_on V (ns_bp_mmap (ns_momS F2 U2)) /\
                smooth_map_on V (ns_bp_mmap (ns_momCp F2)) /\
                smooth_map_on V (\w:real^2. lift(Pax(w$2)))) /\
           (!X eta. X0 <= X /\ X <= X1 /\ abs eta <= &1
                    ==> emin <= ns_profE F1 X eta /\ emin <= ns_profE F2 X eta) /\
           (!r w. r <= k + 1 /\ w IN ns_bp_cstrip X0 X1
                  ==> norm(iterated_partial (REPLICATE r 2)
                             (ns_bp_mmap (ns_profE F1)) w) <= Bd /\
                      norm(iterated_partial (REPLICATE r 2)
                             (ns_bp_mmap (ns_profE F2)) w) <= Bd /\
                      norm(iterated_partial (REPLICATE r 2) U1 w) <= Bd /\
                      norm(iterated_partial (REPLICATE r 2) U2 w) <= Bd /\
                      norm(iterated_partial (REPLICATE r 2) (ns_bp_mmap (ns_momM U1)) w) <= Bd /\
                      norm(iterated_partial (REPLICATE r 2) (ns_bp_mmap (ns_momI F1)) w) <= Bd /\
                      norm(iterated_partial (REPLICATE r 2) (ns_bp_mmap (ns_momJ F1 U1)) w) <= Bd /\
                      norm(iterated_partial (REPLICATE r 2) (ns_bp_mmap (ns_momS F1 U1)) w) <= Bd /\
                      norm(iterated_partial (REPLICATE r 2) (ns_bp_mmap (ns_momCp F1)) w) <= Bd /\
                      norm(iterated_partial (REPLICATE r 2) (ns_bp_mmap (ns_momM U2)) w) <= Bd /\
                      norm(iterated_partial (REPLICATE r 2) (ns_bp_mmap (ns_momI F2)) w) <= Bd /\
                      norm(iterated_partial (REPLICATE r 2) (ns_bp_mmap (ns_momJ F2 U2)) w) <= Bd /\
                      norm(iterated_partial (REPLICATE r 2) (ns_bp_mmap (ns_momS F2 U2)) w) <= Bd /\
                      norm(iterated_partial (REPLICATE r 2) (ns_bp_mmap (ns_momCp F2)) w) <= Bd /\
                      norm(iterated_partial (REPLICATE r 2) (\w:real^2. lift(Pax(w$2))) w) <= Bd) /\
           (!r w. r <= k + 1 /\ w IN ns_bp_cstrip X0 X1
                  ==> norm(iterated_partial (REPLICATE r 2)
                             (\w:real^2. lift(ns_profE F2 (w$1) (w$2) - ns_profE F1 (w$1) (w$2))) w)
                      <= del /\
                      norm(iterated_partial (REPLICATE r 2) (\w:real^2. U2 w - U1 w) w) <= del /\
                      norm(iterated_partial (REPLICATE r 2)
                             (\w:real^2. lift(ns_momM U2 (w$1) (w$2) - ns_momM U1 (w$1) (w$2))) w)
                      <= del /\
                      norm(iterated_partial (REPLICATE r 2)
                             (\w:real^2. lift(ns_momI F2 (w$1) (w$2) - ns_momI F1 (w$1) (w$2))) w)
                      <= del /\
                      norm(iterated_partial (REPLICATE r 2)
                             (\w:real^2. lift(ns_momJ F2 U2 (w$1) (w$2) - ns_momJ F1 U1 (w$1) (w$2))) w)
                      <= del /\
                      norm(iterated_partial (REPLICATE r 2)
                             (\w:real^2. lift(ns_momS F2 U2 (w$1) (w$2) - ns_momS F1 U1 (w$1) (w$2))) w)
                      <= del /\
                      norm(iterated_partial (REPLICATE r 2)
                             (\w:real^2. lift(ns_momCp F2 (w$1) (w$2) - ns_momCp F1 (w$1) (w$2))) w)
                      <= del)
           ==> !r w. r <= k /\ w IN ns_bp_cstrip X0 X1
                     ==> norm(iterated_partial (REPLICATE r 2)
                                (\w:real^2. lift(ns_bp_Qm h F2 U2 (w$1) (w$2) -
                                                 ns_bp_Qm h F1 U1 (w$1) (w$2))) w) <= C * del /\
                         norm(iterated_partial (REPLICATE r 2)
                                (\w:real^2. lift(ns_bp_Nm h F2 U2 (ns_bp_press Pax F2) (w$1) (w$2) -
                                                 ns_bp_Nm h F1 U1 (ns_bp_press Pax F1) (w$1) (w$2))) w)
                         <= C * del /\
                         norm(iterated_partial (REPLICATE r 2)
                                (\w:real^2. lift(ns_bp_ps1m h F2 U2 (w$1) (w$2) -
                                                 ns_bp_ps1m h F1 U1 (w$1) (w$2))) w) <= C * del /\
                         norm(iterated_partial (REPLICATE r 2)
                                (\w:real^2. lift(ns_bp_ps2m h F2 U2 (ns_bp_press Pax F2) (w$1) (w$2) -
                                                 ns_bp_ps2m h F1 U1 (ns_bp_press Pax F1) (w$1) (w$2))) w)
                         <= C * del)`,
  CONJ_TAC THENL [ACCEPT_TAC NS_T46L44_PART_I; ACCEPT_TAC NS_T46L44_PART_II]);;

