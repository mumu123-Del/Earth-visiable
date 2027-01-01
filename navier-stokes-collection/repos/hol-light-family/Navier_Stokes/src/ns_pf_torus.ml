(* ========================================================================= *)
(* Unit ns_pf_torus (part of the Sections 6-9 layer): Lemma 6.2 (common      *)
(* torus: Haar invariance of the covering powers Jg^i and the deck count     *)
(* 14^i) and the GraphRestriction pitfall (a zero torus mean does not force  *)
(* a zero restriction to the graph Y = Y(r, t)).                             *)
(*                                                                           *)
(* Fragment f0: one-dimensional periodic integrals.  For a continuous        *)
(* 1-periodic g on real^1: integer periodicity, the integral over any        *)
(* period [d, d + 1], over m periods, and the invariance of the integral     *)
(* over [0, 1] under x -> m x + c (m a positive integer).                    *)
(* ========================================================================= *)

needs "src/ns_sec69_base.ml";;

prioritize_real();;

type_invention_error := true;;

let NS_PF_TORUS_PER_NUM = prove
 (`!g:real^1->real^N.
     (!x. g(x + vec 1) = g x) ==> !n x. g(x + lift(&n)) = g x`,
  GEN_TAC THEN DISCH_TAC THEN INDUCT_TAC THEN
  REWRITE_TAC[LIFT_NUM; VECTOR_ADD_RID] THEN
  X_GEN_TAC `x:real^1` THEN
  SUBGOAL_THEN `x + vec(SUC n) = (x + vec n) + vec 1:real^1` SUBST1_TAC THENL
   [REWRITE_TAC[GSYM DROP_EQ; DROP_ADD; DROP_VEC; GSYM REAL_OF_NUM_SUC] THEN
    REAL_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[LIFT_NUM]]);;

let NS_PF_TORUS_PER_INTEGER = prove
 (`!g:real^1->real^N.
     (!x. g(x + vec 1) = g x) ==> !x n. integer n ==> g(x + lift n) = g x`,
  GEN_TAC THEN DISCH_THEN(ASSUME_TAC o MATCH_MP NS_PF_TORUS_PER_NUM) THEN
  REPEAT GEN_TAC THEN REWRITE_TAC[INTEGER_CASES] THEN
  DISCH_THEN(DISJ_CASES_THEN (X_CHOOSE_THEN `m:num` SUBST1_TAC)) THEN
  ASM_REWRITE_TAC[] THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`m:num`; `x + lift(-- &m)`]) THEN
  SUBGOAL_THEN `(x + lift(-- &m)) + lift(&m) = x:real^1` SUBST1_TAC THENL
   [REWRITE_TAC[LIFT_NEG] THEN VECTOR_ARITH_TAC;
    MESON_TAC[]]);;

print_string "NS_PF_TORUS_F0_LOADED\n";;

let NS_PF_TORUS_OFFSET1 = prove
 (`!(g:real^1->real^N) d.
     g continuous_on (:real^1) /\ (!x. g(x + vec 1) = g x)
     ==> integral (interval[d,d + vec 1]) g = integral (interval[vec 0,vec 1]) g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!a b:real^1. (g:real^1->real^N) integrable_on interval[a,b]` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x n. integer n ==> (g:real^1->real^N)(x + lift n) = g x` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_TORUS_PER_INTEGER THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `?t n. &0 <= t /\ t < &1 /\ integer n /\ d = lift n + lift t`
    STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXISTS_TAC [`frac(drop d)`; `floor(drop d)`] THEN
    REWRITE_TAC[FLOOR_FRAC; GSYM LIFT_ADD] THEN
    REWRITE_TAC[GSYM DROP_EQ; LIFT_DROP] THEN MESON_TAC[FLOOR_FRAC; REAL_ADD_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN `integral (interval[d,d + vec 1]) (g:real^1->real^N) =
                integral (interval[lift t,lift t + vec 1]) g` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[GSYM VECTOR_ADD_ASSOC; INTERVAL_TRANSLATION; GSYM INTEGRAL_TRANSLATION] THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    ONCE_REWRITE_TAC[VECTOR_ADD_SYM] THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:real^1->real^N`; `lift t`; `lift t + vec 1`; `vec 1:real^1`]
    INTEGRAL_COMBINE) THEN
  ASM_REWRITE_TAC[DROP_ADD; LIFT_DROP; DROP_VEC] THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN `integral (interval[vec 1,lift t + vec 1]) (g:real^1->real^N) =
                integral (interval[vec 0,lift t]) g` SUBST1_TAC THENL
   [SUBGOAL_THEN `interval[vec 1,lift t + vec 1] =
                  interval[vec 1 + vec 0,vec 1 + lift t]:real^1->bool`
     SUBST1_TAC THENL
     [REWRITE_TAC[VECTOR_ADD_RID] THEN AP_TERM_TAC THEN
      REWRITE_TAC[CONS_11; PAIR_EQ] THEN VECTOR_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[INTERVAL_TRANSLATION; GSYM INTEGRAL_TRANSLATION] THEN
    AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN GEN_TAC THEN
    ONCE_REWRITE_TAC[VECTOR_ADD_SYM] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ONCE_REWRITE_TAC[VECTOR_ADD_SYM] THEN
  MATCH_MP_TAC INTEGRAL_COMBINE THEN ASM_REWRITE_TAC[DROP_VEC; LIFT_DROP] THEN
  ASM_REAL_ARITH_TAC);;

let NS_PF_TORUS_MULTI_PERIOD = prove
 (`!(g:real^1->real^N) c.
     g continuous_on (:real^1) /\ (!x. g(x + vec 1) = g x)
     ==> !m. integral (interval[c,c + lift(&m)]) g =
             &m % integral (interval[vec 0,vec 1]) g`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!a b:real^1. (g:real^1->real^N) integrable_on interval[a,b]` ASSUME_TAC THENL
   [REPEAT GEN_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
    ALL_TAC] THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[LIFT_NUM; VECTOR_ADD_RID; INTEGRAL_REFL; VECTOR_MUL_LZERO];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`g:real^1->real^N`; `c:real^1`; `c + lift(&(SUC m))`; `c + lift(&m)`]
    INTEGRAL_COMBINE) THEN
  ASM_REWRITE_TAC[DROP_ADD; LIFT_DROP; GSYM REAL_OF_NUM_SUC] THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; DISCH_THEN(SUBST1_TAC o SYM)] THEN
  SUBGOAL_THEN `c + lift(&m + &1) = (c + lift(&m)) + vec 1:real^1` SUBST1_TAC THENL
   [REWRITE_TAC[LIFT_ADD; LIFT_NUM] THEN VECTOR_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_TORUS_OFFSET1] THEN VECTOR_ARITH_TAC);;

let NS_PF_TORUS_SCALE_SHIFT = prove
 (`!(g:real^1->real^N) m c.
     g continuous_on (:real^1) /\ (!x. g(x + vec 1) = g x) /\ ~(m = 0)
     ==> integral (interval[vec 0,vec 1]) (\x. g(&m % x + c)) =
         integral (interval[vec 0,vec 1]) g`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `~(&m = &0)` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_EQ]; ALL_TAC] THEN
  MP_TAC(ISPECL [`g:real^1->real^N`;
                 `integral (interval[c,c + lift(&m)]) (g:real^1->real^N)`;
                 `interval[c:real^1,c + lift(&m)]`; `&m`; `c:real^1`]
    HAS_INTEGRAL_AFFINITY) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL] THEN
    MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `IMAGE (\x. inv(&m) % x + --(inv(&m) % c)) (interval[c,c + lift(&m)]) =
    interval[vec 0,vec 1:real^1]`
  SUBST1_TAC THENL
   [REWRITE_TAC[IMAGE_AFFINITY_INTERVAL; INTERVAL_EQ_EMPTY_1; DROP_ADD; LIFT_DROP] THEN
    REWRITE_TAC[REAL_ARITH `x + y < x <=> y < &0`; REAL_OF_NUM_LT; LT;
                REAL_LE_INV_EQ; REAL_POS] THEN
    AP_TERM_TAC THEN REWRITE_TAC[CONS_11; PAIR_EQ] THEN
    REWRITE_TAC[GSYM DROP_EQ; DROP_ADD; DROP_CMUL; DROP_NEG; DROP_VEC; LIFT_DROP] THEN
    UNDISCH_TAC `~(&m = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_TORUS_MULTI_PERIOD; DIMINDEX_1; REAL_POW_1; REAL_ABS_NUM;
               VECTOR_MUL_ASSOC; REAL_MUL_LINV; VECTOR_MUL_LID] THEN
  DISCH_THEN(ACCEPT_TAC o MATCH_MP INTEGRAL_UNIQUE));;

print_string "NS_PF_TORUS_F0B_LOADED\n";;

(* ========================================================================= *)
(* Fragment f1: Haar invariance of the covering powers.  Composition of a    *)
(* continuous Z^2-periodic map with an integer linear map; the two integer   *)
(* shears with a positive integer scaling, (y1, y2) -> (y1, m y2 + k y1)     *)
(* and (y1, y2) -> (m y1 + k y2, y2), preserve the integral over [0,1]^2     *)
(* (Fubini plus the 1-dimensional lemmas of f0); the factorization           *)
(*   Jg = [[1,0],[-2,7]] [[2,1],[0,1]] [[1,0],[1,1]]                         *)
(* gives the invariance under Jg, and induction gives it under Jg^i (6.19).  *)
(* ========================================================================= *)

let NS_PF_TORUS_LIN_CP = prove
 (`!(f:real^2->real^N) (g:real^2->real^N) (L:real^2->real^2).
     f continuous_on (:real^2) /\ (!y a. ns_zvec a ==> f(y + a) = f y) /\
     linear L /\ (!a. ns_zvec a ==> ns_zvec(L a)) /\ (!y. g y = f(L y))
     ==> g continuous_on (:real^2) /\ (!y a. ns_zvec a ==> g(y + a) = g y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `g = (f:real^2->real^N) o (L:real^2->real^2)` SUBST1_TAC THENL
   [ASM_REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN ASM_SIMP_TAC[LINEAR_CONTINUOUS_ON] THEN
    ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV];
    ASM_SIMP_TAC[o_THM; LINEAR_ADD]]);;

let NS_PF_TORUS_SLICE_CONT = prove
 (`!(f:real^2->real^N) s.
     f continuous_on (:real^2)
     ==> (\u:real^1. f(vector[s; drop u])) continuous_on (:real^1) /\
         (\u:real^1. f(vector[drop u; s])) continuous_on (:real^1)`,
  REPEAT STRIP_TAC THENL
   [SUBGOAL_THEN `(\u:real^1. (f:real^2->real^N)(vector[s; drop u])) =
                  f o (\u. vector[s; &0] + drop u % vector[&0; &1])`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN GEN_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
                  VECTOR_MUL_COMPONENT] THEN REAL_ARITH_TAC;
      ALL_TAC];
    SUBGOAL_THEN `(\u:real^1. (f:real^2->real^N)(vector[drop u; s])) =
                  f o (\u. vector[&0; s] + drop u % vector[&1; &0])`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM] THEN GEN_TAC THEN AP_TERM_TAC THEN
      REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
                  VECTOR_MUL_COMPONENT] THEN REAL_ARITH_TAC;
      ALL_TAC]] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN
  (CONJ_TAC THENL
    [MATCH_MP_TAC CONTINUOUS_ON_ADD THEN REWRITE_TAC[CONTINUOUS_ON_CONST] THEN
     MATCH_MP_TAC CONTINUOUS_ON_VMUL THEN
     REWRITE_TAC[o_DEF; LIFT_DROP; CONTINUOUS_ON_ID];
     ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]]));;

let NS_PF_TORUS_SLICE_PER = prove
 (`!f:real^2->real^N.
     (!y a. ns_zvec a ==> f(y + a) = f y)
     ==> (!s t. f(vector[s; t + &1]) = f(vector[s; t])) /\
         (!s t. f(vector[s + &1; t]) = f(vector[s; t]))`,
  GEN_TAC THEN DISCH_TAC THEN CONJ_TAC THEN REPEAT GEN_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`vector[s; t]:real^2`; `vector[&0; &1]:real^2`]);
    FIRST_X_ASSUM(MP_TAC o SPECL [`vector[s; t]:real^2`; `vector[&1; &0]:real^2`])] THEN
  REWRITE_TAC[ns_zvec; VECTOR_2; INTEGER_CLOSED] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN AP_TERM_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT] THEN
  REAL_ARITH_TAC);;

print_string "NS_PF_TORUS_F1A_LOADED\n";;

let NS_PF_TORUS_SHEAR2 = prove
 (`!(f:real^2->real^N) (g:real^2->real^N) m k.
     f continuous_on (:real^2) /\ (!y a. ns_zvec a ==> f(y + a) = f y) /\
     ~(m = 0) /\ integer k /\ (!y. g y = f(vector[y$1; &m * y$2 + k * y$1]))
     ==> g continuous_on (:real^2) /\ (!y a. ns_zvec a ==> g(y + a) = g y) /\
         integral (interval[vec 0,vec 1]) g = integral (interval[vec 0,vec 1]) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^2->real^N`; `g:real^2->real^N`;
                 `\y:real^2. vector[y$1; &m * y$2 + k * y$1]:real^2`] NS_PF_TORUS_LIN_CP) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[linear; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
                  VECTOR_MUL_COMPONENT] THEN REAL_ARITH_TAC;
      REWRITE_TAC[ns_zvec; VECTOR_2] THEN ASM_SIMP_TAC[INTEGER_CLOSED]];
    STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `(g:real^2->real^N) continuous_on interval[vec 0,vec 1] /\
                (f:real^2->real^N) continuous_on interval[vec 0,vec 1]`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_TI_FUBINI; VECTOR_2] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `s:real^1` THEN
  MP_TAC(ISPECL [`\u:real^1. (f:real^2->real^N)(vector[drop s; drop u])`; `m:num`;
                 `lift(k * drop s)`] NS_PF_TORUS_SCALE_SHIFT) THEN
  ASM_SIMP_TAC[DROP_ADD; DROP_CMUL; LIFT_DROP; DROP_VEC; NS_PF_TORUS_SLICE_CONT;
               NS_PF_TORUS_SLICE_PER]);;

let NS_PF_TORUS_SHEAR1 = prove
 (`!(f:real^2->real^N) (g:real^2->real^N) m k.
     f continuous_on (:real^2) /\ (!y a. ns_zvec a ==> f(y + a) = f y) /\
     ~(m = 0) /\ integer k /\ (!y. g y = f(vector[&m * y$1 + k * y$2; y$2]))
     ==> g continuous_on (:real^2) /\ (!y a. ns_zvec a ==> g(y + a) = g y) /\
         integral (interval[vec 0,vec 1]) g = integral (interval[vec 0,vec 1]) f`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^2->real^N`; `g:real^2->real^N`;
                 `\y:real^2. vector[&m * y$1 + k * y$2; y$2]:real^2`] NS_PF_TORUS_LIN_CP) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REWRITE_TAC[linear; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
                  VECTOR_MUL_COMPONENT] THEN REAL_ARITH_TAC;
      REWRITE_TAC[ns_zvec; VECTOR_2] THEN ASM_SIMP_TAC[INTEGER_CLOSED]];
    STRIP_TAC THEN ASM_REWRITE_TAC[]] THEN
  SUBGOAL_THEN `(g:real^2->real^N) continuous_on interval[vec 0,vec 1] /\
                (f:real^2->real^N) continuous_on interval[vec 0,vec 1]`
  STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[CONTINUOUS_ON_SUBSET; SUBSET_UNIV]; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_TI_FUBINI_ALT; VECTOR_2] THEN
  AP_TERM_TAC THEN REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `t:real^1` THEN
  MP_TAC(ISPECL [`\u:real^1. (f:real^2->real^N)(vector[drop u; drop t])`; `m:num`;
                 `lift(k * drop t)`] NS_PF_TORUS_SCALE_SHIFT) THEN
  ASM_SIMP_TAC[DROP_ADD; DROP_CMUL; LIFT_DROP; DROP_VEC; NS_PF_TORUS_SLICE_CONT;
               NS_PF_TORUS_SLICE_PER]);;

print_string "NS_PF_TORUS_F1B_LOADED\n";;

let NS_PF_TORUS_JG_HAAR = prove
 (`!f:real^2->real^N.
     f continuous_on (:real^2) /\ (!y a. ns_zvec a ==> f(y + a) = f y)
     ==> (\y. f(ns_Jg y)) continuous_on (:real^2) /\
         (!y a. ns_zvec a ==> f(ns_Jg(y + a)) = f(ns_Jg y)) /\
         integral (interval[vec 0,vec 1]) (\y. f(ns_Jg y)) =
         integral (interval[vec 0,vec 1]) f`,
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^2->real^N`;
                 `\v:real^2. (f:real^2->real^N)(vector[v$1; &7 * v$2 + --(&2) * v$1])`;
                 `7`; `--(&2)`] NS_PF_TORUS_SHEAR2) THEN
  ASM_REWRITE_TAC[ARITH_EQ; INTEGER_CLOSED; INTEGER_NEG] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`\v:real^2. (f:real^2->real^N)(vector[v$1; &7 * v$2 + --(&2) * v$1])`;
                 `\u:real^2. (f:real^2->real^N)(vector[&2 * u$1 + u$2; &5 * u$2 - &4 * u$1])`;
                 `2`; `&1`] NS_PF_TORUS_SHEAR1) THEN
  ASM_REWRITE_TAC[ARITH_EQ; INTEGER_CLOSED] THEN ANTS_TAC THENL
   [GEN_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2] THEN REAL_ARITH_TAC;
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`\u:real^2. (f:real^2->real^N)(vector[&2 * u$1 + u$2; &5 * u$2 - &4 * u$1])`;
                 `\y:real^2. (f:real^2->real^N)(ns_Jg y)`;
                 `1`; `&1`] NS_PF_TORUS_SHEAR2) THEN
  ASM_REWRITE_TAC[ARITH_EQ; INTEGER_CLOSED] THEN ANTS_TAC THENL
   [GEN_TAC THEN AP_TERM_TAC THEN
    REWRITE_TAC[ns_Jg; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2] THEN REAL_ARITH_TAC;
    SIMP_TAC[]]);;

let NS_PF_TORUS_JPOW_HAAR = prove
 (`!i (f:real^2->real^N).
     f continuous_on (:real^2) /\ (!y a. ns_zvec a ==> f(y + a) = f y)
     ==> integral (interval[vec 0:real^2,vec 1]) (\y. f(ns_Jpow i y)) =
         integral (interval[vec 0:real^2,vec 1]) f`,
  INDUCT_TAC THENL [REWRITE_TAC[ns_Jpow; ETA_AX]; ALL_TAC] THEN
  GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPEC `f:real^2->real^N` NS_PF_TORUS_JG_HAAR) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `\y:real^2. (f:real^2->real^N)(ns_Jg y)`) THEN
  ASM_REWRITE_TAC[ns_Jpow]);;

print_string "NS_PF_TORUS_F1C_LOADED\n";;

(* ========================================================================= *)
(* Fragment f2: the deck count.  The deck points of level i in [0,1)^2,      *)
(*   D_i = { a in [0,1)^2 : Jg^i a in Z^2 },                                 *)
(* number 14^i.  The map a -> frac(Jg a) sends D_(i+1) onto D_i, and its     *)
(* fibre over b is { a in [0,1)^2 : Jg a - b in Z^2 }, which has exactly     *)
(* 14 points: 14 a_1 = frac(5 b_1 - b_2) + j (j = 0..13) and                 *)
(* a_2 = frac(b_1 - 3 a_1).  Induction gives |D_i| = 14^i.                   *)
(* ========================================================================= *)

let NS_PF_TORUS_JG_LINEAR = prove
 (`linear ns_Jg`,
  REWRITE_TAC[linear; ns_Jg; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
              VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN REAL_ARITH_TAC);;

let NS_PF_TORUS_JPOW_LINEAR = prove
 (`!i. linear (ns_Jpow i)`,
  INDUCT_TAC THENL
   [SUBGOAL_THEN `ns_Jpow 0 = (\y:real^2. y)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_Jpow]; REWRITE_TAC[LINEAR_ID]];
    SUBGOAL_THEN `ns_Jpow (SUC i) = ns_Jg o ns_Jpow i` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_Jpow];
      MATCH_MP_TAC LINEAR_COMPOSE THEN ASM_REWRITE_TAC[NS_PF_TORUS_JG_LINEAR]]]);;

let NS_PF_TORUS_ZVEC_JG = prove
 (`!a. ns_zvec a ==> ns_zvec(ns_Jg a)`,
  REWRITE_TAC[ns_zvec; ns_Jg; VECTOR_2] THEN SIMP_TAC[INTEGER_CLOSED]);;

let NS_PF_TORUS_ZVEC_JPOW = prove
 (`!i a. ns_zvec a ==> ns_zvec(ns_Jpow i a)`,
  INDUCT_TAC THEN ASM_SIMP_TAC[ns_Jpow; NS_PF_TORUS_ZVEC_JG]);;

let NS_PF_TORUS_JPOW_SUC_ALT = prove
 (`!i a. ns_Jpow (SUC i) a = ns_Jpow i (ns_Jg a)`,
  INDUCT_TAC THENL
   [REWRITE_TAC[ns_Jpow];
    GEN_TAC THEN ONCE_REWRITE_TAC[ns_Jpow] THEN ASM_REWRITE_TAC[]]);;

let NS_PF_TORUS_UNIT_INTEGER = prove
 (`!x. integer x /\ &0 <= x /\ x < &1 ==> x = &0`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:real`; `&1`] REAL_LT_INTEGERS) THEN
  ASM_REWRITE_TAC[INTEGER_CLOSED] THEN ASM_REAL_ARITH_TAC);;

(* The fibre of one covering step, in coordinates.                           *)
let NS_PF_TORUS_FIBER_REAL = prove
 (`!b1 b2 x1 x2.
     (&0 <= x1 /\ x1 < &1 /\ &0 <= x2 /\ x2 < &1 /\
      integer((&3 * x1 + x2) - b1) /\ integer((x1 + &5 * x2) - b2)) <=>
     (?j. j < 14 /\ x1 = (frac(&5 * b1 - b2) + &j) / &14 /\
          x2 = frac(b1 - &3 * ((frac(&5 * b1 - b2) + &j) / &14)))`,
  REPEAT GEN_TAC THEN EQ_TAC THENL
   [STRIP_TAC THEN
    SUBGOAL_THEN `integer(&14 * x1 - frac(&5 * b1 - b2))` ASSUME_TAC THENL
     [SUBGOAL_THEN
       `&14 * x1 - frac(&5 * b1 - b2) =
        (&5 * ((&3 * x1 + x2) - b1) - ((x1 + &5 * x2) - b2)) + floor(&5 * b1 - b2)`
      SUBST1_TAC THENL
       [REWRITE_TAC[FRAC_FLOOR] THEN REAL_ARITH_TAC;
        ASM_SIMP_TAC[INTEGER_CLOSED; FLOOR]];
      ALL_TAC] THEN
    MP_TAC(SPEC `&5 * b1 - b2` FLOOR_FRAC) THEN STRIP_TAC THEN
    SUBGOAL_THEN `&0 <= &14 * x1 - frac(&5 * b1 - b2)` ASSUME_TAC THENL
     [MP_TAC(SPECL [`-- &1`; `&14 * x1 - frac(&5 * b1 - b2)`] REAL_LT_INTEGERS) THEN
      ASM_REWRITE_TAC[INTEGER_CLOSED; INTEGER_NEG] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPEC `&14 * x1 - frac(&5 * b1 - b2)` INTEGER_POS) THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `j:num`) THEN
    EXISTS_TAC `j:num` THEN
    SUBGOAL_THEN `x1 = (frac(&5 * b1 - b2) + &j) / &14` ASSUME_TAC THENL
     [UNDISCH_TAC `&14 * x1 - frac(&5 * b1 - b2) = &j` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[GSYM REAL_OF_NUM_LT] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONV_TAC SYM_CONV THEN REWRITE_TAC[GSYM FRAC_UNIQUE] THEN
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `b1 - &3 * x1 - x2 = --((&3 * x1 + x2) - b1)` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ASM_REWRITE_TAC[INTEGER_NEG]];
    DISCH_THEN(X_CHOOSE_THEN `j:num` STRIP_ASSUME_TAC) THEN
    MP_TAC(SPEC `&5 * b1 - b2` FLOOR_FRAC) THEN
    MP_TAC(SPEC `b1 - &3 * x1` FLOOR_FRAC) THEN
    SUBGOAL_THEN `&14 * x1 = frac(&5 * b1 - b2) + &j` MP_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    SUBGOAL_THEN `&j <= &13` MP_TAC THENL
     [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `x2 = frac(b1 - &3 * ((frac(&5 * b1 - b2) + &j) / &14))` THEN
    UNDISCH_TAC `x1 = (frac(&5 * b1 - b2) + &j) / &14` THEN
    DISCH_THEN(SUBST1_TAC o SYM) THEN DISCH_THEN SUBST1_TAC THEN
    REWRITE_TAC[FRAC_FLOOR] THEN
    MAP_EVERY ABBREV_TAC [`u = floor(b1 - &3 * x1)`; `v = floor(&5 * b1 - b2)`] THEN
    REPEAT STRIP_TAC THENL
     [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `(&3 * x1 + ((b1 - &3 * x1) - u)) - b1 = --u` SUBST1_TAC THENL
       [REAL_ARITH_TAC; ASM_REWRITE_TAC[INTEGER_NEG]];
      SUBGOAL_THEN `(x1 + &5 * ((b1 - &3 * x1) - u)) - b2 = (v - &j) - &5 * u`
      SUBST1_TAC THENL
       [ASM_REAL_ARITH_TAC; ASM_SIMP_TAC[INTEGER_CLOSED]]]]);;

print_string "NS_PF_TORUS_F2A_LOADED\n";;

let NS_PF_TORUS_FIBER = prove
 (`!b:real^2.
     FINITE {a:real^2 | &0 <= a$1 /\ a$1 < &1 /\ &0 <= a$2 /\ a$2 < &1 /\
                        ns_zvec(ns_Jg a - b)} /\
     CARD {a:real^2 | &0 <= a$1 /\ a$1 < &1 /\ &0 <= a$2 /\ a$2 < &1 /\
                      ns_zvec(ns_Jg a - b)} = 14`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `{a:real^2 | &0 <= a$1 /\ a$1 < &1 /\ &0 <= a$2 /\ a$2 < &1 /\ ns_zvec(ns_Jg a - b)} =
    IMAGE (\j. vector[(frac(&5 * b$1 - b$2) + &j) / &14;
                      frac(b$1 - &3 * ((frac(&5 * b$1 - b$2) + &j) / &14))]:real^2)
          {j | j < 14}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_IMAGE] THEN X_GEN_TAC `a:real^2` THEN
    REWRITE_TAC[ns_zvec; ns_Jg; VECTOR_SUB_COMPONENT; VECTOR_2] THEN
    REWRITE_TAC[NS_PF_TORUS_FIBER_REAL] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2] THEN MESON_TAC[];
    ALL_TAC] THEN
  SIMP_TAC[FINITE_IMAGE; FINITE_NUMSEG_LT] THEN
  W(MP_TAC o PART_MATCH (lhand o rand) CARD_IMAGE_INJ o lhand o snd) THEN
  REWRITE_TAC[FINITE_NUMSEG_LT; CARD_NUMSEG_LT; IN_ELIM_THM] THEN
  DISCH_THEN MATCH_MP_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
  MAP_EVERY X_GEN_TAC [`j1:num`; `j2:num`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `&j1 = &j2` MP_TAC THENL
   [UNDISCH_TAC `(frac(&5 * (b:real^2)$1 - b$2) + &j1) / &14 =
                  (frac(&5 * b$1 - b$2) + &j2) / &14` THEN
    CONV_TAC REAL_FIELD;
    REWRITE_TAC[REAL_OF_NUM_EQ]]);;

(* Fractional part of a plane vector, as a lattice translate.               *)
let NS_PF_TORUS_FRAC_VEC = prove
 (`!u:real^2. vector[frac(u$1); frac(u$2)]:real^2 = u - vector[floor(u$1); floor(u$2)] /\
             ns_zvec(vector[floor(u$1); floor(u$2)]:real^2)`,
  GEN_TAC THEN REWRITE_TAC[ns_zvec; VECTOR_2; FLOOR] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_SUB_COMPONENT; FRAC_FLOOR]);;

(* The deck points of level i + 1 over a deck point b of level i.           *)
let NS_PF_TORUS_DECK_FIBER = prove
 (`!i (a:real^2) (b:real^2).
     &0 <= b$1 /\ b$1 < &1 /\ &0 <= b$2 /\ b$2 < &1 /\ ns_zvec(ns_Jpow i b)
     ==> ((&0 <= a$1 /\ a$1 < &1 /\ &0 <= a$2 /\ a$2 < &1 /\ ns_zvec(ns_Jpow (SUC i) a)) /\
          vector[frac((ns_Jg a)$1); frac((ns_Jg a)$2)] = b <=>
          &0 <= a$1 /\ a$1 < &1 /\ &0 <= a$2 /\ a$2 < &1 /\ ns_zvec(ns_Jg a - b))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN EQ_TAC THENL
   [DISCH_THEN(CONJUNCTS_THEN2 STRIP_ASSUME_TAC (SUBST1_TAC o SYM)) THEN
    ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[CONJUNCT1(SPEC `ns_Jg a` NS_PF_TORUS_FRAC_VEC)] THEN
    REWRITE_TAC[VECTOR_ARITH `x - (x - y):real^2 = y`; NS_PF_TORUS_FRAC_VEC];
    STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `vector[frac((ns_Jg a)$1); frac((ns_Jg a)$2)]:real^2 = b` SUBST1_TAC THENL
     [UNDISCH_TAC `ns_zvec(ns_Jg a - b)` THEN
      REWRITE_TAC[ns_zvec; VECTOR_SUB_COMPONENT] THEN STRIP_TAC THEN
      REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2] THEN
      REWRITE_TAC[GSYM FRAC_UNIQUE] THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[NS_PF_TORUS_JPOW_SUC_ALT] THEN
    SUBGOAL_THEN `ns_Jg a = b + (ns_Jg a - b)` SUBST1_TAC THENL
     [VECTOR_ARITH_TAC; ALL_TAC] THEN
    SIMP_TAC[LINEAR_ADD; NS_PF_TORUS_JPOW_LINEAR] THEN
    MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 NS_TI_ZVEC_CLAUSES)))) THEN
    ASM_SIMP_TAC[NS_PF_TORUS_ZVEC_JPOW]]);;

(* The deck count of level i: 14^i points of [0,1)^2.                        *)
let NS_PF_TORUS_DECK = prove
 (`!i. FINITE {a:real^2 | &0 <= a$1 /\ a$1 < &1 /\ &0 <= a$2 /\ a$2 < &1 /\
                          ns_zvec(ns_Jpow i a)} /\
       CARD {a:real^2 | &0 <= a$1 /\ a$1 < &1 /\ &0 <= a$2 /\ a$2 < &1 /\
                        ns_zvec(ns_Jpow i a)} = 14 EXP i`,
  INDUCT_TAC THENL
   [SUBGOAL_THEN
     `{a:real^2 | &0 <= a$1 /\ a$1 < &1 /\ &0 <= a$2 /\ a$2 < &1 /\ ns_zvec(ns_Jpow 0 a)} =
      {vec 0}`
    SUBST1_TAC THENL
     [REWRITE_TAC[EXTENSION; IN_ELIM_THM; IN_SING; ns_Jpow; ns_zvec] THEN
      X_GEN_TAC `a:real^2` THEN
      REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VEC_COMPONENT] THEN
      EQ_TAC THENL
       [MESON_TAC[NS_PF_TORUS_UNIT_INTEGER];
        STRIP_TAC THEN ASM_REWRITE_TAC[INTEGER_CLOSED] THEN REAL_ARITH_TAC];
      REWRITE_TAC[FINITE_SING; CARD_SING; EXP]];
    ALL_TAC] THEN
  POP_ASSUM STRIP_ASSUME_TAC THEN
  ABBREV_TAC
   `D = {a:real^2 | &0 <= a$1 /\ a$1 < &1 /\ &0 <= a$2 /\ a$2 < &1 /\ ns_zvec(ns_Jpow i a)}` THEN
  ABBREV_TAC
   `D' = {a:real^2 | &0 <= a$1 /\ a$1 < &1 /\ &0 <= a$2 /\ a$2 < &1 /\
                     ns_zvec(ns_Jpow (SUC i) a)}` THEN
  ABBREV_TAC
   `phi = \a:real^2. vector[frac((ns_Jg a)$1); frac((ns_Jg a)$2)]:real^2` THEN
  SUBGOAL_THEN `IMAGE (phi:real^2->real^2) D' SUBSET D` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["phi"; "D"; "D'"] THEN
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; VECTOR_2; FLOOR_FRAC] THEN
    X_GEN_TAC `a:real^2` THEN STRIP_TAC THEN
    REWRITE_TAC[CONJUNCT1(SPEC `ns_Jg a` NS_PF_TORUS_FRAC_VEC)] THEN
    SIMP_TAC[LINEAR_SUB; NS_PF_TORUS_JPOW_LINEAR] THEN
    MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2(CONJUNCT2 NS_TI_ZVEC_CLAUSES))))) THEN
    ASM_REWRITE_TAC[GSYM NS_PF_TORUS_JPOW_SUC_ALT] THEN
    MATCH_MP_TAC NS_PF_TORUS_ZVEC_JPOW THEN REWRITE_TAC[NS_PF_TORUS_FRAC_VEC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!b. b IN D
        ==> {a | a IN D' /\ (phi:real^2->real^2) a = b} =
            {a:real^2 | &0 <= a$1 /\ a$1 < &1 /\ &0 <= a$2 /\ a$2 < &1 /\
                        ns_zvec(ns_Jg a - b)}`
  ASSUME_TAC THENL
   [X_GEN_TAC `b:real^2` THEN MAP_EVERY EXPAND_TAC ["phi"; "D"; "D'"] THEN
    REWRITE_TAC[IN_ELIM_THM; EXTENSION] THEN DISCH_TAC THEN
    X_GEN_TAC `a:real^2` THEN MATCH_MP_TAC NS_PF_TORUS_DECK_FIBER THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `FINITE(D':real^2->bool)` ASSUME_TAC THENL
   [SUBGOAL_THEN `D' = {x | x IN D' /\ (phi:real^2->real^2) x IN D}` SUBST1_TAC THENL
     [UNDISCH_TAC `IMAGE (phi:real^2->real^2) D' SUBSET D` THEN SET_TAC[]; ALL_TAC] THEN
    MATCH_MP_TAC FINITE_FINITE_PREIMAGE_GENERAL THEN
    ASM_SIMP_TAC[NS_PF_TORUS_FIBER];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  ASM_SIMP_TAC[CARD_EQ_NSUM] THEN
  MP_TAC(ISPECL [`phi:real^2->real^2`; `\a:real^2. 1`; `D':real^2->bool`; `D:real^2->bool`]
    NSUM_GROUP) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  MATCH_MP_TAC EQ_TRANS THEN EXISTS_TAC `nsum D (\b:real^2. 14)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NSUM_EQ THEN X_GEN_TAC `b:real^2` THEN DISCH_TAC THEN
    ASM_SIMP_TAC[] THEN
    MP_TAC(SPEC `b:real^2` NS_PF_TORUS_FIBER) THEN SIMP_TAC[GSYM CARD_EQ_NSUM];
    ASM_SIMP_TAC[NSUM_CONST; GSYM CARD_EQ_NSUM; EXP] THEN ARITH_TAC]);;

print_string "NS_PF_TORUS_F2B_LOADED\n";;

(* ========================================================================= *)
(* Fragment f3: the GraphRestriction pitfall (Lean GraphRestriction.lean,   *)
(* zero_mean_does_not_force_zero, period 2 pi there, period 1 here).  The    *)
(* lifted field                                                              *)
(*   G(x, y) = cos(2 pi ((y_1 - bg x_3) - x_1^(d_r)))                         *)
(* is smooth for x_1 = r > 0, Z^2-periodic in y, has zero torus mean at      *)
(* every slow point x, and its restriction to the graph y = Y(r, t) of the   *)
(* phase map (6.3) is identically 1, since Y(r, t)_1 = r^(d_r) + bg t.       *)
(* ========================================================================= *)

let NS_PF_TORUS_OPEN_RPOS = prove
 (`open {p:real^(3,2)finite_sum | &0 < (fstcart p)$1}`,
  MP_TAC(ISPECL [`fstcart:real^(3,2)finite_sum->real^3`; `{y:real^3 | y$1 > &0}`]
    CONTINUOUS_OPEN_PREIMAGE_UNIV) THEN
  REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; IN_ELIM_THM; real_gt] THEN
  DISCH_THEN MATCH_MP_TAC THEN MESON_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART]);;

(* The witness field and its smoothness for r > 0.                           *)
let NS_PF_TORUS_GR_SMOOTH = prove
 (`!h. smooth_map_on {p:real^(3,2)finite_sum | &0 < (fstcart p)$1}
         (\p. lift(cos((&2 * pi) *
                       (((sndcart p)$1 - ns_bg * (fstcart p)$3) -
                        (fstcart p)$1 rpow ns_dr h))))`,
  GEN_TAC THEN
  ABBREV_TAC `S = {p:real^(3,2)finite_sum | &0 < (fstcart p)$1}` THEN
  SUBGOAL_THEN `open (S:real^(3,2)finite_sum->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "S" THEN REWRITE_TAC[NS_PF_TORUS_OPEN_RPOS]; ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on S (\p:real^(3,2)finite_sum. lift((sndcart p)$1 - ns_bg * (fstcart p)$3))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NSPA_SMOOTH_LINEAR THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[linear; FSTCART_ADD; FSTCART_CMUL; SNDCART_ADD; SNDCART_CMUL;
                VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; GSYM LIFT_ADD;
                GSYM LIFT_CMUL; LIFT_EQ] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on S (\p:real^(3,2)finite_sum. lift((fstcart p)$1 rpow ns_dr h))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`S:real^(3,2)finite_sum->bool`;
                   `\p:real^(3,2)finite_sum. lift((fstcart p)$1)`; `ns_dr h`]
      SMOOTH_MAP_ON_LIFT_RPOW) THEN
    REWRITE_TAC[LIFT_DROP] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`S:real^(3,2)finite_sum->bool`;
                     `fstcart:real^(3,2)finite_sum->real^3`; `1`]
        SMOOTH_MAP_ON_LIFT_COMPONENT) THEN
      ASM_SIMP_TAC[NSPA_SMOOTH_LINEAR; LINEAR_FSTCART];
      EXPAND_TAC "S" THEN SIMP_TAC[IN_ELIM_THM]];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`S:real^(3,2)finite_sum->bool`;
                 `\p:real^(3,2)finite_sum. lift((sndcart p)$1 - ns_bg * (fstcart p)$3)`;
                 `\p:real^(3,2)finite_sum. lift((fstcart p)$1 rpow ns_dr h)`]
    SMOOTH_MAP_ON_LIFT_SUB) THEN
  ASM_REWRITE_TAC[LIFT_DROP] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`S:real^(3,2)finite_sum->bool`; `&2 * pi`;
                 `\p:real^(3,2)finite_sum. lift(((sndcart p)$1 - ns_bg * (fstcart p)$3) -
                                               (fstcart p)$1 rpow ns_dr h)`]
    SMOOTH_MAP_ON_LIFT_CMUL) THEN
  ASM_REWRITE_TAC[LIFT_DROP] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`S:real^(3,2)finite_sum->bool`;
                 `\p:real^(3,2)finite_sum. lift((&2 * pi) *
                                               (((sndcart p)$1 - ns_bg * (fstcart p)$3) -
                                                (fstcart p)$1 rpow ns_dr h))`]
    SMOOTH_MAP_ON_LIFT_COS) THEN
  ASM_REWRITE_TAC[LIFT_DROP]);;

(* Z^2-periodicity in the torus slot.                                       *)
let NS_PF_TORUS_GR_PER = prove
 (`!h. ns_zper (\p:real^(3,2)finite_sum.
                 lift(cos((&2 * pi) *
                          (((sndcart p)$1 - ns_bg * (fstcart p)$3) -
                           (fstcart p)$1 rpow ns_dr h))))`,
  GEN_TAC THEN REWRITE_TAC[ns_zper; ns_tshift; ns_zvec; FSTCART_PASTECART; SNDCART_PASTECART;
                           VECTOR_ADD_COMPONENT] THEN
  MAP_EVERY X_GEN_TAC [`p:real^(3,2)finite_sum`; `a:real^2`] THEN STRIP_TAC THEN
  AP_TERM_TAC THEN
  SUBGOAL_THEN
   `(&2 * pi) * ((((sndcart(p:real^(3,2)finite_sum))$1 + (a:real^2)$1) -
                  ns_bg * (fstcart p)$3) -
                 (fstcart p)$1 rpow ns_dr h) =
    (&2 * pi) * (((sndcart p)$1 - ns_bg * (fstcart p)$3) - (fstcart p)$1 rpow ns_dr h) +
    (&2 * pi) * a$1`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[COS_ADD; COS_INTEGER_2PI; SIN_INTEGER_2PI] THEN REAL_ARITH_TAC);;

(* Zero torus mean at every slow point.                                      *)
let NS_PF_TORUS_GR_MEAN = prove
 (`!h x. ns_ymean (\p:real^(3,2)finite_sum.
                    lift(cos((&2 * pi) *
                             (((sndcart p)$1 - ns_bg * (fstcart p)$3) -
                              (fstcart p)$1 rpow ns_dr h)))) x = vec 0`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_ymean; FSTCART_PASTECART; SNDCART_PASTECART] THEN
  ABBREV_TAC `c = ns_bg * (x:real^3)$3 + x$1 rpow ns_dr h` THEN
  SUBGOAL_THEN
   `!y:real^2. lift(cos((&2 * pi) * ((y$1 - ns_bg * (x:real^3)$3) - x$1 rpow ns_dr h))) =
               cos(&2 * pi * c) % lift(cos(&2 * pi * (basis 1 dot y))) +
               sin(&2 * pi * c) % lift(sin(&2 * pi * (basis 1 dot y)))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN SIMP_TAC[DOT_BASIS; DIMINDEX_2; ARITH] THEN
    REWRITE_TAC[GSYM LIFT_CMUL; GSYM LIFT_ADD; LIFT_EQ] THEN
    SUBGOAL_THEN
     `(&2 * pi) * (((y:real^2)$1 - ns_bg * (x:real^3)$3) - x$1 rpow ns_dr h) =
      &2 * pi * y$1 - &2 * pi * c`
    SUBST1_TAC THENL [EXPAND_TAC "c" THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[COS_SUB] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_zvec(basis 1:real^2) /\ ~(basis 1:real^2 = vec 0)` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_TI_ZVEC_CLAUSES] THEN SIMP_TAC[BASIS_NONZERO; DIMINDEX_2; ARITH];
    ALL_TAC] THEN
  SIMP_TAC[INTEGRAL_ADD; INTEGRAL_CMUL; INTEGRABLE_CMUL; NS_TI_CONT_INTEGRABLE;
           NS_TI_CONT_LIFT_COS_SIN] THEN
  ASM_SIMP_TAC[NS_TI_INT_MODE; VECTOR_MUL_RZERO; VECTOR_ADD_RID]);;

(* The restriction to the graph of the phase map is identically 1.           *)
let NS_PF_TORUS_GR_RESTRICT = prove
 (`!h z. ns_restrict h (\p:real^(3,2)finite_sum.
                         lift(cos((&2 * pi) *
                                  (((sndcart p)$1 - ns_bg * (fstcart p)$3) -
                                   (fstcart p)$1 rpow ns_dr h)))) z = vec 1`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_restrict; FSTCART_PASTECART; SNDCART_PASTECART; ns_yph; ns_vr; ns_vt;
              VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; VECTOR_2] THEN
  REWRITE_TAC[REAL_ARITH `((a * &1 + b * c) - c * b) - a = &0`; REAL_MUL_RZERO; COS_0;
              LIFT_NUM]);;

print_string "NS_PF_TORUS_F3_LOADED\n";;

(* ========================================================================= *)
(* Fragment f4: the two theorems of unit ns_pf_torus.                        *)
(* ========================================================================= *)

(* Lemma 6.2 (common torus): Haar means of pullbacks (6.19); the deck group *)
(* of level i has 14^i points in [0,1)^2.                                   *)
let NS_LEMMA_6_2 = prove
 (`(!(f:real^2->real^N) i.
    f continuous_on (:real^2) /\ (!y a. ns_zvec a ==> f(y + a) = f y)
    ==> integral (interval[vec 0:real^2,vec 1]) (\y. f(ns_Jpow i y)) =
        integral (interval[vec 0:real^2,vec 1]) f) /\
 (!i. FINITE {a:real^2 | &0 <= a$1 /\ a$1 < &1 /\ &0 <= a$2 /\ a$2 < &1 /\ ns_zvec(ns_Jpow i a)} /\
      CARD {a:real^2 | &0 <= a$1 /\ a$1 < &1 /\ &0 <= a$2 /\ a$2 < &1 /\ ns_zvec(ns_Jpow i a)} =
      14 EXP i)`,
  REWRITE_TAC[NS_PF_TORUS_DECK] THEN REPEAT STRIP_TAC THEN
  MATCH_MP_TAC NS_PF_TORUS_JPOW_HAAR THEN ASM_REWRITE_TAC[]);;

(* GraphRestriction warning: a zero torus mean does not make the restriction *)
(* small (Lean GraphRestriction.zero_mean_does_not_force_zero).            *)
let NS_GRAPH_RESTRICTION = prove
 (`!h. ?G:real^(3,2)finite_sum->real^1.
        smooth_map_on {p:real^(3,2)finite_sum | &0 < (fstcart p)$1} G /\ ns_zper G /\
        (!x. ns_ymean G x = vec 0) /\
        (!z. &0 < ns_rr2 z ==> ns_restrict h G z = vec 1)`,
  GEN_TAC THEN
  EXISTS_TAC `\p:real^(3,2)finite_sum.
                lift(cos((&2 * pi) *
                         (((sndcart p)$1 - ns_bg * (fstcart p)$3) -
                          (fstcart p)$1 rpow ns_dr h)))` THEN
  REWRITE_TAC[NS_PF_TORUS_GR_SMOOTH; NS_PF_TORUS_GR_PER; NS_PF_TORUS_GR_MEAN;
              NS_PF_TORUS_GR_RESTRICT]);;

print_string "NS_PF_TORUS_LOADED\n";;

