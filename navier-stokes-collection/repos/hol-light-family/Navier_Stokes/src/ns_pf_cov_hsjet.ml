(* ========================================================================= *)
(* Unit ns_pf_cov_hsjet: weighted jets of the Cramer solution and of its    *)
(* square roots, item 3 of NS_PF_COV_H_SBOX2 (ns_pf_cov_hsbox.ml), generic  *)
(* over the index type A (NS_PF_COV_HSJET).                                  *)
(* Route: det has weight 1 (bilinear in the entries), inv(det) has weight 1  *)
(* (NS_PF_COV_WB_INV), the numerators have weight shellw (T0star), so the   *)
(* Cramer solution has weight shellw; sqrt y = y y^(-1/2) with the rpow      *)
(* rule at -1/2 (NS_PF_COV_WB_RPOW) and the product rule.                    *)
(*                                                                           *)
(* Fragment j0: header and the quotient rule inv(d) N.                       *)
(* ========================================================================= *)

needs "src/ns_pf_cov_camp.ml";;

prioritize_real();;

type_invention_error := true;;

(* inv(d) N keeps the weight of N when d has weight 1 and c <= (S lg) |d|.    *)
let NS_PF_HSJ_INVMUL = prove
 (`!(s:A->real^M->bool) (U:A->real^M->bool) E S lg w beta
    (d:A->real^M->real) (N:A->real^M->real) c2.
     &0 < c2 /\
     (!j. open (U j) /\ s j SUBSET U j /\ smooth_map_on (U j) (\x. lift(d j x)) /\
          smooth_map_on (U j) (\x. lift(N j x)) /\ (!x. x IN U j ==> ~(d j x = &0))) /\
     (!j x. x IN s j ==> &1 <= S j * lg j x /\ &0 <= w j x) /\ (!j. &0 < E j) /\
     (!j x. x IN s j ==> c2 <= (S j * lg j x) pow 1 * abs(d j x)) /\
     ns_wbound s E S lg (\j x. &1) (&0) (\j x. lift(d j x)) /\
     ns_wbound s E S lg w beta (\j x. lift(N j x))
     ==> ns_wbound s E S lg w beta (\j x. lift(inv(d j x) * N j x)) /\
         (!j. smooth_map_on (U j) (\x. lift(inv(d j x) * N j x)))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "U") (CONJUNCTS_THEN2 (LABEL_TAC "dom")
   (CONJUNCTS_THEN2 (LABEL_TAC "E") (CONJUNCTS_THEN2 (LABEL_TAC "low")
   (CONJUNCTS_THEN2 (LABEL_TAC "wd") (LABEL_TAC "wN"))))))) THEN
  SUBGOAL_THEN
   `!j:A. smooth_map_on ((U:A->real^M->bool) j) (\x:real^M. lift(inv((d:A->real^M->real) j x))) /\
          smooth_map_on (U j) (\x:real^M. lift(inv(d j x) * (N:A->real^M->real) j x))`
  (LABEL_TAC "sm") THENL
   [X_GEN_TAC `j:A` THEN USE_THEN "U" (MP_TAC o SPEC `j:A`) THEN STRIP_TAC THEN
    SUBGOAL_THEN `smooth_map_on ((U:A->real^M->bool) j) (\x:real^M. lift(inv((d:A->real^M->real) j x)))`
    ASSUME_TAC THENL [MATCH_MP_TAC NS_PF_COV_SM_INV THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_COV_SM_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [ALL_TAC; USE_THEN "sm" (fun th -> REWRITE_TAC[th])] THEN
  SUBGOAL_THEN `ns_wbound (s:A->real^M->bool) E S lg (\j x. &1) (&0)
                  (\j x. lift(inv((d:A->real^M->real) j x)))` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`s:A->real^M->bool`; `U:A->real^M->bool`; `E:A->real`; `S:A->real`;
                   `lg:A->real^M->real`; `\j:A x:real^M. &1`; `\j x. lift((d:A->real^M->real) j x)`;
                   `c2:real`; `1`] NS_PF_COV_WB_INV) THEN
    REWRITE_TAC[LIFT_DROP; REAL_INV_1; REAL_MUL_RID; REAL_LT_01] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN USE_THEN "dom" (fun th -> MESON_TAC[th]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`s:A->real^M->bool`; `U:A->real^M->bool`; `E:A->real`; `S:A->real`;
                 `lg:A->real^M->real`; `\j:A x:real^M. &1`; `w:A->real^M->real`; `&0`; `beta:real`;
                 `\j x. lift(inv((d:A->real^M->real) j x))`; `\j x. lift((N:A->real^M->real) j x)`]
                NS_PF_CLASSES_WB_DROPMUL) THEN
  REWRITE_TAC[LIFT_DROP; GSYM LIFT_CMUL; REAL_MUL_LID; REAL_ADD_LID; ETA_AX] THEN
  DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[REAL_POS] THEN
  X_GEN_TAC `j:A` THEN USE_THEN "U" (MP_TAC o SPEC `j:A`) THEN USE_THEN "sm" (MP_TAC o SPEC `j:A`) THEN
  SIMP_TAC[]);;

print_string "NS_PF_HSJ_J0_LOADED\n";;

(* ========================================================================= *)
(* Fragment j1: NS_PF_COV_HSJET.                                             *)
(* ========================================================================= *)

let NS_PF_COV_HSJET = prove
 (`!(c:ns69ctx) (D:A->real^(3,2)finite_sum->bool) (U:A->real^(3,2)finite_sum->bool) (E:A->real) (S:A->real)
    (Hm:A->real^(3,2)finite_sum->real^2^2) c2.
     ns69_fixed c /\ &0 < c2 /\ (!j. &0 < E j) /\ (!j p. p IN D j ==> &1 <= S j) /\
     (!j. open (U j) /\ D j SUBSET U j /\ U j SUBSET ns_cshell c) /\
     (!j a b. smooth_map_on (U j) (\p. lift(Hm j p$a$b))) /\
     (!j p. p IN U j ==> ~(ns_det2 (Hm j p) = &0) /\ ns_strict_cone (Hm j p) (ns_T0star c (fstcart p))) /\
     (!j p. p IN D j
            ==> c2 * sqrt(S j) * ns_shellw c p <= ns_cramer (Hm j p) (ns_T0star c (fstcart p))$1 /\
                c2 * sqrt(S j) * ns_shellw c p <= ns_cramer (Hm j p) (ns_T0star c (fstcart p))$2 /\
                c2 / S j <= abs(ns_det2 (Hm j p))) /\
     ns_wbound D E S (\j. ns_shelld c) (\j p. &1) (&0)
       (\j p. vector[Hm j p$1$1; Hm j p$1$2; Hm j p$2$1; Hm j p$2$2]:real^4)
     ==> ns_wbound D E S (\j. ns_shelld c) (\j. ns_shellw c) (&0)
           (\j p. ns_cramer (Hm j p) (ns_T0star c (fstcart p))) /\
         (!k. k = 1 \/ k = 2
              ==> ns_wbound D E S (\j. ns_shelld c) (\j p. sqrt(ns_shellw c p)) (&0)
                    (\j p. lift(sqrt(ns_cramer (Hm j p) (ns_T0star c (fstcart p))$k))))`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 (LABEL_TAC "E")
   (CONJUNCTS_THEN2 (LABEL_TAC "S1") (CONJUNCTS_THEN2 (LABEL_TAC "U") (CONJUNCTS_THEN2 (LABEL_TAC "smH")
   (CONJUNCTS_THEN2 (LABEL_TAC "nz") (CONJUNCTS_THEN2 (LABEL_TAC "low") (LABEL_TAC "wH"))))))))) THEN
  (* shell facts on U and on D *)
  SUBGOAL_THEN `!j:A p. p IN (U:A->real^(3,2)finite_sum->bool) j
                ==> p IN ns_ldom (ns69_h c) /\ &0 < ns_shellw c p /\ &1 <= ns_shelld c p`
  (LABEL_TAC "shU") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `p:real^(3,2)finite_sum`] NS_PF_CLASSES_SHELL) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_MESON_TAC[SUBSET]; SIMP_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j:A p. p IN (D:A->real^(3,2)finite_sum->bool) j
                ==> p IN (U:A->real^(3,2)finite_sum->bool) j /\ p IN ns_cshell c /\ &1 <= (S:A->real) j /\
                    &1 <= S j * ns_shelld c p /\ &0 < ns_shellw c p /\ &1 <= sqrt(S j) /\
                    &1 <= ns_shelld c p`
  (LABEL_TAC "dom") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `p IN (U:A->real^(3,2)finite_sum->bool) j /\ p IN ns_cshell c` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[SUBSET]; ALL_TAC] THEN
    SUBGOAL_THEN `&1 <= (S:A->real) j` ASSUME_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < ns_shellw c p /\ &1 <= ns_shelld c p` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPECL [`&1`; `(S:A->real) j`] SQRT_MONO_LE) THEN ASM_REWRITE_TAC[SQRT_1] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j:A x. x IN (D:A->real^(3,2)finite_sum->bool) j
                ==> &1 <= (S:A->real) j * ns_shelld c x /\ &0 <= ns_shellw c x`
  (LABEL_TAC "dom1") THENL
   [USE_THEN "dom" (fun th -> MESON_TAC[th; REAL_LT_IMP_LE]); ALL_TAC] THEN
  (* smoothness on U *)
  SUBGOAL_THEN `!j:A. smooth_map_on ((U:A->real^(3,2)finite_sum->bool) j) (\p. ns_T0star c (fstcart p))`
  (LABEL_TAC "smT") THENL
   [X_GEN_TAC `j:A` THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `ns_ldom (ns69_h c)` THEN ASM_SIMP_TAC[NS_PF_COV_T0STAR_SMOOTH] THEN
    REWRITE_TAC[SUBSET] THEN USE_THEN "shU" (fun th -> MESON_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j:A. smooth_map_on ((U:A->real^(3,2)finite_sum->bool) j) (\p. ns_T0star c (fstcart p)) /\
          smooth_map_on (U j)
            (\p. vector[(Hm:A->real^(3,2)finite_sum->real^2^2) j p$1$1; Hm j p$1$2; Hm j p$2$1; Hm j p$2$2]:real^4) /\
          smooth_map_on (U j) (\p. lift(ns_det2 (Hm j p))) /\
          smooth_map_on (U j) (\p. lift(ns_T0star c (fstcart p)$1 * Hm j p$2$2 - Hm j p$1$2 * ns_T0star c (fstcart p)$2)) /\
          smooth_map_on (U j) (\p. lift(Hm j p$1$1 * ns_T0star c (fstcart p)$2 - ns_T0star c (fstcart p)$1 * Hm j p$2$1)) /\
          smooth_map_on (U j) (\p. ns_cramer (Hm j p) (ns_T0star c (fstcart p))) /\
          (!k. k = 1 \/ k = 2 ==> smooth_map_on (U j) (\p. lift(ns_cramer (Hm j p) (ns_T0star c (fstcart p))$k))) /\
          (!k. k = 1 \/ k = 2 ==> smooth_map_on (U j) (\p. lift(sqrt(ns_cramer (Hm j p) (ns_T0star c (fstcart p))$k)))) /\
          (!p. p IN U j ==> ~(ns_det2 (Hm j p) = &0) /\
                            &0 < ns_cramer (Hm j p) (ns_T0star c (fstcart p))$1 /\
                            &0 < ns_cramer (Hm j p) (ns_T0star c (fstcart p))$2)`
  (LABEL_TAC "sm") THENL
   [X_GEN_TAC `j:A` THEN
    USE_THEN "U" (MP_TAC o SPEC `j:A`) THEN STRIP_TAC THEN
    SUBGOAL_THEN `!a b. smooth_map_on ((U:A->real^(3,2)finite_sum->bool) j)
                    (\p. lift((Hm:A->real^(3,2)finite_sum->real^2^2) j p$a$b))` ASSUME_TAC THENL
     [USE_THEN "smH" (fun th -> REWRITE_TAC[th]); ALL_TAC] THEN
    SUBGOAL_THEN `smooth_map_on ((U:A->real^(3,2)finite_sum->bool) j) (\p. ns_T0star c (fstcart p))`
    ASSUME_TAC THENL [USE_THEN "smT" (fun th -> REWRITE_TAC[th]); ALL_TAC] THEN
    SUBGOAL_THEN `!k. smooth_map_on ((U:A->real^(3,2)finite_sum->bool) j) (\p. lift(ns_T0star c (fstcart p)$k))`
    ASSUME_TAC THENL
     [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SUBGOAL_THEN `!p. p IN (U:A->real^(3,2)finite_sum->bool) j
                  ==> ~(ns_det2 ((Hm:A->real^(3,2)finite_sum->real^2^2) j p) = &0) /\
                      &0 < ns_cramer (Hm j p) (ns_T0star c (fstcart p))$1 /\
                      &0 < ns_cramer (Hm j p) (ns_T0star c (fstcart p))$2` ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN
      USE_THEN "nz" (fun th -> MP_TAC(MATCH_MP th
        (ASSUME `(p:real^(3,2)finite_sum) IN (U:A->real^(3,2)finite_sum->bool) j`))) THEN
      REWRITE_TAC[ns_strict_cone];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`(U:A->real^(3,2)finite_sum->bool) j`; `(Hm:A->real^(3,2)finite_sum->real^2^2) j`;
                   `\p:real^(3,2)finite_sum. ns_T0star c (fstcart p)`;
                   `\p:real^(3,2)finite_sum. ns_T0star c (fstcart p)`] NS_PF_CC_INCR_SQRT_SMOOTH) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; REWRITE_TAC[] THEN STRIP_TAC] THEN
    SUBGOAL_THEN `smooth_map_on ((U:A->real^(3,2)finite_sum->bool) j)
                    (\p. vector[(Hm:A->real^(3,2)finite_sum->real^2^2) j p$1$1; Hm j p$1$2; Hm j p$2$1; Hm j p$2$2]:real^4)`
    ASSUME_TAC THENL
     [MP_TAC(ISPECL [`(U:A->real^(3,2)finite_sum->bool) j`;
                     `\p. vector[(Hm:A->real^(3,2)finite_sum->real^2^2) j p$1$1; Hm j p$1$2; Hm j p$2$1; Hm j p$2$2]:real^4`]
                    SMOOTH_MAP_ON_COMPONENTWISE) THEN
      ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
      REWRITE_TAC[DIMINDEX_4; ARITH_RULE `1 <= k /\ k <= 4 <=> k = 1 \/ k = 2 \/ k = 3 \/ k = 4`] THEN
      GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_4];
      ALL_TAC] THEN
    SUBGOAL_THEN `smooth_map_on ((U:A->real^(3,2)finite_sum->bool) j)
                    (\p. lift(ns_det2 ((Hm:A->real^(3,2)finite_sum->real^2^2) j p)))` ASSUME_TAC THENL
     [REWRITE_TAC[ns_det2] THEN MATCH_MP_TAC NS_PF_COV_SM_SUB THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN MATCH_MP_TAC NS_PF_COV_SM_MUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN
     `smooth_map_on ((U:A->real^(3,2)finite_sum->bool) j)
        (\p. lift(ns_T0star c (fstcart p)$1 * (Hm:A->real^(3,2)finite_sum->real^2^2) j p$2$2 -
                  Hm j p$1$2 * ns_T0star c (fstcart p)$2)) /\
      smooth_map_on (U j)
        (\p. lift(Hm j p$1$1 * ns_T0star c (fstcart p)$2 - ns_T0star c (fstcart p)$1 * Hm j p$2$1))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC NS_PF_COV_SM_SUB THEN ASM_REWRITE_TAC[] THEN
      CONJ_TAC THEN MATCH_MP_TAC NS_PF_COV_SM_MUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN GEN_TAC THEN DISCH_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  (* the two weighted bounds of the data *)
  SUBGOAL_THEN `ns_wbound (D:A->real^(3,2)finite_sum->bool) E S (\j. ns_shelld c) (\j. ns_shellw c) (&0)
                  (\j p. ns_T0star c (fstcart p))` (LABEL_TAC "wT") THENL
   [MATCH_MP_TAC NS_PF_COV_T0STAR_WB THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "dom" (fun th -> MESON_TAC[th]);
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_wbound (D:A->real^(3,2)finite_sum->bool) E S (\j. ns_shelld c) (\j x. &1) (&0)
                  (\j x. lift(ns_det2 ((Hm:A->real^(3,2)finite_sum->real^2^2) j x)))` (LABEL_TAC "wdet") THENL
   [MP_TAC(ISPECL [`D:A->real^(3,2)finite_sum->bool`; `U:A->real^(3,2)finite_sum->bool`; `E:A->real`;
                   `S:A->real`; `\j:A. ns_shelld c`; `\j:A x:real^(3,2)finite_sum. &1`;
                   `\j:A x:real^(3,2)finite_sum. &1`; `&0`; `&0`;
                   `\(u:real^4) (v:real^4). lift(u$1 * v$4 - u$2 * v$3)`;
                   `\j x. vector[(Hm:A->real^(3,2)finite_sum->real^2^2) j x$1$1; Hm j x$1$2; Hm j x$2$1; Hm j x$2$2]:real^4`;
                   `\j x. vector[(Hm:A->real^(3,2)finite_sum->real^2^2) j x$1$1; Hm j x$1$2; Hm j x$2$1; Hm j x$2$2]:real^4`]
                  NS_PF_CLASSES_WB_BILINEAR) THEN
    REWRITE_TAC[VECTOR_4; GSYM ns_det2; REAL_ADD_RID; REAL_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[REAL_POS] THEN REPEAT CONJ_TAC THENL
     [REWRITE_TAC[bilinear; linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM LIFT_ADD; GSYM LIFT_CMUL; LIFT_EQ] THEN REAL_ARITH_TAC;
      X_GEN_TAC `j:A` THEN USE_THEN "U" (MP_TAC o SPEC `j:A`) THEN USE_THEN "sm" (MP_TAC o SPEC `j:A`) THEN
      SIMP_TAC[];
      USE_THEN "dom" (fun th -> MESON_TAC[th]);
      USE_THEN "E" ACCEPT_TAC;
      USE_THEN "wH" ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_wbound (D:A->real^(3,2)finite_sum->bool) E S (\j. ns_shelld c) (\j. ns_shellw c) (&0)
      (\j x. lift(ns_T0star c (fstcart x)$1 * (Hm:A->real^(3,2)finite_sum->real^2^2) j x$2$2 -
                  Hm j x$1$2 * ns_T0star c (fstcart x)$2)) /\
    ns_wbound (D:A->real^(3,2)finite_sum->bool) E S (\j. ns_shelld c) (\j. ns_shellw c) (&0)
      (\j x. lift((Hm:A->real^(3,2)finite_sum->real^2^2) j x$1$1 * ns_T0star c (fstcart x)$2 -
                  ns_T0star c (fstcart x)$1 * Hm j x$2$1))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MP_TAC(ISPECL [`D:A->real^(3,2)finite_sum->bool`; `U:A->real^(3,2)finite_sum->bool`; `E:A->real`;
                     `S:A->real`; `\j:A. ns_shelld c`; `\j:A x:real^(3,2)finite_sum. &1`;
                     `\j:A. ns_shellw c`; `&0`; `&0`;
                     `\(u:real^4) (v:real^2). lift(v$1 * u$4 - u$2 * v$2)`;
                     `\j x. vector[(Hm:A->real^(3,2)finite_sum->real^2^2) j x$1$1; Hm j x$1$2; Hm j x$2$1; Hm j x$2$2]:real^4`;
                     `\j:A p:real^(3,2)finite_sum. ns_T0star c (fstcart p)`] NS_PF_CLASSES_WB_BILINEAR);
      MP_TAC(ISPECL [`D:A->real^(3,2)finite_sum->bool`; `U:A->real^(3,2)finite_sum->bool`; `E:A->real`;
                     `S:A->real`; `\j:A. ns_shelld c`; `\j:A x:real^(3,2)finite_sum. &1`;
                     `\j:A. ns_shellw c`; `&0`; `&0`;
                     `\(u:real^4) (v:real^2). lift(u$1 * v$2 - v$1 * u$3)`;
                     `\j x. vector[(Hm:A->real^(3,2)finite_sum->real^2^2) j x$1$1; Hm j x$1$2; Hm j x$2$1; Hm j x$2$2]:real^4`;
                     `\j:A p:real^(3,2)finite_sum. ns_T0star c (fstcart p)`] NS_PF_CLASSES_WB_BILINEAR)] THEN
    REWRITE_TAC[VECTOR_4; REAL_MUL_LID; REAL_ADD_LID; ETA_AX] THEN DISCH_THEN MATCH_MP_TAC THEN
    REWRITE_TAC[REAL_POS] THEN
    (REPEAT CONJ_TAC THENL
     [REWRITE_TAC[bilinear; linear; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
      REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM LIFT_ADD; GSYM LIFT_CMUL; LIFT_EQ] THEN REAL_ARITH_TAC;
      X_GEN_TAC `j:A` THEN USE_THEN "U" (MP_TAC o SPEC `j:A`) THEN USE_THEN "sm" (MP_TAC o SPEC `j:A`) THEN
      SIMP_TAC[];
      USE_THEN "dom1" ACCEPT_TAC;
      USE_THEN "E" ACCEPT_TAC;
      USE_THEN "wH" ACCEPT_TAC;
      USE_THEN "wT" ACCEPT_TAC]);
    ALL_TAC] THEN
  (* the quotients inv(det) N by NS_PF_HSJ_INVMUL *)
  SUBGOAL_THEN `!j:A x. x IN (U:A->real^(3,2)finite_sum->bool) j
                ==> ~(ns_det2 ((Hm:A->real^(3,2)finite_sum->real^2^2) j x) = &0)` (LABEL_TAC "nzU") THENL
   [USE_THEN "sm" (fun th -> MESON_TAC[th]); ALL_TAC] THEN
  SUBGOAL_THEN `!j:A x. x IN (D:A->real^(3,2)finite_sum->bool) j
                ==> c2 <= ((S:A->real) j * ns_shelld c x) pow 1 *
                          abs(ns_det2 ((Hm:A->real^(3,2)finite_sum->real^2^2) j x))` (LABEL_TAC "lowd") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "dom" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(x:real^(3,2)finite_sum) IN (D:A->real^(3,2)finite_sum->bool) j`))) THEN
    USE_THEN "low" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(x:real^(3,2)finite_sum) IN (D:A->real^(3,2)finite_sum->bool) j`))) THEN
    ABBREV_TAC `ad = abs(ns_det2 ((Hm:A->real^(3,2)finite_sum->real^2^2) j x))` THEN
    SUBGOAL_THEN `&0 <= ad` ASSUME_TAC THENL [EXPAND_TAC "ad" THEN REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
    SUBGOAL_THEN `c2 <= ad * (S:A->real) j` ASSUME_TAC THENL
     [MP_TAC(ISPECL [`c2:real`; `ad:real`; `(S:A->real) j`] REAL_LE_LDIV_EQ) THEN
      ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(fun th -> ASM_REWRITE_TAC[GSYM th])];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`ad * (S:A->real) j`; `&1`; `ns_shelld c x`] REAL_LE_LMUL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_1] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`D:A->real^(3,2)finite_sum->bool`; `U:A->real^(3,2)finite_sum->bool`; `E:A->real`;
                 `S:A->real`; `\j:A. ns_shelld c`; `\j:A. ns_shellw c`; `&0`;
                 `\j x. ns_det2 ((Hm:A->real^(3,2)finite_sum->real^2^2) j x)`;
                 `\j x. ns_T0star c (fstcart x)$1 * (Hm:A->real^(3,2)finite_sum->real^2^2) j x$2$2 -
                        Hm j x$1$2 * ns_T0star c (fstcart x)$2`;
                 `c2:real`] NS_PF_HSJ_INVMUL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  MP_TAC(ISPECL [`D:A->real^(3,2)finite_sum->bool`; `U:A->real^(3,2)finite_sum->bool`; `E:A->real`;
                 `S:A->real`; `\j:A. ns_shelld c`; `\j:A. ns_shellw c`; `&0`;
                 `\j x. ns_det2 ((Hm:A->real^(3,2)finite_sum->real^2^2) j x)`;
                 `\j x. (Hm:A->real^(3,2)finite_sum->real^2^2) j x$1$1 * ns_T0star c (fstcart x)$2 -
                        ns_T0star c (fstcart x)$1 * Hm j x$2$1`;
                 `c2:real`] NS_PF_HSJ_INVMUL) THEN
  REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  (* clause 1: the Cramer solution has weight shellw *)
  SUBGOAL_THEN `ns_wbound (D:A->real^(3,2)finite_sum->bool) E S (\j. ns_shelld c) (\j. ns_shellw c) (&0)
                  (\j p. ns_cramer ((Hm:A->real^(3,2)finite_sum->real^2^2) j p) (ns_T0star c (fstcart p)))`
  (LABEL_TAC "wC") THENL
   [SUBGOAL_THEN
     `(\j p. ns_cramer ((Hm:A->real^(3,2)finite_sum->real^2^2) j p) (ns_T0star c (fstcart p))) =
      (\j p. drop(lift(inv(ns_det2 (Hm j p)) *
                       (ns_T0star c (fstcart p)$1 * Hm j p$2$2 - Hm j p$1$2 * ns_T0star c (fstcart p)$2))) % basis 1 +
             drop(lift(inv(ns_det2 (Hm j p)) *
                       (Hm j p$1$1 * ns_T0star c (fstcart p)$2 - ns_T0star c (fstcart p)$1 * Hm j p$2$1))) % basis 2:real^2)`
    SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM] THEN REPEAT GEN_TAC THEN
      SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; ns_cramer; VECTOR_2; LIFT_DROP; VECTOR_ADD_COMPONENT;
               VECTOR_MUL_COMPONENT; BASIS_COMPONENT; ARITH] THEN
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ISPECL [`D:A->real^(3,2)finite_sum->bool`; `U:A->real^(3,2)finite_sum->bool`; `E:A->real`;
                   `S:A->real`; `\j:A. ns_shelld c`; `\j:A. ns_shellw c`; `&0`;
                   `\j p. lift(inv(ns_det2 ((Hm:A->real^(3,2)finite_sum->real^2^2) j p)) *
                               (ns_T0star c (fstcart p)$1 * Hm j p$2$2 - Hm j p$1$2 * ns_T0star c (fstcart p)$2))`;
                   `\j p. lift(inv(ns_det2 ((Hm:A->real^(3,2)finite_sum->real^2^2) j p)) *
                               (Hm j p$1$1 * ns_T0star c (fstcart p)$2 - ns_T0star c (fstcart p)$1 * Hm j p$2$1))`]
                  NS_PF_COV_WB_VECTOR2) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THENL [USE_THEN "wC" ACCEPT_TAC; ALL_TAC] THEN
  (* clause 2: sqrt(cramer_k) = y y^(-1/2) has weight shellw shellw^(-1/2) = sqrt shellw *)
  SUBGOAL_THEN `!j:A x. x IN (D:A->real^(3,2)finite_sum->bool) j
                ==> &1 <= (S:A->real) j * ns_shelld c x /\ &0 < ns_shellw c x` (LABEL_TAC "dom2") THENL
   [USE_THEN "dom" (fun th -> MESON_TAC[th]); ALL_TAC] THEN
  SUBGOAL_THEN `!j:A x. x IN (D:A->real^(3,2)finite_sum->bool) j
                ==> &1 <= (S:A->real) j * ns_shelld c x /\ &0 <= ns_shellw c x /\
                    &0 <= ns_shellw c x rpow --(&1 / &2)` (LABEL_TAC "dom3") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "dom" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(x:real^(3,2)finite_sum) IN (D:A->real^(3,2)finite_sum->bool) j`))) THEN
    ASM_SIMP_TAC[REAL_LT_IMP_LE; RPOW_POS_LE];
    ALL_TAC] THEN
  X_GEN_TAC `k:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!j:A y. y IN (U:A->real^(3,2)finite_sum->bool) j
                ==> &0 < ns_cramer ((Hm:A->real^(3,2)finite_sum->real^2^2) j y) (ns_T0star c (fstcart y))$k`
  (LABEL_TAC "posk") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "sm" (MP_TAC o SPEC `j:A`) THEN
    DISCH_THEN(MP_TAC o C MATCH_MP (ASSUME `(y:real^(3,2)finite_sum) IN (U:A->real^(3,2)finite_sum->bool) j`) o
               last o CONJUNCTS) THEN
    UNDISCH_TAC `k = 1 \/ k = 2` THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j:A x. x IN (D:A->real^(3,2)finite_sum->bool) j
                ==> c2 * ns_shellw c x <=
                    ns_cramer ((Hm:A->real^(3,2)finite_sum->real^2^2) j x) (ns_T0star c (fstcart x))$k`
  (LABEL_TAC "lowk") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    USE_THEN "dom" (fun th -> STRIP_ASSUME_TAC(MATCH_MP th
      (ASSUME `(x:real^(3,2)finite_sum) IN (D:A->real^(3,2)finite_sum->bool) j`))) THEN
    USE_THEN "low" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(x:real^(3,2)finite_sum) IN (D:A->real^(3,2)finite_sum->bool) j`))) THEN
    MP_TAC(ISPECL [`c2 * ns_shellw c x`; `&1`; `sqrt((S:A->real) j)`] REAL_LE_LMUL) THEN
    ANTS_TAC THENL
     [CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[]]; ALL_TAC] THEN
    UNDISCH_TAC `k = 1 \/ k = 2` THEN DISCH_THEN(DISJ_CASES_THEN SUBST1_TAC) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!j:A. smooth_map_on ((U:A->real^(3,2)finite_sum->bool) j)
            (\p. lift(ns_cramer ((Hm:A->real^(3,2)finite_sum->real^2^2) j p) (ns_T0star c (fstcart p))$k)) /\
          smooth_map_on (U j) (\p. lift(sqrt(ns_cramer (Hm j p) (ns_T0star c (fstcart p))$k))) /\
          smooth_map_on (U j) (\p. lift(ns_cramer (Hm j p) (ns_T0star c (fstcart p))$k rpow --(&1 / &2)))`
  (LABEL_TAC "smk") THENL
   [X_GEN_TAC `j:A` THEN
    SUBGOAL_THEN
     `smooth_map_on ((U:A->real^(3,2)finite_sum->bool) j)
        (\p. lift(ns_cramer ((Hm:A->real^(3,2)finite_sum->real^2^2) j p) (ns_T0star c (fstcart p))$k)) /\
      smooth_map_on (U j) (\p. lift(sqrt(ns_cramer (Hm j p) (ns_T0star c (fstcart p))$k)))`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "sm" (MP_TAC o SPEC `j:A`) THEN STRIP_TAC THEN ASM_SIMP_TAC[]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_COV_SM_RPOW THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_wbound (D:A->real^(3,2)finite_sum->bool) E S (\j. ns_shelld c) (\j. ns_shellw c) (&0)
                  (\j p. lift(ns_cramer ((Hm:A->real^(3,2)finite_sum->real^2^2) j p) (ns_T0star c (fstcart p))$k))`
  (LABEL_TAC "wy") THENL
   [MP_TAC(ISPECL [`D:A->real^(3,2)finite_sum->bool`; `U:A->real^(3,2)finite_sum->bool`; `E:A->real`;
                   `S:A->real`; `\j:A. ns_shelld c`; `\j:A. ns_shellw c`; `&0`;
                   `\j p. ns_cramer ((Hm:A->real^(3,2)finite_sum->real^2^2) j p) (ns_T0star c (fstcart p))`;
                   `k:num`] NS_PF_COV_WB_COMPONENT) THEN
    REWRITE_TAC[] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_wbound (D:A->real^(3,2)finite_sum->bool) E S (\j. ns_shelld c)
                  (\j p. ns_shellw c p rpow --(&1 / &2)) (&0)
                  (\j p. lift(ns_cramer ((Hm:A->real^(3,2)finite_sum->real^2^2) j p) (ns_T0star c (fstcart p))$k
                              rpow --(&1 / &2)))`
  (LABEL_TAC "wr") THENL
   [MP_TAC(ISPECL [`D:A->real^(3,2)finite_sum->bool`; `U:A->real^(3,2)finite_sum->bool`; `E:A->real`;
                   `S:A->real`; `\j:A. ns_shelld c`; `\j:A. ns_shellw c`; `--(&1 / &2)`;
                   `\j p. lift(ns_cramer ((Hm:A->real^(3,2)finite_sum->real^2^2) j p) (ns_T0star c (fstcart p))$k)`;
                   `c2:real`; `0`] NS_PF_COV_WB_RPOW) THEN
    REWRITE_TAC[LIFT_DROP; real_pow; REAL_MUL_LID] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_wbound (D:A->real^(3,2)finite_sum->bool) E S (\j. ns_shelld c)
                  (\j p. ns_shellw c p * ns_shellw c p rpow --(&1 / &2)) (&0)
                  (\j p. drop(lift(ns_cramer ((Hm:A->real^(3,2)finite_sum->real^2^2) j p) (ns_T0star c (fstcart p))$k)) %
                         lift(ns_cramer (Hm j p) (ns_T0star c (fstcart p))$k rpow --(&1 / &2)))`
  (LABEL_TAC "wp") THENL
   [MP_TAC(ISPECL [`D:A->real^(3,2)finite_sum->bool`; `U:A->real^(3,2)finite_sum->bool`; `E:A->real`;
                   `S:A->real`; `\j:A. ns_shelld c`; `\j:A. ns_shellw c`;
                   `\j:A p:real^(3,2)finite_sum. ns_shellw c p rpow --(&1 / &2)`; `&0`; `&0`;
                   `\j p. lift(ns_cramer ((Hm:A->real^(3,2)finite_sum->real^2^2) j p) (ns_T0star c (fstcart p))$k)`;
                   `\j p. lift(ns_cramer ((Hm:A->real^(3,2)finite_sum->real^2^2) j p) (ns_T0star c (fstcart p))$k
                               rpow --(&1 / &2))`] NS_PF_CLASSES_WB_DROPMUL) THEN
    REWRITE_TAC[REAL_ADD_LID] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_CLASSES_WB_LOCAL THEN
  MAP_EVERY EXISTS_TAC
   [`U:A->real^(3,2)finite_sum->bool`;
    `\j p. drop(lift(ns_cramer ((Hm:A->real^(3,2)finite_sum->real^2^2) j p) (ns_T0star c (fstcart p))$k)) %
           lift(ns_cramer (Hm j p) (ns_T0star c (fstcart p))$k rpow --(&1 / &2))`] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `j:A` THEN USE_THEN "U" (MP_TAC o SPEC `j:A`) THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `y:real^(3,2)finite_sum` THEN DISCH_TAC THEN
    REWRITE_TAC[LIFT_DROP; GSYM LIFT_CMUL; LIFT_EQ] THEN
    MATCH_MP_TAC NS_PF_CC_RPOW_HALF THEN USE_THEN "posk" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_COV_WB_WEIGHT_EQ THEN
  EXISTS_TAC `\j:A p:real^(3,2)finite_sum. ns_shellw c p * ns_shellw c p rpow --(&1 / &2)` THEN
  CONJ_TAC THENL
   [MAP_EVERY X_GEN_TAC [`j:A`; `x:real^(3,2)finite_sum`] THEN DISCH_TAC THEN REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_CC_RPOW_HALF THEN
    USE_THEN "dom2" (fun th -> MP_TAC(MATCH_MP th
      (ASSUME `(x:real^(3,2)finite_sum) IN (D:A->real^(3,2)finite_sum->bool) j`))) THEN
    SIMP_TAC[];
    USE_THEN "wp" ACCEPT_TAC]);;

print_string "NS_PF_HSJ_J1_LOADED\n";;

