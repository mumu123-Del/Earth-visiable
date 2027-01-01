(* ========================================================================= *)
(* Unit ns_p55_l51u: Lemma 5.1 with the uniformity of its inner profiles,    *)
(* NS_LEMMA_5_1_UNIF. This uniformity is the parameter regularity of         *)
(* Lemma 5.1 that the proof of Lemma 5.2 retains. The construction is that   *)
(* of ns_p55_l51 (NS_LEMMA_5_1); the extra conjunct ns_p55l52_unif comes     *)
(* from the representations: the profiles of order n >= 1 are smooth on      *)
(* the whole plane, and on the strip 0 <= X <= a^2, abs eta < 1 every        *)
(* iterated partial is the real part of a family derivative that is jointly  *)
(* continuous on [0,B] x odom(rc/(n+1)), hence bounded on the compact set    *)
(* [0,B] x [-1,1].                                                           *)
(* ========================================================================= *)

needs "src/ns_p55_l51.ml";;
needs "src/ns_p55_unif.ml";;

prioritize_real();;

type_invention_error := true;;

let NS_P55L51U_ALL12 = prove
 (`!l. ALL (\i. 1 <= i /\ i <= 2) l <=> ALL (\i. i = 1 \/ i = 2) l`,
  REWRITE_TAC[ARITH_RULE `!i:num. 1 <= i /\ i <= 2 <=> i = 1 \/ i = 2`]);;

let NS_P55L51U_REP_BOUND = prove
 (`!h B O c V (f:real^2->real^1) (Fm:real^1->complex->complex) l.
     p51_setup h B O c V /\ p51_rep B O c V f Fm /\ ALL (\i. i = 1 \/ i = 2) l /\
     p51_cdom (&0) SUBSET O
     ==> ?M. !w. &0 <= w$1 /\ w$1 <= c /\ abs(w$2) < &1
                 ==> norm(iterated_partial l f w) <= M`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o GEN_REWRITE_RULE I [p51_setup]) THEN
  MP_TAC(ISPECL [`l:num list`; `h:real`; `B:real`; `O:complex->bool`; `c:real`;
                 `V:real^2->bool`; `f:real^2->real^1`; `Fm:real^1->complex->complex`]
    NS_P55L51_REP_DL) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `p51_DL B l (Fm:real^1->complex->complex)`;
                 `p51_cdom (&0)`] NS_P55L51_FCONT_BOUNDED) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_P55L51_CDOM_COMPACT; REAL_LE_REFL] THEN
    MATCH_MP_TAC NS_P55L51_FAM_FCONT THEN ASM_MESON_TAC[p51_rep];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `M:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `M:real` THEN X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`B:real`; `O:complex->bool`; `c:real`; `V:real^2->bool`;
                 `iterated_partial l (f:real^2->real^1)`;
                 `p51_DL B l (Fm:real^1->complex->complex)`; `w:real^2`] NS_P55L51_REP_VAL) THEN
  ASM_REWRITE_TAC[p51_strip; IN_ELIM_THM] THEN
  DISCH_THEN(SUBST1_TAC o CONJUNCT1) THEN REWRITE_TAC[NORM_LIFT] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `norm(p51_DL B l (Fm:real^1->complex->complex) (lift((w:real^2)$1)) (Cx(w$2)))` THEN
  REWRITE_TAC[COMPLEX_NORM_GE_RE_IM] THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  REWRITE_TAC[NS_P55L51_IN_IB; LIFT_DROP; p51_cdom; IN_ELIM_THM] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `(w:real^2)$2` THEN
  REWRITE_TAC[COMPLEX_SUB_REFL; COMPLEX_NORM_0; REAL_LE_REFL] THEN ASM_REAL_ARITH_TAC);;

let NS_P55L51U_UNIF_GEN = prove
 (`!a (Fs:num->real^2->real^1) (Us:num->real^2->real^1).
     (!n. 1 <= n
          ==> smooth_map_on (:real^2) (Fs n) /\ smooth_map_on (:real^2) (Us n) /\
              (!l. ALL (\i. i = 1 \/ i = 2) l
                   ==> ?M. !w. &0 <= w$1 /\ w$1 <= a pow 2 /\ abs(w$2) < &1
                               ==> norm(iterated_partial l (Fs n) w) <= M /\
                                   norm(iterated_partial l (Us n) w) <= M))
     ==> ns_p55l52_unif a Fs Us`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_p55l52_unif] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  CONJ_TAC THENL
   [EXISTS_TAC `&1` THEN REWRITE_TAC[REAL_LT_01] THEN CONJ_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `(:real^2)` THEN
    ASM_REWRITE_TAC[SUBSET_UNIV];
    X_GEN_TAC `l:num list` THEN REWRITE_TAC[NS_P55L51U_ALL12] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `M:real` THEN
    MESON_TAC[REAL_LT_IMP_LE]]);;

let NS_P55L51U_INNER_UNIF_OF = prove
 (`!h Xa B c d0 rc (F0:real^1->complex->complex) U0 P0 (Fs:num->real^2->real^1) Us Ps.
     &0 <= h /\ h < &1 / &100 /\ &0 < c /\ c < B /\ Xa < c /\ &0 < d0 /\ &0 < rc /\ rc < &1 /\
     p51_famr B (p51_odom rc) F0 /\ p51_famr B (p51_odom rc) U0 /\ p51_famr B (p51_odom rc) P0 /\
     (!n. 1 <= n ==> smooth_map_on (:real^2) (Fs n) /\ smooth_map_on (:real^2) (Us n) /\
                     smooth_map_on (:real^2) (Ps n)) /\
     (!n. p51_rep B (p51_odom(p51_rad rc n)) c (p51_vstar d0) (Fs n)
                  (p51_seqF B h rc F0 U0 P0 n) /\
          p51_rep B (p51_odom(p51_rad rc n)) c (p51_vstar d0) (Us n)
                  (p51_seqU B h rc F0 U0 P0 n) /\
          p51_rep B (p51_odom(p51_rad rc n)) c (p51_vstar d0) (Ps n)
                  (p51_seqP B h rc F0 U0 P0 n))
     ==> ns_p55_inner h Xa B (sqrt c) Fs Us Ps /\ ns_p55l52_unif (sqrt c) Fs Us`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_P55L51_INNER_OF THEN
    MAP_EVERY EXISTS_TAC [`d0:real`; `rc:real`; `F0:real^1->complex->complex`;
                          `U0:real^1->complex->complex`; `P0:real^1->complex->complex`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_P55L51U_UNIF_GEN THEN
  SUBGOAL_THEN `sqrt c pow 2 = c` SUBST1_TAC THENL
   [ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `smooth_map_on (:real^2) ((Fs:num->real^2->real^1) n) /\
                smooth_map_on (:real^2) ((Us:num->real^2->real^1) n)`
    (fun th -> REWRITE_TAC[th]) THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`rc:real`; `n:num`] NS_P55L51_RAD) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `p51_setup h B (p51_odom(p51_rad rc n)) c (p51_vstar d0)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L51_SETUP_VSTAR THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `p51_cdom (&0) SUBSET p51_odom(p51_rad rc n)` ASSUME_TAC THENL
   [REWRITE_TAC[SUBSET; p51_cdom; p51_odom; IN_ELIM_THM] THEN
    GEN_TAC THEN MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `p51_rep B (p51_odom(p51_rad rc n)) c (p51_vstar d0) ((Fs:num->real^2->real^1) n)
            (p51_seqF B h rc F0 U0 P0 n) /\
    p51_rep B (p51_odom(p51_rad rc n)) c (p51_vstar d0) ((Us:num->real^2->real^1) n)
            (p51_seqU B h rc F0 U0 P0 n)`
    STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `B:real`; `p51_odom(p51_rad rc n)`; `c:real`; `p51_vstar d0`;
                 `(Fs:num->real^2->real^1) n`; `p51_seqF B h rc F0 U0 P0 n`; `l:num list`]
    NS_P55L51U_REP_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `M1:real`) THEN
  MP_TAC(ISPECL [`h:real`; `B:real`; `p51_odom(p51_rad rc n)`; `c:real`; `p51_vstar d0`;
                 `(Us:num->real^2->real^1) n`; `p51_seqU B h rc F0 U0 P0 n`; `l:num list`]
    NS_P55L51U_REP_BOUND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_TAC `M2:real`) THEN
  EXISTS_TAC `abs M1 + abs M2` THEN X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `x <= M1 ==> x <= abs M1 + abs M2`) THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC(REAL_ARITH `x <= M2 ==> x <= abs M1 + abs M2`) THEN ASM_SIMP_TAC[]]);;

let NS_LEMMA_5_1_UNIF = prove
 (`!h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2
    (Fp:real^2->real^1) (U:real^2->real^1) (Pi:real^2->real^1).
     ns_leading_profiles h lam Xa Xb Xan Xv cinf cpatch p1 p2 m1 m2 Fp U Pi /\
     ns_p55_uniform_collar h Xan Fp U Pi
     ==> ?a (Fs:num->real^2->real^1) (Us:num->real^2->real^1) (Ps:num->real^2->real^1).
           Fs 0 = Fp /\ Us 0 = U /\ Ps 0 = Pi /\ ns_p55_inner h Xa Xan a Fs Us Ps /\
           ns_p55l52_unif a Fs Us`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 (MP_TAC o MATCH_MP NS_P55L51_LP_FACTS) MP_TAC) THEN
  REWRITE_TAC[ns_p55_uniform_collar] THEN
  DISCH_THEN(X_CHOOSE_THEN `Om:complex->bool`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "UC")))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)))) THEN
  DISCH_THEN(X_CHOOSE_THEN `d0:real` (X_CHOOSE_THEN `V:real^2->bool` STRIP_ASSUME_TAC)) THEN
  SUBGOAL_THEN `!w:real^2. &0 <= w$1 /\ w$1 <= Xan /\ abs(w$2) < &1 ==> w IN V`
    ASSUME_TAC THENL
   [UNDISCH_TAC `{w:real^2 | --d0 < w$1 /\ abs(w$2) < &1} SUBSET V` THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN
    DISCH_THEN(fun th -> REPEAT STRIP_TAC THEN MATCH_MP_TAC th) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Xan` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `?GF BF. p51_collar Om Xan V (Fp:real^2->real^1) GF BF` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L51_COLLAR_OF THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN USE_THEN "UC" MATCH_MP_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?GU BU. p51_collar Om Xan V (U:real^2->real^1) GU BU` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L51_COLLAR_OF THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN USE_THEN "UC" MATCH_MP_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `?GP BP. p51_collar Om Xan V (Pi:real^2->real^1) GP BP` STRIP_ASSUME_TAC THENL
   [MATCH_MP_TAC NS_P55L51_COLLAR_OF THEN ASM_REWRITE_TAC[] THEN
    GEN_TAC THEN USE_THEN "UC" MATCH_MP_TAC THEN REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPEC `Om:complex->bool` NS_P55L51_CU_R) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `r:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`Om:complex->bool`; `Xan:real`; `V:real^2->bool`; `Fp:real^2->real^1`;
                 `GF:num->real->complex->complex`; `BF:num->real`; `r:real`] NS_P55L51_CU) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`Om:complex->bool`; `Xan:real`; `V:real^2->bool`; `U:real^2->real^1`;
                 `GU:num->real->complex->complex`; `BU:num->real`; `r:real`] NS_P55L51_CU) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`Om:complex->bool`; `Xan:real`; `V:real^2->bool`; `Pi:real^2->real^1`;
                 `GP:num->real->complex->complex`; `BP:num->real`; `r:real`] NS_P55L51_CU) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `open(p51_odom r) /\ (!t. abs t < &1 ==> Cx t IN p51_odom r)`
    STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`h:real`; `Xan:real`; `r:real`] NS_P55L51_ODOM_FSETUP) THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[p51_fsetup]];
    ALL_TAC] THEN
  SUBGOAL_THEN `p51_vstar d0 SUBSET V` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[p51_vstar]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (Xa + Xan) / &2 /\ (Xa + Xan) / &2 < Xan /\ Xa < (Xa + Xan) / &2`
    STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `p51_rep Xan (p51_odom r) ((Xa + Xan) / &2) (p51_vstar d0) Fp
            (\X z. (GF:num->real->complex->complex) 0 (drop X) z) /\
    p51_rep Xan (p51_odom r) ((Xa + Xan) / &2) (p51_vstar d0) U
            (\X z. (GU:num->real->complex->complex) 0 (drop X) z) /\
    p51_rep Xan (p51_odom r) ((Xa + Xan) / &2) (p51_vstar d0) Pi
            (\X z. (GP:num->real->complex->complex) 0 (drop X) z)`
    STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    (MATCH_MP_TAC NS_P55L51_REP0 THEN EXISTS_TAC `V:real^2->bool` THEN
     ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:real^2` THEN STRIP_TAC THEN
     MATCH_MP_TAC NS_P55L51_SL_COLLAR THEN
     SUBGOAL_THEN `&0 <= (w:real^2)$1 /\ w$1 <= Xan` STRIP_ASSUME_TAC THENL
      [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
     ASM_MESON_TAC[]);
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `Xan:real`; `(Xa + Xan) / &2`; `d0:real`; `r:real`;
                 `\X:real^1 z:complex. (GF:num->real->complex->complex) 0 (drop X) z`;
                 `\X:real^1 z:complex. (GU:num->real->complex->complex) 0 (drop X) z`;
                 `\X:real^1 z:complex. (GP:num->real->complex->complex) 0 (drop X) z`;
                 `Fp:real^2->real^1`; `U:real^2->real^1`; `Pi:real^2->real^1`]
    NS_P55L51_HIER) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `Fs:num->real^2->real^1` (X_CHOOSE_THEN `Us:num->real^2->real^1`
    (X_CHOOSE_THEN `Ps:num->real^2->real^1` STRIP_ASSUME_TAC))) THEN
  MAP_EVERY EXISTS_TAC [`sqrt((Xa + Xan) / &2)`; `Fs:num->real^2->real^1`;
                        `Us:num->real^2->real^1`; `Ps:num->real^2->real^1`] THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_P55L51U_INNER_UNIF_OF THEN
  MAP_EVERY EXISTS_TAC
   [`d0:real`; `r:real`;
    `\X:real^1 z:complex. (GF:num->real->complex->complex) 0 (drop X) z`;
    `\X:real^1 z:complex. (GU:num->real->complex->complex) 0 (drop X) z`;
    `\X:real^1 z:complex. (GP:num->real->complex->complex) 0 (drop X) z`] THEN
  ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

