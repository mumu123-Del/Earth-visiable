(* ========================================================================= *)
(* ns_pf_phase_l71.ml: Lemma 7.1 of the paper (phase normals, damping and    *)
(* moving frames of the labels). This is the first of the four files of the  *)
(* Lemma 7.1 development (ns_pf_phase_l71, ns_pf_phase_jr, ns_pf_phase_lcb,  *)
(* ns_pf_phase); ns_pf_phase.ml needs this file.                             *)
(*                                                                           *)
(* Contents: Lemma 7.1 as NS_LEMMA_7_1, its two conjuncts NS_PF_PHASE_L71_C1 *)
(* (phase normal and damping, (7.9)-(7.10)) and NS_PF_PHASE_L71_C2 (moving   *)
(* frame, (7.11)), with the explicit frame constants ns_pf_phase_Bf,         *)
(* ns_pf_phase_Bl, ns_pf_phase_E (built from the generic polynomial frame    *)
(* algebra ns_pf_phase_bf, _bl, _bfd, _rmat, _core of fragment f1); the base *)
(* chart jets NS_PF_PHASE_BASE_JETS (leading parts and O(eps^2) errors on    *)
(* the regions ns_pf_phase_wreg); and helpers (names NS_PF_PHASE_, constants *)
(* ns_pf_phase_). Fragments f1 to f17.                                       *)
(* ========================================================================= *)

needs "src/ns_sec69_base.ml";;

prioritize_real();;

type_invention_error := true;;

(* ========================================================================= *)
(* Fragment f1: generic algebra of the moving frame (no Section 6-9 data).   *)
(* For a normal n in R^3 (components r, theta, z) with tangential part       *)
(* tau = n2^2 + n3^2 > 0 we use the polynomial basis of the plane n-perp     *)
(*   u1 = (tau, -n1 n2, -n1 n3),   u2 = (0, n3, -n2),                        *)
(* the frame Bf = [u1 + mu u2, u1 - mu u2] (columns), its left inverse Bl,   *)
(* and the derivative Bfd of Bf along a direction where n' = m, mu' = mu1.   *)
(* For the matrix K with rows (0,-2f,0), (ka,0,0), (ga,0,0) the projected     *)
(* operator A = ns_Amat K n m then satisfies the exact identity              *)
(*   Bl (A Bf - Bfd) = ns_pf_phase_rmat (ns_pf_phase_core n m f ka ga) mu mu1 *)
(* with an explicit 2x2 core (route difference: the paper's normalized       *)
(* frame (7.7)-(7.8) is replaced by this polynomial one).                    *)
(* ========================================================================= *)

let ns_pf_phase_tau = new_definition
 `ns_pf_phase_tau (n:real^3) = n$2 pow 2 + n$3 pow 2`;;

let ns_pf_phase_bf = new_definition
 `ns_pf_phase_bf (n:real^3) mu =
    vector[vector[ns_pf_phase_tau n; ns_pf_phase_tau n];
           vector[--(n$1 * n$2) + mu * n$3; --(n$1 * n$2) - mu * n$3];
           vector[--(n$1 * n$3) - mu * n$2; --(n$1 * n$3) + mu * n$2]]:real^2^3`;;

let ns_pf_phase_bl = new_definition
 `ns_pf_phase_bl (n:real^3) mu =
    vector[vector[inv(&2 * ns_pf_phase_tau n); n$3 / (&2 * mu * ns_pf_phase_tau n);
                  --(n$2) / (&2 * mu * ns_pf_phase_tau n)];
           vector[inv(&2 * ns_pf_phase_tau n); --(n$3) / (&2 * mu * ns_pf_phase_tau n);
                  n$2 / (&2 * mu * ns_pf_phase_tau n)]]:real^3^2`;;

let ns_pf_phase_bfd = new_definition
 `ns_pf_phase_bfd (n:real^3) (m:real^3) mu mu1 =
    vector[vector[&2 * (n$2 * m$2 + n$3 * m$3); &2 * (n$2 * m$2 + n$3 * m$3)];
           vector[--(m$1 * n$2 + n$1 * m$2) + mu1 * n$3 + mu * m$3;
                  --(m$1 * n$2 + n$1 * m$2) - mu1 * n$3 - mu * m$3];
           vector[--(m$1 * n$3 + n$1 * m$3) - mu1 * n$2 - mu * m$2;
                  --(m$1 * n$3 + n$1 * m$3) + mu1 * n$2 + mu * m$2]]:real^2^3`;;

let ns_pf_phase_kmat = new_definition
 `ns_pf_phase_kmat f ka ga =
    vector[vector[&0; --(&2 * f); &0]; vector[ka; &0; &0]; vector[ga; &0; &0]]:real^3^3`;;

let ns_pf_phase_core = new_definition
 `ns_pf_phase_core (n:real^3) (m:real^3) f ka ga =
    vector[vector[n$1 * ((ka - &2 * f) * n$2 + ga * n$3) / (n dot n) - n$1 * m$1 / (n dot n) +
                  n$1 pow 2 * (m$2 * n$2 + m$3 * n$3) / (ns_pf_phase_tau n * (n dot n)) -
                  &2 * (n$2 * m$2 + n$3 * m$3) / ns_pf_phase_tau n;
                  &2 * f * n$3 / (n dot n) +
                  n$1 * (m$3 * n$2 - m$2 * n$3) / (ns_pf_phase_tau n * (n dot n))];
           vector[--(n$3 * ka - n$2 * ga) + n$1 * (m$2 * n$3 - m$3 * n$2) / ns_pf_phase_tau n;
                  --(n$2 * m$2 + n$3 * m$3) / ns_pf_phase_tau n]]:real^2^2`;;

let ns_pf_phase_rmat = new_definition
 `ns_pf_phase_rmat (C:real^2^2) mu mu1 =
    vector[vector[(mu * C$1$1 + mu pow 2 * C$1$2 + C$2$1 + mu * C$2$2 - mu1) / (&2 * mu);
                  (mu * C$1$1 - mu pow 2 * C$1$2 + C$2$1 - mu * C$2$2 + mu1) / (&2 * mu)];
           vector[(mu * C$1$1 + mu pow 2 * C$1$2 - C$2$1 - mu * C$2$2 + mu1) / (&2 * mu);
                  (mu * C$1$1 - mu pow 2 * C$1$2 - C$2$1 + mu * C$2$2 - mu1) / (&2 * mu)]]:real^2^2`;;

let NS_PF_PHASE_BF_ORTH = prove
 (`!(n:real^3) mu. transp(ns_pf_phase_bf n mu) ** n = vec 0`,
  REPEAT GEN_TAC THEN
  SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; matrix_vector_mul; transp; LAMBDA_BETA;
           DIMINDEX_3; SUM_3; ns_pf_phase_bf; VECTOR_2; VECTOR_3; VEC_COMPONENT;
           ns_pf_phase_tau; ARITH] THEN
  REAL_ARITH_TAC);;

let NS_PF_PHASE_BL_BF = prove
 (`!(n:real^3) mu. ~(ns_pf_phase_tau n = &0) /\ ~(mu = &0)
                   ==> ns_pf_phase_bl n mu ** ns_pf_phase_bf n mu = mat 1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_phase_tau] THEN STRIP_TAC THEN
  SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; matrix_mul; mat; LAMBDA_BETA;
           DIMINDEX_3; SUM_3; ns_pf_phase_bf; ns_pf_phase_bl; VECTOR_2; VECTOR_3;
           ns_pf_phase_tau; ARITH] THEN
  REPEAT CONJ_TAC THEN POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  CONV_TAC REAL_FIELD);;

let NS_PF_PHASE_RMAT_EQ = prove
 (`!(n:real^3) (m:real^3) f ka ga mu mu1.
     ~(ns_pf_phase_tau n = &0) /\ ~(mu = &0) /\ ~(n dot n = &0)
     ==> ns_pf_phase_bl n mu **
         (ns_Amat (ns_pf_phase_kmat f ka ga) n m ** ns_pf_phase_bf n mu -
          ns_pf_phase_bfd n m mu mu1) =
         ns_pf_phase_rmat (ns_pf_phase_core n m f ka ga) mu mu1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_pf_phase_tau; DOT_3] THEN STRIP_TAC THEN
  SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; matrix_mul; matrix_vector_mul; transp; ns_Amat;
           MATRIX_SUB_COMPONENT; LAMBDA_BETA; DIMINDEX_3; SUM_3;
           ns_pf_phase_bf; ns_pf_phase_bl; ns_pf_phase_bfd; ns_pf_phase_kmat;
           ns_pf_phase_core; ns_pf_phase_rmat; VECTOR_2; VECTOR_3;
           ns_pf_phase_tau; DOT_3; ARITH] THEN
  REPEAT CONJ_TAC THEN POP_ASSUM_LIST(MP_TAC o end_itlist CONJ) THEN
  CONV_TAC REAL_FIELD);;

let NS_PF_PHASE_REF_RELATIONS = prove
 (`!F0 g1 g2 nn N1 N2 lam0 c0 Bs w s mu.
     &0 < nn /\ nn pow 2 = g1 pow 2 + g2 pow 2 /\ N1 = g1 / nn /\ N2 = g2 / nn /\
     lam0 pow 2 = --(&2 * F0 * N1) * (&2 * F0 * N1 + nn) /\ ~(F0 * N1 = &0) /\
     c0 = lam0 / (&2 * F0 * N1) /\ ~(Bs = &0) /\ &0 < w /\ w pow 2 = &1 + s pow 2 /\
     mu = Bs * c0 * w
     ==> mu * (&2 * F0 * N1 / (Bs * (&1 + s pow 2))) = lam0 / w /\
         mu pow 2 * (&2 * F0 * N1 / (Bs * (&1 + s pow 2))) =
         --(Bs * (N1 * (&2 * F0 + g1) - --N2 * g2))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(&1 + s pow 2 = &0)` ASSUME_TAC THENL
   [MP_TAC(SPEC `s:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(w = &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(nn = &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(F0 = &0) /\ ~(N1 = &0)` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[REAL_ENTIRE]; ALL_TAC] THEN
  SUBGOAL_THEN `N1 * g1 + N2 * g2 = nn` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `nn pow 2 = g1 pow 2 + g2 pow 2` THEN UNDISCH_TAC `~(nn = &0)` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  UNDISCH_THEN `N1 = g1 / nn` (K ALL_TAC) THEN UNDISCH_THEN `N2 = g2 / nn` (K ALL_TAC) THEN
  UNDISCH_THEN `mu = Bs * c0 * w` SUBST1_TAC THEN
  UNDISCH_THEN `c0 = lam0 / (&2 * F0 * N1)` SUBST1_TAC THEN
  CONJ_TAC THENL
   [UNDISCH_TAC `w pow 2 = &1 + s pow 2` THEN
    MAP_EVERY UNDISCH_TAC [`~(Bs = &0)`; `~(w = &0)`; `~(F0 = &0)`; `~(N1 = &0)`;
                           `~(&1 + s pow 2 = &0)`] THEN
    CONV_TAC REAL_FIELD;
    SUBGOAL_THEN `--(Bs * (N1 * (&2 * F0 + g1) - --N2 * g2)) = --(Bs * (&2 * F0 * N1 + nn))`
    SUBST1_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `w pow 2 = &1 + s pow 2` THEN
    UNDISCH_TAC `lam0 pow 2 = --(&2 * F0 * N1) * (&2 * F0 * N1 + nn)` THEN
    MAP_EVERY UNDISCH_TAC [`~(Bs = &0)`; `~(w = &0)`; `~(F0 = &0)`; `~(N1 = &0)`;
                           `~(&1 + s pow 2 = &0)`] THEN
    CONV_TAC REAL_FIELD]);;

let NS_PF_PHASE_RMAT_REF = prove
 (`!c12 c21 mu lam.
     ~(mu = &0) /\ mu * c12 = lam /\ mu pow 2 * c12 = c21
     ==> ns_pf_phase_rmat (vector[vector[&0; c12]; vector[c21; &0]]:real^2^2) mu (&0) =
         (lambda i j. if i = j then (if i = 1 then &1 else --(&1)) * lam else &0)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; LAMBDA_BETA; ns_pf_phase_rmat; VECTOR_2; ARITH] THEN
  FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  UNDISCH_TAC `~(mu = &0)` THEN CONV_TAC REAL_FIELD);;

let NS_PF_PHASE_ABS5 = prove
 (`!mu a b c e f d.
     abs a <= d /\ abs b <= d /\ abs c <= d /\ abs e <= d
     ==> abs(mu * a + mu pow 2 * b + c + mu * e + f) <= (abs mu + &1) pow 2 * d + abs f`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abs(mu * a) <= abs mu * d /\ abs(mu pow 2 * b) <= abs mu pow 2 * d /\
                abs(mu * e) <= abs mu * d`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_POW] THEN REPEAT CONJ_TAC THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
    MATCH_MP_TAC REAL_POW_LE THEN REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `abs(mu * a) + abs(mu pow 2 * b) + abs c + abs(mu * e) + abs f` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `(x + &1) pow 2 * d = x pow 2 * d + &2 * x * d + d`] THEN
  ASM_REAL_ARITH_TAC);;

let NS_PF_PHASE_RMAT_PERTURB = prove
 (`!(C:real^2^2) (C0:real^2^2) mu mu1 d.
     ~(mu = &0) /\ (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> abs(C$i$j - C0$i$j) <= d)
     ==> !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
               ==> abs((ns_pf_phase_rmat C mu mu1 - ns_pf_phase_rmat C0 mu (&0))$i$j) <=
                   ((abs mu + &1) pow 2 * d + abs mu1) / (&2 * abs mu)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs((C:real^2^2)$1$1 - (C0:real^2^2)$1$1) <= d /\ abs(C$1$2 - C0$1$2) <= d /\
                abs(C$2$1 - (C0:real^2^2)$2$1) <= d /\ abs(C$2$2 - C0$2$2) <= d`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < abs mu` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 * abs mu` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `a = (C:real^2^2)$1$1 - (C0:real^2^2)$1$1` THEN
  ABBREV_TAC `b = (C:real^2^2)$1$2 - (C0:real^2^2)$1$2` THEN
  ABBREV_TAC `c = (C:real^2^2)$2$1 - (C0:real^2^2)$2$1` THEN
  ABBREV_TAC `e = (C:real^2^2)$2$2 - (C0:real^2^2)$2$2` THEN
  SUBGOAL_THEN
   `abs(mu * a + mu pow 2 * b + c + mu * e + --mu1) <= (abs mu + &1) pow 2 * d + abs(--mu1) /\
    abs(mu * a + mu pow 2 * --b + c + mu * --e + mu1) <= (abs mu + &1) pow 2 * d + abs mu1 /\
    abs(mu * a + mu pow 2 * b + --c + mu * --e + mu1) <= (abs mu + &1) pow 2 * d + abs mu1 /\
    abs(mu * a + mu pow 2 * --b + --c + mu * e + --mu1) <= (abs mu + &1) pow 2 * d + abs(--mu1)`
  MP_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_PF_PHASE_ABS5 THEN ASM_REWRITE_TAC[REAL_ABS_NEG];
    REWRITE_TAC[REAL_ABS_NEG] THEN STRIP_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 DISJ_CASES_TAC DISJ_CASES_TAC) THEN
  ASM_REWRITE_TAC[MATRIX_SUB_COMPONENT; ns_pf_phase_rmat; VECTOR_2] THEN
  REWRITE_TAC[real_div; GSYM REAL_SUB_RDISTRIB] THEN
  REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_INV; REAL_ABS_NUM] THEN
  REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN
  FIRST [MATCH_MP_TAC(REAL_ARITH `!x y B. x = y /\ abs y <= B ==> abs x <= B`) THEN
         EXISTS_TAC `mu * a + mu pow 2 * b + c + mu * e + --mu1` THEN
         ASM_REWRITE_TAC[] THEN EXPAND_TAC "a" THEN EXPAND_TAC "b" THEN EXPAND_TAC "c" THEN
         EXPAND_TAC "e" THEN REAL_ARITH_TAC;
         MATCH_MP_TAC(REAL_ARITH `!x y B. x = y /\ abs y <= B ==> abs x <= B`) THEN
         EXISTS_TAC `mu * a + mu pow 2 * --b + c + mu * --e + mu1` THEN
         ASM_REWRITE_TAC[] THEN EXPAND_TAC "a" THEN EXPAND_TAC "b" THEN EXPAND_TAC "c" THEN
         EXPAND_TAC "e" THEN REAL_ARITH_TAC;
         MATCH_MP_TAC(REAL_ARITH `!x y B. x = y /\ abs y <= B ==> abs x <= B`) THEN
         EXISTS_TAC `mu * a + mu pow 2 * b + --c + mu * --e + mu1` THEN
         ASM_REWRITE_TAC[] THEN EXPAND_TAC "a" THEN EXPAND_TAC "b" THEN EXPAND_TAC "c" THEN
         EXPAND_TAC "e" THEN REAL_ARITH_TAC;
         MATCH_MP_TAC(REAL_ARITH `!x y B. x = y /\ abs y <= B ==> abs x <= B`) THEN
         EXISTS_TAC `mu * a + mu pow 2 * --b + --c + mu * e + --mu1` THEN
         ASM_REWRITE_TAC[] THEN EXPAND_TAC "a" THEN EXPAND_TAC "b" THEN EXPAND_TAC "c" THEN
         EXPAND_TAC "e" THEN REAL_ARITH_TAC]);;

let NS_PF_PHASE_ABS_MUL_LE = prove
 (`!x y A B. abs x <= A /\ abs y <= B ==> abs(x * y) <= A * B`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_MUL] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS]);;

let NS_PF_PHASE_ABS_DIV_LE = prove
 (`!x y A t. abs x <= A /\ &0 < t /\ t <= y ==> abs(x / y) <= A / t`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < y` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < y ==> abs y = y`] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `A / y` THEN CONJ_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_DIV2_EQ]; ALL_TAC] THEN
  REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
   [ASM_MESON_TAC[REAL_ABS_POS; REAL_LE_TRANS]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[]);;

let NS_PF_PHASE_ABS_MUL_DIFF = prove
 (`!x y x0 y0. abs(x * y - x0 * y0) <= abs(x - x0) * abs y + abs x0 * abs(y - y0)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[GSYM REAL_ABS_MUL] THEN
  MATCH_MP_TAC(REAL_ARITH `z = a + b ==> abs z <= abs a + abs b`) THEN REAL_ARITH_TAC);;

let NS_PF_PHASE_ABS_MUL_DIFF_LE = prove
 (`!x y x0 y0 d A B.
     abs(x - x0) <= d /\ abs y <= A /\ abs x0 <= B /\ abs(y - y0) <= d
     ==> abs(x * y - x0 * y0) <= (A + B) * d`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`x:real`; `y:real`; `x0:real`; `y0:real`] NS_PF_PHASE_ABS_MUL_DIFF) THEN
  MP_TAC(SPECL [`x - x0`; `y:real`; `d:real`; `A:real`] NS_PF_PHASE_ABS_MUL_LE) THEN
  MP_TAC(SPECL [`x0:real`; `y - y0`; `B:real`; `d:real`] NS_PF_PHASE_ABS_MUL_LE) THEN
  ASM_REWRITE_TAC[REAL_ABS_MUL] THEN REAL_ARITH_TAC);;

let NS_PF_PHASE_CORE21_BOUND = prove
 (`!n1 n2 n3 r2 r3 m2 m3 ka ga ka0 ga0 P M d t0.
     abs n1 <= P /\ abs n2 <= P /\ abs n3 <= P /\ abs r2 <= P /\ abs r3 <= P /\
     abs(n2 - r2) <= d /\ abs(n3 - r3) <= d /\ abs m2 <= d /\ abs m3 <= d /\
     abs(ka - ka0) <= d /\ abs(ga - ga0) <= d /\ abs ka <= M /\ abs ga <= M /\
     &0 < t0 /\ t0 <= n2 pow 2 + n3 pow 2
     ==> abs((--(n3 * ka - n2 * ga) + n1 * (m2 * n3 - m3 * n2) / (n2 pow 2 + n3 pow 2)) -
             --(r3 * ka0 - r2 * ga0))
         <= (&2 * (M + P) + &2 * P * P / t0) * d`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abs(n3 * ka - r3 * ka0) <= (M + P) * d /\ abs(n2 * ga - r2 * ga0) <= (M + P) * d`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_PF_PHASE_ABS_MUL_DIFF_LE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(n1 * (m2 * n3 - m3 * n2)) <= P * (&2 * P * d)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PHASE_ABS_MUL_LE THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPECL [`m2:real`; `n3:real`; `d:real`; `P:real`] NS_PF_PHASE_ABS_MUL_LE) THEN
    MP_TAC(SPECL [`m3:real`; `n2:real`; `d:real`; `P:real`] NS_PF_PHASE_ABS_MUL_LE) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`n1 * (m2 * n3 - m3 * n2)`; `n2 pow 2 + n3 pow 2`; `P * (&2 * P * d)`; `t0:real`]
         NS_PF_PHASE_ABS_DIV_LE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `P * (&2 * P * d) / t0 = (&2 * P * P / t0) * d` SUBST1_TAC THENL
   [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let NS_PF_PHASE_CORE22_BOUND = prove
 (`!n2 n3 m2 m3 P d t0.
     abs n2 <= P /\ abs n3 <= P /\ abs m2 <= d /\ abs m3 <= d /\
     &0 < t0 /\ t0 <= n2 pow 2 + n3 pow 2
     ==> abs(--(n2 * m2 + n3 * m3) / (n2 pow 2 + n3 pow 2)) <= (&2 * P / t0) * d`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `abs(--(n2 * m2 + n3 * m3)) <= &2 * P * d` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_NEG] THEN
    MP_TAC(SPECL [`n2:real`; `m2:real`; `P:real`; `d:real`] NS_PF_PHASE_ABS_MUL_LE) THEN
    MP_TAC(SPECL [`n3:real`; `m3:real`; `P:real`; `d:real`] NS_PF_PHASE_ABS_MUL_LE) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`--(n2 * m2 + n3 * m3)`; `n2 pow 2 + n3 pow 2`; `&2 * P * d`; `t0:real`]
         NS_PF_PHASE_ABS_DIV_LE) THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;
let NS_PF_PHASE_CORE11_BOUND = prove
 (`!n1 n2 n3 r2 r3 m1 m2 m3 f ka ga f0 ka0 ga0 P M d t0.
     abs n1 <= P /\ abs n2 <= P /\ abs n3 <= P /\
     abs(n2 - r2) <= d /\ abs(n3 - r3) <= d /\ abs m1 <= d /\ abs m2 <= d /\ abs m3 <= d /\
     abs(f - f0) <= d /\ abs(ka - ka0) <= d /\ abs(ga - ga0) <= d /\
     abs f0 <= M /\ abs ka0 <= M /\ abs ga0 <= M /\
     r2 * (ka0 - &2 * f0) + r3 * ga0 = &0 /\
     &0 < t0 /\ t0 <= n2 pow 2 + n3 pow 2
     ==> abs(n1 * ((ka - &2 * f) * n2 + ga * n3) / (n1 pow 2 + n2 pow 2 + n3 pow 2) -
             n1 * m1 / (n1 pow 2 + n2 pow 2 + n3 pow 2) +
             n1 pow 2 * (m2 * n2 + m3 * n3) /
               ((n2 pow 2 + n3 pow 2) * (n1 pow 2 + n2 pow 2 + n3 pow 2)) -
             &2 * (n2 * m2 + n3 * m3) / (n2 pow 2 + n3 pow 2))
         <= (P * (&4 * P + &4 * M) / t0 + P / t0 + &2 * P pow 3 / (t0 * t0) + &4 * P / t0) * d`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `nu = n1 pow 2 + n2 pow 2 + n3 pow 2` THEN
  ABBREV_TAC `tau = n2 pow 2 + n3 pow 2` THEN
  SUBGOAL_THEN `t0 <= nu /\ t0 * t0 <= tau * nu` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `tau <= nu` ASSUME_TAC THENL
     [MP_TAC(SPEC `n1:real` REAL_LE_POW_2) THEN UNDISCH_TAC `n1 pow 2 + tau = nu` THEN
      REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= d` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs m1` THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= P` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs n1` THEN ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((ka - &2 * f) * n2 + ga * n3) <= (&4 * P + &4 * M) * d` ASSUME_TAC THENL
   [SUBGOAL_THEN `(ka - &2 * f) * n2 + ga * n3 =
                  ((ka - &2 * f) * n2 - (ka0 - &2 * f0) * r2) + (ga * n3 - ga0 * r3)`
    SUBST1_TAC THENL [UNDISCH_TAC `r2 * (ka0 - &2 * f0) + r3 * ga0 = &0` THEN REAL_ARITH_TAC;
                      ALL_TAC] THEN
    MP_TAC(SPECL [`ka - &2 * f`; `n2:real`; `ka0 - &2 * f0`; `r2:real`] NS_PF_PHASE_ABS_MUL_DIFF) THEN
    MP_TAC(SPECL [`ga:real`; `n3:real`; `ga0:real`; `r3:real`] NS_PF_PHASE_ABS_MUL_DIFF) THEN
    SUBGOAL_THEN `abs((ka - &2 * f) - (ka0 - &2 * f0)) * abs n2 <= (&3 * d) * P /\
                  abs(ka0 - &2 * f0) * abs(n2 - r2) <= (&3 * M) * d /\
                  abs(ga - ga0) * abs n3 <= d * P /\ abs ga0 * abs(n3 - r3) <= M * d`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[REAL_ABS_POS] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(m2 * n2 + m3 * n3) <= &2 * P * d /\ abs(n2 * m2 + n3 * m3) <= &2 * P * d`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(SPECL [`m2:real`; `n2:real`; `d:real`; `P:real`] NS_PF_PHASE_ABS_MUL_LE) THEN
    MP_TAC(SPECL [`m3:real`; `n3:real`; `d:real`; `P:real`] NS_PF_PHASE_ABS_MUL_LE) THEN
    MP_TAC(SPECL [`n2:real`; `m2:real`; `P:real`; `d:real`] NS_PF_PHASE_ABS_MUL_LE) THEN
    MP_TAC(SPECL [`n3:real`; `m3:real`; `P:real`; `d:real`] NS_PF_PHASE_ABS_MUL_LE) THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(n1 * ((ka - &2 * f) * n2 + ga * n3) / nu) <= P * ((&4 * P + &4 * M) * d) / t0`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PHASE_ABS_MUL_LE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_PHASE_ABS_DIV_LE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(n1 * m1 / nu) <= P * d / t0` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PHASE_ABS_MUL_LE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_PHASE_ABS_DIV_LE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(n1 pow 2 * (m2 * n2 + m3 * n3) / (tau * nu)) <= P pow 2 * (&2 * P * d) / (t0 * t0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PHASE_ABS_MUL_LE THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_ABS_POW] THEN MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REWRITE_TAC[REAL_ABS_POS];
      MATCH_MP_TAC NS_PF_PHASE_ABS_DIV_LE THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(&2 * (n2 * m2 + n3 * m3) / tau) <= &2 * (&2 * P * d) / t0` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PHASE_ABS_MUL_LE THEN REWRITE_TAC[REAL_ABS_NUM; REAL_LE_REFL] THEN
    MATCH_MP_TAC NS_PF_PHASE_ABS_DIV_LE THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `!A B C' D. abs a <= A /\ abs b <= B /\ abs c <= C' /\ abs e <= D /\ A + B + C' + D <= X
               ==> abs(a - b + c - e) <= X`) THEN
  MAP_EVERY EXISTS_TAC [`P * ((&4 * P + &4 * M) * d) / t0`; `P * d / t0`;
                        `P pow 2 * (&2 * P * d) / (t0 * t0)`; `&2 * (&2 * P * d) / t0`] THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let NS_PF_PHASE_CORE12_BOUND = prove
 (`!n1 n2 n3 r1 r2 r3 m2 m3 f f0 P M d t0.
     abs n1 <= P /\ abs n2 <= P /\ abs n3 <= P /\ abs r1 <= P /\ abs r2 <= P /\ abs r3 <= P /\
     abs(n1 - r1) <= d /\ abs(n2 - r2) <= d /\ abs(n3 - r3) <= d /\ abs m2 <= d /\ abs m3 <= d /\
     abs(f - f0) <= d /\ abs f0 <= M /\
     &0 < t0 /\ t0 <= n2 pow 2 + n3 pow 2 /\ t0 <= r1 pow 2 + r2 pow 2 + r3 pow 2
     ==> abs((&2 * f * n3 / (n1 pow 2 + n2 pow 2 + n3 pow 2) +
              n1 * (m3 * n2 - m2 * n3) /
                ((n2 pow 2 + n3 pow 2) * (n1 pow 2 + n2 pow 2 + n3 pow 2))) -
             &2 * f0 * r3 / (r1 pow 2 + r2 pow 2 + r3 pow 2))
         <= (&2 * (&3 * P pow 3 + &9 * M * P pow 2) / (t0 * t0) + &2 * P pow 2 / (t0 * t0)) * d`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `nu = n1 pow 2 + n2 pow 2 + n3 pow 2` THEN
  ABBREV_TAC `nr = r1 pow 2 + r2 pow 2 + r3 pow 2` THEN
  ABBREV_TAC `tau = n2 pow 2 + n3 pow 2` THEN
  SUBGOAL_THEN `t0 <= nu /\ t0 * t0 <= tau * nu /\ t0 * t0 <= nu * nr` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `tau <= nu` ASSUME_TAC THENL
     [MP_TAC(SPEC `n1:real` REAL_LE_POW_2) THEN UNDISCH_TAC `n1 pow 2 + tau = nu` THEN
      REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= d /\ &0 <= P /\ &0 <= M` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THENL
     [EXISTS_TAC `abs m2`; EXISTS_TAC `abs n1`; EXISTS_TAC `abs f0`] THEN
    ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(f * n3 - f0 * r3) <= (P + M) * d` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PHASE_ABS_MUL_DIFF_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `abs nr <= &3 * P pow 2` ASSUME_TAC THENL
   [EXPAND_TAC "nr" THEN
    SUBGOAL_THEN `r1 pow 2 <= P pow 2 /\ r2 pow 2 <= P pow 2 /\ r3 pow 2 <= P pow 2`
    MP_TAC THENL
     [REPEAT CONJ_TAC THEN ONCE_REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN
      ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPEC `r1:real` REAL_LE_POW_2) THEN MP_TAC(SPEC `r2:real` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `r3:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(nr - nu) <= &6 * P * d` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["nr"; "nu"; "tau"] THEN
    SUBGOAL_THEN `!x y. abs x <= P /\ abs y <= P /\ abs(y - x) <= d
                        ==> abs(x pow 2 - y pow 2) <= (&2 * P) * d`
    ASSUME_TAC THENL
     [REPEAT STRIP_TAC THEN
      SUBGOAL_THEN `x pow 2 - y pow 2 = (x + y) * (x - y)` SUBST1_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC NS_PF_PHASE_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `abs(r1 pow 2 - n1 pow 2) <= (&2 * P) * d /\ abs(r2 pow 2 - n2 pow 2) <= (&2 * P) * d /\
                  abs(r3 pow 2 - n3 pow 2) <= (&2 * P) * d`
    MP_TAC THENL
     [REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(f * n3 * nr - f0 * r3 * nu) <= (&3 * P pow 3 + &9 * M * P pow 2) * d`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `f * n3 * nr - f0 * r3 * nu = (f * n3 - f0 * r3) * nr + (f0 * r3) * (nr - nu)`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MP_TAC(SPECL [`f * n3 - f0 * r3`; `nr:real`; `(P + M) * d`; `&3 * P pow 2`]
           NS_PF_PHASE_ABS_MUL_LE) THEN
    MP_TAC(SPECL [`f0 * r3`; `nr - nu`; `M * P`; `&6 * P * d`] NS_PF_PHASE_ABS_MUL_LE) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `abs(f0 * r3) <= M * P` (fun th -> REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC NS_PF_PHASE_ABS_MUL_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < nu /\ &0 < nr /\ &0 < tau` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&2 * f * n3 / nu - &2 * f0 * r3 / nr = &2 * (f * n3 * nr - f0 * r3 * nu) / (nu * nr)`
  ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < nu` THEN UNDISCH_TAC `&0 < nr` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `abs(&2 * (f * n3 * nr - f0 * r3 * nu) / (nu * nr)) <=
                &2 * ((&3 * P pow 3 + &9 * M * P pow 2) * d) / (t0 * t0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PHASE_ABS_MUL_LE THEN REWRITE_TAC[REAL_ABS_NUM; REAL_LE_REFL] THEN
    MATCH_MP_TAC NS_PF_PHASE_ABS_DIV_LE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(n1 * (m3 * n2 - m2 * n3) / (tau * nu)) <= P * (&2 * P * d) / (t0 * t0)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PHASE_ABS_MUL_LE THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_PF_PHASE_ABS_DIV_LE THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [MP_TAC(SPECL [`m3:real`; `n2:real`; `d:real`; `P:real`] NS_PF_PHASE_ABS_MUL_LE) THEN
      MP_TAC(SPECL [`m2:real`; `n3:real`; `d:real`; `P:real`] NS_PF_PHASE_ABS_MUL_LE) THEN
      ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  MATCH_MP_TAC(REAL_ARITH
   `!A B z. (x - y = z) /\ abs z <= A /\ abs w <= B /\ A + B <= X ==> abs((x + w) - y) <= X`) THEN
  MAP_EVERY EXISTS_TAC [`&2 * ((&3 * P pow 3 + &9 * M * P pow 2) * d) / (t0 * t0)`;
                        `P * (&2 * P * d) / (t0 * t0)`] THEN
  EXISTS_TAC `&2 * (f * n3 * nr - f0 * r3 * nu) / (nu * nr)` THEN
  ASM_REWRITE_TAC[] THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let NS_PF_PHASE_DOT3_POW = prove
 (`!n:real^3. n dot n = n$1 pow 2 + n$2 pow 2 + n$3 pow 2`,
  REWRITE_TAC[DOT_3] THEN REAL_ARITH_TAC);;

(* Nonnegativity of sums, products, quotients and powers of nonnegative atoms. *)
let NS_PF_PHASE_NONNEG_TAC =
  REPEAT((MATCH_MP_TAC REAL_LE_ADD ORELSE MATCH_MP_TAC REAL_LE_MUL ORELSE
          MATCH_MP_TAC REAL_LE_DIV ORELSE MATCH_MP_TAC REAL_POW_LE) THEN TRY CONJ_TAC) THEN
  ASM_REAL_ARITH_TAC;;

let NS_PF_PHASE_CORE_PERTURB = prove
 (`!M t0. &0 < t0 /\ &0 <= M
     ==> ?L. &0 <= L /\
       !Bs s K1 K2 f0 ka0 ga0 (n:real^3) (m:real^3) f ka ga d.
         &0 < Bs /\ Bs <= M /\ abs s <= M /\ K1 pow 2 + K2 pow 2 = &1 /\
         abs f0 <= M /\ abs ka0 <= M /\ abs ga0 <= M /\
         K1 * (ka0 - &2 * f0) + K2 * ga0 = &0 /\
         t0 <= ns_pf_phase_tau n /\ t0 <= Bs pow 2 /\ &0 <= d /\ d <= &1 /\
         abs(n$1 - Bs * s) <= d /\ abs(n$2 - Bs * K1) <= d /\ abs(n$3 - Bs * K2) <= d /\
         abs(m$1) <= d /\ abs(m$2) <= d /\ abs(m$3) <= d /\
         abs(f - f0) <= d /\ abs(ka - ka0) <= d /\ abs(ga - ga0) <= d
         ==> !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                   ==> abs(ns_pf_phase_core n m f ka ga$i$j -
                           (vector[vector[&0; &2 * f0 * K2 / (Bs * (&1 + s pow 2))];
                                   vector[--(Bs * (K2 * ka0 - K1 * ga0)); &0]]:real^2^2)$i$j)
                       <= L * d`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `P = M pow 2 + M + &1` THEN
  EXISTS_TAC
   `(P * (&4 * P + &4 * M) / t0 + P / t0 + &2 * P pow 3 / (t0 * t0) + &4 * P / t0) +
    (&2 * (&3 * P pow 3 + &9 * M * P pow 2) / (t0 * t0) + &2 * P pow 2 / (t0 * t0)) +
    (&2 * ((M + &1) + P) + &2 * P * P / t0) + (&2 * P / t0)` THEN
  SUBGOAL_THEN `&0 <= P` ASSUME_TAC THENL
   [EXPAND_TAC "P" THEN MP_TAC(SPEC `M:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= P * (&4 * P + &4 * M) / t0 + P / t0 + &2 * P pow 3 / (t0 * t0) + &4 * P / t0 /\
                &0 <= &2 * (&3 * P pow 3 + &9 * M * P pow 2) / (t0 * t0) + &2 * P pow 2 / (t0 * t0) /\
                &0 <= &2 * ((M + &1) + P) + &2 * P * P / t0 /\ &0 <= &2 * P / t0`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN NS_PF_PHASE_NONNEG_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs K1 <= &1 /\ abs K2 <= &1` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN ONCE_REWRITE_TAC[GSYM REAL_ABS_1] THEN
    ONCE_REWRITE_TAC[REAL_LE_SQUARE_ABS] THEN
    MP_TAC(SPEC `K1:real` REAL_LE_POW_2) THEN MP_TAC(SPEC `K2:real` REAL_LE_POW_2) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(Bs * s) <= P /\ abs(Bs * K1) <= P /\ abs(Bs * K2) <= P /\
                abs(Bs * s) + &1 <= P /\ abs(Bs * K1) + &1 <= P /\ abs(Bs * K2) + &1 <= P`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `abs(Bs * s) <= M pow 2 /\ abs(Bs * K1) <= M /\ abs(Bs * K2) <= M`
    STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL; REAL_POW_2] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 < Bs ==> abs Bs = Bs`] THEN REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
        MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
      MP_TAC(SPEC `M:real` REAL_LE_POW_2) THEN EXPAND_TAC "P" THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs((n:real^3)$1) <= P /\ abs(n$2) <= P /\ abs(n$3) <= P` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs ka <= M + &1 /\ abs ga <= M + &1` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `t0 <= (Bs * s) pow 2 + (Bs * K1) pow 2 + (Bs * K2) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `Bs pow 2` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_POW_MUL] THEN
    SUBGOAL_THEN `Bs pow 2 * s pow 2 + Bs pow 2 * K1 pow 2 + Bs pow 2 * K2 pow 2 =
                  Bs pow 2 + Bs pow 2 * s pow 2`
    SUBST1_TAC THENL
     [UNDISCH_TAC `K1 pow 2 + K2 pow 2 = &1` THEN CONV_TAC REAL_RING; ALL_TAC] THEN
    MATCH_MP_TAC(REAL_ARITH `&0 <= y ==> x <= x + y`) THEN
    MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 * f0 * K2 / (Bs * (&1 + s pow 2)) =
                &2 * f0 * (Bs * K2) / ((Bs * s) pow 2 + (Bs * K1) pow 2 + (Bs * K2) pow 2)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `~(Bs = &0) /\ ~(&1 + s pow 2 = &0)` STRIP_ASSUME_TAC THENL
     [MP_TAC(SPEC `s:real` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `K1 pow 2 + K2 pow 2 = &1` THEN
    UNDISCH_TAC `~(Bs = &0)` THEN UNDISCH_TAC `~(&1 + s pow 2 = &0)` THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `(Bs * K1) * (ka0 - &2 * f0) + (Bs * K2) * ga0 = &0` ASSUME_TAC THENL
   [UNDISCH_TAC `K1 * (ka0 - &2 * f0) + K2 * ga0 = &0` THEN CONV_TAC REAL_RING; ALL_TAC] THEN
  SUBGOAL_THEN `--(Bs * (K2 * ka0 - K1 * ga0)) = --((Bs * K2) * ka0 - (Bs * K1) * ga0)`
  ASSUME_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`(n:real^3)$1`; `(n:real^3)$2`; `(n:real^3)$3`; `Bs * K1`; `Bs * K2`;
                `(m:real^3)$1`; `(m:real^3)$2`; `(m:real^3)$3`; `f:real`; `ka:real`; `ga:real`;
                `f0:real`; `ka0:real`; `ga0:real`; `P:real`; `M:real`; `d:real`; `t0:real`]
         NS_PF_PHASE_CORE11_BOUND) THEN
  MP_TAC(SPECL [`(n:real^3)$1`; `(n:real^3)$2`; `(n:real^3)$3`; `Bs * s`; `Bs * K1`; `Bs * K2`;
                `(m:real^3)$2`; `(m:real^3)$3`; `f:real`; `f0:real`; `P:real`; `M:real`; `d:real`;
                `t0:real`] NS_PF_PHASE_CORE12_BOUND) THEN
  MP_TAC(SPECL [`(n:real^3)$1`; `(n:real^3)$2`; `(n:real^3)$3`; `Bs * K1`; `Bs * K2`;
                `(m:real^3)$2`; `(m:real^3)$3`; `ka:real`; `ga:real`; `ka0:real`; `ga0:real`;
                `P:real`; `M + &1`; `d:real`; `t0:real`] NS_PF_PHASE_CORE21_BOUND) THEN
  MP_TAC(SPECL [`(n:real^3)$2`; `(n:real^3)$3`; `(m:real^3)$2`; `(m:real^3)$3`; `P:real`;
                `d:real`; `t0:real`] NS_PF_PHASE_CORE22_BOUND) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ns_pf_phase_tau]) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `abs((n:real^3)$1 - Bs * s) <= d /\ abs((n:real^3)$2 - Bs * K1) <= d /\
                abs((n:real^3)$3 - Bs * K2) <= d /\ abs((m:real^3)$1) <= d /\
                abs((m:real^3)$2) <= d /\ abs((m:real^3)$3) <= d`
  (fun th -> REWRITE_TAC[th]) THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REPEAT DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
   [MAP_EVERY UNDISCH_TAC [`1 <= i`; `i <= 2`; `1 <= j`; `j <= 2`] THEN ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 DISJ_CASES_TAC DISJ_CASES_TAC) THEN
  ASM_REWRITE_TAC[ns_pf_phase_core; ns_pf_phase_tau; NS_PF_PHASE_DOT3_POW; VECTOR_2] THEN
  REWRITE_TAC[REAL_SUB_RZERO] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_PHASE_FRAME_ERROR = prove
 (`!M t0 m0. &0 < t0 /\ &0 <= M /\ &0 < m0
     ==> ?L. &0 <= L /\
       !Bs s K1 K2 f0 ka0 ga0 (n:real^3) (m:real^3) f ka ga d mu mu1 lam.
         &0 < Bs /\ Bs <= M /\ abs s <= M /\ K1 pow 2 + K2 pow 2 = &1 /\
         abs f0 <= M /\ abs ka0 <= M /\ abs ga0 <= M /\
         K1 * (ka0 - &2 * f0) + K2 * ga0 = &0 /\
         t0 <= ns_pf_phase_tau n /\ t0 <= Bs pow 2 /\ &0 <= d /\ d <= &1 /\
         abs(n$1 - Bs * s) <= d /\ abs(n$2 - Bs * K1) <= d /\ abs(n$3 - Bs * K2) <= d /\
         abs(m$1) <= d /\ abs(m$2) <= d /\ abs(m$3) <= d /\
         abs(f - f0) <= d /\ abs(ka - ka0) <= d /\ abs(ga - ga0) <= d /\
         m0 <= abs mu /\ abs mu <= M /\
         mu * (&2 * f0 * K2 / (Bs * (&1 + s pow 2))) = lam /\
         mu pow 2 * (&2 * f0 * K2 / (Bs * (&1 + s pow 2))) = --(Bs * (K2 * ka0 - K1 * ga0))
         ==> !i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2
                   ==> abs((ns_pf_phase_bl n mu **
                            (ns_Amat (ns_pf_phase_kmat f ka ga) n m ** ns_pf_phase_bf n mu -
                             ns_pf_phase_bfd n m mu mu1) -
                            (lambda i j. if i = j then (if i = 1 then &1 else --(&1)) * lam
                                         else &0))$i$j)
                       <= L * (d + abs mu1)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`M:real`; `t0:real`] NS_PF_PHASE_CORE_PERTURB) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `L0:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `((M + &1) pow 2 * L0 + &1) / (&2 * m0)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC REAL_LE_MUL THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`Bs:real`; `s:real`; `K1:real`; `K2:real`; `f0:real`; `ka0:real`;
                                `ga0:real`; `n:real^3`; `m:real^3`; `f:real`; `ka:real`;
                                `ga:real`; `d:real`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `~(ns_pf_phase_tau n = &0) /\ ~(mu = &0) /\ ~((n:real^3) dot n = &0)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ns_pf_phase_tau n <= (n:real^3) dot n` ASSUME_TAC THENL
     [REWRITE_TAC[ns_pf_phase_tau; NS_PF_PHASE_DOT3_POW] THEN
      MP_TAC(SPEC `(n:real^3)$1` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(lambda i j. if i = j then (if i = 1 then &1 else --(&1)) * lam else &0):real^2^2 =
    ns_pf_phase_rmat (vector[vector[&0; &2 * f0 * K2 / (Bs * (&1 + s pow 2))];
                             vector[--(Bs * (K2 * ka0 - K1 * ga0)); &0]]:real^2^2) mu (&0)`
  SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC NS_PF_PHASE_RMAT_REF THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`n:real^3`; `m:real^3`; `f:real`; `ka:real`; `ga:real`; `mu:real`; `mu1:real`]
         NS_PF_PHASE_RMAT_EQ) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_pf_phase_core n m f ka ga`;
                 `vector[vector[&0; &2 * f0 * K2 / (Bs * (&1 + s pow 2))];
                         vector[--(Bs * (K2 * ka0 - K1 * ga0)); &0]]:real^2^2`;
                 `mu:real`; `mu1:real`; `L0 * d`] NS_PF_PHASE_RMAT_PERTURB) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`i:num`; `j:num`]) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC(REAL_ARITH `y <= z ==> x <= y ==> x <= z`) THEN
  SUBGOAL_THEN `&0 < &2 * abs mu /\ &0 < &2 * m0` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(abs mu + &1) pow 2 <= (M + &1) pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (M + &1) pow 2 /\ &0 <= abs mu1` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_POS] THEN MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(abs mu + &1) pow 2 * L0 * d + abs mu1 <= ((M + &1) pow 2 * L0 + &1) * (d + abs mu1)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(abs mu + &1) pow 2 * L0 * d <= (M + &1) pow 2 * L0 * d /\
                  &0 <= (M + &1) pow 2 * L0 * abs mu1`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (abs mu + &1) pow 2 * L0 * d + abs mu1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_ADD THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `((abs mu + &1) pow 2 * L0 * d + abs mu1) / (&2 * m0)` THEN CONJ_TAC THENL
   [REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[real_div] THEN
  ONCE_REWRITE_TAC[REAL_ARITH `(a * b) * c = (a * c) * b:real`] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM real_div] THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC]);;

let NS_PF_PHASE_FORALL_IJ = prove
 (`(!P. (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 2 ==> P i j) <=>
        P 1 1 /\ P 1 2 /\ P 2 1 /\ P 2 2) /\
   (!P. (!i j. 1 <= i /\ i <= 2 /\ 1 <= j /\ j <= 3 ==> P i j) <=>
        P 1 1 /\ P 1 2 /\ P 1 3 /\ P 2 1 /\ P 2 2 /\ P 2 3) /\
   (!P. (!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 2 ==> P i j) <=>
        P 1 1 /\ P 1 2 /\ P 2 1 /\ P 2 2 /\ P 3 1 /\ P 3 2) /\
   (!P. (!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3 ==> P i j) <=>
        P 1 1 /\ P 1 2 /\ P 1 3 /\ P 2 1 /\ P 2 2 /\ P 2 3 /\ P 3 1 /\ P 3 2 /\ P 3 3)`,
  REPEAT CONJ_TAC THEN GEN_TAC THEN EQ_TAC THENL
   [DISCH_TAC THEN REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2)` MP_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 DISJ_CASES_TAC DISJ_CASES_TAC) THEN ASM_REWRITE_TAC[];
    DISCH_TAC THEN REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(i = 1 \/ i = 2) /\ (j = 1 \/ j = 2 \/ j = 3)` MP_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 DISJ_CASES_TAC (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(i = 1 \/ i = 2 \/ i = 3) /\ (j = 1 \/ j = 2)` MP_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC) DISJ_CASES_TAC) THEN
    ASM_REWRITE_TAC[];
    DISCH_TAC THEN REPEAT CONJ_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC;
    STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    SUBGOAL_THEN `(i = 1 \/ i = 2 \/ i = 3) /\ (j = 1 \/ j = 2 \/ j = 3)` MP_TAC THENL
     [ASM_ARITH_TAC; ALL_TAC] THEN
    DISCH_THEN(CONJUNCTS_THEN2 (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC)
                               (REPEAT_TCL DISJ_CASES_THEN ASSUME_TAC)) THEN
    ASM_REWRITE_TAC[]]);;

let NS_PF_PHASE_ABS_DIV_LE_ABS = prove
 (`!x y A t. abs x <= A /\ &0 < t /\ t <= abs y ==> abs(x / y) <= A / t`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[REAL_ABS_DIV] THEN
  MP_TAC(SPECL [`abs x`; `abs y`; `A:real`; `t:real`] NS_PF_PHASE_ABS_DIV_LE) THEN
  ASM_REWRITE_TAC[REAL_ABS_ABS] THEN
  SUBGOAL_THEN `&0 < abs y` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ABS_ABS]);;

let NS_PF_PHASE_BL_ONORM = prove
 (`!(n:real^3) mu P t0 m0.
     abs(n$2) <= P /\ abs(n$3) <= P /\ &0 < t0 /\ t0 <= ns_pf_phase_tau n /\
     &0 < m0 /\ m0 <= abs mu
     ==> onorm(\v. ns_pf_phase_bl n mu ** v) <= &2 * &3 * (inv(&2 * t0) + P / (&2 * m0 * t0))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_pf_phase_bl n mu`; `inv(&2 * t0) + P / (&2 * m0 * t0)`]
         ONORM_LE_MATRIX_COMPONENT) THEN
  REWRITE_TAC[DIMINDEX_2; DIMINDEX_3] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `&0 <= P` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs((n:real^3)$2)` THEN
    ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 * m0 * t0 <= abs(&2 * mu * ns_pf_phase_tau n) /\ &0 < &2 * m0 * t0`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_NUM] THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_POS] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_OF_NUM_LT; ARITH] THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(inv(&2 * ns_pf_phase_tau n)) <= inv(&2 * t0) /\
                abs((n:real^3)$3 / (&2 * mu * ns_pf_phase_tau n)) <= P / (&2 * m0 * t0) /\
                abs(--((n:real^3)$2) / (&2 * mu * ns_pf_phase_tau n)) <= P / (&2 * m0 * t0) /\
                abs(--((n:real^3)$3) / (&2 * mu * ns_pf_phase_tau n)) <= P / (&2 * m0 * t0) /\
                abs((n:real^3)$2 / (&2 * mu * ns_pf_phase_tau n)) <= P / (&2 * m0 * t0)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [REWRITE_TAC[REAL_ABS_INV] THEN MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
      ALL_TAC; ALL_TAC; ALL_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_PHASE_ABS_DIV_LE_ABS THEN ASM_REWRITE_TAC[REAL_ABS_NEG];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= inv(&2 * t0) /\ &0 <= P / (&2 * m0 * t0)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_INV THEN ASM_REAL_ARITH_TAC;
                    MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[NS_PF_PHASE_FORALL_IJ; ns_pf_phase_bl; VECTOR_2; VECTOR_3] THEN
  REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC);;

let NS_PF_PHASE_BF_ONORM = prove
 (`!(n:real^3) mu P M.
     abs(n$1) <= P /\ abs(n$2) <= P /\ abs(n$3) <= P /\ abs mu <= M
     ==> onorm(\v. ns_pf_phase_bf n mu ** v) <= &3 * &2 * (&2 * P pow 2 + P * P + M * P)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_pf_phase_bf n mu`; `&2 * P pow 2 + P * P + M * P`]
         ONORM_LE_MATRIX_COMPONENT) THEN
  REWRITE_TAC[DIMINDEX_2; DIMINDEX_3] THEN DISCH_THEN MATCH_MP_TAC THEN
  SUBGOAL_THEN `&0 <= P /\ &0 <= M` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THENL
     [EXISTS_TAC `abs((n:real^3)$2)`; EXISTS_TAC `abs mu`] THEN
    ASM_REWRITE_TAC[REAL_ABS_POS];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_pf_phase_tau n) <= &2 * P pow 2 /\
                abs((n:real^3)$1 * n$2) <= P * P /\ abs((n:real^3)$1 * n$3) <= P * P /\
                abs(mu * (n:real^3)$2) <= M * P /\ abs(mu * (n:real^3)$3) <= M * P /\
                &0 <= P pow 2 /\ &0 <= P * P /\ &0 <= M * P`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN
    TRY(MATCH_MP_TAC NS_PF_PHASE_ABS_MUL_LE THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY(MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    TRY(MATCH_MP_TAC REAL_POW_LE THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    REWRITE_TAC[ns_pf_phase_tau] THEN
    SUBGOAL_THEN `(n:real^3)$2 pow 2 <= P pow 2 /\ (n:real^3)$3 pow 2 <= P pow 2` MP_TAC THENL
     [CONJ_TAC THEN ONCE_REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN ASM_REAL_ARITH_TAC;
      MP_TAC(SPEC `(n:real^3)$2` REAL_LE_POW_2) THEN MP_TAC(SPEC `(n:real^3)$3` REAL_LE_POW_2) THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[NS_PF_PHASE_FORALL_IJ; ns_pf_phase_bf; VECTOR_2; VECTOR_3] THEN
  REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC);;

print_string "NS_PF_PHASE_F1_LOADED\n";;

(* ========================================================================= *)
(* Fragment f2: band scalars.  Q = 2^-n, eps = Q^h, the carrier k =         *)
(* ceil(eps^(-1/2)) with 1 <= eps k^2 <= 4 and 1/k <= eps^(1/2), the        *)
(* rounding ns_rnz (nearest nonzero integer), the angular frequency k p in  *)
(* Z \ {0}, the torus levels (ilev, clev <= ilev, cband ~ 1/S, Ls ~ S) and  *)
(* "polynomial times exponential" thresholds.                                *)
(* ========================================================================= *)

let NS_PF_PHASE_BQ = prove
 (`!n. &0 < ns_bQ n /\ ns_bQ n <= &1`,
  GEN_TAC THEN REWRITE_TAC[ns_bQ] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_INV THEN MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_INV_LE_1 THEN MATCH_MP_TAC REAL_POW_LE_1 THEN REAL_ARITH_TAC]);;

let NS_PF_PHASE_BEPS = prove
 (`!h n. &0 < h ==> &0 < ns_beps h n /\ ns_beps h n <= &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_beps] THEN
  MP_TAC(SPEC `n:num` NS_PF_PHASE_BQ) THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC RPOW_1_LE THEN ASM_REAL_ARITH_TAC]);;

(* y = eps^(-1/2) satisfies 1 <= y and eps * y^2 = 1.                         *)
let NS_PF_PHASE_EPS_ROOT = prove
 (`!h n. &0 < h
         ==> &1 <= ns_beps h n rpow (--(&1 / &2)) /\
             ns_beps h n * (ns_beps h n rpow (--(&1 / &2))) pow 2 = &1 /\
             ns_beps h n rpow (&1 / &2) * ns_beps h n rpow (--(&1 / &2)) = &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_PHASE_BEPS) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ns_beps h n`, `e:real`) THEN GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[RPOW_NEG] THEN
  SUBGOAL_THEN `&0 < e rpow (&1 / &2) /\ e rpow (&1 / &2) <= &1` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[];
                    MATCH_MP_TAC RPOW_1_LE THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(e rpow (&1 / &2)) pow 2 = e` ASSUME_TAC THENL
   [ASM_SIMP_TAC[RPOW_SQRT; REAL_LT_IMP_LE; SQRT_POW_2]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_INV_1_LE THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[REAL_POW_INV] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_MUL_RINV THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_MUL_RINV THEN ASM_REAL_ARITH_TAC]);;

let NS_PF_PHASE_KFREQ = prove
 (`!h n. &0 < h
         ==> integer(ns_kfreq h n) /\ &1 <= ns_kfreq h n /\
             ns_beps h n rpow (--(&1 / &2)) <= ns_kfreq h n /\
             ns_kfreq h n < ns_beps h n rpow (--(&1 / &2)) + &1`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_kfreq] THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_PHASE_EPS_ROOT) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ns_beps h n rpow (--(&1 / &2))`, `y:real`) THEN GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPEC `--y` FLOOR) THEN STRIP_TAC THEN
  ASM_SIMP_TAC[INTEGER_NEG] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_PHASE_EPS_K2 = prove
 (`!h n. &0 < h
         ==> &1 <= ns_beps h n * ns_kfreq h n pow 2 /\ ns_beps h n * ns_kfreq h n pow 2 <= &4`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_PHASE_EPS_ROOT) THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_PHASE_KFREQ) THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_PHASE_BEPS) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ns_kfreq h n`, `k:real`) THEN
  SPEC_TAC(`ns_beps h n rpow (--(&1 / &2))`, `y:real`) THEN
  SPEC_TAC(`ns_beps h n rpow (&1 / &2)`, `z:real`) THEN
  SPEC_TAC(`ns_beps h n`, `e:real`) THEN REPEAT GEN_TAC THEN
  REPEAT STRIP_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `e * y pow 2` THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `e * (&2 * y) pow 2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_POW_MUL] THEN
      UNDISCH_TAC `e * y pow 2 = &1` THEN REAL_ARITH_TAC]]);;

let NS_PF_PHASE_INV_K = prove
 (`!h n. &0 < h ==> inv(ns_kfreq h n) <= ns_beps h n rpow (&1 / &2)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_PHASE_EPS_ROOT) THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_PHASE_KFREQ) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ns_kfreq h n`, `k:real`) THEN
  SPEC_TAC(`ns_beps h n rpow (--(&1 / &2))`, `y:real`) THEN
  SPEC_TAC(`ns_beps h n rpow (&1 / &2)`, `z:real`) THEN REPEAT GEN_TAC THEN
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `z = inv y` SUBST1_TAC THENL
   [MATCH_MP_TAC REAL_EQ_LCANCEL_IMP THEN EXISTS_TAC `y:real` THEN
    SUBGOAL_THEN `~(y = &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_MUL_RINV] THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC]);;

let NS_PF_PHASE_RNZ = prove
 (`!y. integer(ns_rnz y) /\ ~(ns_rnz y = &0) /\ abs(ns_rnz y - y) <= &1`,
  GEN_TAC THEN REWRITE_TAC[ns_rnz] THEN MP_TAC(SPEC `y + &1 / &2` FLOOR) THEN STRIP_TAC THEN
  COND_CASES_TAC THENL
   [COND_CASES_TAC THEN REWRITE_TAC[INTEGER_CLOSED; INTEGER_NEG] THEN
    ASM_REAL_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC]);;

(* k p is a nonzero integer, and p is within 1/k of x0$1 * ptil$1.          *)
let NS_PF_PHASE_LP = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab.
     &0 < ns69_h c
     ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g us lab) /\
         ~(ns_lp c g us lab = &0) /\
         abs(ns_lp c g us lab - (ns69g_x0 g lab)$1 * ns_lptil c g us lab$1)
           <= inv(ns_kfreq (ns69_h c) (ns_lband lab))`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN REWRITE_TAC[ns_lp] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_PHASE_KFREQ) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`ns_kfreq (ns69_h c) (ns_lband lab)`, `k:real`) THEN GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(k = &0) /\ &0 < k` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `k * (ns69g_x0 g lab)$1 * ns_lptil c g us lab$1` NS_PF_PHASE_RNZ) THEN
  SPEC_TAC(`ns_rnz(k * (ns69g_x0 g lab)$1 * ns_lptil c g us lab$1)`, `r:real`) THEN
  SPEC_TAC(`(ns69g_x0 g lab)$1 * ns_lptil c g us lab$1`, `pt:real`) THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[REAL_DIV_LMUL; REAL_DIV_EQ_0] THEN
  SUBGOAL_THEN `r / k - pt = (r - k * pt) / k` SUBST1_TAC THENL
   [UNDISCH_TAC `~(k = &0)` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_DIV] THEN ASM_SIMP_TAC[REAL_ARITH `&0 < k ==> abs k = k`] THEN
  REWRITE_TAC[real_div] THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE]);;

(* Copied from ns_pf_labels.ml (NS_PF_LABELS_BQ_RPOW ... _ILEV), renamed;    *)
(* that file is not loaded here.                                             *)
let NS_PF_PHASE_BQ_RPOW = prove
 (`!h n. ns_bQ n rpow (--(&1 + h)) = (&2 rpow (&1 + h)) pow n`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_bQ; RPOW_INV; RPOW_NEG; REAL_INV_INV] THEN
  REWRITE_TAC[GSYM RPOW_POW] THEN
  SIMP_TAC[RPOW_RPOW; REAL_POS] THEN REWRITE_TAC[REAL_MUL_SYM]);;

let NS_PF_PHASE_GAMMA_BOUNDS = prove
 (`!h. &0 <= h /\ h <= &1 ==> &2 <= &2 rpow (&1 + h) /\ &2 rpow (&1 + h) <= &4`,
  GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 rpow &1` THEN CONJ_TAC THENL
     [REWRITE_TAC[RPOW_POW; REAL_POW_1; REAL_LE_REFL];
      MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 rpow &2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[RPOW_POW] THEN REAL_ARITH_TAC]]);;

let NS_PF_PHASE_TG = prove
 (`&4 <= ns_Tg /\ &1 < ns_Tg`,
  REWRITE_TAC[ns_Tg] THEN MP_TAC(SPEC `&2` SQRT_POS_LE) THEN REAL_ARITH_TAC);;

let NS_PF_PHASE_SQ_LE_2POW = prove
 (`!n. 4 <= n ==> n EXP 2 <= 2 EXP n`,
  INDUCT_TAC THENL [ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN
  ASM_CASES_TAC `n = 3` THENL [ASM_REWRITE_TAC[] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `4 <= n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `n EXP 2 <= 2 EXP n` MP_TAC THENL [ASM_MESON_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `4 * n <= n * n` MP_TAC THENL
   [REWRITE_TAC[LE_MULT_RCANCEL] THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[EXP_2; EXP; ADD1] THEN ASM_ARITH_TAC);;

let NS_PF_PHASE_XN_GE1 = prove
 (`!h n. &0 <= h /\ h <= &1 /\ 4 <= n ==> &1 <= ns_bQ n rpow (--(&1 + h)) / ns_bS n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[NS_PF_PHASE_BQ_RPOW; ns_bS] THEN
  SUBGOAL_THEN `&0 < &n pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 pow n` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_POW; REAL_OF_NUM_LE] THEN
    MATCH_MP_TAC NS_PF_PHASE_SQ_LE_2POW THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC REAL_POW_LE2 THEN
    MP_TAC(SPEC `h:real` NS_PF_PHASE_GAMMA_BOUNDS) THEN ASM_REWRITE_TAC[] THEN
    REAL_ARITH_TAC]);;

let NS_PF_PHASE_FLOORLOG = prove
 (`!x b. &1 <= x /\ &1 < b ==> ?i. b pow i <= x /\ x < b pow (SUC i)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`b:real`; `x:real`] REAL_ARCH_POW) THEN ASM_REWRITE_TAC[] THEN
  GEN_REWRITE_TAC LAND_CONV [num_WOP] THEN
  DISCH_THEN(X_CHOOSE_THEN `k:num` STRIP_ASSUME_TAC) THEN
  DISJ_CASES_THEN2 SUBST_ALL_TAC (X_CHOOSE_THEN `i:num` SUBST_ALL_TAC)
    (SPEC `k:num` num_CASES) THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[real_pow]) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `i:num` THEN ASM_REWRITE_TAC[GSYM REAL_NOT_LT] THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC);;

let NS_PF_PHASE_ILEV = prove
 (`!h n. &0 <= h /\ h <= &1 /\ 4 <= n
     ==> ns_Tg pow (ns_ilev h n) <= ns_bQ n rpow (--(&1 + h)) / ns_bS n /\
         ns_bQ n rpow (--(&1 + h)) / ns_bS n < ns_Tg pow (SUC (ns_ilev h n))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_ilev] THEN
  CONV_TAC SELECT_CONV THEN MATCH_MP_TAC NS_PF_PHASE_FLOORLOG THEN
  ASM_SIMP_TAC[NS_PF_PHASE_XN_GE1; NS_PF_PHASE_TG]);;

(* Q^(-1-h) Q^(1+h) = 1.                                                      *)
let NS_PF_PHASE_BQ_CANCEL = prove
 (`!h n. ns_bQ n rpow (--(&1 + h)) * ns_bQ n rpow (&1 + h) = &1`,
  REPEAT GEN_TAC THEN MP_TAC(SPEC `n:num` NS_PF_PHASE_BQ) THEN STRIP_TAC THEN
  ASM_SIMP_TAC[GSYM RPOW_ADD] THEN REWRITE_TAC[REAL_ARITH `--x + x = &0`; RPOW_0]);;

(* c_i = Tg^i Q^(1+h) is in (1/(Tg S), 1/S].                                  *)
let NS_PF_PHASE_CBAND = prove
 (`!h n. &0 <= h /\ h <= &1 /\ 4 <= n
     ==> &0 < ns_cband h n /\ ns_cband h n <= inv(ns_bS n) /\
         inv(ns_Tg * ns_bS n) < ns_cband h n`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_PHASE_ILEV) THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_PHASE_BQ_CANCEL) THEN
  MP_TAC NS_PF_PHASE_TG THEN
  SUBGOAL_THEN `&0 < ns_bS n` MP_TAC THENL
   [REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
    UNDISCH_TAC `&0 <= h /\ h <= &1 /\ 4 <= n` THEN ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_bQ n rpow (&1 + h)` MP_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN REWRITE_TAC[NS_PF_PHASE_BQ]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_Tg pow (ns_ilev h n)` MP_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN MP_TAC NS_PF_PHASE_TG THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_cband; real_pow] THEN
  SPEC_TAC(`ns_bQ n rpow (&1 + h)`, `a:real`) THEN
  SPEC_TAC(`ns_bQ n rpow (--(&1 + h))`, `b:real`) THEN
  SPEC_TAC(`ns_bS n`, `S:real`) THEN SPEC_TAC(`ns_Tg pow (ns_ilev h n)`, `t:real`) THEN
  SPEC_TAC(`ns_Tg`, `Tg:real`) THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(b / S) * a = inv S` ASSUME_TAC THENL
   [SUBGOAL_THEN `~(S = &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `b * a = &1` THEN UNDISCH_TAC `~(S = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[];
    FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `inv S < Tg * (t * a)` ASSUME_TAC THENL
     [FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LT_RMUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[REAL_INV_MUL] THEN
    SUBGOAL_THEN `&0 < Tg` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `inv Tg * inv S < inv Tg * (Tg * (t * a))` MP_TAC THENL
     [MATCH_MP_TAC REAL_LT_LMUL THEN ASM_SIMP_TAC[REAL_LT_INV_EQ]; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_MUL_ASSOC; REAL_MUL_LINV; REAL_LT_IMP_NZ; REAL_MUL_LID]]);;

let NS_PF_PHASE_DIV_LE = prove
 (`!A B C D. &0 < B /\ &0 < D /\ A * D <= C * B ==> A / B <= C / D`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  SUBGOAL_THEN `C / D * B = (C * B) / D` SUBST1_TAC THENL
   [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ]);;

let NS_PF_PHASE_XN_MONO2 = prove
 (`!h k. &0 <= h /\ h <= &1 /\ 4 <= k
         ==> ns_bQ k rpow (--(&1 + h)) / ns_bS k <=
             ns_bQ (k + 2) rpow (--(&1 + h)) / ns_bS (k + 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[NS_PF_PHASE_BQ_RPOW; ns_bS; REAL_POW_ADD; GSYM REAL_OF_NUM_ADD] THEN
  MP_TAC(SPEC `h:real` NS_PF_PHASE_GAMMA_BOUNDS) THEN ASM_REWRITE_TAC[] THEN
  SPEC_TAC(`&2 rpow (&1 + h)`, `ga:real`) THEN GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&4 <= &k` MP_TAC THENL [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  SPEC_TAC(`&k`, `x:real`) THEN GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < ga pow k` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_PHASE_DIV_LE THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(x + &2) pow 2 <= ga pow 2 * x pow 2` ASSUME_TAC THENL
   [SUBGOAL_THEN `&4 <= ga pow 2 /\ &4 * x <= x * x` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [SUBGOAL_THEN `&2 pow 2 <= ga pow 2` MP_TAC THENL
         [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
        MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&4 * x pow 2` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_POW_2] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]];
    ALL_TAC] THEN
  SUBGOAL_THEN `ga pow k * (x + &2) pow 2 <= ga pow k * ga pow 2 * x pow 2` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE]; REAL_ARITH_TAC]);;

let NS_PF_PHASE_CLEV_LE = prove
 (`!h n. &0 <= h /\ h <= &1 /\ 6 <= n ==> ns_clev h n <= ns_ilev h n`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_clev] THEN
  MP_TAC(SPECL [`h:real`; `n - 2`] NS_PF_PHASE_ILEV) THEN
  MP_TAC(SPECL [`h:real`; `n:num`] NS_PF_PHASE_ILEV) THEN
  MP_TAC(SPECL [`h:real`; `n - 2`] NS_PF_PHASE_XN_MONO2) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `4 <= n - 2 /\ 4 <= n /\ n - 2 + 2 = n` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  REWRITE_TAC[GSYM LT_SUC_LE] THEN
  SUBGOAL_THEN `ns_Tg pow (ns_ilev h (n - 2)) < ns_Tg pow (SUC(ns_ilev h n))` MP_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ONCE_REWRITE_TAC[GSYM CONTRAPOS_THM] THEN REWRITE_TAC[NOT_LT; REAL_NOT_LT] THEN
  DISCH_TAC THEN MATCH_MP_TAC REAL_POW_MONO THEN
  ASM_REWRITE_TAC[] THEN MP_TAC NS_PF_PHASE_TG THEN REAL_ARITH_TAC);;

let NS_PF_PHASE_CFAC_CBAND = prove
 (`!h n. ns_clev h n <= ns_ilev h n
         ==> ns_cfac h n * ns_Tg pow (ns_ilev h n - ns_clev h n) = ns_cband h n`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_cfac; ns_cband] THEN
  SUBGOAL_THEN `ns_Tg pow (ns_clev h n) * ns_Tg pow (ns_ilev h n - ns_clev h n) =
                ns_Tg pow (ns_ilev h n)`
  (fun th -> REWRITE_TAC[GSYM th]) THENL
   [REWRITE_TAC[GSYM REAL_POW_ADD] THEN AP_TERM_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  REAL_ARITH_TAC);;

let NS_PF_PHASE_LS = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     &0 <= ns69_h c /\ ns69_h c <= &1 /\ 4 <= ns_lband lab /\ &0 < ns69g_r0 g
     ==> &2 * ns69g_r0 g * ns_bS (ns_lband lab) <= ns_Ls c g lab /\
         ns_Ls c g lab <= &2 * ns69g_r0 g * ns_Tg * ns_bS (ns_lband lab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_Ls] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_PHASE_CBAND) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < ns_bS (ns_lband lab)` MP_TAC THENL
   [REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC NS_PF_PHASE_TG THEN UNDISCH_TAC `&0 < ns69g_r0 g` THEN
  SPEC_TAC(`ns_cband (ns69_h c) (ns_lband lab)`, `cb:real`) THEN
  SPEC_TAC(`ns_bS (ns_lband lab)`, `S:real`) THEN SPEC_TAC(`ns_Tg`, `Tg:real`) THEN
  SPEC_TAC(`ns69g_r0 g`, `r:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `&2 * r / cb = (&2 * r) * inv cb` SUBST1_TAC THENL
   [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `S <= inv cb /\ inv cb <= Tg * S` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_INV_INV] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
      ASM_REAL_ARITH_TAC;
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_INV_INV] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_INV THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]);;

(* Exponentials beat polynomials: for b > 1 and e > 0, eventually n^m <= e b^n. *)
let NS_PF_PHASE_POLY_EXP = prove
 (`!m b e. &1 < b /\ &0 < e ==> ?N. !n. N <= n ==> &n pow m <= e * b pow n`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < log b` ASSUME_TAC THENL [ASM_SIMP_TAC[LOG_POS_LT]; ALL_TAC] THEN
  MP_TAC REALLIM_LOG_OVER_N THEN REWRITE_TAC[REALLIM_SEQUENTIALLY; REAL_SUB_RZERO] THEN
  DISCH_THEN(MP_TAC o SPEC `log b / (&2 * (&m + &1))`) THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `N1:num`) THEN
  MP_TAC(SPEC `--(&2 * log e) / log b` REAL_ARCH_SIMPLE) THEN
  DISCH_THEN(X_CHOOSE_TAC `N2:num`) THEN
  EXISTS_TAC `N1 + N2 + 1` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &n` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `log(&n) <= log b / (&2 * (&m + &1)) * &n` ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < x ==> abs x = x`] THEN
    ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&m * log(&n) <= log b * &n / &2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&m * (log b / (&2 * (&m + &1)) * &n)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_POS]; ALL_TAC] THEN
    SUBGOAL_THEN `&m * (log b / (&2 * (&m + &1)) * &n) = (&m / (&m + &1)) * (log b * &n / &2)`
    SUBST1_TAC THENL
     [REWRITE_TAC[real_div] THEN
      SUBGOAL_THEN `~(&m + &1 = &0)` MP_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL
     [SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&0 < &m + &1`] THEN REAL_ARITH_TAC;
      NS_PF_PHASE_NONNEG_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `--(&2 * log e) / log b <= &n` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&N2` THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `--(log e) <= log b * &n / &2` ASSUME_TAC THENL
   [UNDISCH_TAC `--(&2 * log e) / log b <= &n` THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&n pow m = exp(&m * log(&n)) /\ e * b pow n = exp(log e + &n * log b)`
  (CONJUNCTS_THEN SUBST1_TAC) THENL
   [ASM_SIMP_TAC[GSYM LOG_POW; EXP_LOG; REAL_POW_LT; REAL_EXP_ADD] THEN
    ASM_SIMP_TAC[REAL_EXP_N; EXP_LOG; REAL_ARITH `&1 < b ==> &0 < b`];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_EXP_MONO_LE] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_PHASE_POLY_BQ = prove
 (`!m h e. &0 < h /\ &0 < e ==> ?N. !n. N <= n ==> &n pow m * ns_bQ n rpow h <= e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`m:num`; `&2 rpow h`; `e:real`] NS_PF_PHASE_POLY_EXP) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC RPOW_LT_1 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ns_bQ n rpow h = inv((&2 rpow h) pow n)` SUBST1_TAC THENL
   [REWRITE_TAC[ns_bQ; RPOW_INV; GSYM RPOW_POW] THEN
    SIMP_TAC[RPOW_RPOW; REAL_POS] THEN REWRITE_TAC[REAL_MUL_SYM];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (&2 rpow h) pow n` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN MATCH_MP_TAC RPOW_POS_LT THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ]);;
print_string "NS_PF_PHASE_F2_LOADED\n";;

(* ========================================================================= *)
(* Fragment f3: the pulse coordinate.  Coordinates in the basis (vr, vt),    *)
(* linearity of the powers of Jg (Jg vt = Tg vt), uniqueness of the          *)
(* rectangle coordinates under the slot system, local affineness of          *)
(* ns_vcoord on the open enlarged rectangle, openness of ns_orect, the       *)
(* derivative along vt (equal to 1 / cfac), smoothness of the pulse          *)
(* coordinate on {p | sndcart p IN ns_orect c g (2 r0) lab}.                 *)
(* ========================================================================= *)

let ns_pf_phase_ca = new_definition
 `ns_pf_phase_ca (w:real^2) = (w$1 - ns_bg * w$2) / (&1 + ns_bg pow 2)`;;

let ns_pf_phase_cb = new_definition
 `ns_pf_phase_cb (w:real^2) = (ns_bg * w$1 + w$2) / (&1 + ns_bg pow 2)`;;

(* Copied from ns_pf_labels.ml, renamed.                                     *)
let NS_PF_PHASE_BG = prove
 (`&0 < ns_bg /\ ns_bg < &1`,
  REWRITE_TAC[ns_bg] THEN
  MP_TAC(SPECL [`&1`; `&2`] SQRT_MONO_LT) THEN
  MP_TAC(SPECL [`&2`; `&4`] SQRT_MONO_LT) THEN
  REWRITE_TAC[SQRT_1] THEN
  SUBGOAL_THEN `sqrt(&4) = &2` SUBST1_TAC THENL
   [MATCH_MP_TAC SQRT_UNIQUE THEN CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  REAL_ARITH_TAC);;

let NS_PF_PHASE_JG_COMPONENTS = prove
 (`!y:real^2. (ns_Jg y)$1 = &3 * y$1 + y$2 /\ (ns_Jg y)$2 = y$1 + &5 * y$2`,
  REWRITE_TAC[ns_Jg; VECTOR_2]);;

let NS_PF_PHASE_JPOW_ADD = prove
 (`!i (x:real^2) y. ns_Jpow i (x + y) = ns_Jpow i x + ns_Jpow i y`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ns_Jpow] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; NS_PF_PHASE_JG_COMPONENTS;
              VECTOR_ADD_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_PF_PHASE_JPOW_CMUL = prove
 (`!i c (x:real^2). ns_Jpow i (c % x) = c % ns_Jpow i x`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ns_Jpow] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; NS_PF_PHASE_JG_COMPONENTS;
              VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_PF_PHASE_JPOW_LINEAR = prove
 (`!i. linear(ns_Jpow i)`,
  REWRITE_TAC[linear; NS_PF_PHASE_JPOW_ADD; NS_PF_PHASE_JPOW_CMUL]);;

let NS_PF_PHASE_JG_VT = prove
 (`ns_Jg ns_vt = ns_Tg % ns_vt`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; NS_PF_PHASE_JG_COMPONENTS;
              VECTOR_MUL_COMPONENT; ns_vt; ns_bg; ns_Tg; VECTOR_2] THEN
  MP_TAC(SPEC `&2` SQRT_POW_2) THEN REWRITE_TAC[REAL_POS] THEN
  CONV_TAC REAL_RING);;

let NS_PF_PHASE_JG_CMUL = prove
 (`!c (x:real^2). ns_Jg (c % x) = c % ns_Jg x`,
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; NS_PF_PHASE_JG_COMPONENTS;
              VECTOR_MUL_COMPONENT] THEN REAL_ARITH_TAC);;

let NS_PF_PHASE_JPOW_VT = prove
 (`!i. ns_Jpow i ns_vt = ns_Tg pow i % ns_vt`,
  INDUCT_TAC THEN ASM_REWRITE_TAC[ns_Jpow; real_pow; VECTOR_MUL_LID] THEN
  REWRITE_TAC[NS_PF_PHASE_JG_CMUL; NS_PF_PHASE_JG_VT; VECTOR_MUL_ASSOC; REAL_MUL_SYM]);;

(* Copied from ns_pf_labels.ml, renamed.                                     *)
let NS_PF_PHASE_JPOW_BOUND = prove
 (`!i (y:real^2) M. abs(y$1) <= M /\ abs(y$2) <= M
     ==> abs((ns_Jpow i y)$1) <= &6 pow i * M /\ abs((ns_Jpow i y)$2) <= &6 pow i * M`,
  INDUCT_TAC THENL
   [SIMP_TAC[ns_Jpow; real_pow; REAL_MUL_LID]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`y:real^2`; `M:real`]) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_Jpow; real_pow; NS_PF_PHASE_JG_COMPONENTS] THEN REAL_ARITH_TAC);;

let NS_PF_PHASE_CACB = prove
 (`!w:real^2. w = ns_pf_phase_ca w % ns_vr + ns_pf_phase_cb w % ns_vt`,
  GEN_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_ADD_COMPONENT;
                           VECTOR_MUL_COMPONENT; ns_vr; ns_vt; VECTOR_2;
                           ns_pf_phase_ca; ns_pf_phase_cb] THEN
  SUBGOAL_THEN `~(&1 + ns_bg pow 2 = &0)` MP_TAC THENL
   [MP_TAC(SPEC `ns_bg` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let NS_PF_PHASE_CACB_LINEAR = prove
 (`(!x y:real^2. ns_pf_phase_ca(x + y) = ns_pf_phase_ca x + ns_pf_phase_ca y) /\
   (!x y:real^2. ns_pf_phase_cb(x + y) = ns_pf_phase_cb x + ns_pf_phase_cb y) /\
   (!c x:real^2. ns_pf_phase_ca(c % x) = c * ns_pf_phase_ca x) /\
   (!c x:real^2. ns_pf_phase_cb(c % x) = c * ns_pf_phase_cb x) /\
   ns_pf_phase_ca ns_vt = &0 /\ ns_pf_phase_cb ns_vt = &1`,
  REWRITE_TAC[ns_pf_phase_ca; ns_pf_phase_cb; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
              ns_vt; VECTOR_2] THEN
  SUBGOAL_THEN `~(&1 + ns_bg pow 2 = &0)` MP_TAC THENL
   [MP_TAC(SPEC `ns_bg` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let NS_PF_PHASE_CACB_BOUND = prove
 (`!w:real^2. abs(ns_pf_phase_ca w) <= abs(w$1) + abs(w$2) /\
              abs(ns_pf_phase_cb w) <= abs(w$1) + abs(w$2)`,
  GEN_TAC THEN REWRITE_TAC[ns_pf_phase_ca; ns_pf_phase_cb] THEN
  MP_TAC NS_PF_PHASE_BG THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= &1 + ns_bg pow 2` ASSUME_TAC THENL
   [MP_TAC(SPEC `ns_bg` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_DIV] THEN
  SUBGOAL_THEN `abs(&1 + ns_bg pow 2) = &1 + ns_bg pow 2` SUBST1_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &1 + ns_bg pow 2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
  SUBGOAL_THEN `abs(ns_bg * (w:real^2)$2) <= abs(w$2) /\ abs(ns_bg * (w:real^2)$1) <= abs(w$1)`
  MP_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL] THEN ASM_SIMP_TAC[REAL_ARITH `&0 < b ==> abs b = b`] THEN
    CONJ_TAC THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (abs((w:real^2)$1) + abs(w$2)) * ns_bg pow 2` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

let NS_PF_PHASE_ZVEC_SUB = prove
 (`!k k':real^2. ns_zvec k /\ ns_zvec k' ==> ns_zvec(k - k')`,
  SIMP_TAC[ns_zvec; VECTOR_SUB_COMPONENT; INTEGER_CLOSED]);;

let NS_PF_PHASE_RPAIR_EQ = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H:real^2) xi et k.
     ns_slot_system c g /\ abs xi < &2 * ns69g_r0 g /\ abs et < &2 * ns69g_r0 g /\ ns_zvec k /\
     ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) H =
     ns69g_cen g lab + xi % ns_vr + et % ns_vt + k
     ==> ns_rpair c g lab H = (xi, et)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REWRITE_TAC[ns_rpair] THEN
  MATCH_MP_TAC SELECT_UNIQUE THEN
  REWRITE_TAC[FORALL_PAIR_THM; PAIR_EQ] THEN
  MAP_EVERY X_GEN_TAC [`xi':real`; `et':real`] THEN EQ_TAC THENL
   [ALL_TAC;
    DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN EXISTS_TAC `k:real^2` THEN ASM_REWRITE_TAC[]] THEN
  DISCH_THEN(X_CHOOSE_THEN `k':real^2` STRIP_ASSUME_TAC) THEN
  UNDISCH_TAC `ns_slot_system c g` THEN REWRITE_TAC[ns_slot_system] THEN
  DISCH_THEN(MP_TAC o SPECL [`xi' - xi`; `et' - et`; `k - k':real^2`] o CONJUNCT1 o CONJUNCT2) THEN
  ANTS_TAC THENL
   [RULE_ASSUM_TAC(REWRITE_RULE[FST; SND]) THEN
    REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC) THEN
    TRY(MATCH_MP_TAC NS_PF_PHASE_ZVEC_SUB THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
    UNDISCH_TAC `ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) H =
                 ns69g_cen g lab + xi % ns_vr + et % ns_vt + k` THEN
    UNDISCH_TAC `ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)) H =
                 ns69g_cen g lab + xi' % ns_vr + et' % ns_vt + k'` THEN
    DISCH_THEN SUBST1_TAC THEN CONV_TAC VECTOR_ARITH;
    REAL_ARITH_TAC]);;

let NS_PF_PHASE_ORECT_LOCAL = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H0:real^2).
     H0 IN ns_orect c g (&2 * ns69g_r0 g) lab
     ==> ?e. &0 < e /\
         !y. norm(y - H0) < e
             ==> y IN ns_orect c g (&2 * ns69g_r0 g) lab /\
                 (ns_slot_system c g
                  ==> ns_vcoord c g lab y =
                      ns_vcoord c g lab H0 +
                      ns_pf_phase_cb
                        (ns_Jpow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))
                                 (y - H0)) /
                      ns_cband (ns69_h c) (ns_lband lab))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_orect; IN_ELIM_THM] THEN
  ABBREV_TAC `d = ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)` THEN
  DISCH_THEN(X_CHOOSE_THEN `xi0:real` (X_CHOOSE_THEN `et0:real`
    (X_CHOOSE_THEN `k:real^2` STRIP_ASSUME_TAC))) THEN
  ABBREV_TAC `m = &2 * ns69g_r0 g - max (abs xi0) (abs et0)` THEN
  SUBGOAL_THEN `&0 < m` ASSUME_TAC THENL [EXPAND_TAC "m" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 * &6 pow d` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN REWRITE_TAC[REAL_OF_NUM_LT; ARITH] THEN
    MATCH_MP_TAC REAL_POW_LT THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  EXISTS_TAC `m / (&2 * &6 pow d)` THEN ASM_SIMP_TAC[REAL_LT_DIV] THEN
  X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN
  ABBREV_TAC `w = ns_Jpow d (y - H0:real^2)` THEN
  SUBGOAL_THEN `abs(ns_pf_phase_ca w) < m /\ abs(ns_pf_phase_cb w) < m` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `abs((w:real^2)$1) <= &6 pow d * norm(y - H0:real^2) /\
                  abs((w:real^2)$2) <= &6 pow d * norm(y - H0:real^2)`
    STRIP_ASSUME_TAC THENL
     [EXPAND_TAC "w" THEN MATCH_MP_TAC NS_PF_PHASE_JPOW_BOUND THEN
      REWRITE_TAC[COMPONENT_LE_NORM];
      ALL_TAC] THEN
    SUBGOAL_THEN `&2 * &6 pow d * norm(y - H0:real^2) < m` ASSUME_TAC THENL
     [UNDISCH_TAC `norm(y - H0:real^2) < m / (&2 * &6 pow d)` THEN
      ASM_SIMP_TAC[REAL_LT_RDIV_EQ] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(SPEC `w:real^2` NS_PF_PHASE_CACB_BOUND) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_Jpow d y = ns69g_cen g lab + (xi0 + ns_pf_phase_ca w) % ns_vr +
                              (et0 + ns_pf_phase_cb w) % ns_vt + k`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `y:real^2 = H0 + (y - H0)` SUBST1_TAC THENL
     [VECTOR_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[NS_PF_PHASE_JPOW_ADD] THEN ASM_REWRITE_TAC[VECTOR_ARITH `H0 + y - H0:real^2 = y`] THEN
    GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [NS_PF_PHASE_CACB] THEN VECTOR_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(xi0 + ns_pf_phase_ca w) < &2 * ns69g_r0 g /\
                abs(et0 + ns_pf_phase_cb w) < &2 * ns69g_r0 g`
  STRIP_ASSUME_TAC THENL [EXPAND_TAC "m" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [MAP_EVERY EXISTS_TAC [`xi0 + ns_pf_phase_ca w`; `et0 + ns_pf_phase_cb w`; `k:real^2`] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_TAC THEN REWRITE_TAC[ns_vcoord] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `y:real^2`;
                `xi0 + ns_pf_phase_ca w`; `et0 + ns_pf_phase_cb w`; `k:real^2`]
         NS_PF_PHASE_RPAIR_EQ) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `H0:real^2`;
                `xi0:real`; `et0:real`; `k:real^2`] NS_PF_PHASE_RPAIR_EQ) THEN
  ASM_REWRITE_TAC[] THEN REPEAT(DISCH_THEN SUBST1_TAC) THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let NS_PF_PHASE_ORECT_OPEN = prove
 (`!(c:ns69ctx) (g:ns69geo) lab. open(ns_orect c g (&2 * ns69g_r0 g) lab)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[OPEN_CONTAINS_BALL] THEN X_GEN_TAC `H0:real^2` THEN
  DISCH_THEN(MP_TAC o MATCH_MP NS_PF_PHASE_ORECT_LOCAL) THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `e:real` THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[SUBSET; IN_BALL] THEN X_GEN_TAC `y:real^2` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `y:real^2`) THEN ANTS_TAC THENL
   [ONCE_REWRITE_TAC[NORM_SUB] THEN ASM_REWRITE_TAC[GSYM dist]; SIMP_TAC[]]);;

let NS_PF_PHASE_VT_NZ = prove
 (`~(ns_vt = vec 0) /\ &0 < norm ns_vt`,
  REWRITE_TAC[NORM_POS_LT] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_2; FORALL_2; ns_vt; VECTOR_2; VEC_COMPONENT] THEN
  REAL_ARITH_TAC);;

let NS_PF_PHASE_VCOORD_VT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab (H0:real^2).
     ns_slot_system c g /\ H0 IN ns_orect c g (&2 * ns69g_r0 g) lab /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab)
     ==> ?e. &0 < e /\
             !t. abs t < e
                 ==> H0 + t % ns_vt IN ns_orect c g (&2 * ns69g_r0 g) lab /\
                     ns_vcoord c g lab (H0 + t % ns_vt) =
                     ns_vcoord c g lab H0 + t / ns_cfac (ns69_h c) (ns_lband lab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o MATCH_MP NS_PF_PHASE_ORECT_LOCAL) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `e / norm ns_vt` THEN
  ASM_SIMP_TAC[REAL_LT_DIV; NS_PF_PHASE_VT_NZ] THEN X_GEN_TAC `t:real` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `H0 + t % ns_vt`) THEN ANTS_TAC THENL
   [REWRITE_TAC[VECTOR_ARITH `(H0 + t % v) - H0:real^2 = t % v`; NORM_MUL] THEN
    UNDISCH_TAC `abs t < e / norm ns_vt` THEN
    SIMP_TAC[REAL_LT_RDIV_EQ; NS_PF_PHASE_VT_NZ];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC SUBST1_TAC) THEN
  ASM_REWRITE_TAC[VECTOR_ARITH `(H0 + t % v) - H0:real^2 = t % v`] THEN
  REWRITE_TAC[NS_PF_PHASE_JPOW_CMUL; NS_PF_PHASE_JPOW_VT; VECTOR_MUL_ASSOC;
              NS_PF_PHASE_CACB_LINEAR; REAL_MUL_RID] THEN
  AP_TERM_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_PHASE_CFAC_CBAND) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
  SUBGOAL_THEN `&0 < ns_Tg pow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LT THEN MP_TAC NS_PF_PHASE_TG THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `~(ns_cfac (ns69_h c) (ns_lband lab) = &0)` MP_TAC THENL
   [REWRITE_TAC[ns_cfac] THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC REAL_LT_MUL THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN MP_TAC NS_PF_PHASE_TG THEN REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_POS_LT THEN REWRITE_TAC[NS_PF_PHASE_BQ]];
    ALL_TAC] THEN
  UNDISCH_TAC `&0 < ns_Tg pow (ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab))` THEN
  CONV_TAC REAL_FIELD);;

let NS_PF_PHASE_OPEN_SNDCART = prove
 (`!u:real^2->bool. open u ==> open {p:real^(3,2)finite_sum | sndcart p IN u}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{p:real^(3,2)finite_sum | sndcart p IN u} = (:real^3) PCROSS u` SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_ELIM_THM; PCROSS; IN_UNIV] THEN
    MESON_TAC[PASTECART_FST_SND; FSTCART_PASTECART; SNDCART_PASTECART];
    ASM_SIMP_TAC[OPEN_PCROSS; OPEN_UNIV]]);;

let NS_PF_PHASE_SMOOTH_LINEAR = prove
 (`!s (f:real^M->real^N). open s /\ linear f ==> smooth_map_on s f`,
  SIMP_TAC[smooth_map_on; CONTINUOUSLY_DIFFERENTIABLE_LINEAR_OPEN]);;

let NS_PF_PHASE_VCOORD_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     ns_slot_system c g
     ==> smooth_map_on {p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}
                       (\p. lift(ns_vcoord c g lab (sndcart p)))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_QSCALE_SMOOTH_LOCAL THEN
  SIMP_TAC[NS_PF_PHASE_OPEN_SNDCART; NS_PF_PHASE_ORECT_OPEN] THEN
  X_GEN_TAC `p:real^(3,2)finite_sum` THEN REWRITE_TAC[IN_ELIM_THM] THEN DISCH_TAC THEN
  FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_PHASE_ORECT_LOCAL) THEN
  DISCH_THEN(X_CHOOSE_THEN `e:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `{q:real^(3,2)finite_sum | sndcart q IN ball(sndcart(p:real^(3,2)finite_sum),e)}` THEN
  SIMP_TAC[NS_PF_PHASE_OPEN_SNDCART; OPEN_BALL] THEN
  ASM_REWRITE_TAC[IN_ELIM_THM; CENTRE_IN_BALL] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_BALL] THEN X_GEN_TAC `q:real^(3,2)finite_sum` THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `sndcart(q:real^(3,2)finite_sum)`) THEN
    ANTS_TAC THENL [ONCE_REWRITE_TAC[NORM_SUB] THEN ASM_REWRITE_TAC[GSYM dist]; SIMP_TAC[]];
    ALL_TAC] THEN
  ABBREV_TAC `d = ns_ilev (ns69_h c) (ns_lband lab) - ns_clev (ns69_h c) (ns_lband lab)` THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
  EXISTS_TAC `\q:real^(3,2)finite_sum.
                lift(ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum)) -
                     ns_pf_phase_cb (ns_Jpow d (sndcart p)) / ns_cband (ns69_h c) (ns_lband lab)) +
                lift(ns_pf_phase_cb (ns_Jpow d (sndcart q)) / ns_cband (ns69_h c) (ns_lband lab))` THEN
  SIMP_TAC[NS_PF_PHASE_OPEN_SNDCART; OPEN_BALL] THEN CONJ_TAC THENL
   [X_GEN_TAC `q:real^(3,2)finite_sum` THEN REWRITE_TAC[IN_ELIM_THM; IN_BALL] THEN
    DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `sndcart(q:real^(3,2)finite_sum)`) THEN
    ANTS_TAC THENL [ONCE_REWRITE_TAC[NORM_SUB] THEN ASM_REWRITE_TAC[GSYM dist]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN DISCH_THEN(SUBST1_TAC o CONJUNCT2) THEN
    REWRITE_TAC[GSYM LIFT_ADD] THEN AP_TERM_TAC THEN
    REWRITE_TAC[VECTOR_SUB; NS_PF_PHASE_JPOW_ADD; NS_PF_PHASE_JPOW_CMUL; VECTOR_NEG_MINUS1;
                NS_PF_PHASE_CACB_LINEAR] THEN
    REWRITE_TAC[GSYM VECTOR_NEG_MINUS1; real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN
  SIMP_TAC[NS_PF_PHASE_OPEN_SNDCART; OPEN_BALL; SMOOTH_MAP_ON_CONST] THEN
  MATCH_MP_TAC NS_PF_PHASE_SMOOTH_LINEAR THEN
  SIMP_TAC[NS_PF_PHASE_OPEN_SNDCART; OPEN_BALL] THEN
  REWRITE_TAC[linear; LIFT_ADD; LIFT_CMUL; SNDCART_ADD; SNDCART_CMUL;
              NS_PF_PHASE_JPOW_ADD; NS_PF_PHASE_JPOW_CMUL; NS_PF_PHASE_CACB_LINEAR] THEN
  REWRITE_TAC[real_div; REAL_ADD_RDISTRIB; GSYM LIFT_ADD; GSYM LIFT_CMUL] THEN
  REPEAT GEN_TAC THEN AP_TERM_TAC THEN REAL_ARITH_TAC);;

let NS_PF_PHASE_RECT_SUB = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     &0 < ns69g_r0 g ==> ns_rect c g (ns69g_r0 g) lab SUBSET ns_orect c g (&2 * ns69g_r0 g) lab`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET; ns_rect; ns_orect; IN_ELIM_THM] THEN
  X_GEN_TAC `H:real^2` THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `xi:real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `et:real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `k:real^2` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_PHASE_ECL_EDOM = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     &0 < ns69g_r0 g ==> ns_Ecl c g lab SUBSET ns_Edom c g lab`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET; ns_Ecl; ns_Edom; IN_ELIM_THM] THEN
  X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PHASE_RECT_SUB) THEN
  ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* The pulse coordinate of a point of the closed rectangle lies in [0, Ls]. *)
let NS_PF_PHASE_VCOORD_RECT = prove
 (`!(c:ns69ctx) (g:ns69geo) lab H.
     ns_slot_system c g /\ &0 < ns_cband (ns69_h c) (ns_lband lab) /\
     H IN ns_rect c g (ns69g_r0 g) lab
     ==> &0 <= ns_vcoord c g lab H /\ ns_vcoord c g lab H <= ns_Ls c g lab`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_rect; IN_ELIM_THM] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  DISCH_THEN(X_CHOOSE_THEN `xi:real` (X_CHOOSE_THEN `et:real`
    (X_CHOOSE_THEN `k:real^2` STRIP_ASSUME_TAC))) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`; `H:real^2`;
                `xi:real`; `et:real`; `k:real^2`] NS_PF_PHASE_RPAIR_EQ) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_TAC THEN ASM_REWRITE_TAC[ns_vcoord; ns_Ls] THEN
  REWRITE_TAC[REAL_ARITH `&2 * r / c = (&2 * r) / c`] THEN
  ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]);;
print_string "NS_PF_PHASE_F3_LOADED\n";;

(* ========================================================================= *)
(* Fragment f4: generic smoothness and jet calculus.  Smoothness of lifted   *)
(* real expressions (+ - * / neg pow rpow sqrt) with a recursive tactic; the *)
(* chain rule in coordinates; jets of components and finite sums; the jet   *)
(* bound of a composition of smooth maps between Euclidean spaces (a        *)
(* multivariate Faa di Bruno bound, NS_PF_PHASE_JET_COMPOSE); finitely many *)
(* multi-indices have a common bound.                                        *)
(* ========================================================================= *)

(* Smoothness of lifted real expressions (adapted from NS_SIM_SMOOTH_* of   *)
(* ns_similarity.ml): + - * / neg pow rpow sqrt, with a recursive tactic.    *)
let NS_PF_PHASE_SM_ADD = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x + g x))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`;
                 `\x:real^M. lift((g:real^M->real) x)`] SMOOTH_MAP_ON_LIFT_ADD) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_PF_PHASE_SM_SUB = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x - g x))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`;
                 `\x:real^M. lift((g:real^M->real) x)`] SMOOTH_MAP_ON_LIFT_SUB) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_PF_PHASE_SM_MUL = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x))
     ==> smooth_map_on s (\x. lift(f x * g x))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`;
                 `\x:real^M. lift((g:real^M->real) x)`] SMOOTH_MAP_ON_LIFT_MUL) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_PF_PHASE_SM_DIV = prove
 (`!s (f:real^M->real) g.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ smooth_map_on s (\x. lift(g x)) /\
     (!x. x IN s ==> ~(g x = &0))
     ==> smooth_map_on s (\x. lift(f x / g x))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`;
                 `\x:real^M. lift((g:real^M->real) x)`] SMOOTH_MAP_ON_LIFT_DIV) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_PF_PHASE_SM_NEG = prove
 (`!s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x)) ==> smooth_map_on s (\x. lift(--(f x)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`] SMOOTH_MAP_ON_LIFT_NEG) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_PF_PHASE_SM_POW = prove
 (`!s (f:real^M->real) n.
     open s /\ smooth_map_on s (\x. lift(f x)) ==> smooth_map_on s (\x. lift(f x pow n))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`; `n:num`]
         SMOOTH_MAP_ON_LIFT_POW) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_PF_PHASE_SM_RPOW = prove
 (`!s (f:real^M->real) a.
     open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> &0 < f x)
     ==> smooth_map_on s (\x. lift(f x rpow a))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`; `a:real`]
         SMOOTH_MAP_ON_LIFT_RPOW) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_PF_PHASE_SM_SQRT = prove
 (`!s (f:real^M->real).
     open s /\ smooth_map_on s (\x. lift(f x)) /\ (!x. x IN s ==> &0 < f x)
     ==> smooth_map_on s (\x. lift(sqrt(f x)))`,
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `\x:real^M. lift((f:real^M->real) x)`]
         SMOOTH_MAP_ON_LIFT_SQRT) THEN
  REWRITE_TAC[LIFT_DROP]);;

let NS_PF_PHASE_SM_CONST = prove
 (`!s c. smooth_map_on (s:real^M->bool) (\x. lift c)`,
  REWRITE_TAC[SMOOTH_MAP_ON_CONST]);;

(* Recursive proof tactic: the leaves are closed by the given theorems       *)
(* (typically smoothness of building blocks, openness, nonvanishing and      *)
(* positivity).                                                              *)
let NS_PF_PHASE_SMOOTH_TAC ths =
  let base = FIRST (map MATCH_ACCEPT_TAC (ths @ [NS_PF_PHASE_SM_CONST])) in
  let rec tac g =
    (base ORELSE
     (MATCH_MP_TAC NS_PF_PHASE_SM_ADD THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_PHASE_SM_SUB THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_PHASE_SM_MUL THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_PHASE_SM_DIV THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_PHASE_SM_NEG THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_PHASE_SM_POW THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_PHASE_SM_RPOW THEN REPEAT CONJ_TAC THEN tac) ORELSE
     (MATCH_MP_TAC NS_PF_PHASE_SM_SQRT THEN REPEAT CONJ_TAC THEN tac)) g in
  tac;;

let NS_PF_PHASE_SMOOTH_ASM_TAC = W(fun (asl,w) -> NS_PF_PHASE_SMOOTH_TAC (map snd asl));;

(* Chain rule in coordinates: d_i (f o g) = sum_k (d_i g_k) (d_k f) o g.      *)
let NS_PF_PHASE_PD_CHAIN_SUM = prove
 (`!i (g:real^M->real^K) (f:real^K->real^N) x.
     g differentiable at x /\ f differentiable at (g x)
     ==> partial_derivative i (f o g) x =
         vsum (1..dimindex(:K))
              (\k. drop(partial_derivative i (\y. lift(g y$k)) x) % partial_derivative k f (g x))`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CHAIN] THEN
  GEN_REWRITE_TAC (LAND_CONV o RAND_CONV) [GSYM BASIS_EXPANSION] THEN
  SUBGOAL_THEN `linear(frechet_derivative (f:real^K->real^N) (at (g(x:real^M))))` ASSUME_TAC THENL
   [MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[LINEAR_VSUM_MUL; FINITE_NUMSEG] THEN
  MATCH_MP_TAC VSUM_EQ THEN X_GEN_TAC `k:num` THEN REWRITE_TAC[IN_NUMSEG] THEN STRIP_TAC THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_COMPONENT; LIFT_DROP; partial_derivative]);;

(* Jets of a component.                                                       *)
let NS_PF_PHASE_ITERATED_PARTIAL_COMPONENT = prove
 (`!l s (g:real^M->real^N) k x.
     open s /\ smooth_map_on s g /\ x IN s
     ==> iterated_partial l (\y. lift(g y$k)) x = lift(iterated_partial l g x$k)`,
  LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial] THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `partial_derivative h (iterated_partial t (\y. lift((g:real^M->real^N) y$k))) x =
                partial_derivative h (\y. lift(iterated_partial t g y$k)) x`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `s:real^M->bool` THEN
    ASM_MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC PARTIAL_DERIVATIVE_COMPONENT THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `s:real^M->bool` THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL]);;

let NS_PF_PHASE_JET_COMPONENT = prove
 (`!m s (g:real^M->real^N) k A.
     open s /\ smooth_map_on s g /\ ns_jet_bound m s g A
     ==> ns_jet_bound m s (\y. lift(g y$k)) A`,
  REWRITE_TAC[ns_jet_bound] THEN REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`l:num list`; `s:real^M->bool`; `g:real^M->real^N`; `k:num`; `x:real^M`]
         NS_PF_PHASE_ITERATED_PARTIAL_COMPONENT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN REWRITE_TAC[NORM_LIFT] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `norm(iterated_partial l (g:real^M->real^N) x)` THEN
  CONJ_TAC THENL [ALL_TAC; FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]] THEN
  MP_TAC(ISPECL [`iterated_partial l (g:real^M->real^N) x`; `k:num`] COMPONENT_LE_NORM) THEN
  REWRITE_TAC[] THEN
  SUBGOAL_THEN `?k'. 1 <= k' /\ k' <= dimindex(:N) /\ !z:real^N. z$k = z$k'` STRIP_ASSUME_TAC THENL
   [MESON_TAC[FINITE_INDEX_INRANGE]; ALL_TAC] THEN
  ASM_MESON_TAC[COMPONENT_LE_NORM]);;

(* Jets of a finite vector sum.                                               *)
let NS_PF_PHASE_JET_VSUM = prove
 (`!m s (f:num->real^M->real^N) A n.
     open s /\ (!k. 1 <= k /\ k <= n ==> smooth_map_on s (f k) /\ ns_jet_bound m s (f k) A)
     ==> ns_jet_bound m s (\x. vsum(1..n) (\k. f k x)) (&n * A)`,
  REPEAT GEN_TAC THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC) THEN
  SPEC_TAC(`n:num`, `n:num`) THEN INDUCT_TAC THENL
   [REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH; REAL_MUL_LZERO] THEN
    DISCH_THEN(K ALL_TAC) THEN REWRITE_TAC[ns_jet_bound] THEN REPEAT STRIP_TAC THEN
    SUBGOAL_THEN `!l. iterated_partial l (\x:real^M. vec 0:real^N) = (\x. vec 0)`
      (fun th -> REWRITE_TAC[th; NORM_0; REAL_LE_REFL]) THEN
    LIST_INDUCT_TAC THEN ASM_REWRITE_TAC[iterated_partial] THEN
    REWRITE_TAC[FUN_EQ_THM; PARTIAL_DERIVATIVE_CONST];
    DISCH_THEN(LABEL_TAC "h") THEN
    REWRITE_TAC[VSUM_CLAUSES_NUMSEG; ARITH_RULE `1 <= SUC n`; GSYM REAL_OF_NUM_SUC] THEN
    REWRITE_TAC[REAL_ADD_RDISTRIB; REAL_MUL_LID] THEN
    SUBGOAL_THEN `!k. 1 <= k /\ k <= n ==> smooth_map_on s ((f:num->real^M->real^N) k) /\
                                          ns_jet_bound m s (f k) A`
    ASSUME_TAC THENL
     [GEN_TAC THEN DISCH_TAC THEN USE_THEN "h" MATCH_MP_TAC THEN
      POP_ASSUM MP_TAC THEN ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `smooth_map_on s ((f:num->real^M->real^N) (SUC n)) /\ ns_jet_bound m s (f (SUC n)) A`
    STRIP_ASSUME_TAC THENL
     [USE_THEN "h" MATCH_MP_TAC THEN ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC NS_JET_BOUND_ADD THEN ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_VSUM_OPEN THEN ASM_REWRITE_TAC[FINITE_NUMSEG; IN_NUMSEG] THEN
      ASM_SIMP_TAC[];
      FIRST_X_ASSUM(fun th -> MATCH_MP_TAC th THEN ASM_REWRITE_TAC[] THEN NO_TAC) ORELSE
      (FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[])]]);;

let NS_PF_PHASE_LE_CAP = prove
 (`!C A P. &1 <= C /\ &0 <= A /\ &1 <= P ==> A <= C * A * P`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&1 * &1 <= C * P` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `A * &1 <= A * (C * P)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]);;

(* Jets of the components of a partial derivative of g, from nonempty jets  *)
(* of g of one more order.                                                    *)
let NS_PF_PHASE_JET_PD_COMPONENT = prove
 (`!m s (g:real^M->real^K) i k B.
     open s /\ smooth_map_on s g /\ 1 <= i /\ i <= dimindex(:M) /\
     (!l x. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ ~(l = []) /\ LENGTH l <= SUC m /\ x IN s
            ==> norm(iterated_partial l g x) <= B)
     ==> ns_jet_bound m s (partial_derivative i (\y. lift(g y$k))) B`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_JET_BOUND_EQ_OPEN THEN
  EXISTS_TAC `\y. lift(partial_derivative i (g:real^M->real^K) y$k)` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `y:real^M` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC PARTIAL_DERIVATIVE_COMPONENT THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `s:real^M->bool` THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_PHASE_JET_COMPONENT THEN REWRITE_TAC[ETA_AX] THEN
  ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE] THEN
  UNDISCH_TAC `!l x. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ ~(l = []) /\ LENGTH l <= SUC m /\
                     x IN s ==> norm(iterated_partial l (g:real^M->real^K) x) <= B` THEN
  REWRITE_TAC[NS_JET_NONEMPTY_SUC] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* Jet bounds of a composition f o g of smooth maps between open sets of     *)
(* Euclidean spaces (a multivariate Faa di Bruno bound, by induction on the *)
(* order): jets of f up to order m bounded by A on g(s), nonempty jets of g  *)
(* up to order m bounded by B on s.                                          *)
let NS_PF_PHASE_JET_COMPOSE = prove
 (`!m. ?C. &1 <= C /\
     !(s:real^M->bool) (t:real^K->bool) (g:real^M->real^K) (f:real^K->real^N) A B.
       open s /\ open t /\ (!x. x IN s ==> g x IN t) /\ smooth_map_on s g /\ smooth_map_on t f /\
       (!l x. ALL (\i. 1 <= i /\ i <= dimindex(:K)) l /\ LENGTH l <= m /\ x IN s
              ==> norm(iterated_partial l f (g x)) <= A) /\
       (!l x. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ ~(l = []) /\ LENGTH l <= m /\ x IN s
              ==> norm(iterated_partial l g x) <= B) /\
       &0 <= A /\ &0 <= B
       ==> ns_jet_bound m s (f o g) (C * A * (&1 + B) pow m)`,
  INDUCT_TAC THENL
   [EXISTS_TAC `&1` THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT STRIP_TAC THEN REWRITE_TAC[NS_JET_BOUND_0; o_THM] THEN REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(fun th -> MP_TAC(SPECL [`[]:num list`; `x:real^M`] th) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[ALL; LENGTH; LE_REFL] THEN NO_TAC; ALL_TAC]) THEN
    REWRITE_TAC[iterated_partial; real_pow] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(X_CHOOSE_THEN `C0:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "ih"))) THEN
  EXISTS_TAC `C0 + &(dimindex(:K)) * &2 pow m * C0` THEN
  SUBGOAL_THEN `&0 <= &(dimindex(:K)) * &2 pow m * C0` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    REWRITE_TAC[REAL_POS] THEN TRY(MATCH_MP_TAC REAL_POW_LE) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`s:real^M->bool`; `t:real^K->bool`; `g:real^M->real^K`;
                       `f:real^K->real^N`; `A:real`; `B:real`] THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "fA") (CONJUNCTS_THEN2 (LABEL_TAC "gB") STRIP_ASSUME_TAC))))))) THEN
  SUBGOAL_THEN `&1 <= (&1 + B) pow (SUC m) /\ &0 <= (&1 + B) pow m /\
                (&1 + B) pow (SUC m) = (&1 + B) * (&1 + B) pow m`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[real_pow]];
    ALL_TAC] THEN
  REWRITE_TAC[NS_JET_BOUND_SUC] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN REWRITE_TAC[o_THM] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `A:real` THEN CONJ_TAC THENL
     [USE_THEN "fA" (MP_TAC o SPECL [`[]:num list`; `x:real^M`]) THEN
      ANTS_TAC THENL [ASM_REWRITE_TAC[ALL; LENGTH; LE_0]; REWRITE_TAC[iterated_partial]];
      MATCH_MP_TAC NS_PF_PHASE_LE_CAP THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  MATCH_MP_TAC NS_JET_BOUND_EQ_OPEN THEN
  EXISTS_TAC `\x. vsum(1..dimindex(:K))
                    (\k. drop(partial_derivative i (\y. lift((g:real^M->real^K) y$k)) x) %
                         partial_derivative k (f:real^K->real^N) (g x))` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `x:real^M` THEN DISCH_TAC THEN CONV_TAC SYM_CONV THEN
    MATCH_MP_TAC NS_PF_PHASE_PD_CHAIN_SUM THEN CONJ_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THENL
     [EXISTS_TAC `s:real^M->bool`; EXISTS_TAC `t:real^K->bool`] THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_JET_BOUND_LE THEN
  EXISTS_TAC `&(dimindex(:K)) * (&2 pow m * B * (C0 * A * (&1 + B) pow m))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_PHASE_JET_VSUM THEN ASM_REWRITE_TAC[] THEN
    X_GEN_TAC `k:num` THEN STRIP_TAC THEN
    SUBGOAL_THEN `smooth_map_on s (partial_derivative i (\y. lift((g:real^M->real^K) y$k))) /\
                  smooth_map_on s (\x. partial_derivative k (f:real^K->real^N) (g x))`
    STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_PARTIAL_DERIVATIVE THEN
        ASM_SIMP_TAC[SMOOTH_MAP_ON_LIFT_COMPONENT];
        REWRITE_TAC[GSYM o_DEF] THEN MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
        EXISTS_TAC `t:real^K->bool` THEN
        ASM_SIMP_TAC[SUBSET; FORALL_IN_IMAGE; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
    MATCH_MP_TAC NS_JET_BOUND_MUL THEN ASM_REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_PHASE_JET_PD_COMPONENT THEN ASM_REWRITE_TAC[] THEN
      REPEAT STRIP_TAC THEN USE_THEN "gB" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REWRITE_TAC[GSYM o_DEF] THEN
    USE_THEN "ih" (MP_TAC o SPECL [`s:real^M->bool`; `t:real^K->bool`; `g:real^M->real^K`;
                                   `partial_derivative k (f:real^K->real^N)`; `A:real`; `B:real`]) THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
     [MAP_EVERY X_GEN_TAC [`l:num list`; `x:real^M`] THEN STRIP_TAC THEN
      REWRITE_TAC[GSYM NS_JET_ITERATED_PARTIAL_SNOC] THEN USE_THEN "fA" MATCH_MP_TAC THEN
      ASM_REWRITE_TAC[ALL_APPEND; ALL; LENGTH_APPEND; LENGTH] THEN ASM_ARITH_TAC;
      REPEAT STRIP_TAC THEN USE_THEN "gB" MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= A * (&1 + B) pow m` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&(dimindex(:K)) * &2 pow m * B * C0 * A * (&1 + B) pow m <=
                (&(dimindex(:K)) * &2 pow m * C0) * (&1 + B) * (A * (&1 + B) pow m)`
  MP_TAC THENL
   [SUBGOAL_THEN `&(dimindex(:K)) * &2 pow m * B * C0 * A * (&1 + B) pow m =
                  (&(dimindex(:K)) * &2 pow m * C0) * B * (A * (&1 + B) pow m)`
    SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= C0 * (&1 + B) * (A * (&1 + B) pow m)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REAL_ARITH_TAC);;

(* Copied from ns_pf_classes.ml, renamed.                                    *)
let NS_PF_PHASE_MULTI_FINITE = prove
 (`!d m. FINITE {l:num list | ALL (\i. 1 <= i /\ i <= d) l /\ LENGTH l <= m}`,
  GEN_TAC THEN INDUCT_TAC THENL
   [MATCH_MP_TAC FINITE_SUBSET THEN EXISTS_TAC `{[]:num list}` THEN
    REWRITE_TAC[FINITE_SING; SUBSET; IN_ELIM_THM; IN_SING; LE; LENGTH_EQ_NIL] THEN MESON_TAC[];
    MATCH_MP_TAC FINITE_SUBSET THEN
    EXISTS_TAC `([]:num list) INSERT
                IMAGE (\p:num#(num list). CONS (FST p) (SND p))
                  ((1..d) CROSS {l:num list | ALL (\i. 1 <= i /\ i <= d) l /\ LENGTH l <= m})` THEN
    ASM_SIMP_TAC[FINITE_INSERT; FINITE_IMAGE; FINITE_CROSS; FINITE_NUMSEG] THEN
    REWRITE_TAC[SUBSET; IN_ELIM_THM; IN_INSERT; IN_IMAGE; EXISTS_PAIR_THM; IN_CROSS; IN_NUMSEG] THEN
    LIST_INDUCT_TAC THEN REWRITE_TAC[ALL; LENGTH; NOT_CONS_NIL; CONS_11; LE_SUC] THEN
    MESON_TAC[]]);;

(* A family of bounds indexed by a finite set has a common bound.            *)
let NS_PF_PHASE_FINITE_UNIFORM = prove
 (`!(P:A->real->bool) s.
     FINITE s /\ (!a C C'. P a C /\ C <= C' ==> P a C') /\ (!a. a IN s ==> ?C. P a C)
     ==> ?C. !a. a IN s ==> P a C`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `f:A->real`) THEN
  EXISTS_TAC `sum s (\a. abs((f:A->real) a))` THEN X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN EXISTS_TAC `(f:A->real) a` THEN ASM_SIMP_TAC[] THEN
  MP_TAC(ISPECL [`\a. abs((f:A->real) a)`; `s:A->bool`; `a:A`] SUM_DELETE) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 <= sum (s DELETE (a:A)) (\a. abs((f:A->real) a))` MP_TAC THENL
   [MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
  REAL_ARITH_TAC);;

(* Pointwise bounds of all multi-indices give jet bounds of every order.    *)
let NS_PF_PHASE_JET_OF_ALL = prove
 (`!s (f:real^M->real^N).
     (!l. ALL (\i. 1 <= i /\ i <= dimindex(:M)) l
          ==> ?C. !x. x IN s ==> norm(iterated_partial l f x) <= C)
     ==> !m. ?A. ns_jet_bound m s f A`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_jet_bound] THEN
  MP_TAC(ISPECL
   [`\(l:num list) C. !x:real^M. x IN s ==> norm(iterated_partial l (f:real^M->real^N) x) <= C`;
    `{l:num list | ALL (\i. 1 <= i /\ i <= dimindex(:M)) l /\ LENGTH l <= m}`]
   NS_PF_PHASE_FINITE_UNIFORM) THEN
  REWRITE_TAC[NS_PF_PHASE_MULTI_FINITE; IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [MESON_TAC[REAL_LE_TRANS]; ASM_MESON_TAC[]]; ALL_TAC] THEN
  MESON_TAC[]);;

print_string "NS_PF_PHASE_F4_LOADED\n";;

(* ========================================================================= *)
(* Fragment f5: the scale qs(x) = q(Z, T) of a chart point.  Implicit        *)
(* derivatives of q (NS_PF_PHASE_Q_DERIV), the chart partials of qs          *)
(* (NS_PF_PHASE_QS_PD), and the q-scale class: x |-> Phi(x, qs x) with Phi   *)
(* smooth on U_h is closed under chart partials (NS_PF_PHASE_QCLASS), so its *)
(* jets are bounded where (x, qs x) stays in a compact subset of U_h         *)
(* (NS_PF_PHASE_QCLASS_BOUND), uniformly up to T -> 0+.                      *)
(* ========================================================================= *)

(* Implicit derivatives of the scale q(z, tau): with w = (z, tau), tau > 0,   *)
(*   (1 - 2h z^2 q^(2h-1)) dq/dz = 2 z q^(2h),  (1 - 2h z^2 q^(2h-1)) dq/dtau = 1. *)
let NS_PF_PHASE_Q_DERIV = prove
 (`!h (w:real^2).
     &0 < h /\ h < &1 / &2 /\ &0 < w$2
     ==> (&1 - &2 * h * w$1 pow 2 * ns_q h (w$1) (w$2) rpow (&2 * h - &1)) *
         drop(frechet_derivative (\w:real^2. lift(ns_q h (w$1) (w$2))) (at w) (basis 1)) =
         &2 * w$1 * ns_q h (w$1) (w$2) rpow (&2 * h) /\
         (&1 - &2 * h * w$1 pow 2 * ns_q h (w$1) (w$2) rpow (&2 * h - &1)) *
         drop(frechet_derivative (\w:real^2. lift(ns_q h (w$1) (w$2))) (at w) (basis 2)) = &1`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `Q = \w:real^2. lift(ns_q h (w$1) (w$2))` THEN
  SUBGOAL_THEN `(Q:real^2->real^1) differentiable at w` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `{w:real^2 | &0 < w$2}` THEN
    EXPAND_TAC "Q" THEN ASM_SIMP_TAC[NS_Q_SMOOTH_2D; NS_QSCALE_OPEN_S; IN_ELIM_THM];
    ALL_TAC] THEN
  ABBREV_TAC `Q' = frechet_derivative (Q:real^2->real^1) (at w)` THEN
  SUBGOAL_THEN `((Q:real^2->real^1) has_derivative Q') (at w) /\ linear(Q':real^2->real^1)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Q'" THEN ASM_SIMP_TAC[GSYM FRECHET_DERIVATIVE_WORKS; LINEAR_FRECHET_DERIVATIVE];
    ALL_TAC] THEN
  ABBREV_TAC `psi = \v:real^2. vector[v$1; drop((Q:real^2->real^1) v)]:real^2` THEN
  SUBGOAL_THEN `(psi has_derivative (\k:real^2. vector[k$1; drop((Q':real^2->real^1) k)]:real^2)) (at w)`
  ASSUME_TAC THENL
   [EXPAND_TAC "psi" THEN ONCE_REWRITE_TAC[HAS_DERIVATIVE_COMPONENTWISE_AT] THEN
    REWRITE_TAC[DIMINDEX_2; FORALL_2; VECTOR_2; LIFT_DROP; ETA_AX] THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN REWRITE_TAC[LINEAR_LIFT_COMPONENT];
    ALL_TAC] THEN
  ABBREV_TAC `q = ns_q h ((w:real^2)$1) ((w:real^2)$2)` THEN
  SUBGOAL_THEN `&0 < q /\ q - (w:real^2)$1 pow 2 * q rpow (&2 * h) = w$2 /\
                (w:real^2)$1 pow 2 * q rpow (&2 * h - &1) < &1`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN ASM_SIMP_TAC[NS_Q_ROOT; NS_Q_LOWER]; ALL_TAC] THEN
  SUBGOAL_THEN `(psi:real^2->real^2) w = vector[(w:real^2)$1; q]` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["psi"; "Q"; "q"] THEN REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `(psi:real^2->real^2) w`] NS_QSCALE_PHI_DERIV) THEN
  ASM_REWRITE_TAC[VECTOR_2] THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `((ns_qscale_phi h o psi) has_derivative
     ((\k:real^2. k - ((&2 * (w:real^2)$1 * q rpow (&2 * h)) * k$1 +
                        ((w:real^2)$1 pow 2 * (&2 * h) * q rpow (&2 * h - &1)) * k$2) % basis 2) o
      (\k:real^2. vector[k$1; drop((Q':real^2->real^1) k)]:real^2))) (at w)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DIFF_CHAIN_AT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `((ns_qscale_phi h o psi) has_derivative (\k:real^2. k)) (at w)` ASSUME_TAC THENL
   [MATCH_MP_TAC HAS_DERIVATIVE_TRANSFORM_WITHIN_OPEN THEN
    EXISTS_TAC `\v:real^2. v` THEN EXISTS_TAC `{v:real^2 | &0 < v$2}` THEN
    ASM_REWRITE_TAC[NS_QSCALE_OPEN_S; IN_ELIM_THM; HAS_DERIVATIVE_ID] THEN
    X_GEN_TAC `v:real^2` THEN DISCH_TAC THEN
    MAP_EVERY EXPAND_TAC ["psi"; "Q"] THEN
    REWRITE_TAC[o_THM; ns_qscale_phi; LIFT_DROP] THEN
    MP_TAC(SPECL [`h:real`; `(v:real^2)$1`; `(v:real^2)$2`] NS_Q_ROOT) THEN ASM_REWRITE_TAC[] THEN
    STRIP_TAC THEN
    SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT;
             VECTOR_2; BASIS_COMPONENT; DIMINDEX_2; ARITH] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_qscale_phi h o (psi:real^2->real^2)`;
                 `(\k:real^2. k - ((&2 * (w:real^2)$1 * q rpow (&2 * h)) * k$1 +
                        ((w:real^2)$1 pow 2 * (&2 * h) * q rpow (&2 * h - &1)) * k$2) % basis 2) o
                  (\k:real^2. vector[k$1; drop((Q':real^2->real^1) k)]:real^2)`;
                 `\k:real^2. k`; `w:real^2`] FRECHET_DERIVATIVE_UNIQUE_AT) THEN
  ASM_REWRITE_TAC[FUN_EQ_THM; o_THM] THEN DISCH_TAC THEN
  CONJ_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o AP_TERM `\v:real^2. v$2` o SPEC `basis 1:real^2`);
    FIRST_X_ASSUM(MP_TAC o AP_TERM `\v:real^2. v$2` o SPEC `basis 2:real^2`)] THEN
  SIMP_TAC[VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT; VECTOR_2; BASIS_COMPONENT;
           DIMINDEX_2; ARITH] THEN
  REAL_ARITH_TAC);;

(* ------------------------------------------------------------------------- *)
(* The q-scale class: functions x |-> Phi(x, qs(x)) with Phi smooth on the  *)
(* open set U_h = {(x, q) | 0 < q, 0 < (1 - 2h) q + 2h x3} of R^4 are closed *)
(* under chart partial derivatives (implicit differentiation of q), so their *)
(* jets are bounded on any set where (x, qs x) stays in a compact subset.   *)
(* ------------------------------------------------------------------------- *)

let ns_pf_phase_gam = new_definition
 `ns_pf_phase_gam h (x:real^3) = pastecart x (lift(ns_qs h x)):real^(3,1)finite_sum`;;

let ns_pf_phase_U = new_definition
 `ns_pf_phase_U h =
    {w:real^(3,1)finite_sum | &0 < drop(sndcart w) /\
                              &0 < (&1 - &2 * h) * drop(sndcart w) + &2 * h * (fstcart w)$3}`;;

(* d qs / d x_i as a function of (x, q).                                      *)
let ns_pf_phase_qd = new_definition
 `ns_pf_phase_qd h i (w:real^(3,1)finite_sum) =
    lift(if i = 2
         then &2 * (fstcart w)$2 * drop(sndcart w) rpow (&2 * h) * drop(sndcart w) /
              ((&1 - &2 * h) * drop(sndcart w) + &2 * h * (fstcart w)$3)
         else if i = 3
         then drop(sndcart w) / ((&1 - &2 * h) * drop(sndcart w) + &2 * h * (fstcart w)$3)
         else &0)`;;

let NS_PF_PHASE_LINEAR_LIFT_TAC =
  REWRITE_TAC[linear] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM DROP_EQ; DROP_ADD; DROP_CMUL; LIFT_DROP; SNDCART_ADD; SNDCART_CMUL;
              FSTCART_ADD; FSTCART_CMUL; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC;;

let NS_PF_PHASE_OPEN_U = prove
 (`!h. open(ns_pf_phase_U h)`,
  GEN_TAC THEN REWRITE_TAC[ns_pf_phase_U] THEN
  SUBGOAL_THEN
   `{w:real^(3,1)finite_sum | &0 < drop(sndcart w) /\
                              &0 < (&1 - &2 * h) * drop(sndcart w) + &2 * h * (fstcart w)$3} =
    {w | (\w. lift(drop(sndcart w))) w IN {y:real^1 | y$1 > &0}} INTER
    {w | (\w. lift((&1 - &2 * h) * drop(sndcart w) + &2 * h * (fstcart w)$3)) w IN
         {y:real^1 | y$1 > &0}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; GSYM drop; LIFT_DROP; real_gt];
    ALL_TAC] THEN
  MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT] THEN GEN_TAC THEN
  MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN NS_PF_PHASE_LINEAR_LIFT_TAC);;

let NS_PF_PHASE_GAM_IN_U = prove
 (`!h x:real^3. &0 < h /\ h < &1 / &2 /\ &0 < x$3 ==> ns_pf_phase_gam h x IN ns_pf_phase_U h`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_pf_phase_gam; ns_pf_phase_U; IN_ELIM_THM; FSTCART_PASTECART; SNDCART_PASTECART;
              LIFT_DROP] THEN
  MP_TAC(SPECL [`h:real`; `(x:real^3)$2`; `(x:real^3)$3`] NS_Q_ROOT) THEN
  ASM_REWRITE_TAC[ns_qs] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LT_ADD THEN CONJ_TAC THEN
  REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC);;

let NS_PF_PHASE_U_LEAVES = prove
 (`!h. (!k. smooth_map_on (ns_pf_phase_U h) (\w:real^(3,1)finite_sum. lift((fstcart w)$k))) /\
       smooth_map_on (ns_pf_phase_U h) (\w:real^(3,1)finite_sum. lift(drop(sndcart w))) /\
       (!w. w IN ns_pf_phase_U h ==> &0 < drop(sndcart w)) /\
       (!w. w IN ns_pf_phase_U h
            ==> ~((&1 - &2 * h) * drop(sndcart w) + &2 * h * (fstcart w)$3 = &0))`,
  GEN_TAC THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_PHASE_SMOOTH_LINEAR THEN
    REWRITE_TAC[NS_PF_PHASE_OPEN_U] THEN NS_PF_PHASE_LINEAR_LIFT_TAC;
    MATCH_MP_TAC NS_PF_PHASE_SMOOTH_LINEAR THEN
    REWRITE_TAC[NS_PF_PHASE_OPEN_U] THEN NS_PF_PHASE_LINEAR_LIFT_TAC;
    SIMP_TAC[ns_pf_phase_U; IN_ELIM_THM];
    SIMP_TAC[ns_pf_phase_U; IN_ELIM_THM; REAL_LT_IMP_NZ]]);;

let NS_PF_PHASE_QD_SMOOTH = prove
 (`!h i. smooth_map_on (ns_pf_phase_U h) (ns_pf_phase_qd h i)`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `ns_pf_phase_qd h i = (\w. ns_pf_phase_qd h i w)` SUBST1_TAC THENL
   [REWRITE_TAC[ETA_AX]; REWRITE_TAC[ns_pf_phase_qd]] THEN
  MP_TAC(SPEC `h:real` NS_PF_PHASE_U_LEAVES) THEN STRIP_TAC THEN
  MP_TAC(SPEC `h:real` NS_PF_PHASE_OPEN_U) THEN DISCH_TAC THEN
  ASM_CASES_TAC `i = 2` THEN ASM_REWRITE_TAC[] THENL
   [NS_PF_PHASE_SMOOTH_ASM_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `i = 3` THEN ASM_REWRITE_TAC[NS_PF_PHASE_SM_CONST] THEN
  NS_PF_PHASE_SMOOTH_ASM_TAC);;

let NS_PF_PHASE_QS_PD = prove
 (`!h (x:real^3) i.
     &0 < h /\ h < &1 / &2 /\ &0 < x$3 /\ 1 <= i /\ i <= 3
     ==> partial_derivative i (\x:real^3. lift(ns_qs h x)) x =
         ns_pf_phase_qd h i (ns_pf_phase_gam h x)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `Q = \w:real^2. lift(ns_q h (w$1) (w$2))` THEN
  ABBREV_TAC `L = \x:real^3. vector[x$2; x$3]:real^2` THEN
  SUBGOAL_THEN `(\x:real^3. lift(ns_qs h x)) = (Q:real^2->real^1) o (L:real^3->real^2)`
  SUBST1_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Q"; "L"] THEN REWRITE_TAC[FUN_EQ_THM; o_THM; ns_qs; VECTOR_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `linear(L:real^3->real^2)` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN REWRITE_TAC[linear; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
                                    VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ((L:real^3->real^2) x)$2` ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN ASM_REWRITE_TAC[VECTOR_2]; ALL_TAC] THEN
  SUBGOAL_THEN `(Q:real^2->real^1) differentiable at ((L:real^3->real^2) x)` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `{w:real^2 | &0 < w$2}` THEN
    EXPAND_TAC "Q" THEN ASM_SIMP_TAC[NS_Q_SMOOTH_2D; NS_QSCALE_OPEN_S; IN_ELIM_THM];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CHAIN; DIFFERENTIABLE_LINEAR; PARTIAL_DERIVATIVE_LINEAR] THEN
  MP_TAC(ISPECL [`h:real`; `(L:real^3->real^2) x`] NS_PF_PHASE_Q_DERIV) THEN
  ASM_REWRITE_TAC[] THEN EXPAND_TAC "Q" THEN
  SUBGOAL_THEN `((L:real^3->real^2) x)$1 = x$2 /\ ((L:real^3->real^2) x)$2 = x$3` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "L" THEN REWRITE_TAC[VECTOR_2]; ALL_TAC] THEN
  ASM_REWRITE_TAC[GSYM ns_qs] THEN
  SUBGOAL_THEN `ns_qs h (x:real^3) = ns_q h (x$2) (x$3)` (fun th -> REWRITE_TAC[GSYM th]) THENL
   [REWRITE_TAC[ns_qs]; ALL_TAC] THEN
  ABBREV_TAC `q = ns_qs h (x:real^3)` THEN
  SUBGOAL_THEN `&0 < q /\ q - (x:real^3)$2 pow 2 * q rpow (&2 * h) = x$3` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "q" THEN REWRITE_TAC[ns_qs] THEN ASM_SIMP_TAC[NS_Q_ROOT]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 - &2 * h * (x:real^3)$2 pow 2 * q rpow (&2 * h - &1) =
                ((&1 - &2 * h) * q + &2 * h * x$3) / q`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RPOW_SUB; RPOW_POW; REAL_POW_1] THEN
    UNDISCH_TAC `q - (x:real^3)$2 pow 2 * q rpow (&2 * h) = x$3` THEN
    UNDISCH_TAC `&0 < q` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (&1 - &2 * h) * q + &2 * h * (x:real^3)$3` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_ADD THEN CONJ_TAC THEN
    REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `(i = 1 \/ i = 2) \/ i = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[ns_pf_phase_qd; ns_pf_phase_gam; FSTCART_PASTECART; SNDCART_PASTECART; LIFT_DROP] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ARITH] THENL
   [SUBGOAL_THEN `(L:real^3->real^2) (basis 1) = vec 0` SUBST1_TAC THENL
     [EXPAND_TAC "L" THEN SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VEC_COMPONENT;
                                   BASIS_COMPONENT; DIMINDEX_3; ARITH];
      REWRITE_TAC[LIFT_NUM] THEN
      MP_TAC(ISPEC `frechet_derivative (Q:real^2->real^1) (at ((L:real^3->real^2) x))` LINEAR_0) THEN
      ANTS_TAC THENL [MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[]; SIMP_TAC[]]];
    SUBGOAL_THEN `(L:real^3->real^2) (basis 2) = basis 1` SUBST1_TAC THENL
     [EXPAND_TAC "L" THEN SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
                                   BASIS_COMPONENT; DIMINDEX_3; ARITH];
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[GSYM DROP_EQ] THEN REWRITE_TAC[LIFT_DROP] THEN
    UNDISCH_TAC `((&1 - &2 * h) * q + &2 * h * (x:real^3)$3) / q *
                 drop(frechet_derivative (Q:real^2->real^1) (at ((L:real^3->real^2) x))
                      (basis 1)) = &2 * x$2 * q rpow (&2 * h)` THEN
    UNDISCH_TAC `&0 < q` THEN UNDISCH_TAC `&0 < (&1 - &2 * h) * q + &2 * h * (x:real^3)$3` THEN
    CONV_TAC REAL_FIELD;
    SUBGOAL_THEN `(L:real^3->real^2) (basis 3) = basis 2` SUBST1_TAC THENL
     [EXPAND_TAC "L" THEN SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2;
                                   BASIS_COMPONENT; DIMINDEX_3; ARITH];
      ALL_TAC] THEN
    ONCE_REWRITE_TAC[GSYM DROP_EQ] THEN REWRITE_TAC[LIFT_DROP] THEN
    UNDISCH_TAC `((&1 - &2 * h) * q + &2 * h * (x:real^3)$3) / q *
                 drop(frechet_derivative (Q:real^2->real^1) (at ((L:real^3->real^2) x))
                      (basis 2)) = &1` THEN
    UNDISCH_TAC `&0 < q` THEN UNDISCH_TAC `&0 < (&1 - &2 * h) * q + &2 * h * (x:real^3)$3` THEN
    CONV_TAC REAL_FIELD]);;

let NS_PF_PHASE_QS_SMOOTH = prove
 (`!h. &0 < h /\ h < &1 / &2
       ==> smooth_map_on {x:real^3 | &0 < x$3} (\x. lift(ns_qs h x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `(\x:real^3. lift(ns_qs h x)) =
    (\w:real^2. lift(ns_q h (w$1) (w$2))) o (\x:real^3. vector[x$2; x$3]:real^2)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_qs; VECTOR_2]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN EXISTS_TAC `{w:real^2 | &0 < w$2}` THEN
  ASM_SIMP_TAC[NS_Q_SMOOTH_2D; NS_QSCALE_OPEN_S] THEN REPEAT CONJ_TAC THENL
   [MP_TAC(ISPECL [`&0`; `3`] (INST_TYPE [`:3`,`:N`] OPEN_HALFSPACE_COMPONENT_GT)) THEN
    REWRITE_TAC[real_gt];
    REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; VECTOR_2];
    MATCH_MP_TAC NS_PF_PHASE_SMOOTH_LINEAR THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`&0`; `3`] (INST_TYPE [`:3`,`:N`] OPEN_HALFSPACE_COMPONENT_GT)) THEN
      REWRITE_TAC[real_gt];
      REWRITE_TAC[linear; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
                  VECTOR_MUL_COMPONENT]]]);;

let NS_PF_PHASE_OPEN_TPOS = prove
 (`open {x:real^3 | &0 < x$3}`,
  MP_TAC(ISPECL [`&0`; `3`] (INST_TYPE [`:3`,`:N`] OPEN_HALFSPACE_COMPONENT_GT)) THEN
  REWRITE_TAC[real_gt]);;

let NS_PF_PHASE_GAM_SMOOTH = prove
 (`!h. &0 < h /\ h < &1 / &2 ==> smooth_map_on {x:real^3 | &0 < x$3} (ns_pf_phase_gam h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_pf_phase_gam h = (\x:real^3. pastecart x (lift(ns_qs h x)))` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_pf_phase_gam]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN
  ASM_SIMP_TAC[NS_PF_PHASE_QS_SMOOTH; NS_PF_PHASE_OPEN_TPOS; SMOOTH_MAP_ON_ID]);;

let NS_PF_PHASE_GAM_PD = prove
 (`!h (x:real^3) i.
     &0 < h /\ h < &1 / &2 /\ &0 < x$3 /\ 1 <= i /\ i <= 3
     ==> partial_derivative i (ns_pf_phase_gam h) x =
         pastecart (basis i) (ns_pf_phase_qd h i (ns_pf_phase_gam h x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:real^3. lift(ns_qs h x)) differentiable at x` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `{x:real^3 | &0 < x$3}` THEN
    ASM_SIMP_TAC[NS_PF_PHASE_QS_SMOOTH; NS_PF_PHASE_OPEN_TPOS; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(ns_pf_phase_gam h has_derivative
     (\k. pastecart k (frechet_derivative (\x:real^3. lift(ns_qs h x)) (at x) k))) (at x)`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ns_pf_phase_gam h = (\x:real^3. pastecart x (lift(ns_qs h x)))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; ns_pf_phase_gam]; ALL_TAC] THEN
    MATCH_MP_TAC HAS_DERIVATIVE_PASTECART THEN REWRITE_TAC[HAS_DERIVATIVE_ID] THEN
    ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS; ETA_AX];
    ALL_TAC] THEN
  REWRITE_TAC[partial_derivative] THEN
  FIRST_ASSUM(SUBST1_TAC o SYM o MATCH_MP FRECHET_DERIVATIVE_AT) THEN REWRITE_TAC[] THEN
  AP_TERM_TAC THEN REWRITE_TAC[GSYM partial_derivative] THEN
  ASM_SIMP_TAC[NS_PF_PHASE_QS_PD]);;

let NS_PF_PHASE_PASTECART_DECOMP = prove
 (`!i (th:real^1). 1 <= i /\ i <= 3
     ==> pastecart (basis i:real^3) th =
         (basis i:real^(3,1)finite_sum) + drop th % (basis 4:real^(3,1)finite_sum)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_1] THEN
  X_GEN_TAC `k:num` THEN STRIP_TAC THEN
  ASM_SIMP_TAC[pastecart; LAMBDA_BETA; DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_1;
               VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; BASIS_COMPONENT] THEN
  SUBGOAL_THEN `k = 1 \/ k = 2 \/ k = 3 \/ k = 4` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ARITH; drop] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; DIMINDEX_1; ARITH] THEN REAL_ARITH_TAC);;

let NS_PF_PHASE_OPEN_GAM_PREIMAGE = prove
 (`!h V. &0 < h /\ h < &1 / &2 /\ open V
         ==> open {x:real^3 | &0 < x$3 /\ ns_pf_phase_gam h x IN V}`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `{x:real^3 | &0 < x$3 /\ ns_pf_phase_gam h x IN V} =
                {x | x IN {x:real^3 | &0 < x$3} /\ ns_pf_phase_gam h x IN V}`
  SUBST1_TAC THENL [REWRITE_TAC[IN_ELIM_THM]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE THEN
  ASM_REWRITE_TAC[NS_PF_PHASE_OPEN_TPOS] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN
  ASM_SIMP_TAC[NS_PF_PHASE_GAM_SMOOTH; NS_PF_PHASE_OPEN_TPOS; ETA_AX]);;

let NS_PF_PHASE_QCLASS_V = prove
 (`!h V l (Phi:real^(3,1)finite_sum->real^N).
     &0 < h /\ h < &1 / &2 /\ open V /\ V SUBSET ns_pf_phase_U h /\
     ALL (\i. 1 <= i /\ i <= 3) l /\ smooth_map_on V Phi
     ==> ?Phi'. smooth_map_on V Phi' /\
                !x. &0 < x$3 /\ ns_pf_phase_gam h x IN V
                    ==> iterated_partial l (Phi o ns_pf_phase_gam h) x = Phi'(ns_pf_phase_gam h x)`,
  GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[iterated_partial; o_THM] THEN MESON_TAC[]; ALL_TAC] THEN
  GEN_TAC THEN REWRITE_TAC[ALL] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `Phi:real^(3,1)finite_sum->real^N`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Phi1:real^(3,1)finite_sum->real^N` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `\w. partial_derivative h' (Phi1:real^(3,1)finite_sum->real^N) w +
                  drop(ns_pf_phase_qd h h' w) % partial_derivative 4 Phi1 w` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; ETA_AX] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `ns_pf_phase_U h` THEN
    ASM_REWRITE_TAC[NS_PF_PHASE_QD_SMOOTH];
    ALL_TAC] THEN
  X_GEN_TAC `x:real^3` THEN STRIP_TAC THEN REWRITE_TAC[iterated_partial] THEN
  SUBGOAL_THEN
   `partial_derivative h' (iterated_partial t ((Phi:real^(3,1)finite_sum->real^N) o ns_pf_phase_gam h)) x =
    partial_derivative h' (Phi1 o ns_pf_phase_gam h) x`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `{x:real^3 | &0 < x$3 /\ ns_pf_phase_gam h x IN V}` THEN
    ASM_SIMP_TAC[NS_PF_PHASE_OPEN_GAM_PREIMAGE; IN_ELIM_THM; o_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_pf_phase_gam h differentiable at (x:real^3) /\
                (Phi1:real^(3,1)finite_sum->real^N) differentiable at (ns_pf_phase_gam h x)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THENL
     [EXISTS_TAC `{x:real^3 | &0 < x$3}` THEN
      ASM_SIMP_TAC[NS_PF_PHASE_GAM_SMOOTH; NS_PF_PHASE_OPEN_TPOS; IN_ELIM_THM];
      EXISTS_TAC `V:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CHAIN; NS_PF_PHASE_GAM_PD; NS_PF_PHASE_PASTECART_DECOMP] THEN
  SUBGOAL_THEN `linear(frechet_derivative (Phi1:real^(3,1)finite_sum->real^N)
                                          (at (ns_pf_phase_gam h x)))`
  ASSUME_TAC THENL [MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[LINEAR_ADD; LINEAR_CMUL] THEN REWRITE_TAC[partial_derivative]);;

let NS_PF_PHASE_QCLASS_BOUND_V = prove
 (`!h V (Phi:real^(3,1)finite_sum->real^N) K l.
     &0 < h /\ h < &1 / &2 /\ open V /\ V SUBSET ns_pf_phase_U h /\ smooth_map_on V Phi /\
     compact K /\ K SUBSET V /\ ALL (\i. 1 <= i /\ i <= 3) l
     ==> ?C. !x. &0 < x$3 /\ ns_pf_phase_gam h x IN K
                 ==> norm(iterated_partial l (Phi o ns_pf_phase_gam h) x) <= C`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `V:real^(3,1)finite_sum->bool`; `l:num list`;
                 `Phi:real^(3,1)finite_sum->real^N`] NS_PF_PHASE_QCLASS_V) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `Phi':real^(3,1)finite_sum->real^N` STRIP_ASSUME_TAC) THEN
  SUBGOAL_THEN `bounded(IMAGE (Phi':real^(3,1)finite_sum->real^N) K)` MP_TAC THENL
   [MATCH_MP_TAC COMPACT_IMP_BOUNDED THEN MATCH_MP_TAC COMPACT_CONTINUOUS_IMAGE THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN
    EXISTS_TAC `V:real^(3,1)finite_sum->bool` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS_ON THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[BOUNDED_POS; FORALL_IN_IMAGE] THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  EXISTS_TAC `B:real` THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_pf_phase_gam h x IN (V:real^(3,1)finite_sum->bool)` ASSUME_TAC THENL
   [ASM SET_TAC[]; ALL_TAC] THEN
  ASM_SIMP_TAC[]);;

print_string "NS_PF_PHASE_F5_LOADED\n";;

(* ========================================================================= *)
(* Fragment f6: the base field in charts.  Smoothness of u_B on t < 1, the  *)
(* physical point of a chart point (ns_pf_phase_ppt), smoothness of the     *)
(* chart coefficients F = V / R and G for T > 0, the similarity identity    *)
(* ppt = sim_point(Q qs, Xc, ceta) (NS_PF_PHASE_PPT_SIM) and the            *)
(* decompositions F = qs^(-A-1/2) Fp(Xc, ceta) + qs^(-A) e_theta(w) / R,    *)
(* G = qs^(-A) (U(Xc, ceta) + e_z(w)) with the (5.42) error functions.      *)
(* ========================================================================= *)

let NS_PF_PHASE_FIXED_BASICS = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> &0 < ns69_h c /\ ns69_h c < &1 / &100 /\ &0 < ns69_Xa c /\ ns69_Xa c < ns69_Xb c`,
  GEN_TAC THEN REWRITE_TAC[ns69_fixed] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[ns_leading_profiles] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_REAL_ARITH_TAC);;

let NS_PF_PHASE_OPEN_T1 = prove
 (`open {z:real^(3,1)finite_sum | drop(sndcart z) < &1}`,
  SUBGOAL_THEN `{z:real^(3,1)finite_sum | drop(sndcart z) < &1} =
                {z | (\z. lift(drop(sndcart z))) z IN {y:real^1 | y$1 < &1}}`
  SUBST1_TAC THENL [REWRITE_TAC[EXTENSION; IN_ELIM_THM; GSYM drop; LIFT_DROP]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_LT] THEN GEN_TAC THEN
  MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN NS_PF_PHASE_LINEAR_LIFT_TAC);;

let NS_PF_PHASE_UB_SMOOTH = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> smooth_map_on {z:real^(3,1)finite_sum | drop(sndcart z) < &1} (ns69_uB c)`,
  GEN_TAC THEN REWRITE_TAC[ns69_fixed; ns_base_field; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  REWRITE_TAC[ns69_uB] THEN MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN
  ASM_SIMP_TAC[NS_PF_PHASE_OPEN_T1; SMOOTH_MAP_ON_NS_CURL; ETA_AX]);;

(* The physical point (r, 0, z, t) at angle 0 of a chart point x of band n.   *)
let ns_pf_phase_ppt = new_definition
 `ns_pf_phase_ppt h n (x:real^3) =
    pastecart (vector[(ns_unchart h n x)$1; &0; (ns_unchart h n x)$2]:real^3)
              (lift((ns_unchart h n x)$3)):real^(3,1)finite_sum`;;

let NS_PF_PHASE_BCYL_PPT = prove
 (`!(c:ns69ctx) n x. ns_bcyl c (ns_unchart (ns69_h c) n x) = ns69_uB c (ns_pf_phase_ppt (ns69_h c) n x)`,
  REWRITE_TAC[ns_bcyl; ns_pf_phase_ppt]);;

let NS_PF_PHASE_OPEN_TPOS2 = prove
 (`open {x:real^3 | &0 < x$1 /\ &0 < x$3}`,
  SUBGOAL_THEN `{x:real^3 | &0 < x$1 /\ &0 < x$3} = {x | x$1 > &0} INTER {x | x$3 > &0}`
  SUBST1_TAC THENL [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt]; ALL_TAC] THEN
  MATCH_MP_TAC OPEN_INTER THEN REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT]);;

let NS_PF_PHASE_PPT_SMOOTH = prove
 (`!h n s. open s ==> smooth_map_on s (ns_pf_phase_ppt h n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN
   `ns_pf_phase_ppt h n =
    (\x:real^3. pastecart (vec 0:real^3) (lift(&1)) +
                pastecart (vector[sqrt(ns_bQ n) * x$1; &0; ns_bQ n rpow ns_dexp h * x$2]:real^3)
                          (lift(--(ns_bQ n * x$3))))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; ns_pf_phase_ppt; ns_unchart; VECTOR_3; PASTECART_ADD; PASTECART_INJ] THEN
    GEN_TAC THEN REWRITE_TAC[GSYM LIFT_ADD; LIFT_EQ] THEN
    REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_ADD_COMPONENT; VEC_COMPONENT; VECTOR_3] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_ADD_OPEN THEN ASM_REWRITE_TAC[SMOOTH_MAP_ON_CONST] THEN
  MATCH_MP_TAC NS_PF_PHASE_SMOOTH_LINEAR THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[linear; PASTECART_ADD; GSYM PASTECART_CMUL; PASTECART_INJ] THEN
  REWRITE_TAC[GSYM LIFT_ADD; GSYM LIFT_CMUL; LIFT_EQ] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
              VECTOR_3] THEN
  REAL_ARITH_TAC);;

let NS_PF_PHASE_PPT_T1 = prove
 (`!h n x:real^3. &0 < x$3 ==> drop(sndcart(ns_pf_phase_ppt h n x)) < &1`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_pf_phase_ppt; SNDCART_PASTECART; LIFT_DROP; ns_unchart; VECTOR_3] THEN
  MP_TAC(SPEC `n:num` NS_PF_PHASE_BQ) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_bQ n * (x:real^3)$3` MP_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC]);;

(* The base velocity read at the chart point is smooth for T > 0.           *)
let NS_PF_PHASE_UBPPT_SMOOTH = prove
 (`!(c:ns69ctx) n. ns69_fixed c
     ==> smooth_map_on {x:real^3 | &0 < x$3} (\x. ns69_uB c (ns_pf_phase_ppt (ns69_h c) n x))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x:real^3. ns69_uB c (ns_pf_phase_ppt (ns69_h c) n x)) =
                ns69_uB c o ns_pf_phase_ppt (ns69_h c) n` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
  EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
  ASM_SIMP_TAC[NS_PF_PHASE_OPEN_TPOS; NS_PF_PHASE_OPEN_T1; NS_PF_PHASE_UB_SMOOTH;
               NS_PF_PHASE_PPT_SMOOTH] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN SIMP_TAC[NS_PF_PHASE_PPT_T1]);;

let NS_PF_PHASE_BCHART_EQ = prove
 (`!(c:ns69ctx) n x.
     ns_bchart c n x = ns_bQ n rpow ns_aexp (ns69_h c) % ns69_uB c (ns_pf_phase_ppt (ns69_h c) n x)`,
  REWRITE_TAC[ns_bchart; NS_PF_PHASE_BCYL_PPT]);;

let NS_PF_PHASE_BF_SMOOTH = prove
 (`!(c:ns69ctx) n. ns69_fixed c
     ==> smooth_map_on {x:real^3 | &0 < x$1 /\ &0 < x$3} (lift o ns_bF c n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(lift o ns_bF c n) =
                (\x:real^3. lift((ns_bQ n rpow ns_aexp (ns69_h c) *
                                 (ns69_uB c (ns_pf_phase_ppt (ns69_h c) n x))$2) / x$1))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_bF; NS_PF_PHASE_BCHART_EQ; VECTOR_MUL_COMPONENT]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {x:real^3 | &0 < x$1 /\ &0 < x$3}
                  (\x. lift((ns69_uB c (ns_pf_phase_ppt (ns69_h c) n x))$2)) /\
                smooth_map_on {x:real^3 | &0 < x$1 /\ &0 < x$3} (\x. lift(x$1)) /\
                (!x. x IN {x:real^3 | &0 < x$1 /\ &0 < x$3} ==> ~(x$1 = &0)) /\
                open {x:real^3 | &0 < x$1 /\ &0 < x$3}`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_PF_PHASE_OPEN_TPOS2] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN REWRITE_TAC[NS_PF_PHASE_OPEN_TPOS2] THEN
      MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{x:real^3 | &0 < x$3}` THEN
      ASM_SIMP_TAC[NS_PF_PHASE_UBPPT_SMOOTH] THEN SET_TAC[];
      SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE; NS_PF_PHASE_OPEN_TPOS2];
      SIMP_TAC[IN_ELIM_THM; REAL_LT_IMP_NZ]];
    ALL_TAC] THEN
  NS_PF_PHASE_SMOOTH_ASM_TAC);;

let NS_PF_PHASE_BG_SMOOTH = prove
 (`!(c:ns69ctx) n. ns69_fixed c
     ==> smooth_map_on {x:real^3 | &0 < x$3} (lift o ns_bG c n)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(lift o ns_bG c n) =
                (\x:real^3. lift(ns_bQ n rpow ns_aexp (ns69_h c) *
                                 (ns69_uB c (ns_pf_phase_ppt (ns69_h c) n x))$3))`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_bG; NS_PF_PHASE_BCHART_EQ; VECTOR_MUL_COMPONENT]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on {x:real^3 | &0 < x$3}
                  (\x. lift((ns69_uB c (ns_pf_phase_ppt (ns69_h c) n x))$3)) /\
                open {x:real^3 | &0 < x$3}`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[NS_PF_PHASE_OPEN_TPOS] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN REWRITE_TAC[NS_PF_PHASE_OPEN_TPOS] THEN
    ASM_SIMP_TAC[NS_PF_PHASE_UBPPT_SMOOTH];
    ALL_TAC] THEN
  NS_PF_PHASE_SMOOTH_ASM_TAC);;

(* The similarity identity: the physical point of a chart point x (T > 0)  *)
(* is the similarity point of (q, X, eta) = (Q qs(x), Xc(x), ceta(x)).      *)
let NS_PF_PHASE_PPT_SIM = prove
 (`!h n x:real^3.
     &0 < h /\ h < &1 / &2 /\ &0 < x$1 /\ &0 < x$3
     ==> ns_pf_phase_ppt h n x =
         ns_sim_point h (vector[ns_bQ n * ns_qs h x; ns_Xc h x; ns_ceta h x])`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_pf_phase_ppt; ns_sim_point; ns_unchart; ns_Xc; ns_ceta; ns_dexp; VECTOR_3;
              PASTECART_INJ; LIFT_EQ] THEN
  MP_TAC(SPECL [`h:real`; `(x:real^3)$2`; `(x:real^3)$3`] NS_Q_ROOT) THEN
  ASM_REWRITE_TAC[GSYM ns_qs] THEN
  SUBGOAL_THEN `ns_q h ((x:real^3)$2) (x$3) = ns_qs h x` SUBST1_TAC THENL
   [REWRITE_TAC[ns_qs]; ALL_TAC] THEN
  ABBREV_TAC `q = ns_qs h (x:real^3)` THEN STRIP_TAC THEN
  MP_TAC(SPEC `n:num` NS_PF_PHASE_BQ) THEN
  ABBREV_TAC `Q = ns_bQ n` THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < q rpow (&1 / &2 - h)` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `&2 * (Q * q) * (x:real^3)$1 pow 2 / (&2 * q) = Q * x$1 pow 2` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < q` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_SIMP_TAC[SQRT_MUL; REAL_LT_IMP_LE; REAL_LE_POW_2; POW_2_SQRT];
    ASM_SIMP_TAC[RPOW_MUL] THEN UNDISCH_TAC `&0 < q rpow (&1 / &2 - h)` THEN
    CONV_TAC REAL_FIELD;
    SUBGOAL_THEN `(Q * q) * (&1 - ((x:real^3)$2 / q rpow (&1 / &2 - h)) pow 2) = Q * x$3`
      (fun th -> REWRITE_TAC[th]) THEN
    SUBGOAL_THEN `(q rpow (&1 / &2 - h)) pow 2 = q / q rpow (&2 * h)` ASSUME_TAC THENL
     [ASM_SIMP_TAC[GSYM RPOW_POW; RPOW_RPOW; REAL_LT_IMP_LE] THEN
      SUBGOAL_THEN `(&1 / &2 - h) * &2 = &1 - &2 * h` SUBST1_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[RPOW_SUB] THEN REWRITE_TAC[RPOW_POW; REAL_POW_1];
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 < q rpow (&2 * h)` ASSUME_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_DIV] THEN ASM_REWRITE_TAC[] THEN
    UNDISCH_TAC `q - (x:real^3)$2 pow 2 * q rpow (&2 * h) = x$3` THEN
    UNDISCH_TAC `&0 < q` THEN UNDISCH_TAC `&0 < q rpow (&2 * h)` THEN
    CONV_TAC REAL_FIELD]);;

(* The similarity point of a chart point and the two (5.42) error functions. *)
let ns_pf_phase_wpt = new_definition
 `ns_pf_phase_wpt h n (x:real^3) = vector[ns_bQ n * ns_qs h x; ns_Xc h x; ns_ceta h x]:real^3`;;

let ns_pf_phase_eth = new_definition
 `ns_pf_phase_eth (c:ns69ctx) (w:real^3) =
    w$1 rpow (&1 / &2 + ns69_h c) * (ns69_uB c (ns_sim_point (ns69_h c) w))$2 -
    ns_profE (ns69_Fp c) (w$2) (w$3)`;;

let ns_pf_phase_ez = new_definition
 `ns_pf_phase_ez (c:ns69ctx) (w:real^3) =
    w$1 rpow (&1 / &2 + ns69_h c) * (ns69_uB c (ns_sim_point (ns69_h c) w))$3 -
    ns_pv (ns69_U c) (w$2) (w$3)`;;

let NS_PF_PHASE_UB_WPT = prove
 (`!(c:ns69ctx) n x.
     &0 < ns69_h c /\ ns69_h c < &1 / &2 /\ &0 < x$1 /\ &0 < x$3
     ==> ns_bQ n rpow ns_aexp (ns69_h c) * (ns69_uB c (ns_pf_phase_ppt (ns69_h c) n x))$2 =
         ns_qs (ns69_h c) x rpow (--ns_aexp (ns69_h c)) *
         (ns_profE (ns69_Fp c) (ns_Xc (ns69_h c) x) (ns_ceta (ns69_h c) x) +
          ns_pf_phase_eth c (ns_pf_phase_wpt (ns69_h c) n x)) /\
         ns_bQ n rpow ns_aexp (ns69_h c) * (ns69_uB c (ns_pf_phase_ppt (ns69_h c) n x))$3 =
         ns_qs (ns69_h c) x rpow (--ns_aexp (ns69_h c)) *
         (ns_pv (ns69_U c) (ns_Xc (ns69_h c) x) (ns_ceta (ns69_h c) x) +
          ns_pf_phase_ez c (ns_pf_phase_wpt (ns69_h c) n x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ASM_SIMP_TAC[NS_PF_PHASE_PPT_SIM; GSYM ns_pf_phase_wpt] THEN
  REWRITE_TAC[ns_pf_phase_eth; ns_pf_phase_ez] THEN
  REWRITE_TAC[ns_pf_phase_wpt; VECTOR_3] THEN
  REWRITE_TAC[REAL_ARITH `a + b - a:real = b`; GSYM ns_pf_phase_wpt] THEN
  ABBREV_TAC `u = ns69_uB c (ns_sim_point (ns69_h c) (ns_pf_phase_wpt (ns69_h c) n x))` THEN
  MP_TAC(SPEC `n:num` NS_PF_PHASE_BQ) THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < ns_qs (ns69_h c) x` ASSUME_TAC THENL
   [REWRITE_TAC[ns_qs] THEN ASM_SIMP_TAC[NS_Q_ROOT]; ALL_TAC] THEN
  REWRITE_TAC[ns_aexp] THEN
  ASM_SIMP_TAC[RPOW_MUL; RPOW_NEG; REAL_MUL_ASSOC] THEN
  SUBGOAL_THEN `~(ns_qs (ns69_h c) x rpow (&1 / &2 + ns69_h c) = &0)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONV_TAC REAL_FIELD);;

let NS_PF_PHASE_BF_DECOMP = prove
 (`!(c:ns69ctx) n x.
     &0 < ns69_h c /\ ns69_h c < &1 / &2 /\ &0 < x$1 /\ &0 < x$3
     ==> ns_bF c n x =
         ns_qs (ns69_h c) x rpow (--ns_aexp (ns69_h c) - &1 / &2) *
         ns_pv (ns69_Fp c) (ns_Xc (ns69_h c) x) (ns_ceta (ns69_h c) x) +
         ns_qs (ns69_h c) x rpow (--ns_aexp (ns69_h c)) *
         ns_pf_phase_eth c (ns_pf_phase_wpt (ns69_h c) n x) / x$1`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_bF; NS_PF_PHASE_BCHART_EQ; VECTOR_MUL_COMPONENT] THEN
  ASM_SIMP_TAC[NS_PF_PHASE_UB_WPT] THEN
  SUBGOAL_THEN `&0 < ns_qs (ns69_h c) x` ASSUME_TAC THENL
   [REWRITE_TAC[ns_qs] THEN ASM_SIMP_TAC[NS_Q_ROOT]; ALL_TAC] THEN
  ABBREV_TAC `q = ns_qs (ns69_h c) x` THEN
  REWRITE_TAC[ns_profE; ns_Xc] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `sqrt(&2 * (x:real^3)$1 pow 2 / (&2 * q)) = x$1 / sqrt q` SUBST1_TAC THENL
   [SUBGOAL_THEN `&2 * (x:real^3)$1 pow 2 / (&2 * q) = x$1 pow 2 / q` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < q` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    ASM_SIMP_TAC[SQRT_DIV; REAL_LE_POW_2; REAL_LT_IMP_LE; POW_2_SQRT];
    ALL_TAC] THEN
  SUBGOAL_THEN `q rpow (--ns_aexp (ns69_h c) - &1 / &2) = q rpow (--ns_aexp (ns69_h c)) / sqrt q`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RPOW_SUB; RPOW_SQRT; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt q` ASSUME_TAC THENL [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  UNDISCH_TAC `&0 < (x:real^3)$1` THEN UNDISCH_TAC `&0 < sqrt q` THEN CONV_TAC REAL_FIELD);;

let NS_PF_PHASE_BG_DECOMP = prove
 (`!(c:ns69ctx) n x.
     &0 < ns69_h c /\ ns69_h c < &1 / &2 /\ &0 < x$1 /\ &0 < x$3
     ==> ns_bG c n x =
         ns_qs (ns69_h c) x rpow (--ns_aexp (ns69_h c)) *
         (ns_pv (ns69_U c) (ns_Xc (ns69_h c) x) (ns_ceta (ns69_h c) x) +
          ns_pf_phase_ez c (ns_pf_phase_wpt (ns69_h c) n x))`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[ns_bG; NS_PF_PHASE_BCHART_EQ; VECTOR_MUL_COMPONENT] THEN
  ASM_SIMP_TAC[NS_PF_PHASE_UB_WPT]);;

print_string "NS_PF_PHASE_F6_LOADED\n";;

(* ========================================================================= *)
(* Fragment f7: base chart jets. Rescaling of the first similarity variable  *)
(* (NS_PF_PHASE_SCALE_PARTIALS), smoothness of the similarity point and of   *)
(* the (5.42) error functions, the (5.42) clause (NS_PF_PHASE_542), rescaled *)
(* error jets O(eps^2) (NS_PF_PHASE_ERR_JETS), the chart region W            *)
(* (ns_pf_phase_wreg) with its compact box, jets of the explicit factors, of *)
(* the profiles and of the errors composed with the similarity map, and the  *)
(* result NS_PF_PHASE_BASE_JETS: all jets of F_n and G_n on W are bounded    *)
(* uniformly in large bands, and their jets minus the leading parts          *)
(* qs^(-A-1/2) Fp(Xc, ceta), qs^(-A) U(Xc, ceta) are O(eps^2).               *)
(* ========================================================================= *)

(* Rescaling the first variable: (f o L_Q)(y) = f(Q y1, y2, y3).             *)
let ns_pf_phase_lq = new_definition
 `ns_pf_phase_lq Q (y:real^3) = vector[Q * y$1; y$2; y$3]:real^3`;;

let NS_PF_PHASE_LQ_LINEAR = prove
 (`!Q. linear(ns_pf_phase_lq Q)`,
  REWRITE_TAC[linear; ns_pf_phase_lq; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3;
              VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN REAL_ARITH_TAC);;

let NS_PF_PHASE_LQ_BASIS = prove
 (`!Q i. 1 <= i /\ i <= 3
         ==> ns_pf_phase_lq Q (basis i) = (if i = 1 then Q else &1) % basis i`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3` MP_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ARITH] THEN
  SIMP_TAC[ns_pf_phase_lq; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_MUL_COMPONENT;
           BASIS_COMPONENT; ARITH] THEN REAL_ARITH_TAC);;

let NS_PF_PHASE_OPEN_LQ_PREIMAGE = prove
 (`!Q s. open s ==> open {y:real^3 | ns_pf_phase_lq Q y IN s}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  ASM_SIMP_TAC[LINEAR_CONTINUOUS_AT; NS_PF_PHASE_LQ_LINEAR; ETA_AX]);;

let NS_PF_PHASE_SCALE_PARTIALS = prove
 (`!Q (f:real^3->real^N) s l.
     open s /\ smooth_map_on s f /\ ALL (\i. 1 <= i /\ i <= 3) l
     ==> !y. ns_pf_phase_lq Q y IN s
             ==> iterated_partial l (f o ns_pf_phase_lq Q) y =
                 Q pow (ns_qcount l) % iterated_partial l f (ns_pf_phase_lq Q y)`,
  GEN_TAC THEN GEN_TAC THEN GEN_TAC THEN LIST_INDUCT_TAC THENL
   [REWRITE_TAC[iterated_partial; ns_qcount; FILTER; LENGTH; real_pow; VECTOR_MUL_LID; o_THM];
    ALL_TAC] THEN
  REWRITE_TAC[ALL] THEN STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o check (is_imp o concl)) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN X_GEN_TAC `y:real^3` THEN DISCH_TAC THEN
  REWRITE_TAC[iterated_partial] THEN
  SUBGOAL_THEN
   `partial_derivative h (iterated_partial t ((f:real^3->real^N) o ns_pf_phase_lq Q)) y =
    partial_derivative h (\y. Q pow (ns_qcount t) % iterated_partial t f (ns_pf_phase_lq Q y)) y`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN
    EXISTS_TAC `{y:real^3 | ns_pf_phase_lq Q y IN s}` THEN
    ASM_SIMP_TAC[NS_PF_PHASE_OPEN_LQ_PREIMAGE; IN_ELIM_THM];
    ALL_TAC] THEN
  SUBGOAL_THEN `(iterated_partial t (f:real^3->real^N)) differentiable at (ns_pf_phase_lq Q y)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `s:real^3->bool` THEN
    ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL];
    ALL_TAC] THEN
  SUBGOAL_THEN `(\y. iterated_partial t (f:real^3->real^N) (ns_pf_phase_lq Q y)) differentiable at y`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(\y. iterated_partial t (f:real^3->real^N) (ns_pf_phase_lq Q y)) =
                  iterated_partial t f o ns_pf_phase_lq Q` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN
    ASM_SIMP_TAC[DIFFERENTIABLE_LINEAR; NS_PF_PHASE_LQ_LINEAR];
    ALL_TAC] THEN
  ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CMUL] THEN
  SUBGOAL_THEN `partial_derivative h (\y. iterated_partial t (f:real^3->real^N) (ns_pf_phase_lq Q y)) y =
                (if h = 1 then Q else &1) %
                partial_derivative h (iterated_partial t f) (ns_pf_phase_lq Q y)`
  SUBST1_TAC THENL
   [SUBGOAL_THEN `(\y. iterated_partial t (f:real^3->real^N) (ns_pf_phase_lq Q y)) =
                  iterated_partial t f o ns_pf_phase_lq Q` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    ASM_SIMP_TAC[PARTIAL_DERIVATIVE_CHAIN; DIFFERENTIABLE_LINEAR; NS_PF_PHASE_LQ_LINEAR;
                 PARTIAL_DERIVATIVE_LINEAR; NS_PF_PHASE_LQ_BASIS] THEN
    SUBGOAL_THEN `linear(frechet_derivative (iterated_partial t (f:real^3->real^N))
                                            (at (ns_pf_phase_lq Q y)))`
    ASSUME_TAC THENL [MATCH_MP_TAC LINEAR_FRECHET_DERIVATIVE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    ASM_SIMP_TAC[LINEAR_CMUL] THEN REWRITE_TAC[partial_derivative];
    ALL_TAC] THEN
  REWRITE_TAC[VECTOR_MUL_ASSOC; ns_qcount; FILTER] THEN
  COND_CASES_TAC THEN ASM_REWRITE_TAC[LENGTH; real_pow; REAL_MUL_RID] THEN
  REWRITE_TAC[REAL_MUL_SYM]);;

let NS_PF_PHASE_OPEN_S0 = prove
 (`open {w:real^3 | &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1}`,
  SUBGOAL_THEN `{w:real^3 | &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1} =
                {w | w$1 > &0} INTER {w | w$2 > &0} INTER {w | w$3 < &1} INTER {w | w$3 > --(&1)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
  REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT]);;

let NS_PF_PHASE_OPEN_STRIP2 = prove
 (`open {w:real^2 | &0 < w$1 /\ abs(w$2) < &1}`,
  SUBGOAL_THEN `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1} =
                {w | w$1 > &0} INTER {w | w$2 < &1} INTER {w | w$2 > --(&1)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
  REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT]);;

let NS_PF_PHASE_PROFILES_SMOOTH = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> smooth_map_on {w:real^2 | &0 < w$1 /\ abs(w$2) < &1} (ns69_Fp c) /\
         smooth_map_on {w:real^2 | &0 < w$1 /\ abs(w$2) < &1} (ns69_U c)`,
  GEN_TAC THEN REWRITE_TAC[ns69_fixed; ns_leading_profiles] THEN STRIP_TAC THEN
  CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `V:real^2->bool` THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `{w:real^2 | --d0 < w$1 /\ abs(w$2) < &1} SUBSET V` THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN DISCH_THEN(fun th -> REPEAT STRIP_TAC THEN
    MATCH_MP_TAC th) THEN ASM_REAL_ARITH_TAC);;

let NS_PF_PHASE_SIM_SMOOTH = prove
 (`!h. smooth_map_on {w:real^3 | &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1} (ns_sim_point h)`,
  GEN_TAC THEN
  SUBGOAL_THEN `ns_sim_point h =
                (\w:real^3. pastecart (vector[sqrt(&2 * w$1 * w$2); &0; w$1 rpow (&1 / &2 - h) * w$3]:real^3)
                                      (lift(&1 - w$1 * (&1 - w$3 pow 2))))`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; ns_sim_point]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN REWRITE_TAC[NS_PF_PHASE_OPEN_S0] THEN
  SUBGOAL_THEN `(!k. smooth_map_on {w:real^3 | &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1} (\w. lift(w$k))) /\
                (!w. w IN {w:real^3 | &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1} ==> &0 < w$1) /\
                (!w. w IN {w:real^3 | &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1} ==> &0 < &2 * w$1 * w$2)`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE; NS_PF_PHASE_OPEN_S0; IN_ELIM_THM] THEN
    REPEAT STRIP_TAC THEN REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC NS_PF_PHASE_OPEN_S0 THEN DISCH_TAC THEN
  CONJ_TAC THENL [ALL_TAC; NS_PF_PHASE_SMOOTH_ASM_TAC] THEN
  MP_TAC(ISPECL [`{w:real^3 | &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1}`;
                 `\w:real^3. vector[sqrt(&2 * w$1 * w$2); &0; w$1 rpow (&1 / &2 - h) * w$3]:real^3`]
                SMOOTH_MAP_ON_COMPONENTWISE) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIMINDEX_3; ARITH_RULE `1 <= k /\ k <= 3 <=> k = 1 \/ k = 2 \/ k = 3`] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[VECTOR_3] THEN NS_PF_PHASE_SMOOTH_ASM_TAC);;

let NS_PF_PHASE_SIM_T1 = prove
 (`!h w:real^3. &0 < w$1 /\ abs(w$3) < &1 ==> drop(sndcart(ns_sim_point h w)) < &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_sim_point; SNDCART_PASTECART; LIFT_DROP] THEN
  SUBGOAL_THEN `&0 < (w:real^3)$1 * (&1 - w$3 pow 2)` MP_TAC THENL
   [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC(REAL_ARITH `x pow 2 < &1 ==> &0 < &1 - x pow 2`) THEN
    ASM_REWRITE_TAC[ABS_SQUARE_LT_1];
    REAL_ARITH_TAC]);;

let NS_PF_PHASE_P23_SMOOTH = prove
 (`!(f:real^2->real^1).
     smooth_map_on {w:real^2 | &0 < w$1 /\ abs(w$2) < &1} f
     ==> smooth_map_on {w:real^3 | &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1}
                       (\w. lift(drop(f(vector[w$2; w$3]))))`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[LIFT_DROP] THEN
  SUBGOAL_THEN `(\w:real^3. (f:real^2->real^1)(vector[w$2; w$3])) = f o (\w:real^3. vector[w$2; w$3]:real^2)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
  EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1}` THEN
  ASM_REWRITE_TAC[NS_PF_PHASE_OPEN_S0; NS_PF_PHASE_OPEN_STRIP2] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; VECTOR_2] THEN SIMP_TAC[];
    MATCH_MP_TAC NS_PF_PHASE_SMOOTH_LINEAR THEN REWRITE_TAC[NS_PF_PHASE_OPEN_S0] THEN
    REWRITE_TAC[linear; CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT]]);;

let NS_PF_PHASE_UBSIM_SMOOTH = prove
 (`!(c:ns69ctx) k.
     ns69_fixed c
     ==> smooth_map_on {w:real^3 | &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1}
                       (\w. lift((ns69_uB c (ns_sim_point (ns69_h c) w))$k))`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN
  REWRITE_TAC[NS_PF_PHASE_OPEN_S0] THEN
  SUBGOAL_THEN `(\w:real^3. ns69_uB c (ns_sim_point (ns69_h c) w)) =
                ns69_uB c o ns_sim_point (ns69_h c)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
  EXISTS_TAC `{z:real^(3,1)finite_sum | drop(sndcart z) < &1}` THEN
  ASM_SIMP_TAC[NS_PF_PHASE_OPEN_S0; NS_PF_PHASE_OPEN_T1; NS_PF_PHASE_UB_SMOOTH;
               NS_PF_PHASE_SIM_SMOOTH] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN
  SIMP_TAC[NS_PF_PHASE_SIM_T1]);;

let NS_PF_PHASE_ETH_SMOOTH = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> smooth_map_on {w:real^3 | &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1}
                       (\w. lift(ns_pf_phase_eth c w)) /\
         smooth_map_on {w:real^3 | &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1}
                       (\w. lift(ns_pf_phase_ez c w))`,
  GEN_TAC THEN DISCH_TAC THEN
  REWRITE_TAC[ns_pf_phase_eth; ns_pf_phase_ez; ns_profE; ns_pv] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_PROFILES_SMOOTH) THEN
  MP_TAC(SPEC `ns69_Fp c` NS_PF_PHASE_P23_SMOOTH) THEN
  MP_TAC(SPEC `ns69_U c` NS_PF_PHASE_P23_SMOOTH) THEN ASM_REWRITE_TAC[] THEN
  REPEAT DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `2`] NS_PF_PHASE_UBSIM_SMOOTH) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `3`] NS_PF_PHASE_UBSIM_SMOOTH) THEN ASM_REWRITE_TAC[] THEN
  REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(!k. smooth_map_on {w:real^3 | &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1} (\w. lift(w$k))) /\
                (!w. w IN {w:real^3 | &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1} ==> &0 < w$1) /\
                (!w. w IN {w:real^3 | &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1} ==> &0 < &2 * w$2) /\
                open {w:real^3 | &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1}`
  STRIP_ASSUME_TAC THENL
   [SIMP_TAC[SMOOTH_MAP_ON_LIFT_COORDINATE; NS_PF_PHASE_OPEN_S0; IN_ELIM_THM] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  CONJ_TAC THEN NS_PF_PHASE_SMOOTH_ASM_TAC);;

let NS_PF_PHASE_542 = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> !Xlo Xhi l. &0 < Xlo /\ Xlo < ns69_Xa c /\ ns69_Xb c < Xhi /\ ALL (\i. 1 <= i /\ i <= 3) l
         ==> ?C q1. &0 < q1 /\
               !w. &0 < w$1 /\ w$1 <= q1 /\ Xlo <= w$2 /\ w$2 <= Xhi /\ abs(w$3) < &1
                   ==> norm(iterated_partial l (\w. lift(ns_pf_phase_eth c w)) w)
                         <= C * w$1 rpow (&2 * ns69_h c - &(ns_qcount l)) /\
                       norm(iterated_partial l (\w. lift(ns_pf_phase_ez c w)) w)
                         <= C * w$1 rpow (&2 * ns69_h c - &(ns_qcount l))`,
  GEN_TAC THEN REWRITE_TAC[ns69_fixed; ns_base_field; LET_DEF; LET_END_DEF] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`Xlo:real`; `Xhi:real`; `l:num list`] o
    check (fun th -> try (let v,_ = dest_forall(concl th) in fst(dest_var v) = "Xlo") with _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `q1:real` THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:real^3` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `w:real^3`) THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_pf_phase_eth; ns_pf_phase_ez; ns69_uB; NORM_1] THEN SIMP_TAC[]);;

let NS_PF_PHASE_RPOW_SCALE_BOUND = prove
 (`!Q y1 c1 c2 a k C0.
     &0 < Q /\ &0 < c1 /\ c1 <= y1 /\ y1 <= c2 /\ &0 <= a
     ==> Q pow k * C0 * (Q * y1) rpow (a - &k) <=
         (abs C0 * c2 rpow a * c1 rpow (--(&k))) * Q rpow a`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < y1` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `Q pow k * C0 * (Q * y1) rpow (a - &k) =
                C0 * Q rpow a * (y1 rpow a * y1 rpow (--(&k)))`
  SUBST1_TAC THENL
   [ASM_SIMP_TAC[RPOW_MUL; RPOW_SUB; RPOW_NEG; RPOW_POW] THEN
    SUBGOAL_THEN `&0 < Q pow k /\ &0 < y1 pow k` MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Q rpow a /\ &0 <= y1 rpow a /\ y1 rpow a <= c2 rpow a /\
                &0 <= y1 rpow (--(&k)) /\ y1 rpow (--(&k)) <= c1 rpow (--(&k))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_POS_LE THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[RPOW_NEG; RPOW_POW] THEN MATCH_MP_TAC REAL_LE_INV2 THEN
      CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `abs C0 * Q rpow a * (c2 rpow a * c1 rpow (--(&k)))` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs C0 * Q rpow a * (y1 rpow a * y1 rpow (--(&k)))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_LT_IMP_LE] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[]];
    REAL_ARITH_TAC]);;

let NS_PF_PHASE_BQ_SMALL = prove
 (`!e. &0 < e ==> ?N. !n. N <= n ==> ns_bQ n <= e`,
  REPEAT STRIP_TAC THEN MP_TAC(SPECL [`0`; `&1`; `e:real`] NS_PF_PHASE_POLY_BQ) THEN
  ASM_REWRITE_TAC[REAL_LT_01; real_pow; REAL_MUL_LID] THEN
  MATCH_MP_TAC MONO_EXISTS THEN GEN_TAC THEN MATCH_MP_TAC MONO_FORALL THEN GEN_TAC THEN
  MATCH_MP_TAC MONO_IMP THEN REWRITE_TAC[] THEN
  MP_TAC(SPEC `n:num` NS_PF_PHASE_BQ) THEN SIMP_TAC[RPOW_POW; REAL_POW_1; REAL_LT_IMP_LE]);;

(* The rescaled error functions e(Q y1, y2, y3) have all jets O(eps^2) on a  *)
(* fixed box of (y1, y2, y3), eventually in the band.                         *)
let NS_PF_PHASE_ERR_JETS = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> !c1 c2 Xlo Xhi l.
           &0 < c1 /\ c1 < c2 /\ &0 < Xlo /\ Xlo < ns69_Xa c /\ ns69_Xb c < Xhi /\
           ALL (\i. 1 <= i /\ i <= 3) l
           ==> ?C N. !n y. N <= n /\ c1 < y$1 /\ y$1 < c2 /\ Xlo < y$2 /\ y$2 < Xhi /\ abs(y$3) < &1
                       ==> norm(iterated_partial l ((\w. lift(ns_pf_phase_eth c w)) o
                                                    ns_pf_phase_lq (ns_bQ n)) y)
                             <= C * ns_beps (ns69_h c) n pow 2 /\
                           norm(iterated_partial l ((\w. lift(ns_pf_phase_ez c w)) o
                                                    ns_pf_phase_lq (ns_bQ n)) y)
                             <= C * ns_beps (ns69_h c) n pow 2`,
  GEN_TAC THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`Xlo:real`; `Xhi:real`; `l:num list`] o MATCH_MP NS_PF_PHASE_542) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (X_CHOOSE_THEN `q1:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(SPEC `q1 / c2` NS_PF_PHASE_BQ_SMALL) THEN
  ANTS_TAC THENL [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `N:num`) THEN
  ABBREV_TAC `k = ns_qcount l` THEN
  EXISTS_TAC `abs C0 * c2 rpow (&2 * ns69_h c) * c1 rpow (--(&k))` THEN
  EXISTS_TAC `N:num` THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `Q = ns_bQ n` THEN
  SUBGOAL_THEN `&0 < Q /\ Q * c2 <= q1` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "Q" THEN REWRITE_TAC[NS_PF_PHASE_BQ] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 < c2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_pf_phase_lq Q (y:real^3) IN {w:real^3 | &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1}`
  ASSUME_TAC THENL
   [REWRITE_TAC[IN_ELIM_THM; ns_pf_phase_lq; VECTOR_3] THEN
    REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC REAL_LT_MUL) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_ETH_SMOOTH) THEN
  MP_TAC(ISPECL [`Q:real`; `\w:real^3. lift(ns_pf_phase_eth c w)`;
                 `{w:real^3 | &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1}`; `l:num list`]
         NS_PF_PHASE_SCALE_PARTIALS) THEN
  MP_TAC(ISPECL [`Q:real`; `\w:real^3. lift(ns_pf_phase_ez c w)`;
                 `{w:real^3 | &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1}`; `l:num list`]
         NS_PF_PHASE_SCALE_PARTIALS) THEN
  ASM_REWRITE_TAC[NS_PF_PHASE_OPEN_S0] THEN
  DISCH_THEN(MP_TAC o SPEC `y:real^3`) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  DISCH_THEN(MP_TAC o SPEC `y:real^3`) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `ns_pf_phase_lq Q (y:real^3)`) THEN
  REWRITE_TAC[ns_pf_phase_lq; VECTOR_3] THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC REAL_LT_MUL) THEN TRY ASM_REAL_ARITH_TAC THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `Q * c2` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[GSYM ns_pf_phase_lq] THEN STRIP_TAC THEN
  SUBGOAL_THEN `Q pow k * C0 * (Q * (y:real^3)$1) rpow (&2 * ns69_h c - &k) <=
                (abs C0 * c2 rpow (&2 * ns69_h c) * c1 rpow (--(&k))) * ns_beps (ns69_h c) n pow 2`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `ns_beps (ns69_h c) n pow 2 = Q rpow (&2 * ns69_h c)` SUBST1_TAC THENL
     [EXPAND_TAC "Q" THEN REWRITE_TAC[ns_beps] THEN
      SIMP_TAC[GSYM RPOW_POW; RPOW_RPOW; NS_PF_PHASE_BQ; REAL_LT_IMP_LE] THEN
      AP_TERM_TAC THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC NS_PF_PHASE_RPOW_SCALE_BOUND THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REWRITE_TAC[NORM_MUL; REAL_ABS_POW] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < Q ==> abs Q = Q`] THEN
  CONJ_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `Q pow k * C0 * (Q * (y:real^3)$1) rpow (&2 * ns69_h c - &k)` THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_SIMP_TAC[REAL_POW_LE; REAL_LT_IMP_LE]);;

(* The same with an eventual threshold N alongside the constant.            *)
let NS_PF_PHASE_FINITE_UNIFORM2 = prove
 (`!(P:A->real->num->bool) s.
     FINITE s /\ (!a C C' N N'. P a C N /\ C <= C' /\ N <= N' ==> P a C' N') /\
     (!a. a IN s ==> ?C N. P a C N)
     ==> ?C N. !a. a IN s ==> P a C N`,
  REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `f:A->real`) THEN
  FIRST_X_ASSUM(MP_TAC o GEN_REWRITE_RULE BINDER_CONV [RIGHT_IMP_EXISTS_THM]) THEN
  REWRITE_TAC[SKOLEM_THM] THEN DISCH_THEN(X_CHOOSE_TAC `g:A->num`) THEN
  EXISTS_TAC `sum s (\a. abs((f:A->real) a))` THEN EXISTS_TAC `nsum s (g:A->num)` THEN
  X_GEN_TAC `a:A` THEN DISCH_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN
  MAP_EVERY EXISTS_TAC [`(f:A->real) a`; `(g:A->num) a`] THEN ASM_SIMP_TAC[] THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`\a. abs((f:A->real) a)`; `s:A->bool`; `a:A`] SUM_DELETE) THEN
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&0 <= sum (s DELETE (a:A)) (\a. abs((f:A->real) a))` MP_TAC THENL
     [MATCH_MP_TAC SUM_POS_LE THEN REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
    REAL_ARITH_TAC;
    MP_TAC(ISPECL [`g:A->num`; `s:A->bool`; `a:A`] NSUM_DELETE) THEN
    ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

(* The chart region W (R in (r1,r2), |Z| < ze, 0 < T < t1, c1 < qs < c2) and *)
(* the compact box K of (x, qs x) used for the q-scale class.               *)
let ns_pf_phase_vbox = new_definition
 `ns_pf_phase_vbox r1 r2 ze t1 c1 c2 =
    interval(vector[r1; --ze; --t1]:real^3, vector[r2; ze; t1]) PCROSS
    interval(lift c1, lift c2)`;;

let ns_pf_phase_kbox = new_definition
 `ns_pf_phase_kbox r1 r2 ze t1 c1 c2 =
    interval[vector[r1; --ze; &0]:real^3, vector[r2; ze; t1]] PCROSS
    interval[lift c1, lift c2]`;;

let ns_pf_phase_wreg = new_definition
 `ns_pf_phase_wreg h r1 r2 ze t1 c1 c2 =
    {x:real^3 | &0 < x$3 /\ ns_pf_phase_gam h x IN ns_pf_phase_vbox r1 r2 ze t1 c1 c2}`;;

let ns_pf_phase_V = new_definition
 `ns_pf_phase_V h = ns_pf_phase_U h INTER {w:real^(3,1)finite_sum | &0 < (fstcart w)$1}`;;

let NS_PF_PHASE_WREG = prove
 (`!h r1 r2 ze t1 c1 c2 x.
     x IN ns_pf_phase_wreg h r1 r2 ze t1 c1 c2 <=>
     r1 < x$1 /\ x$1 < r2 /\ abs(x$2) < ze /\ &0 < x$3 /\ x$3 < t1 /\
     c1 < ns_qs h x /\ ns_qs h x < c2`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_pf_phase_wreg; ns_pf_phase_vbox; ns_pf_phase_gam; IN_ELIM_THM;
              PASTECART_IN_PCROSS; IN_INTERVAL; DIMINDEX_3; DIMINDEX_1; FORALL_3; FORALL_1;
              VECTOR_3; GSYM drop; LIFT_DROP] THEN
  REAL_ARITH_TAC);;

let NS_PF_PHASE_WREG_OPEN = prove
 (`!h r1 r2 ze t1 c1 c2. &0 < h /\ h < &1 / &2 ==> open(ns_pf_phase_wreg h r1 r2 ze t1 c1 c2)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_pf_phase_wreg] THEN
  MATCH_MP_TAC NS_PF_PHASE_OPEN_GAM_PREIMAGE THEN
  ASM_REWRITE_TAC[ns_pf_phase_vbox] THEN MATCH_MP_TAC OPEN_PCROSS THEN
  REWRITE_TAC[OPEN_INTERVAL]);;

let NS_PF_PHASE_WREG_KBOX = prove
 (`!h r1 r2 ze t1 c1 c2 x.
     x IN ns_pf_phase_wreg h r1 r2 ze t1 c1 c2
     ==> ns_pf_phase_gam h x IN ns_pf_phase_kbox r1 r2 ze t1 c1 c2`,
  REWRITE_TAC[NS_PF_PHASE_WREG] THEN
  REWRITE_TAC[ns_pf_phase_kbox; ns_pf_phase_gam; PASTECART_IN_PCROSS; IN_INTERVAL;
              DIMINDEX_3; DIMINDEX_1; FORALL_3; FORALL_1; VECTOR_3; GSYM drop; LIFT_DROP] THEN
  REAL_ARITH_TAC);;

let NS_PF_PHASE_KBOX_COMPACT = prove
 (`!r1 r2 ze t1 c1 c2. compact(ns_pf_phase_kbox r1 r2 ze t1 c1 c2)`,
  REWRITE_TAC[ns_pf_phase_kbox] THEN REPEAT GEN_TAC THEN
  MATCH_MP_TAC COMPACT_PCROSS THEN REWRITE_TAC[COMPACT_INTERVAL]);;

let NS_PF_PHASE_V_OPEN = prove
 (`!h. open(ns_pf_phase_V h)`,
  GEN_TAC THEN REWRITE_TAC[ns_pf_phase_V] THEN MATCH_MP_TAC OPEN_INTER THEN
  REWRITE_TAC[NS_PF_PHASE_OPEN_U] THEN
  SUBGOAL_THEN `{w:real^(3,1)finite_sum | &0 < (fstcart w)$1} =
                {w | (\w. lift((fstcart w)$1)) w IN {y:real^1 | y$1 > &0}}`
  SUBST1_TAC THENL [REWRITE_TAC[EXTENSION; IN_ELIM_THM; GSYM drop; LIFT_DROP; real_gt]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT] THEN GEN_TAC THEN
  MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN NS_PF_PHASE_LINEAR_LIFT_TAC);;

let NS_PF_PHASE_KBOX_V = prove
 (`!h r1 r2 ze t1 c1 c2.
     &0 < h /\ h < &1 / &2 /\ &0 < r1 /\ &0 < c1
     ==> ns_pf_phase_kbox r1 r2 ze t1 c1 c2 SUBSET ns_pf_phase_V h`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[SUBSET; ns_pf_phase_kbox; ns_pf_phase_V; ns_pf_phase_U; IN_INTER; IN_ELIM_THM] THEN
  REWRITE_TAC[FORALL_PASTECART; PASTECART_IN_PCROSS; FSTCART_PASTECART; SNDCART_PASTECART;
              IN_INTERVAL; DIMINDEX_3; DIMINDEX_1; FORALL_3; FORALL_1; VECTOR_3; GSYM drop;
              LIFT_DROP] THEN
  REPEAT STRIP_TAC THEN TRY(ASM_REAL_ARITH_TAC) THEN
  MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `(&1 - &2 * h) * drop y + &0` THEN CONJ_TAC THENL
   [REWRITE_TAC[REAL_ADD_RID] THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_ADD2 THEN REWRITE_TAC[REAL_LE_REFL] THEN
    NS_PF_PHASE_NONNEG_TAC]);;

(* The explicit factors of the decompositions as functions of (x, q).       *)
let ns_pf_phase_phiF1 = new_definition
 `ns_pf_phase_phiF1 h = \w:real^(3,1)finite_sum. lift(drop(sndcart w) rpow (--ns_aexp h - &1 / &2))`;;

let ns_pf_phase_phiF2 = new_definition
 `ns_pf_phase_phiF2 h =
    \w:real^(3,1)finite_sum. lift(drop(sndcart w) rpow (--ns_aexp h) / (fstcart w)$1)`;;

let ns_pf_phase_phiG = new_definition
 `ns_pf_phase_phiG h = \w:real^(3,1)finite_sum. lift(drop(sndcart w) rpow (--ns_aexp h))`;;

let ns_pf_phase_phiP = new_definition
 `ns_pf_phase_phiP h =
    \w:real^(3,1)finite_sum.
      vector[(fstcart w)$1 pow 2 / (&2 * drop(sndcart w));
             (fstcart w)$2 / drop(sndcart w) rpow ns_dexp h]:real^2`;;

let ns_pf_phase_phiQ = new_definition
 `ns_pf_phase_phiQ h =
    \w:real^(3,1)finite_sum.
      vector[drop(sndcart w); (fstcart w)$1 pow 2 / (&2 * drop(sndcart w));
             (fstcart w)$2 / drop(sndcart w) rpow ns_dexp h]:real^3`;;

let NS_PF_PHASE_PHI_GAM = prove
 (`!h x:real^3.
     (ns_pf_phase_phiF1 h o ns_pf_phase_gam h) x = lift(ns_qs h x rpow (--ns_aexp h - &1 / &2)) /\
     (ns_pf_phase_phiF2 h o ns_pf_phase_gam h) x = lift(ns_qs h x rpow (--ns_aexp h) / x$1) /\
     (ns_pf_phase_phiG h o ns_pf_phase_gam h) x = lift(ns_qs h x rpow (--ns_aexp h)) /\
     (ns_pf_phase_phiP h o ns_pf_phase_gam h) x = vector[ns_Xc h x; ns_ceta h x] /\
     (ns_pf_phase_phiQ h o ns_pf_phase_gam h) x = vector[ns_qs h x; ns_Xc h x; ns_ceta h x]`,
  REWRITE_TAC[o_THM; ns_pf_phase_phiF1; ns_pf_phase_phiF2; ns_pf_phase_phiG; ns_pf_phase_phiP;
              ns_pf_phase_phiQ; ns_pf_phase_gam; FSTCART_PASTECART; SNDCART_PASTECART;
              LIFT_DROP; ns_Xc; ns_ceta]);;

let NS_PF_PHASE_V_LEAVES = prove
 (`!h. (!k. smooth_map_on (ns_pf_phase_V h) (\w:real^(3,1)finite_sum. lift((fstcart w)$k))) /\
       smooth_map_on (ns_pf_phase_V h) (\w:real^(3,1)finite_sum. lift(drop(sndcart w))) /\
       (!w. w IN ns_pf_phase_V h ==> &0 < drop(sndcart w)) /\
       (!w. w IN ns_pf_phase_V h ==> ~((fstcart w)$1 = &0)) /\
       (!w. w IN ns_pf_phase_V h ==> ~(&2 * drop(sndcart w) = &0)) /\
       (!w. w IN ns_pf_phase_V h ==> ~(drop(sndcart w) rpow ns_dexp h = &0)) /\
       open(ns_pf_phase_V h)`,
  GEN_TAC THEN REWRITE_TAC[NS_PF_PHASE_V_OPEN] THEN
  SUBGOAL_THEN `!w. w IN ns_pf_phase_V h ==> &0 < drop(sndcart w) /\ &0 < (fstcart w)$1`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_pf_phase_V; ns_pf_phase_U; IN_INTER; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_PHASE_SMOOTH_LINEAR THEN
    REWRITE_TAC[NS_PF_PHASE_V_OPEN] THEN NS_PF_PHASE_LINEAR_LIFT_TAC;
    MATCH_MP_TAC NS_PF_PHASE_SMOOTH_LINEAR THEN
    REWRITE_TAC[NS_PF_PHASE_V_OPEN] THEN NS_PF_PHASE_LINEAR_LIFT_TAC;
    ASM_MESON_TAC[];
    ASM_MESON_TAC[REAL_LT_IMP_NZ];
    ASM_MESON_TAC[REAL_LT_IMP_NZ; REAL_ARITH `&0 < x ==> &0 < &2 * x`];
    ASM_MESON_TAC[REAL_LT_IMP_NZ; RPOW_POS_LT]]);;

let NS_PF_PHASE_PHI_SMOOTH = prove
 (`!h. smooth_map_on (ns_pf_phase_V h) (ns_pf_phase_phiF1 h) /\
       smooth_map_on (ns_pf_phase_V h) (ns_pf_phase_phiF2 h) /\
       smooth_map_on (ns_pf_phase_V h) (ns_pf_phase_phiG h) /\
       smooth_map_on (ns_pf_phase_V h) (ns_pf_phase_phiP h) /\
       smooth_map_on (ns_pf_phase_V h) (ns_pf_phase_phiQ h)`,
  GEN_TAC THEN MP_TAC(SPEC `h:real` NS_PF_PHASE_V_LEAVES) THEN STRIP_TAC THEN
  REWRITE_TAC[ns_pf_phase_phiF1; ns_pf_phase_phiF2; ns_pf_phase_phiG] THEN
  REPEAT CONJ_TAC THEN TRY NS_PF_PHASE_SMOOTH_ASM_TAC THENL
   [MP_TAC(ISPECL [`ns_pf_phase_V h`; `ns_pf_phase_phiP h`] SMOOTH_MAP_ON_COMPONENTWISE);
    MP_TAC(ISPECL [`ns_pf_phase_V h`; `ns_pf_phase_phiQ h`] SMOOTH_MAP_ON_COMPONENTWISE)] THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  REWRITE_TAC[DIMINDEX_2; DIMINDEX_3; ARITH_RULE `1 <= k /\ k <= 2 <=> k = 1 \/ k = 2`;
              ARITH_RULE `1 <= k /\ k <= 3 <=> k = 1 \/ k = 2 \/ k = 3`] THEN
  REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[ns_pf_phase_phiP; ns_pf_phase_phiQ; VECTOR_2; VECTOR_3] THEN
  NS_PF_PHASE_SMOOTH_ASM_TAC);;

let NS_PF_PHASE_V_SUB_U = prove
 (`!h. ns_pf_phase_V h SUBSET ns_pf_phase_U h`,
  REWRITE_TAC[ns_pf_phase_V] THEN SET_TAC[]);;

(* Jets of x |-> Phi(x, qs x) on the region W, for Phi smooth on V_h.       *)
let NS_PF_PHASE_WREG_JETS = prove
 (`!h r1 r2 ze t1 c1 c2 (Phi:real^(3,1)finite_sum->real^N).
     &0 < h /\ h < &1 / &2 /\ &0 < r1 /\ &0 < c1 /\ smooth_map_on (ns_pf_phase_V h) Phi
     ==> !m. ?A. ns_jet_bound m (ns_pf_phase_wreg h r1 r2 ze t1 c1 c2) (Phi o ns_pf_phase_gam h) A`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN MATCH_MP_TAC NS_PF_PHASE_JET_OF_ALL THEN
  REWRITE_TAC[DIMINDEX_3] THEN X_GEN_TAC `l:num list` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`h:real`; `ns_pf_phase_V h`; `Phi:real^(3,1)finite_sum->real^N`;
                 `ns_pf_phase_kbox r1 r2 ze t1 c1 c2`; `l:num list`] NS_PF_PHASE_QCLASS_BOUND_V) THEN
  ASM_SIMP_TAC[NS_PF_PHASE_V_OPEN; NS_PF_PHASE_V_SUB_U; NS_PF_PHASE_KBOX_COMPACT;
               NS_PF_PHASE_KBOX_V] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN DISCH_TAC THEN
  X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN
  ASM_SIMP_TAC[NS_PF_PHASE_WREG_KBOX] THEN
  UNDISCH_TAC `x IN ns_pf_phase_wreg h r1 r2 ze t1 c1 c2` THEN SIMP_TAC[NS_PF_PHASE_WREG]);;

let NS_PF_PHASE_WREG_SMOOTH = prove
 (`!h r1 r2 ze t1 c1 c2 (Phi:real^(3,1)finite_sum->real^N).
     &0 < h /\ h < &1 / &2 /\ &0 < r1 /\ &0 < c1 /\ smooth_map_on (ns_pf_phase_V h) Phi
     ==> smooth_map_on (ns_pf_phase_wreg h r1 r2 ze t1 c1 c2) (Phi o ns_pf_phase_gam h)`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
  EXISTS_TAC `ns_pf_phase_V h` THEN
  ASM_SIMP_TAC[NS_PF_PHASE_WREG_OPEN; NS_PF_PHASE_V_OPEN] THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:real`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`]
           NS_PF_PHASE_KBOX_V) THEN ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN
    ASM_SIMP_TAC[NS_PF_PHASE_WREG_KBOX];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN EXISTS_TAC `{x:real^3 | &0 < x$3}` THEN
    ASM_SIMP_TAC[NS_PF_PHASE_GAM_SMOOTH] THEN
    REWRITE_TAC[SUBSET; NS_PF_PHASE_WREG; IN_ELIM_THM] THEN SIMP_TAC[]]);;

(* |ceta| < 1 for T > 0.                                                       *)
let NS_PF_PHASE_CETA_LT1 = prove
 (`!h x:real^3. &0 < h /\ h < &1 / &2 /\ &0 < x$3 ==> abs(ns_ceta h x) < &1`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[GSYM ABS_SQUARE_LT_1; ns_ceta; ns_dexp] THEN
  MP_TAC(SPECL [`h:real`; `(x:real^3)$2`; `(x:real^3)$3`] NS_Q_LOWER) THEN
  MP_TAC(SPECL [`h:real`; `(x:real^3)$2`; `(x:real^3)$3`] NS_Q_ROOT) THEN
  ASM_REWRITE_TAC[GSYM ns_qs] THEN
  SUBGOAL_THEN `ns_q h ((x:real^3)$2) (x$3) = ns_qs h x` SUBST1_TAC THENL
   [REWRITE_TAC[ns_qs]; ALL_TAC] THEN
  ABBREV_TAC `q = ns_qs h (x:real^3)` THEN REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(q rpow (&1 / &2 - h)) pow 2 = q rpow (&1 - &2 * h)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[GSYM RPOW_POW; RPOW_RPOW; REAL_LT_IMP_LE] THEN AP_TERM_TAC THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < q rpow (&1 - &2 * h)` ASSUME_TAC THENL
   [MATCH_MP_TAC RPOW_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[REAL_POW_DIV] THEN ASM_SIMP_TAC[REAL_LT_LDIV_EQ; REAL_MUL_LID] THEN
  SUBGOAL_THEN `q rpow (&2 * h - &1) = inv(q rpow (&1 - &2 * h))` SUBST_ALL_TAC THENL
   [REWRITE_TAC[GSYM RPOW_NEG] THEN AP_TERM_TAC THEN REAL_ARITH_TAC; ALL_TAC] THEN
  UNDISCH_TAC `(x:real^3)$2 pow 2 * inv(q rpow (&1 - &2 * h)) < &1` THEN
  ASM_SIMP_TAC[GSYM real_div; REAL_LT_LDIV_EQ; REAL_MUL_LID]);;

let NS_PF_PHASE_PROFILE_JETS = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> !R m. ?A. !l w. ALL (\i. 1 <= i /\ i <= 2) l /\ LENGTH l <= m /\
                         &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1
                         ==> norm(iterated_partial l (ns69_Fp c) w) <= A /\
                             norm(iterated_partial l (ns69_U c) w) <= A`,
  GEN_TAC THEN REWRITE_TAC[ns69_fixed; ns_leading_profiles] THEN STRIP_TAC THEN
  REPEAT GEN_TAC THEN
  MP_TAC(ISPECL
   [`\(l:num list) A. !w:real^2. &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1
                        ==> norm(iterated_partial l (ns69_Fp c) w) <= A /\
                            norm(iterated_partial l (ns69_U c) w) <= A`;
    `{l:num list | ALL (\i. 1 <= i /\ i <= 2) l /\ LENGTH l <= m}`] NS_PF_PHASE_FINITE_UNIFORM) THEN
  REWRITE_TAC[NS_PF_PHASE_MULTI_FINITE; IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL [MESON_TAC[REAL_LE_TRANS]; ALL_TAC] THEN
    X_GEN_TAC `l:num list` THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPECL [`R:real`; `l:num list`] o
      check (fun th -> try (let v,_ = dest_forall(concl th) in fst(dest_var v) = "R") with _ -> false)) THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `M:real` THEN
    REWRITE_TAC[ns_strip; IN_ELIM_THM] THEN DISCH_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `w:real^2`) THEN ANTS_TAC THENL [ASM_REAL_ARITH_TAC; SIMP_TAC[]];
    MESON_TAC[]]);;

let NS_PF_PHASE_OPEN_TSTRIP = prove
 (`!R. open {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}`,
  GEN_TAC THEN
  SUBGOAL_THEN `{w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1} =
                {w | w$1 > &0} INTER {w | w$1 < R} INTER {w | w$2 < &1} INTER {w | w$2 > --(&1)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
  REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT]);;

let NS_PF_PHASE_JET_ABS = prove
 (`!m s (f:real^M->real^N). (?A. ns_jet_bound m s f A) ==> ?A. &0 <= A /\ ns_jet_bound m s f A`,
  REPEAT STRIP_TAC THEN EXISTS_TAC `abs A` THEN REWRITE_TAC[REAL_ABS_POS] THEN
  MATCH_MP_TAC NS_JET_BOUND_LE THEN EXISTS_TAC `A:real` THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NS_PF_PHASE_PROF_COMP_JETS = prove
 (`!c:ns69ctx r1 r2 ze t1 c1 c2.
     ns69_fixed c /\ &0 < r1 /\ &0 < c1
     ==> !m. ?A. ns_jet_bound m (ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2)
                   (ns69_Fp c o (ns_pf_phase_phiP (ns69_h c) o ns_pf_phase_gam (ns69_h c))) A /\
                 ns_jet_bound m (ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2)
                   (ns69_U c o (ns_pf_phase_phiP (ns69_h c) o ns_pf_phase_gam (ns69_h c))) A`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `m:num` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  ABBREV_TAC `h = ns69_h c` THEN
  SUBGOAL_THEN `h < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `R = r2 pow 2 / (&2 * c1) + &1` THEN
  ABBREV_TAC `s = ns_pf_phase_wreg h r1 r2 ze t1 c1 c2` THEN
  ABBREV_TAC `t = {w:real^2 | &0 < w$1 /\ w$1 < R /\ abs(w$2) < &1}` THEN
  SUBGOAL_THEN `open (s:real^3->bool) /\ open (t:real^2->bool)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s"; "t"] THEN
    ASM_SIMP_TAC[NS_PF_PHASE_WREG_OPEN; NS_PF_PHASE_OPEN_TSTRIP];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN s ==> (ns_pf_phase_phiP h o ns_pf_phase_gam h) x IN t` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s"; "t"] THEN REWRITE_TAC[NS_PF_PHASE_WREG; NS_PF_PHASE_PHI_GAM] THEN
    REWRITE_TAC[IN_ELIM_THM; VECTOR_2] THEN X_GEN_TAC `x:real^3` THEN STRIP_TAC THEN
    ASM_SIMP_TAC[NS_PF_PHASE_CETA_LT1] THEN REWRITE_TAC[ns_Xc] THEN
    SUBGOAL_THEN `&0 < &2 * ns_qs h x /\ &0 < (x:real^3)$1` STRIP_ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
    EXPAND_TAC "R" THEN MATCH_MP_TAC(REAL_ARITH `a <= b ==> a < b + &1`) THEN
    MATCH_MP_TAC NS_PF_PHASE_DIV_LE THEN REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC REAL_POW_LE) THEN
    TRY ASM_REAL_ARITH_TAC THEN
    MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on s (ns_pf_phase_phiP h o ns_pf_phase_gam h)` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN MATCH_MP_TAC NS_PF_PHASE_WREG_SMOOTH THEN
    ASM_REWRITE_TAC[NS_PF_PHASE_PHI_SMOOTH];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on t (ns69_Fp c) /\ smooth_map_on t (ns69_U c)` STRIP_ASSUME_TAC THENL
   [FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_PROFILES_SMOOTH) THEN
    CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1}` THEN ASM_REWRITE_TAC[] THEN
    EXPAND_TAC "t" THEN SET_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`;
                 `ns_pf_phase_phiP h`] NS_PF_PHASE_WREG_JETS) THEN
  ASM_REWRITE_TAC[NS_PF_PHASE_PHI_SMOOTH] THEN DISCH_THEN(MP_TAC o SPEC `m:num`) THEN
  DISCH_THEN(MP_TAC o MATCH_MP NS_PF_PHASE_JET_ABS) THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`R:real`; `m:num`] o MATCH_MP NS_PF_PHASE_PROFILE_JETS) THEN
  DISCH_THEN(X_CHOOSE_TAC `A0:real`) THEN
  MP_TAC(SPEC `m:num` (INST_TYPE [`:3`,`:M`; `:2`,`:K`; `:1`,`:N`] NS_PF_PHASE_JET_COMPOSE)) THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "comp"))) THEN
  EXISTS_TAC `C0 * abs A0 * (&1 + B) pow m` THEN
  SUBGOAL_THEN `!l x. ALL (\i. 1 <= i /\ i <= dimindex(:3)) l /\ ~(l = []) /\ LENGTH l <= m /\ x IN s
                      ==> norm(iterated_partial l (ns_pf_phase_phiP h o ns_pf_phase_gam h) x) <= B`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN UNDISCH_TAC
     `ns_jet_bound m s (ns_pf_phase_phiP h o ns_pf_phase_gam h) B` THEN
    REWRITE_TAC[ns_jet_bound] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  CONJ_TAC THEN (USE_THEN "comp" MATCH_MP_TAC THEN EXISTS_TAC `t:real^2->bool` THEN
  ASM_REWRITE_TAC[REAL_ABS_POS] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `x:real^3`] THEN REWRITE_TAC[DIMINDEX_2] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(ns_pf_phase_phiP h o ns_pf_phase_gam h) x IN t` MP_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`l:num list`; `(ns_pf_phase_phiP h o ns_pf_phase_gam h) x`]) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC));;

let NS_PF_PHASE_OPEN_BOX3 = prove
 (`!c1 c2 Xlo Xhi.
     open {y:real^3 | c1 < y$1 /\ y$1 < c2 /\ Xlo < y$2 /\ y$2 < Xhi /\ abs(y$3) < &1}`,
  REPEAT GEN_TAC THEN
  SUBGOAL_THEN `{y:real^3 | c1 < y$1 /\ y$1 < c2 /\ Xlo < y$2 /\ y$2 < Xhi /\ abs(y$3) < &1} =
                {y | y$1 > c1} INTER {y | y$1 < c2} INTER {y | y$2 > Xlo} INTER {y | y$2 < Xhi} INTER
                {y | y$3 < &1} INTER {y | y$3 > --(&1)}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; real_gt] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
  REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT]);;

let NS_PF_PHASE_ERRLQ_SMOOTH = prove
 (`!c:ns69ctx Q c1 c2 Xlo Xhi.
     ns69_fixed c /\ &0 < Q /\ &0 < c1 /\ &0 < Xlo
     ==> smooth_map_on {y:real^3 | c1 < y$1 /\ y$1 < c2 /\ Xlo < y$2 /\ y$2 < Xhi /\ abs(y$3) < &1}
                       ((\w. lift(ns_pf_phase_eth c w)) o ns_pf_phase_lq Q) /\
         smooth_map_on {y:real^3 | c1 < y$1 /\ y$1 < c2 /\ Xlo < y$2 /\ y$2 < Xhi /\ abs(y$3) < &1}
                       ((\w. lift(ns_pf_phase_ez c w)) o ns_pf_phase_lq Q)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_ETH_SMOOTH) THEN
  CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
  EXISTS_TAC `{w:real^3 | &0 < w$1 /\ &0 < w$2 /\ abs(w$3) < &1}` THEN
  ASM_REWRITE_TAC[NS_PF_PHASE_OPEN_BOX3; NS_PF_PHASE_OPEN_S0] THEN
  (CONJ_TAC THENL
    [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; ns_pf_phase_lq; VECTOR_3] THEN
     REPEAT STRIP_TAC THEN TRY(MATCH_MP_TAC REAL_LT_MUL) THEN ASM_REAL_ARITH_TAC;
     MATCH_MP_TAC NS_PF_PHASE_SMOOTH_LINEAR THEN
     REWRITE_TAC[NS_PF_PHASE_OPEN_BOX3; NS_PF_PHASE_LQ_LINEAR]]));;

let NS_PF_PHASE_DIV_LT = prove
 (`!A B C D. &0 < B /\ &0 < D /\ A * D < C * B ==> A / B < C / D`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_LT_LDIV_EQ] THEN
  SUBGOAL_THEN `C / D * B = (C * B) / D` SUBST1_TAC THENL
   [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LT_RDIV_EQ]);;

let NS_PF_PHASE_XC_WREG = prove
 (`!h r1 r2 ze t1 c1 c2 x.
     &0 < r1 /\ &0 < c1 /\ x IN ns_pf_phase_wreg h r1 r2 ze t1 c1 c2
     ==> r1 pow 2 / (&2 * c2) < ns_Xc h x /\ ns_Xc h x < r2 pow 2 / (&2 * c1)`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NS_PF_PHASE_WREG; ns_Xc] THEN STRIP_TAC THEN
  CONJ_TAC THEN MATCH_MP_TAC NS_PF_PHASE_DIV_LT THEN
  (CONJ_TAC THENL [ASM_REAL_ARITH_TAC; CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]]) THEN
  MATCH_MP_TAC REAL_LT_MUL2 THEN REPEAT CONJ_TAC THEN
  TRY(MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC) THEN
  TRY(MATCH_MP_TAC REAL_POW_LT2 THEN REWRITE_TAC[ARITH_EQ] THEN ASM_REAL_ARITH_TAC) THEN
  ASM_REAL_ARITH_TAC);;

let NS_PF_PHASE_ERR_COMP_JETS = prove
 (`!c:ns69ctx r1 r2 ze t1 c1 c2.
     ns69_fixed c /\ &0 < r1 /\ &0 < c1 /\ c1 < c2
     ==> !m. ?A N. !n. N <= n
             ==> ns_jet_bound m (ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2)
                   (((\w. lift(ns_pf_phase_eth c w)) o ns_pf_phase_lq (ns_bQ n)) o
                    (ns_pf_phase_phiQ (ns69_h c) o ns_pf_phase_gam (ns69_h c)))
                   (A * ns_beps (ns69_h c) n pow 2) /\
                 ns_jet_bound m (ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2)
                   (((\w. lift(ns_pf_phase_ez c w)) o ns_pf_phase_lq (ns_bQ n)) o
                    (ns_pf_phase_phiQ (ns69_h c) o ns_pf_phase_gam (ns69_h c)))
                   (A * ns_beps (ns69_h c) n pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `m:num` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  ABBREV_TAC `h = ns69_h c` THEN
  SUBGOAL_THEN `h < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `Xlo = min (ns69_Xa c / &2) (r1 pow 2 / (&4 * c2))` THEN
  ABBREV_TAC `Xhi = max (&2 * ns69_Xb c) (r2 pow 2 / c1 + &1)` THEN
  SUBGOAL_THEN `&0 < Xlo /\ Xlo < ns69_Xa c /\ ns69_Xb c < Xhi /\
                Xlo < r1 pow 2 / (&2 * c2) /\ r2 pow 2 / (&2 * c1) < Xhi`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Xlo"; "Xhi"] THEN
    SUBGOAL_THEN `&0 < r1 pow 2 / (&4 * c2) /\ r1 pow 2 / (&4 * c2) < r1 pow 2 / (&2 * c2) /\
                  r2 pow 2 / (&2 * c1) < r2 pow 2 / c1 + &1`
    MP_TAC THENL
     [SUBGOAL_THEN `&0 < r1 pow 2 /\ &0 < c2` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
        ALL_TAC] THEN
      REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC NS_PF_PHASE_DIV_LT THEN REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
        MATCH_MP_TAC REAL_LT_LMUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC(REAL_ARITH `a <= b ==> a < b + &1`) THEN
        MATCH_MP_TAC NS_PF_PHASE_DIV_LE THEN REPEAT CONJ_TAC THEN TRY ASM_REAL_ARITH_TAC THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `s = ns_pf_phase_wreg h r1 r2 ze t1 c1 c2` THEN
  ABBREV_TAC `t = {y:real^3 | c1 < y$1 /\ y$1 < c2 /\ Xlo < y$2 /\ y$2 < Xhi /\ abs(y$3) < &1}` THEN
  SUBGOAL_THEN `open (s:real^3->bool) /\ open (t:real^3->bool)` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["s"; "t"] THEN ASM_SIMP_TAC[NS_PF_PHASE_WREG_OPEN; NS_PF_PHASE_OPEN_BOX3];
    ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN s ==> (ns_pf_phase_phiQ h o ns_pf_phase_gam h) x IN t` ASSUME_TAC THENL
   [X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:real`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`;
                   `x:real^3`] NS_PF_PHASE_XC_WREG) THEN
    UNDISCH_TAC `x IN (s:real^3->bool)` THEN EXPAND_TAC "s" THEN
    REWRITE_TAC[NS_PF_PHASE_WREG] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    EXPAND_TAC "t" THEN REWRITE_TAC[NS_PF_PHASE_PHI_GAM; IN_ELIM_THM; VECTOR_3] THEN
    ASM_SIMP_TAC[NS_PF_PHASE_CETA_LT1] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on s (ns_pf_phase_phiQ h o ns_pf_phase_gam h)` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN MATCH_MP_TAC NS_PF_PHASE_WREG_SMOOTH THEN
    ASM_REWRITE_TAC[NS_PF_PHASE_PHI_SMOOTH];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`;
                 `ns_pf_phase_phiQ h`] NS_PF_PHASE_WREG_JETS) THEN
  ASM_REWRITE_TAC[NS_PF_PHASE_PHI_SMOOTH] THEN DISCH_THEN(MP_TAC o SPEC `m:num`) THEN
  DISCH_THEN(MP_TAC o MATCH_MP NS_PF_PHASE_JET_ABS) THEN
  DISCH_THEN(X_CHOOSE_THEN `B:real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL
   [`\(l:num list) C N.
       !n y. N <= n /\ c1 < y$1 /\ y$1 < c2 /\ Xlo < y$2 /\ y$2 < Xhi /\ abs(y$3) < &1
             ==> norm(iterated_partial l ((\w. lift(ns_pf_phase_eth c w)) o ns_pf_phase_lq (ns_bQ n)) y)
                   <= C * ns_beps h n pow 2 /\
                 norm(iterated_partial l ((\w. lift(ns_pf_phase_ez c w)) o ns_pf_phase_lq (ns_bQ n)) y)
                   <= C * ns_beps h n pow 2`;
    `{l:num list | ALL (\i. 1 <= i /\ i <= 3) l /\ LENGTH l <= m}`] NS_PF_PHASE_FINITE_UNIFORM2) THEN
  REWRITE_TAC[NS_PF_PHASE_MULTI_FINITE; IN_ELIM_THM] THEN ANTS_TAC THENL
   [CONJ_TAC THENL
     [REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
      FIRST_X_ASSUM(MP_TAC o SPECL [`n:num`; `y:real^3`]) THEN ANTS_TAC THENL
       [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `C * ns_beps h n pow 2 <= C' * ns_beps h n pow 2` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]; REAL_ARITH_TAC];
      X_GEN_TAC `l:num list` THEN STRIP_TAC THEN
      FIRST_ASSUM(MP_TAC o MATCH_MP NS_PF_PHASE_ERR_JETS) THEN
      DISCH_THEN(MP_TAC o SPECL [`c1:real`; `c2:real`; `Xlo:real`; `Xhi:real`; `l:num list`]) THEN
      ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `A0:real` (X_CHOOSE_TAC `N:num`)) THEN
  MP_TAC(SPEC `m:num` (INST_TYPE [`:3`,`:M`; `:3`,`:K`; `:1`,`:N`] NS_PF_PHASE_JET_COMPOSE)) THEN
  DISCH_THEN(X_CHOOSE_THEN `C0:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "comp"))) THEN
  EXISTS_TAC `C0 * abs A0 * (&1 + B) pow m` THEN EXISTS_TAC `N:num` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `!l x. ALL (\i. 1 <= i /\ i <= dimindex(:3)) l /\ ~(l = []) /\ LENGTH l <= m /\ x IN s
                      ==> norm(iterated_partial l (ns_pf_phase_phiQ h o ns_pf_phase_gam h) x) <= B`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN UNDISCH_TAC
     `ns_jet_bound m s (ns_pf_phase_phiQ h o ns_pf_phase_gam h) B` THEN
    REWRITE_TAC[ns_jet_bound] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `ns_bQ n`; `c1:real`; `c2:real`; `Xlo:real`; `Xhi:real`]
         NS_PF_PHASE_ERRLQ_SMOOTH) THEN
  ASM_REWRITE_TAC[NS_PF_PHASE_BQ] THEN EXPAND_TAC "t" THEN STRIP_TAC THEN
  SUBGOAL_THEN `(C0 * abs A0 * (&1 + B) pow m) * ns_beps h n pow 2 =
                C0 * (abs A0 * ns_beps h n pow 2) * (&1 + B) pow m` SUBST1_TAC THENL
   [REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THEN
  (USE_THEN "comp" MATCH_MP_TAC THEN EXISTS_TAC `t:real^3->bool` THEN
   ASM_REWRITE_TAC[] THEN EXPAND_TAC "t" THEN ASM_REWRITE_TAC[] THEN
   CONJ_TAC THENL [ALL_TAC; MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_ABS_POS; REAL_LE_POW_2]] THEN
   MAP_EVERY X_GEN_TAC [`l:num list`; `x:real^3`] THEN REWRITE_TAC[DIMINDEX_3] THEN STRIP_TAC THEN
   SUBGOAL_THEN `(ns_pf_phase_phiQ h o ns_pf_phase_gam h) x IN t` MP_TAC THENL
    [ASM_SIMP_TAC[]; ALL_TAC] THEN
   EXPAND_TAC "t" THEN REWRITE_TAC[IN_ELIM_THM] THEN STRIP_TAC THEN
   FIRST_X_ASSUM(MP_TAC o SPEC `l:num list` o
     check (fun th -> try (let v,_ = dest_forall(concl th) in fst(dest_var v) = "a") with _ -> false)) THEN
   ASM_REWRITE_TAC[] THEN
   DISCH_THEN(MP_TAC o SPECL [`n:num`; `(ns_pf_phase_phiQ h o ns_pf_phase_gam h) x`]) THEN
   ASM_REWRITE_TAC[] THEN
   SUBGOAL_THEN `A0 * ns_beps h n pow 2 <= abs A0 * ns_beps h n pow 2` MP_TAC THENL
    [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN REAL_ARITH_TAC;
     REAL_ARITH_TAC]));;

let NS_PF_PHASE_COMPOSITES_AT = prove
 (`!c:ns69ctx n x.
     (((\w. lift(ns_pf_phase_eth c w)) o ns_pf_phase_lq (ns_bQ n)) o
      (ns_pf_phase_phiQ (ns69_h c) o ns_pf_phase_gam (ns69_h c))) x =
     lift(ns_pf_phase_eth c (ns_pf_phase_wpt (ns69_h c) n x)) /\
     (((\w. lift(ns_pf_phase_ez c w)) o ns_pf_phase_lq (ns_bQ n)) o
      (ns_pf_phase_phiQ (ns69_h c) o ns_pf_phase_gam (ns69_h c))) x =
     lift(ns_pf_phase_ez c (ns_pf_phase_wpt (ns69_h c) n x)) /\
     (ns69_Fp c o (ns_pf_phase_phiP (ns69_h c) o ns_pf_phase_gam (ns69_h c))) x =
     lift(ns_pv (ns69_Fp c) (ns_Xc (ns69_h c) x) (ns_ceta (ns69_h c) x)) /\
     (ns69_U c o (ns_pf_phase_phiP (ns69_h c) o ns_pf_phase_gam (ns69_h c))) x =
     lift(ns_pv (ns69_U c) (ns_Xc (ns69_h c) x) (ns_ceta (ns69_h c) x))`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[o_THM; ns_pf_phase_phiQ; ns_pf_phase_phiP; ns_pf_phase_gam; FSTCART_PASTECART;
              SNDCART_PASTECART; LIFT_DROP; ns_pf_phase_lq; ns_pf_phase_wpt; VECTOR_3; VECTOR_2;
              ns_Xc; ns_ceta; ns_pv]);;

let NS_PF_PHASE_COMPOSITES_SMOOTH = prove
 (`!c:ns69ctx r1 r2 ze t1 c1 c2 n.
     ns69_fixed c /\ &0 < r1 /\ &0 < c1 /\ c1 < c2
     ==> smooth_map_on (ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2)
           (ns69_Fp c o (ns_pf_phase_phiP (ns69_h c) o ns_pf_phase_gam (ns69_h c))) /\
         smooth_map_on (ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2)
           (ns69_U c o (ns_pf_phase_phiP (ns69_h c) o ns_pf_phase_gam (ns69_h c))) /\
         smooth_map_on (ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2)
           (((\w. lift(ns_pf_phase_eth c w)) o ns_pf_phase_lq (ns_bQ n)) o
            (ns_pf_phase_phiQ (ns69_h c) o ns_pf_phase_gam (ns69_h c))) /\
         smooth_map_on (ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2)
           (((\w. lift(ns_pf_phase_ez c w)) o ns_pf_phase_lq (ns_bQ n)) o
            (ns_pf_phase_phiQ (ns69_h c) o ns_pf_phase_gam (ns69_h c)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  ABBREV_TAC `h = ns69_h c` THEN
  SUBGOAL_THEN `h < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `s = ns_pf_phase_wreg h r1 r2 ze t1 c1 c2` THEN
  SUBGOAL_THEN `open(s:real^3->bool)` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN ASM_SIMP_TAC[NS_PF_PHASE_WREG_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on s (ns_pf_phase_phiP h o ns_pf_phase_gam h) /\
                smooth_map_on s (ns_pf_phase_phiQ h o ns_pf_phase_gam h)` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN CONJ_TAC THEN MATCH_MP_TAC NS_PF_PHASE_WREG_SMOOTH THEN
    ASM_REWRITE_TAC[NS_PF_PHASE_PHI_SMOOTH];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!x. x IN s
        ==> &0 < r1 pow 2 / (&2 * c2) /\ r1 pow 2 / (&2 * c2) < ns_Xc h x /\
            ns_Xc h x < r2 pow 2 / (&2 * c1) + &1 /\ abs(ns_ceta h x) < &1 /\
            c1 < ns_qs h x /\ ns_qs h x < c2`
  ASSUME_TAC THENL
   [X_GEN_TAC `x:real^3` THEN EXPAND_TAC "s" THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:real`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`;
                   `x:real^3`] NS_PF_PHASE_XC_WREG) THEN
    ASM_REWRITE_TAC[] THEN UNDISCH_TAC `x IN ns_pf_phase_wreg h r1 r2 ze t1 c1 c2` THEN
    REWRITE_TAC[NS_PF_PHASE_WREG] THEN REPEAT STRIP_TAC THEN
    ASM_SIMP_TAC[NS_PF_PHASE_CETA_LT1] THEN TRY ASM_REAL_ARITH_TAC THEN
    MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_PROFILES_SMOOTH) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `ns_bQ n`; `c1:real`; `c2:real`; `r1 pow 2 / (&2 * c2)`;
                 `r2 pow 2 / (&2 * c1) + &1`] NS_PF_PHASE_ERRLQ_SMOOTH) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NS_PF_PHASE_BQ] THEN MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    STRIP_TAC] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THENL
   [EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1}`;
    EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1}`;
    EXISTS_TAC `{y:real^3 | c1 < y$1 /\ y$1 < c2 /\ r1 pow 2 / (&2 * c2) < y$2 /\
                            y$2 < r2 pow 2 / (&2 * c1) + &1 /\ abs(y$3) < &1}`;
    EXISTS_TAC `{y:real^3 | c1 < y$1 /\ y$1 < c2 /\ r1 pow 2 / (&2 * c2) < y$2 /\
                            y$2 < r2 pow 2 / (&2 * c1) + &1 /\ abs(y$3) < &1}`] THEN
  ASM_REWRITE_TAC[NS_PF_PHASE_OPEN_STRIP2; NS_PF_PHASE_OPEN_BOX3] THEN
  REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; NS_PF_PHASE_PHI_GAM; IN_ELIM_THM; VECTOR_2; VECTOR_3] THEN
  X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `x:real^3` o
    check (fun th -> try (let v,_ = dest_forall(concl th) in fst(dest_var v) = "x") with _ -> false)) THEN
  ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

let NS_PF_PHASE_WREG_FACTOR = prove
 (`!h r1 r2 ze t1 c1 c2 (Phi:real^(3,1)finite_sum->real^N) m.
     &0 < h /\ h < &1 / &2 /\ &0 < r1 /\ &0 < c1 /\ smooth_map_on (ns_pf_phase_V h) Phi
     ==> smooth_map_on (ns_pf_phase_wreg h r1 r2 ze t1 c1 c2) (Phi o ns_pf_phase_gam h) /\
         ?A. &0 <= A /\ ns_jet_bound m (ns_pf_phase_wreg h r1 r2 ze t1 c1 c2) (Phi o ns_pf_phase_gam h) A`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_SIMP_TAC[NS_PF_PHASE_WREG_SMOOTH] THEN
  MATCH_MP_TAC NS_PF_PHASE_JET_ABS THEN
  MP_TAC(ISPECL [`h:real`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`;
                 `Phi:real^(3,1)finite_sum->real^N`] NS_PF_PHASE_WREG_JETS) THEN
  ASM_SIMP_TAC[]);;

(* All jets of the chart coefficients F_n, G_n on the region W, uniformly in *)
(* the band, and the jets of F_n, G_n minus their leading parts are O(eps^2). *)
let NS_PF_PHASE_BASE_IDS = prove
 (`!c:ns69ctx r1 r2 ze t1 c1 c2 n x.
     ns69_fixed c /\ &0 < r1 /\ x IN ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2
     ==> (lift o ns_bF c n) x =
         drop((ns_pf_phase_phiF1 (ns69_h c) o ns_pf_phase_gam (ns69_h c)) x) %
         (ns69_Fp c o (ns_pf_phase_phiP (ns69_h c) o ns_pf_phase_gam (ns69_h c))) x +
         drop((ns_pf_phase_phiF2 (ns69_h c) o ns_pf_phase_gam (ns69_h c)) x) %
         (((\w. lift(ns_pf_phase_eth c w)) o ns_pf_phase_lq (ns_bQ n)) o
          (ns_pf_phase_phiQ (ns69_h c) o ns_pf_phase_gam (ns69_h c))) x /\
         lift(ns_bF c n x - ns_qs (ns69_h c) x rpow (--ns_aexp (ns69_h c) - &1 / &2) *
                            ns_pv (ns69_Fp c) (ns_Xc (ns69_h c) x) (ns_ceta (ns69_h c) x)) =
         drop((ns_pf_phase_phiF2 (ns69_h c) o ns_pf_phase_gam (ns69_h c)) x) %
         (((\w. lift(ns_pf_phase_eth c w)) o ns_pf_phase_lq (ns_bQ n)) o
          (ns_pf_phase_phiQ (ns69_h c) o ns_pf_phase_gam (ns69_h c))) x /\
         (lift o ns_bG c n) x =
         drop((ns_pf_phase_phiG (ns69_h c) o ns_pf_phase_gam (ns69_h c)) x) %
         (ns69_U c o (ns_pf_phase_phiP (ns69_h c) o ns_pf_phase_gam (ns69_h c))) x +
         drop((ns_pf_phase_phiG (ns69_h c) o ns_pf_phase_gam (ns69_h c)) x) %
         (((\w. lift(ns_pf_phase_ez c w)) o ns_pf_phase_lq (ns_bQ n)) o
          (ns_pf_phase_phiQ (ns69_h c) o ns_pf_phase_gam (ns69_h c))) x /\
         lift(ns_bG c n x - ns_qs (ns69_h c) x rpow (--ns_aexp (ns69_h c)) *
                            ns_pv (ns69_U c) (ns_Xc (ns69_h c) x) (ns_ceta (ns69_h c) x)) =
         drop((ns_pf_phase_phiG (ns69_h c) o ns_pf_phase_gam (ns69_h c)) x) %
         (((\w. lift(ns_pf_phase_ez c w)) o ns_pf_phase_lq (ns_bQ n)) o
          (ns_pf_phase_phiQ (ns69_h c) o ns_pf_phase_gam (ns69_h c))) x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[NS_PF_PHASE_WREG] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  SUBGOAL_THEN `&0 < (x:real^3)$1 /\ ns69_h c < &1 / &2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[NS_PF_PHASE_COMPOSITES_AT] THEN REWRITE_TAC[NS_PF_PHASE_PHI_GAM; LIFT_DROP] THEN
  REWRITE_TAC[o_THM] THEN
  ASM_SIMP_TAC[NS_PF_PHASE_BF_DECOMP; NS_PF_PHASE_BG_DECOMP] THEN
  REWRITE_TAC[GSYM LIFT_CMUL; GSYM LIFT_ADD; LIFT_EQ] THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

let NS_PF_PHASE_BASE_JETS = prove
 (`!c:ns69ctx r1 r2 ze t1 c1 c2.
     ns69_fixed c /\ &0 < r1 /\ &0 < c1 /\ c1 < c2
     ==> !m. ?A N. !n. N <= n
             ==> ns_jet_bound m (ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2) (lift o ns_bF c n) A /\
                 ns_jet_bound m (ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2) (lift o ns_bG c n) A /\
                 ns_jet_bound m (ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2)
                   (\x. lift(ns_bF c n x -
                             ns_qs (ns69_h c) x rpow (--ns_aexp (ns69_h c) - &1 / &2) *
                             ns_pv (ns69_Fp c) (ns_Xc (ns69_h c) x) (ns_ceta (ns69_h c) x)))
                   (A * ns_beps (ns69_h c) n pow 2) /\
                 ns_jet_bound m (ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2)
                   (\x. lift(ns_bG c n x -
                             ns_qs (ns69_h c) x rpow (--ns_aexp (ns69_h c)) *
                             ns_pv (ns69_U c) (ns_Xc (ns69_h c) x) (ns_ceta (ns69_h c) x)))
                   (A * ns_beps (ns69_h c) n pow 2)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `m:num` THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `ns69_h c` NS_PF_PHASE_PHI_SMOOTH) THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`ns69_h c`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`;
                 `ns_pf_phase_phiF1 (ns69_h c)`; `m:num`] NS_PF_PHASE_WREG_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `A1:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`ns69_h c`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`;
                 `ns_pf_phase_phiF2 (ns69_h c)`; `m:num`] NS_PF_PHASE_WREG_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `A2:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`ns69_h c`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`;
                 `ns_pf_phase_phiG (ns69_h c)`; `m:num`] NS_PF_PHASE_WREG_FACTOR) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (X_CHOOSE_THEN `A3:real` STRIP_ASSUME_TAC)) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`]
         NS_PF_PHASE_PROF_COMP_JETS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `m:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `A4':real` STRIP_ASSUME_TAC) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`]
         NS_PF_PHASE_ERR_COMP_JETS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `m:num`) THEN
  DISCH_THEN(X_CHOOSE_THEN `A5':real` (X_CHOOSE_TAC `N:num`)) THEN
  ABBREV_TAC `A4 = abs A4'` THEN ABBREV_TAC `A5 = abs A5'` THEN
  SUBGOAL_THEN `&0 <= A4 /\ &0 <= A5 /\ A4' <= A4 /\ A5' <= A5` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["A4"; "A5"] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `&2 pow m * (A1 * A4 + A2 * A5 + A3 * A4 + A3 * A5)` THEN EXISTS_TAC `N:num` THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`;
                 `n:num`] NS_PF_PHASE_COMPOSITES_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `open(ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_PHASE_WREG_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= ns_beps (ns69_h c) n pow 2 /\ ns_beps (ns69_h c) n pow 2 <= &1`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(MP (SPECL [`ns69_h c`; `n:num`] NS_PF_PHASE_BEPS) (ASSUME `&0 < ns69_h c`)) THEN
    STRIP_TAC THEN REWRITE_TAC[REAL_LE_POW_2] THEN
    MATCH_MP_TAC REAL_POW_1_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `s = ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2` THEN
  ABBREV_TAC `e2 = ns_beps (ns69_h c) n pow 2` THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`;
                 `n:num`] NS_PF_PHASE_BASE_IDS) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  ABBREV_TAC `F1 = ns_pf_phase_phiF1 (ns69_h c) o ns_pf_phase_gam (ns69_h c)` THEN
  ABBREV_TAC `F2 = ns_pf_phase_phiF2 (ns69_h c) o ns_pf_phase_gam (ns69_h c)` THEN
  ABBREV_TAC `G1 = ns_pf_phase_phiG (ns69_h c) o ns_pf_phase_gam (ns69_h c)` THEN
  ABBREV_TAC `PF = ns69_Fp c o (ns_pf_phase_phiP (ns69_h c) o ns_pf_phase_gam (ns69_h c))` THEN
  ABBREV_TAC `PU = ns69_U c o (ns_pf_phase_phiP (ns69_h c) o ns_pf_phase_gam (ns69_h c))` THEN
  ABBREV_TAC `EF = ((\w. lift(ns_pf_phase_eth c w)) o ns_pf_phase_lq (ns_bQ n)) o
                   (ns_pf_phase_phiQ (ns69_h c) o ns_pf_phase_gam (ns69_h c))` THEN
  ABBREV_TAC `EG = ((\w. lift(ns_pf_phase_ez c w)) o ns_pf_phase_lq (ns_bQ n)) o
                   (ns_pf_phase_phiQ (ns69_h c) o ns_pf_phase_gam (ns69_h c))` THEN
  SUBGOAL_THEN
   `ns_jet_bound m s (\x. drop((F1:real^3->real^1) x) % (PF:real^3->real^1) x) (&2 pow m * A1 * A4) /\
    ns_jet_bound m s (\x. drop((F2:real^3->real^1) x) % (EF:real^3->real^1) x) (&2 pow m * A2 * (A5 * e2)) /\
    ns_jet_bound m s (\x. drop((G1:real^3->real^1) x) % (PU:real^3->real^1) x) (&2 pow m * A3 * A4) /\
    ns_jet_bound m s (\x. drop((G1:real^3->real^1) x) % (EG:real^3->real^1) x) (&2 pow m * A3 * (A5 * e2))`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_JET_BOUND_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_JET_BOUND_LE THENL
     [EXISTS_TAC `A4':real`; EXISTS_TAC `A5' * e2`; EXISTS_TAC `A4':real`; EXISTS_TAC `A5' * e2`] THEN
    ASM_REWRITE_TAC[] THEN TRY(MATCH_MP_TAC REAL_LE_RMUL) THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on s (\x. drop((F1:real^3->real^1) x) % (PF:real^3->real^1) x) /\
                smooth_map_on s (\x. drop((F2:real^3->real^1) x) % (EF:real^3->real^1) x) /\
                smooth_map_on s (\x. drop((G1:real^3->real^1) x) % (PU:real^3->real^1) x) /\
                smooth_map_on s (\x. drop((G1:real^3->real^1) x) % (EG:real^3->real^1) x)`
  STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 pow m * A1 * A4 + &2 pow m * A2 * (A5 * e2) <=
                &2 pow m * (A1 * A4 + A2 * A5 + A3 * A4 + A3 * A5) /\
                &2 pow m * A3 * A4 + &2 pow m * A3 * (A5 * e2) <=
                &2 pow m * (A1 * A4 + A2 * A5 + A3 * A4 + A3 * A5) /\
                &2 pow m * A2 * (A5 * e2) <= (&2 pow m * (A1 * A4 + A2 * A5 + A3 * A4 + A3 * A5)) * e2 /\
                &2 pow m * A3 * (A5 * e2) <= (&2 pow m * (A1 * A4 + A2 * A5 + A3 * A4 + A3 * A5)) * e2`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= &2 pow m /\ &0 <= A1 * A4 /\ &0 <= A2 * A5 /\ &0 <= A3 * A4 /\
                  &0 <= A3 * A5 /\ &0 <= A1 * A4 * e2 /\ &0 <= A3 * A4 * e2 /\
                  &0 <= A3 * A5 * e2 /\ &0 <= A2 * A5 * e2 /\
                  A2 * A5 * e2 <= A2 * A5 /\ A3 * A5 * e2 <= A3 * A5`
    STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN TRY(MATCH_MP_TAC REAL_POW_LE THEN REAL_ARITH_TAC) THEN
      TRY(MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN NO_TAC) THEN
      TRY(REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[]) THEN NO_TAC) THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN
    REWRITE_TAC[GSYM REAL_MUL_ASSOC; GSYM REAL_ADD_LDISTRIB] THEN
    TRY(MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC) THEN
    ONCE_REWRITE_TAC[REAL_ARITH `(a * b) * e = a * (b * e):real`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[REAL_ADD_RDISTRIB] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_JET_BOUND_LE THEN
    EXISTS_TAC `&2 pow m * A1 * A4 + &2 pow m * A2 * (A5 * e2)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_JET_BOUND_EQ_OPEN THEN
    EXISTS_TAC `\x. drop((F1:real^3->real^1) x) % (PF:real^3->real^1) x +
                    drop((F2:real^3->real^1) x) % (EF:real^3->real^1) x` THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC NS_JET_BOUND_ADD THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_JET_BOUND_LE THEN
    EXISTS_TAC `&2 pow m * A3 * A4 + &2 pow m * A3 * (A5 * e2)` THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC NS_JET_BOUND_EQ_OPEN THEN
    EXISTS_TAC `\x. drop((G1:real^3->real^1) x) % (PU:real^3->real^1) x +
                    drop((G1:real^3->real^1) x) % (EG:real^3->real^1) x` THEN
    ASM_SIMP_TAC[] THEN MATCH_MP_TAC NS_JET_BOUND_ADD THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_JET_BOUND_LE THEN EXISTS_TAC `&2 pow m * A2 * (A5 * e2)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_JET_BOUND_EQ_OPEN THEN
    EXISTS_TAC `\x. drop((F2:real^3->real^1) x) % (EF:real^3->real^1) x` THEN ASM_SIMP_TAC[];
    MATCH_MP_TAC NS_JET_BOUND_LE THEN EXISTS_TAC `&2 pow m * A3 * (A5 * e2)` THEN
    ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_JET_BOUND_EQ_OPEN THEN
    EXISTS_TAC `\x. drop((G1:real^3->real^1) x) % (EG:real^3->real^1) x` THEN ASM_SIMP_TAC[]]);;

print_string "NS_PF_PHASE_F7_LOADED\n";;

(* ========================================================================= *)
(* Fragment f8: line derivatives.  The Frechet derivative in a direction is  *)
(* the derivative of the line restriction, the chain rule through a function *)
(* of two real variables, and the R-derivative of the leading parts          *)
(* q^a f(X, eta) of the chart base coefficients on the region W.            *)
(* ========================================================================= *)

(* The derivative of f at x in direction v is the derivative of the line    *)
(* restriction t |-> f(x + t v) at t = 0.                                     *)
let NS_PF_PHASE_FD_LINE = prove
 (`!(f:real^M->real^1) x v d.
     f differentiable at x /\
     ((\t. drop(f(x + t % v))) has_real_derivative d) (atreal (&0))
     ==> drop(frechet_derivative f (at x) v) = d`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `D = frechet_derivative (f:real^M->real^1) (at x)` THEN
  SUBGOAL_THEN `((f:real^M->real^1) has_derivative D) (at x)` ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS]; ALL_TAC] THEN
  SUBGOAL_THEN `((\s:real^1. x + drop s % (v:real^M)) has_derivative (\s. drop s % v)) (at (vec 0))`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `(\s:real^1. drop s % (v:real^M)) = (\s. vec 0 + drop s % v)` SUBST1_TAC THENL
     [REWRITE_TAC[VECTOR_ADD_LID]; ALL_TAC] THEN
    MATCH_MP_TAC HAS_DERIVATIVE_ADD THEN REWRITE_TAC[HAS_DERIVATIVE_CONST] THEN
    MATCH_MP_TAC HAS_DERIVATIVE_LINEAR THEN
    REWRITE_TAC[linear; DROP_ADD; DROP_CMUL; VECTOR_ADD_RDISTRIB; VECTOR_MUL_ASSOC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(((f:real^M->real^1) o (\s:real^1. x + drop s % (v:real^M))) has_derivative
                 (D o (\s. drop s % v))) (at (vec 0))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DIFF_CHAIN_AT THEN ASM_REWRITE_TAC[DROP_VEC; VECTOR_MUL_LZERO; VECTOR_ADD_RID];
    ALL_TAC] THEN
  UNDISCH_TAC `((\t. drop((f:real^M->real^1)(x + t % v))) has_real_derivative d) (atreal (&0))` THEN
  REWRITE_TAC[HAS_REAL_VECTOR_DERIVATIVE_AT; has_vector_derivative; LIFT_NUM] THEN
  REWRITE_TAC[o_DEF; LIFT_DROP] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\s:real^1. drop s % lift d) = (D:real^M->real^1) o (\s. drop s % v)` MP_TAC THENL
   [MATCH_MP_TAC FRECHET_DERIVATIVE_UNIQUE_AT THEN
    EXISTS_TAC `(f:real^M->real^1) o (\s:real^1. x + drop s % (v:real^M))` THEN
    EXISTS_TAC `vec 0:real^1` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[o_DEF] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o C AP_THM `lift(&1)`) THEN REWRITE_TAC[o_THM; LIFT_DROP; VECTOR_MUL_LID] THEN
  SUBGOAL_THEN `linear(D:real^M->real^1)` ASSUME_TAC THENL
   [ASM_MESON_TAC[has_derivative]; ALL_TAC] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN REWRITE_TAC[LIFT_DROP]);;

(* Real chain rule through a function of two variables.                      *)
let NS_PF_PHASE_REAL_CHAIN2 = prove
 (`!(f:real^2->real^1) a b a' b' t0.
     f differentiable at (vector[a t0; b t0]) /\
     (a has_real_derivative a') (atreal t0) /\ (b has_real_derivative b') (atreal t0)
     ==> ((\t. drop(f(vector[a t; b t]))) has_real_derivative
          (a' * drop(partial_derivative 1 f (vector[a t0; b t0])) +
           b' * drop(partial_derivative 2 f (vector[a t0; b t0])))) (atreal t0)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[HAS_REAL_VECTOR_DERIVATIVE_AT; has_vector_derivative] THEN
  ABBREV_TAC `D = frechet_derivative (f:real^2->real^1) (at (vector[(a:real->real) t0; (b:real->real) t0]))` THEN
  SUBGOAL_THEN `((f:real^2->real^1) has_derivative D) (at (vector[(a:real->real) t0; (b:real->real) t0])) /\ linear D`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "D" THEN ASM_SIMP_TAC[GSYM FRECHET_DERIVATIVE_WORKS; LINEAR_FRECHET_DERIVATIVE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `((\s:real^1. vector[(a:real->real)(drop s); (b:real->real)(drop s)]:real^2) has_derivative
     (\s:real^1. drop s % (vector[a'; b']:real^2))) (at (lift t0))`
  ASSUME_TAC THENL
   [ONCE_REWRITE_TAC[HAS_DERIVATIVE_COMPONENTWISE_AT] THEN
    REWRITE_TAC[DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_MUL_COMPONENT] THEN
    UNDISCH_TAC `((a:real->real) has_real_derivative a') (atreal t0)` THEN
    UNDISCH_TAC `((b:real->real) has_real_derivative b') (atreal t0)` THEN
    REWRITE_TAC[HAS_REAL_VECTOR_DERIVATIVE_AT; has_vector_derivative; o_DEF] THEN
    REPEAT DISCH_TAC THEN REWRITE_TAC[LIFT_CMUL] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(((f:real^2->real^1) o (\s:real^1. vector[(a:real->real)(drop s); (b:real->real)(drop s)]:real^2)) has_derivative
     ((D:real^2->real^1) o (\s:real^1. drop s % (vector[a'; b']:real^2)))) (at (lift t0))`
  MP_TAC THENL
   [MATCH_MP_TAC DIFF_CHAIN_AT THEN ASM_REWRITE_TAC[LIFT_DROP]; ALL_TAC] THEN
  REWRITE_TAC[o_DEF; LIFT_DROP] THEN MATCH_MP_TAC EQ_IMP THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[FUN_EQ_THM] THEN X_GEN_TAC `s:real^1` THEN
  ASM_SIMP_TAC[LINEAR_CMUL] THEN AP_TERM_TAC THEN
  SUBGOAL_THEN `(vector[a'; b']:real^2) = a' % basis 1 + b' % basis 2` SUBST1_TAC THENL
   [SIMP_TAC[CART_EQ; DIMINDEX_2; FORALL_2; VECTOR_2; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
             BASIS_COMPONENT; ARITH] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[LINEAR_ADD; LINEAR_CMUL] THEN EXPAND_TAC "D" THEN
  REWRITE_TAC[GSYM partial_derivative] THEN
  REWRITE_TAC[GSYM DROP_EQ; DROP_ADD; DROP_CMUL; LIFT_DROP]);;

(* d/dR of q^a f(X, eta) on W, with X = R^2 / (2 q) and q, eta independent  *)
(* of R.                                                                     *)
let NS_PF_PHASE_LEAD_PD1 = prove
 (`!c:ns69ctx r1 r2 ze t1 c1 c2 (f:real^2->real^1) a x.
     ns69_fixed c /\ &0 < r1 /\ &0 < c1 /\ c1 < c2 /\ (f = ns69_Fp c \/ f = ns69_U c) /\
     x IN ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2
     ==> drop(partial_derivative 1
               (\y. lift(ns_qs (ns69_h c) y rpow a *
                         ns_pv f (ns_Xc (ns69_h c) y) (ns_ceta (ns69_h c) y))) x) =
         ns_qs (ns69_h c) x rpow a * ns_pX f (ns_Xc (ns69_h c) x) (ns_ceta (ns69_h c) x) *
         x$1 / ns_qs (ns69_h c) x`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `h = ns69_h c` THEN
  ABBREV_TAC `Pa = \w:real^(3,1)finite_sum. lift(drop(sndcart w) rpow a)` THEN
  SUBGOAL_THEN `smooth_map_on (ns_pf_phase_V h) (Pa:real^(3,1)finite_sum->real^1)` ASSUME_TAC THENL
   [EXPAND_TAC "Pa" THEN MP_TAC(SPEC `h:real` NS_PF_PHASE_V_LEAVES) THEN STRIP_TAC THEN
    NS_PF_PHASE_SMOOTH_ASM_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\y. lift(ns_qs h y rpow a * ns_pv (f:real^2->real^1) (ns_Xc h y) (ns_ceta h y))) =
    (\y. drop(((Pa:real^(3,1)finite_sum->real^1) o ns_pf_phase_gam h) y) %
         (f o (ns_pf_phase_phiP h o ns_pf_phase_gam h)) y)`
  SUBST1_TAC THENL
   [EXPAND_TAC "Pa" THEN REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
    REWRITE_TAC[ns_pf_phase_gam; ns_pf_phase_phiP; FSTCART_PASTECART; SNDCART_PASTECART;
                LIFT_DROP; ns_pv; ns_Xc; ns_ceta] THEN
    REWRITE_TAC[LIFT_CMUL; LIFT_DROP];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_pf_phase_wreg h r1 r2 ze t1 c1 c2)
                  (\y. drop(((Pa:real^(3,1)finite_sum->real^1) o ns_pf_phase_gam h) y) %
                       ((f:real^2->real^1) o (ns_pf_phase_phiP h o ns_pf_phase_gam h)) y)`
  ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_SIMP_TAC[NS_PF_PHASE_WREG_OPEN] THEN
    REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_PHASE_WREG_SMOOTH THEN ASM_REWRITE_TAC[];
      MP_TAC(ISPECL [`c:ns69ctx`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`;
                     `0`] NS_PF_PHASE_COMPOSITES_SMOOTH) THEN
      ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
      FIRST_X_ASSUM DISJ_CASES_TAC THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  REWRITE_TAC[partial_derivative] THEN MATCH_MP_TAC NS_PF_PHASE_FD_LINE THEN CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `ns_pf_phase_wreg h r1 r2 ze t1 c1 c2` THEN ASM_SIMP_TAC[NS_PF_PHASE_WREG_OPEN];
    ALL_TAC] THEN
  EXPAND_TAC "Pa" THEN
  REWRITE_TAC[o_THM; ns_pf_phase_gam; ns_pf_phase_phiP; FSTCART_PASTECART; SNDCART_PASTECART;
              LIFT_DROP; DROP_CMUL] THEN
  SUBGOAL_THEN `!t. ns_qs h (x + t % basis 1) = ns_qs h x /\
                    ((x:real^3) + t % basis 1)$1 = x$1 + t /\ (x + t % basis 1)$2 = x$2`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN REWRITE_TAC[ns_qs] THEN
    SIMP_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT; BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN
    REWRITE_TAC[REAL_MUL_RZERO; REAL_ADD_RID; REAL_MUL_RID];
    ALL_TAC] THEN
  ABBREV_TAC `q = ns_qs h (x:real^3)` THEN
  SUBGOAL_THEN `&0 < q` ASSUME_TAC THENL
   [UNDISCH_TAC `x IN ns_pf_phase_wreg h r1 r2 ze t1 c1 c2` THEN
    REWRITE_TAC[NS_PF_PHASE_WREG] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_LMUL_ATREAL THEN
  ABBREV_TAC `et = (x:real^3)$2 / q rpow ns_dexp h` THEN
  MP_TAC(ISPECL [`f:real^2->real^1`; `\t. ((x:real^3)$1 + t) pow 2 / (&2 * q)`; `\t:real. et:real`;
                 `(x:real^3)$1 / q`; `&0`; `&0`] NS_PF_PHASE_REAL_CHAIN2) THEN
  REWRITE_TAC[REAL_ADD_RID] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
      EXISTS_TAC `{w:real^2 | &0 < w$1 /\ abs(w$2) < &1}` THEN
      FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_PROFILES_SMOOTH) THEN
      REWRITE_TAC[NS_PF_PHASE_OPEN_STRIP2; IN_ELIM_THM; VECTOR_2] THEN
      CONJ_TAC THENL [FIRST_X_ASSUM DISJ_CASES_TAC THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
      UNDISCH_TAC `x IN ns_pf_phase_wreg h r1 r2 ze t1 c1 c2` THEN
      REWRITE_TAC[NS_PF_PHASE_WREG] THEN STRIP_TAC THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
        EXPAND_TAC "et" THEN EXPAND_TAC "q" THEN REWRITE_TAC[GSYM ns_ceta] THEN
        MATCH_MP_TAC NS_PF_PHASE_CETA_LT1 THEN ASM_REWRITE_TAC[]];
      REAL_DIFF_TAC THEN UNDISCH_TAC `&0 < q` THEN CONV_TAC REAL_FIELD;
      REWRITE_TAC[HAS_REAL_DERIVATIVE_CONST]];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_LZERO; REAL_ADD_RID] THEN
  SUBGOAL_THEN `ns_pX (f:real^2->real^1) (ns_Xc h x) (ns_ceta h x) * (x:real^3)$1 / q =
                x$1 / q * drop(partial_derivative 1 f (vector[x$1 pow 2 / (&2 * q); et]))`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_pX; ns_Xc; ns_ceta] THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[]);;

print_string "NS_PF_PHASE_F8_LOADED\n";;

(* ========================================================================= *)
(* Fragment f9: raising the first band (accessors, labels, slot system),     *)
(* active points and the region W: points with T > 0 within e0 of a         *)
(* positive active point, and the segments to them, lie in W.               *)
(* ========================================================================= *)

(* Raising the first band: accessors, labels, slot system.                  *)
let NS_PF_PHASE_WITH_N0 = prove
 (`!(g:ns69geo) n1.
     ns69g_n0 (ns69g_with_n0 g n1) = n1 /\
     ns69g_chi (ns69g_with_n0 g n1) = ns69g_chi g /\
     ns69g_sm (ns69g_with_n0 g n1) = ns69g_sm g /\
     ns69g_cen (ns69g_with_n0 g n1) = ns69g_cen g /\
     ns69g_r0 (ns69g_with_n0 g n1) = ns69g_r0 g /\
     ns69g_x0 (ns69g_with_n0 g n1) = ns69g_x0 g /\
     ns69g_chig (ns69g_with_n0 g n1) = ns69g_chig g /\
     ns69g_psi (ns69g_with_n0 g n1) = ns69g_psi g /\
     ns69g_chim (ns69g_with_n0 g n1) = ns69g_chim g /\
     ns69g_rhob (ns69g_with_n0 g n1) = ns69g_rhob g /\
     ns69g_sgth (ns69g_with_n0 g n1) = ns69g_sgth g /\
     ns69g_sgz (ns69g_with_n0 g n1) = ns69g_sgz g /\
     ns69g_fiv (ns69g_with_n0 g n1) = ns69g_fiv g`,
  REWRITE_TAC[FORALL_PAIR_THM] THEN REWRITE_TAC(ns69g_with_n0 :: ns69geo_accessors));;

let NS_PF_PHASE_LABELS_WITH_N0 = prove
 (`!(c:ns69ctx) (g:ns69geo) n1 lab.
     lab IN ns_labels c (ns69g_with_n0 g n1)
     ==> n1 <= ns_lband lab /\ (ns69g_n0 g <= n1 ==> lab IN ns_labels c g)`,
  REWRITE_TAC[ns_labels; IN_ELIM_THM; NS_PF_PHASE_WITH_N0] THEN MESON_TAC[LE_TRANS]);;

let NS_PF_PHASE_SLOT_WITH_N0 = prove
 (`!(c:ns69ctx) (g:ns69geo) n1.
     ns_slot_system c g /\ ns69g_n0 g <= n1 ==> ns_slot_system c (ns69g_with_n0 g n1)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(!lab. ns_Kphys c (ns69g_with_n0 g n1) lab = ns_Kphys c g lab) /\
                (!w lab. ns_arect c (ns69g_with_n0 g n1) w lab = ns_arect c g w lab)`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_Kphys; ns_Kstar; ns_lcut; ns_arect; NS_PF_PHASE_WITH_N0]; ALL_TAC] THEN
  UNDISCH_TAC `ns_slot_system c g` THEN
  REWRITE_TAC[ns_slot_system] THEN ASM_REWRITE_TAC[NS_PF_PHASE_WITH_N0] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MAP_EVERY X_GEN_TAC [`lab:num#(int#int#int)#bool`; `lab':num#(int#int#int)#bool`] THEN
  STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[] THEN
  ASM_MESON_TAC[NS_PF_PHASE_LABELS_WITH_N0]);;

(* Two points of the same doubled box are 4 mesh apart in each coordinate.  *)
let NS_PF_PHASE_SBOX_CLOSE = prove
 (`!n a (x:real^3) y j.
     x IN ns_sbox (&2) n a /\ y IN ns_sbox (&2) n a /\ 1 <= j /\ j <= 3
     ==> abs(y$j - x$j) <= &4 * ns_mesh n`,
  REWRITE_TAC[ns_sbox; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
  REPEAT(FIRST_X_ASSUM(MP_TAC o SPEC `j:num`)) THEN ASM_REWRITE_TAC[] THEN
  REAL_ARITH_TAC);;

(* The exponent 2 / (1 - 2h) of the lower bound of q lies in [2, 3].         *)
let NS_PF_PHASE_QEXP = prove
 (`!h. &0 < h /\ h < &1 / &100
       ==> &2 <= &2 / (&1 - &2 * h) /\ &2 / (&1 - &2 * h) <= &3 /\ &0 < &1 - &2 * h`,
  GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &1 - &2 * h` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_SIMP_TAC[REAL_LE_RDIV_EQ; REAL_LE_LDIV_EQ] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_PHASE_SQRT2_LE = prove
 (`sqrt(&2) <= &3 / &2`,
  MATCH_MP_TAC REAL_LE_LSQRT THEN CONV_TAC REAL_RAT_REDUCE_CONV);;

(* Elementary facts on active points.                                        *)
let NS_PF_PHASE_ACTIVE_FACTS = prove
 (`!c:ns69ctx x:real^3.
     ns69_fixed c /\ x IN ns_active c
     ==> &0 < x$3 /\ x$3 <= &2 /\ &1 / &2 <= ns_qs (ns69_h c) x /\ ns_qs (ns69_h c) x <= &2 /\
         ns69_Xa c <= x$1 pow 2 /\ x$1 pow 2 <= &4 * ns69_Xb c /\ abs(x$2) <= &3 / &2 /\
         (x$3 < &1 / &32 ==> &1 / &3 <= abs(x$2))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns_active; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  ABBREV_TAC `h = ns69_h c` THEN
  MP_TAC(SPEC `h:real` NS_PF_PHASE_QEXP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `h < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `(x:real^3)$2`; `(x:real^3)$3`] NS_Q_LOWER) THEN
  MP_TAC(SPECL [`h:real`; `(x:real^3)$2`; `(x:real^3)$3`] NS_Q_ROOT) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `ns_q h ((x:real^3)$2) (x$3) = ns_qs h x` SUBST1_TAC THENL
   [REWRITE_TAC[ns_qs]; ALL_TAC] THEN
  ABBREV_TAC `q = ns_qs h (x:real^3)` THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[] THENL
   [ASM_REAL_ARITH_TAC;
    UNDISCH_TAC `ns69_Xa c <= ns_Xc h x` THEN ASM_REWRITE_TAC[ns_Xc] THEN
    SUBGOAL_THEN `&0 < &2 * q` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    SUBGOAL_THEN `ns69_Xa c * &1 <= ns69_Xa c * (&2 * q)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    UNDISCH_TAC `ns_Xc h x <= ns69_Xb c` THEN ASM_REWRITE_TAC[ns_Xc] THEN
    SUBGOAL_THEN `&0 < &2 * q` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ] THEN
    SUBGOAL_THEN `&0 <= ns69_Xb c` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SPEC_TAC(`ns69_Xb c`, `b:real`) THEN GEN_TAC THEN DISCH_TAC THEN
    SUBGOAL_THEN `b * &2 * q <= b * &2 * &2` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    SUBGOAL_THEN `abs((x:real^3)$2) rpow &2 <= abs(x$2) rpow (&2 / (&1 - &2 * h))` MP_TAC THENL
     [MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[RPOW_POW; REAL_POW2_ABS] THEN
    SUBGOAL_THEN `(&3 / &2) pow 2 <= abs((x:real^3)$2) pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; REWRITE_TAC[REAL_POW2_ABS]] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `q rpow (&2 * h) <= &2` ASSUME_TAC THENL
     [ASM_CASES_TAC `q <= &1` THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1` THEN CONJ_TAC THENL
         [MATCH_MP_TAC RPOW_1_LE THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `q rpow &1` THEN CONJ_TAC THENL
         [MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC;
          REWRITE_TAC[RPOW_POW; REAL_POW_1] THEN ASM_REAL_ARITH_TAC]];
      ALL_TAC] THEN
    SUBGOAL_THEN `&15 / &32 <= (x:real^3)$2 pow 2 * q rpow (&2 * h)` ASSUME_TAC THENL
     [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(x:real^3)$2 pow 2 * q rpow (&2 * h) <= (x:real^3)$2 pow 2 * &2` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
    REWRITE_TAC[GSYM REAL_NOT_LT] THEN DISCH_TAC THEN
    SUBGOAL_THEN `abs((x:real^3)$2) pow 2 <= (&1 / &3) pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; REWRITE_TAC[REAL_POW2_ABS]] THEN
    CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC]);;

(* The region W of the base chart jets used for Lemma 7.1.                   *)
let ns_pf_phase_W = new_definition
 `ns_pf_phase_W (c:ns69ctx) =
    ns_pf_phase_wreg (ns69_h c) (sqrt(ns69_Xa c) / &2) (&2 * sqrt(ns69_Xb c) + &1) (&3) (&3)
                     (&1 / &128) (&64)`;;

(* Admissible distances to the active region.                               *)
let ns_pf_phase_e0 = new_definition
 `ns_pf_phase_e0 (c:ns69ctx) = min (&1 / &100) (sqrt(ns69_Xa c) / &4)`;;

let NS_PF_PHASE_E0 = prove
 (`!c:ns69ctx. ns69_fixed c ==> &0 < ns_pf_phase_e0 c /\ ns_pf_phase_e0 c <= &1 / &100 /\
                                ns_pf_phase_e0 c <= sqrt(ns69_Xa c) / &4`,
  GEN_TAC THEN DISCH_TAC THEN FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  REWRITE_TAC[ns_pf_phase_e0] THEN
  SUBGOAL_THEN `&0 < sqrt(ns69_Xa c)` MP_TAC THENL [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  REAL_ARITH_TAC);;

(* Positive active points: sqrt(Xa) <= R <= 2 sqrt(Xb).                       *)
let NS_PF_PHASE_ACTIVE_R = prove
 (`!c:ns69ctx x:real^3.
     ns69_fixed c /\ x IN ns_active c /\ &0 < x$1
     ==> sqrt(ns69_Xa c) <= x$1 /\ x$1 <= &2 * sqrt(ns69_Xb c)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `x:real^3`] NS_PF_PHASE_ACTIVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `(x:real^3)$1 = sqrt(x$1 pow 2)` SUBST1_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC POW_2_SQRT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&2 * sqrt(ns69_Xb c) = sqrt(&4 * ns69_Xb c)` SUBST1_TAC THENL
   [REWRITE_TAC[SQRT_MUL] THEN AP_THM_TAC THEN AP_TERM_TAC THEN
    CONV_TAC SYM_CONV THEN MATCH_MP_TAC SQRT_UNIQUE THEN CONV_TAC REAL_RAT_REDUCE_CONV;
    MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REWRITE_TAC[]]);;

(* Negative active points: R <= -sqrt(Xa).                                    *)
let NS_PF_PHASE_ACTIVE_RNEG = prove
 (`!c:ns69ctx x:real^3.
     ns69_fixed c /\ x IN ns_active c /\ ~(&0 < x$1) ==> x$1 <= --sqrt(ns69_Xa c)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `x:real^3`] NS_PF_PHASE_ACTIVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `--((x:real^3)$1) = sqrt(x$1 pow 2)` MP_TAC THENL
   [CONV_TAC SYM_CONV THEN ONCE_REWRITE_TAC[GSYM REAL_POW_NEG] THEN
    REWRITE_TAC[ARITH_RULE `EVEN 2`] THEN
    ONCE_REWRITE_TAC[REAL_ARITH `x pow 2 = (--x) pow 2`] THEN
    MATCH_MP_TAC POW_2_SQRT THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `sqrt(ns69_Xa c) <= sqrt((x:real^3)$1 pow 2)` MP_TAC THENL
   [MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REWRITE_TAC[]; REAL_ARITH_TAC]);;

(* Points with T > 0 near a positive active point lie in W.                  *)
let NS_PF_PHASE_NEAR_ACTIVE = prove
 (`!c:ns69ctx x0:real^3 y:real^3 d.
     ns69_fixed c /\ x0 IN ns_active c /\ &0 < x0$1 /\ &0 <= d /\ d <= ns_pf_phase_e0 c /\
     &0 < y$3 /\ (!j. 1 <= j /\ j <= 3 ==> abs(y$j - x0$j) <= d)
     ==> y IN ns_pf_phase_W c`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_E0) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `x0:real^3`] NS_PF_PHASE_ACTIVE_FACTS) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `x0:real^3`] NS_PF_PHASE_ACTIVE_R) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th) THEN MP_TAC(SPEC `3` th)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN REPEAT DISCH_TAC THEN
  REWRITE_TAC[ns_pf_phase_W; NS_PF_PHASE_WREG] THEN
  ABBREV_TAC `h = ns69_h c` THEN
  MP_TAC(SPEC `h:real` NS_PF_PHASE_QEXP) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `p = &2 / (&1 - &2 * h)` THEN
  SUBGOAL_THEN `h < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(ns69_Xa c)` ASSUME_TAC THENL [ASM_SIMP_TAC[SQRT_POS_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `abs((y:real^3)$2) <= &3 / &2 + &1 / &100` ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 / &128 < ns_qs h (y:real^3) /\ ns_qs h y < &64` STRIP_ASSUME_TAC THENL
  [ALL_TAC; REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC] THEN
  MP_TAC(SPECL [`h:real`; `(y:real^3)$2`; `(y:real^3)$3`] NS_Q_LOWER) THEN
  MP_TAC(SPECL [`h:real`; `(y:real^3)$2`; `(y:real^3)$3`] NS_Q_UPPER) THEN
  ASM_REWRITE_TAC[GSYM ns_qs] THEN
  SUBGOAL_THEN `ns_q h ((y:real^3)$2) (y$3) = ns_qs h y` SUBST1_TAC THENL
   [REWRITE_TAC[ns_qs]; ALL_TAC] THEN
  REPEAT STRIP_TAC THENL
   [ASM_CASES_TAC `&1 / &64 <= (y:real^3)$3` THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&1 / &4 <= abs((y:real^3)$2)` ASSUME_TAC THENL
     [SUBGOAL_THEN `(x0:real^3)$3 < &1 / &32` (fun th -> FIRST_X_ASSUM(MP_TAC o C MATCH_MP th)) THENL
       [ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    SUBGOAL_THEN `(&1 / &4) rpow &3 <= abs((y:real^3)$2) rpow p` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&1 / &4) rpow p` THEN CONJ_TAC THENL
       [MATCH_MP_TAC RPOW_MONO_INV THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[RPOW_POW] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC;
    SUBGOAL_THEN `(sqrt(&2) * abs((y:real^3)$2)) rpow p <= &3 rpow &3` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&3 rpow p` THEN CONJ_TAC THENL
       [MATCH_MP_TAC RPOW_LE2 THEN CONJ_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN SIMP_TAC[SQRT_POS_LE; REAL_POS; REAL_ABS_POS];
          ALL_TAC] THEN
        CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
        MP_TAC NS_PF_PHASE_SQRT2_LE THEN
        SUBGOAL_THEN `sqrt(&2) * abs((y:real^3)$2) <= (&3 / &2) * (&3 / &2 + &1 / &100)` MP_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL2 THEN SIMP_TAC[SQRT_POS_LE; REAL_POS; REAL_ABS_POS] THEN
          ASM_REWRITE_TAC[NS_PF_PHASE_SQRT2_LE];
          REAL_ARITH_TAC];
        MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[RPOW_POW] THEN CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC]);;

(* The whole segment from a positive active point to a nearby point with     *)
(* T > 0 lies in W.                                                          *)
let NS_PF_PHASE_SEG_IN_W = prove
 (`!c:ns69ctx x0:real^3 y:real^3 d.
     ns69_fixed c /\ x0 IN ns_active c /\ &0 < x0$1 /\ &0 <= d /\ d <= ns_pf_phase_e0 c /\
     &0 < y$3 /\ (!j. 1 <= j /\ j <= 3 ==> abs(y$j - x0$j) <= d)
     ==> segment[x0,y] SUBSET ns_pf_phase_W c`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[SUBSET; IN_SEGMENT] THEN
  X_GEN_TAC `z:real^3` THEN DISCH_THEN(X_CHOOSE_THEN `u:real` STRIP_ASSUME_TAC) THEN
  MATCH_MP_TAC NS_PF_PHASE_NEAR_ACTIVE THEN
  MAP_EVERY EXISTS_TAC [`x0:real^3`; `d:real`] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < (x0:real^3)$3` ASSUME_TAC THENL
   [ASM_MESON_TAC[NS_PF_PHASE_ACTIVE_FACTS]; ALL_TAC] THEN
  ASM_REWRITE_TAC[VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN CONJ_TAC THENL
   [ASM_CASES_TAC `u = &0` THENL
     [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LET_ADD THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  X_GEN_TAC `j:num` THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `j:num`) THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `((&1 - u) * (x0:real^3)$j + u * (y:real^3)$j) - x0$j = u * (y$j - x0$j)`
  SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[REAL_ABS_MUL] THEN
  SUBGOAL_THEN `abs u <= &1` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= abs((y:real^3)$j - (x0:real^3)$j)` MP_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  SPEC_TAC(`abs((y:real^3)$j - (x0:real^3)$j)`, `e:real`) THEN
  SPEC_TAC(`abs u`, `a:real`) THEN REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * e` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC]);;

print_string "NS_PF_PHASE_F9_LOADED\n";;

(* ========================================================================= *)
(* Fragment f10: the base coefficients on W for large bands (values, first   *)
(* partials, distance to the leading parts, Lipschitz bounds on segments),  *)
(* the leading profiles on the active range (cone and upper bounds), the    *)
(* leading shear R F*_R = -phi a, G*_R = phi b, and the leading label        *)
(* values at positive active points.                                         *)
(* ========================================================================= *)

(* A linear map is bounded by dim times a bound on its values on the basis. *)
let NS_PF_PHASE_LINEAR_BASIS_BOUND = prove
 (`!(f:real^M->real^N) B.
     linear f /\ (!i. 1 <= i /\ i <= dimindex(:M) ==> norm(f(basis i)) <= B)
     ==> !x. norm(f x) <= &(dimindex(:M)) * B * norm x`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN X_GEN_TAC `x:real^M` THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `sum(1..dimindex(:M)) (\i. norm((f:real^M->real^N)(basis i))) * norm(x:real^M)` THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC (LAND_CONV o funpow 2 RAND_CONV) [GSYM BASIS_EXPANSION] THEN
    ASM_SIMP_TAC[LINEAR_VSUM; FINITE_NUMSEG] THEN
    ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN REWRITE_TAC[GSYM SUM_LMUL] THEN
    MATCH_MP_TAC VSUM_NORM_LE THEN
    SIMP_TAC[FINITE_CROSS; FINITE_NUMSEG; IN_NUMSEG] THEN
    ASM_SIMP_TAC[o_DEF; NORM_MUL; LINEAR_CMUL] THEN
    ASM_SIMP_TAC[REAL_LE_RMUL; NORM_POS_LE; COMPONENT_LE_NORM];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
  REWRITE_TAC[NORM_POS_LE] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `sum(1..dimindex(:M)) (\i:num. B)` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SUM_LE_NUMSEG THEN ASM_SIMP_TAC[];
    REWRITE_TAC[SUM_CONST_NUMSEG; ADD_SUB; REAL_LE_REFL]]);;

(* Mean value bound on a segment inside an open set of smoothness.          *)
let NS_PF_PHASE_JET_LIP = prove
 (`!s (f:real^M->real^N) A x y.
     open s /\ smooth_map_on s f /\ segment[x,y] SUBSET s /\
     (!i z. 1 <= i /\ i <= dimindex(:M) /\ z IN s ==> norm(partial_derivative i f z) <= A)
     ==> norm(f y - f x) <= &(dimindex(:M)) * A * norm(y - x)`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`f:real^M->real^N`; `\z:real^M. frechet_derivative (f:real^M->real^N) (at z)`;
                 `segment[x:real^M,y]`; `&(dimindex(:M)) * A`] DIFFERENTIABLE_BOUND) THEN
  REWRITE_TAC[CONVEX_SEGMENT] THEN ANTS_TAC THENL
   [CONJ_TAC THEN X_GEN_TAC `z:real^M` THEN DISCH_TAC THEN
    (SUBGOAL_THEN `(f:real^M->real^N) differentiable at z` ASSUME_TAC THENL
      [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `s:real^M->bool` THEN
       ASM_MESON_TAC[SUBSET];
       ALL_TAC]) THENL
     [MATCH_MP_TAC HAS_DERIVATIVE_AT_WITHIN THEN ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS];
      SUBGOAL_THEN `linear(frechet_derivative (f:real^M->real^N) (at z))` ASSUME_TAC THENL
       [ASM_SIMP_TAC[LINEAR_FRECHET_DERIVATIVE]; ALL_TAC] THEN
      ASM_SIMP_TAC[ONORM_LE_EQ] THEN REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC NS_PF_PHASE_LINEAR_BASIS_BOUND THEN ASM_REWRITE_TAC[ETA_AX] THEN
      X_GEN_TAC `i:num` THEN STRIP_TAC THEN REWRITE_TAC[GSYM partial_derivative] THEN
      FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_MESON_TAC[SUBSET]];
    DISCH_THEN(MP_TAC o SPECL [`y:real^M`; `x:real^M`]) THEN
    REWRITE_TAC[ENDS_IN_SEGMENT; REAL_MUL_ASSOC]]);;

(* The leading parts q^a f(X, eta) are smooth on the regions W.              *)
let NS_PF_PHASE_LEAD_SMOOTH = prove
 (`!c:ns69ctx r1 r2 ze t1 c1 c2 (f:real^2->real^1) a.
     ns69_fixed c /\ &0 < r1 /\ &0 < c1 /\ c1 < c2 /\ (f = ns69_Fp c \/ f = ns69_U c)
     ==> smooth_map_on (ns_pf_phase_wreg (ns69_h c) r1 r2 ze t1 c1 c2)
           (\y. lift(ns_qs (ns69_h c) y rpow a *
                     ns_pv f (ns_Xc (ns69_h c) y) (ns_ceta (ns69_h c) y)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IMP_CONJ] THEN REPEAT DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  SUBGOAL_THEN `ns69_h c < &1 / &2` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `h = ns69_h c` THEN
  ABBREV_TAC `Pa = \w:real^(3,1)finite_sum. lift(drop(sndcart w) rpow a)` THEN
  SUBGOAL_THEN `smooth_map_on (ns_pf_phase_V h) (Pa:real^(3,1)finite_sum->real^1)` ASSUME_TAC THENL
   [EXPAND_TAC "Pa" THEN MP_TAC(SPEC `h:real` NS_PF_PHASE_V_LEAVES) THEN STRIP_TAC THEN
    NS_PF_PHASE_SMOOTH_ASM_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN
   `(\y. lift(ns_qs h y rpow a * ns_pv (f:real^2->real^1) (ns_Xc h y) (ns_ceta h y))) =
    (\y. drop(((Pa:real^(3,1)finite_sum->real^1) o ns_pf_phase_gam h) y) %
         (f o (ns_pf_phase_phiP h o ns_pf_phase_gam h)) y)`
  SUBST1_TAC THENL
   [EXPAND_TAC "Pa" THEN REWRITE_TAC[FUN_EQ_THM; o_THM] THEN
    REWRITE_TAC[ns_pf_phase_gam; ns_pf_phase_phiP; FSTCART_PASTECART; SNDCART_PASTECART;
                LIFT_DROP; ns_pv; ns_Xc; ns_ceta] THEN
    REWRITE_TAC[LIFT_CMUL; LIFT_DROP];
    ALL_TAC] THEN
  MATCH_MP_TAC SMOOTH_MAP_ON_MUL_DROP_OPEN THEN ASM_SIMP_TAC[NS_PF_PHASE_WREG_OPEN] THEN
  REWRITE_TAC[ETA_AX] THEN CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_PHASE_WREG_SMOOTH THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`c:ns69ctx`; `r1:real`; `r2:real`; `ze:real`; `t1:real`; `c1:real`; `c2:real`;
                   `0`] NS_PF_PHASE_COMPOSITES_SMOOTH) THEN
    ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    FIRST_X_ASSUM DISJ_CASES_TAC THEN ASM_REWRITE_TAC[]]);;

(* The region W of Lemma 7.1: open, R > 0, T > 0, smooth base coefficients.  *)
let NS_PF_PHASE_W_BASICS = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> open(ns_pf_phase_W c) /\
         (!x. x IN ns_pf_phase_W c ==> &0 < x$1 /\ &0 < x$3) /\
         (!n. smooth_map_on (ns_pf_phase_W c) (lift o ns_bF c n) /\
              smooth_map_on (ns_pf_phase_W c) (lift o ns_bG c n))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  SUBGOAL_THEN `&0 <= sqrt(ns69_Xa c)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `!x. x IN ns_pf_phase_W c ==> &0 < x$1 /\ &0 < x$3` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pf_phase_W; NS_PF_PHASE_WREG] THEN REPEAT STRIP_TAC THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[ns_pf_phase_W] THEN MATCH_MP_TAC NS_PF_PHASE_WREG_OPEN THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  GEN_TAC THEN CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THENL
   [EXISTS_TAC `{x:real^3 | &0 < x$1 /\ &0 < x$3}` THEN ASM_SIMP_TAC[NS_PF_PHASE_BF_SMOOTH];
    EXISTS_TAC `{x:real^3 | &0 < x$3}` THEN ASM_SIMP_TAC[NS_PF_PHASE_BG_SMOOTH]] THEN
  REWRITE_TAC[SUBSET; IN_ELIM_THM] THEN ASM_SIMP_TAC[]);;

(* Pointwise values, first and second partials from a jet bound of order 2. *)
let NS_PF_PHASE_JET2_POINT = prove
 (`!s (f:real^3->real^1) A x.
     ns_jet_bound 2 s f A /\ x IN s
     ==> norm(f x) <= A /\
         (!i. 1 <= i /\ i <= 3 ==> norm(partial_derivative i f x) <= A) /\
         (!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 3
                ==> norm(partial_derivative j (partial_derivative i f) x) <= A)`,
  REWRITE_TAC[ns_jet_bound; DIMINDEX_3] THEN REPEAT STRIP_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`[]:num list`; `x:real^3`]);
    FIRST_X_ASSUM(MP_TAC o SPECL [`[i:num]`; `x:real^3`]);
    FIRST_X_ASSUM(MP_TAC o SPECL [`[j:num; i:num]`; `x:real^3`])] THEN
  ASM_REWRITE_TAC[iterated_partial; ALL; LENGTH] THEN CONV_TAC NUM_REDUCE_CONV);;

let NS_PF_PHASE_D1_NORM = prove
 (`!i (ff:real^3->real) x. abs(ns_d1 i ff x) = norm(partial_derivative i (lift o ff) x)`,
  REWRITE_TAC[ns_d1; NORM_1]);;

(* Leading parts of the chart coefficients F and G.                          *)
let ns_pf_phase_LF = new_definition
 `ns_pf_phase_LF (c:ns69ctx) (x:real^3) =
    ns_qs (ns69_h c) x rpow (--ns_aexp (ns69_h c) - &1 / &2) *
    ns_pv (ns69_Fp c) (ns_Xc (ns69_h c) x) (ns_ceta (ns69_h c) x)`;;

let ns_pf_phase_LG = new_definition
 `ns_pf_phase_LG (c:ns69ctx) (x:real^3) =
    ns_qs (ns69_h c) x rpow (--ns_aexp (ns69_h c)) *
    ns_pv (ns69_U c) (ns_Xc (ns69_h c) x) (ns_ceta (ns69_h c) x)`;;

let NS_PF_PHASE_LFG_SMOOTH = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> smooth_map_on (ns_pf_phase_W c) (lift o ns_pf_phase_LF c) /\
         smooth_map_on (ns_pf_phase_W c) (lift o ns_pf_phase_LG c)`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  SUBGOAL_THEN `&0 < sqrt(ns69_Xa c) / &2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[SQRT_POS_LT] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[o_DEF; ns_pf_phase_LF; ns_pf_phase_LG; ns_pf_phase_W] THEN
  CONJ_TAC THEN MATCH_MP_TAC NS_PF_PHASE_LEAD_SMOOTH THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV);;

let NS_PF_PHASE_PD_DIFF = prove
 (`!s (ff:real^3->real) gg i x.
     open s /\ smooth_map_on s (lift o ff) /\ smooth_map_on s (lift o gg) /\ x IN s
     ==> abs(ns_d1 i ff x - ns_d1 i gg x) =
         norm(partial_derivative i (\x. lift(ff x - gg x)) x)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\x. lift(ff x - gg x)) = (\x:real^3. (lift o ff) x - (lift o gg) x)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_SUB]; ALL_TAC] THEN
  SUBGOAL_THEN `partial_derivative i (\x:real^3. (lift o ff) x - (lift o gg) x) x =
                partial_derivative i (lift o ff) x - partial_derivative i (lift o gg) x`
  SUBST1_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_SUB THEN CONJ_TAC THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `s:real^3->bool` THEN
    ASM_REWRITE_TAC[];
    REWRITE_TAC[ns_d1; NORM_1; DROP_SUB]]);;

(* Scalar consequences of jet bounds of order 2.                            *)
let NS_PF_PHASE_JET2_F = prove
 (`!s (ff:real^3->real) A x.
     ns_jet_bound 2 s (lift o ff) A /\ x IN s
     ==> abs(ff x) <= A /\ (!i. 1 <= i /\ i <= 3 ==> abs(ns_d1 i ff x) <= A)`,
  REPEAT GEN_TAC THEN DISCH_THEN(MP_TAC o MATCH_MP NS_PF_PHASE_JET2_POINT) THEN
  REWRITE_TAC[o_THM; NORM_LIFT; NS_PF_PHASE_D1_NORM] THEN SIMP_TAC[]);;

let NS_PF_PHASE_JET2_DIFF = prove
 (`!s (ff:real^3->real) gg B x.
     open s /\ smooth_map_on s (lift o ff) /\ smooth_map_on s (lift o gg) /\
     ns_jet_bound 2 s (\x. lift(ff x - gg x)) B /\ x IN s
     ==> abs(ff x - gg x) <= B /\ abs(ns_d1 1 ff x - ns_d1 1 gg x) <= B`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^3->bool`; `\x. lift((ff:real^3->real) x - gg x)`; `B:real`; `x:real^3`]
         NS_PF_PHASE_JET2_POINT) THEN
  ASM_REWRITE_TAC[NORM_LIFT] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`s:real^3->bool`; `ff:real^3->real`; `gg:real^3->real`; `1`; `x:real^3`]
         NS_PF_PHASE_PD_DIFF) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_X_ASSUM MATCH_MP_TAC THEN ARITH_TAC);;

let NS_PF_PHASE_JET2_LIP = prove
 (`!s (ff:real^3->real) A x y.
     open s /\ smooth_map_on s (lift o ff) /\ ns_jet_bound 2 s (lift o ff) A /\
     segment[x,y] SUBSET s
     ==> abs(ff y - ff x) <= &3 * A * norm(y - x) /\
         (!i. 1 <= i /\ i <= 3 ==> abs(ns_d1 i ff y - ns_d1 i ff x) <= &3 * A * norm(y - x))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`s:real^3->bool`; `lift o (ff:real^3->real)`; `A:real`; `x:real^3`; `y:real^3`]
           NS_PF_PHASE_JET_LIP) THEN
    ASM_REWRITE_TAC[DIMINDEX_3; o_THM; GSYM LIFT_SUB; NORM_LIFT] THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`s:real^3->bool`; `lift o (ff:real^3->real)`; `A:real`; `z:real^3`]
           NS_PF_PHASE_JET2_POINT) THEN
    ASM_SIMP_TAC[];
    X_GEN_TAC `i:num` THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`s:real^3->bool`; `partial_derivative i (lift o (ff:real^3->real))`; `A:real`;
                   `x:real^3`; `y:real^3`] NS_PF_PHASE_JET_LIP) THEN
    ASM_SIMP_TAC[DIMINDEX_3; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE] THEN
    REWRITE_TAC[ns_d1; NORM_1; DROP_SUB] THEN
    DISCH_THEN MATCH_MP_TAC THEN REPEAT STRIP_TAC THEN
    MP_TAC(ISPECL [`s:real^3->bool`; `lift o (ff:real^3->real)`; `A:real`; `z:real^3`]
           NS_PF_PHASE_JET2_POINT) THEN
    ASM_SIMP_TAC[NORM_1]]);;

(* Bounds on W for large bands: values, first partials, distance to the     *)
(* leading parts and Lipschitz bounds along segments in W.                   *)
let NS_PF_PHASE_W_POINT = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> ?A N. &0 <= A /\
           !n. N <= n
               ==> (!x. x IN ns_pf_phase_W c
                        ==> abs(ns_bF c n x) <= A /\ abs(ns_bG c n x) <= A /\
                            (!i. 1 <= i /\ i <= 3
                                 ==> abs(ns_d1 i (ns_bF c n) x) <= A /\
                                     abs(ns_d1 i (ns_bG c n) x) <= A) /\
                            abs(ns_bF c n x - ns_pf_phase_LF c x) <= A * ns_beps (ns69_h c) n pow 2 /\
                            abs(ns_d1 1 (ns_bF c n) x - ns_d1 1 (ns_pf_phase_LF c) x)
                              <= A * ns_beps (ns69_h c) n pow 2 /\
                            abs(ns_bG c n x - ns_pf_phase_LG c x) <= A * ns_beps (ns69_h c) n pow 2 /\
                            abs(ns_d1 1 (ns_bG c n) x - ns_d1 1 (ns_pf_phase_LG c) x)
                              <= A * ns_beps (ns69_h c) n pow 2) /\
                   (!x y. segment[x,y] SUBSET ns_pf_phase_W c
                        ==> abs(ns_bF c n y - ns_bF c n x) <= A * norm(y - x) /\
                            (!i. 1 <= i /\ i <= 3
                                 ==> abs(ns_d1 i (ns_bF c n) y - ns_d1 i (ns_bF c n) x)
                                       <= A * norm(y - x) /\
                                     abs(ns_d1 i (ns_bG c n) y - ns_d1 i (ns_bG c n) x)
                                       <= A * norm(y - x)))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_W_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_LFG_SMOOTH) THEN
  SUBGOAL_THEN `&0 < sqrt(ns69_Xa c) / &2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[SQRT_POS_LT] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `sqrt(ns69_Xa c) / &2`; `&2 * sqrt(ns69_Xb c) + &1`; `&3`; `&3`;
                 `&1 / &128`; `&64`] NS_PF_PHASE_BASE_JETS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN CONV_TAC REAL_RAT_REDUCE_CONV; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `2`) THEN REWRITE_TAC[GSYM ns_pf_phase_W] THEN
  REWRITE_TAC[GSYM ns_pf_phase_LF; GSYM ns_pf_phase_LG] THEN
  DISCH_THEN(X_CHOOSE_THEN `A0:real` (X_CHOOSE_THEN `N:num` (LABEL_TAC "J"))) THEN
  EXISTS_TAC `&3 * abs A0` THEN EXISTS_TAC `N:num` THEN
  CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  REMOVE_THEN "J" (MP_TAC o SPEC `n:num`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_jet_bound 2 (ns_pf_phase_W c) (lift o ns_bF c n) (abs A0) /\
                ns_jet_bound 2 (ns_pf_phase_W c) (lift o ns_bG c n) (abs A0)`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC NS_JET_BOUND_LE THEN EXISTS_TAC `A0:real` THEN
    ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `A0 * ns_beps (ns69_h c) n pow 2 <= (&3 * abs A0) * ns_beps (ns69_h c) n pow 2`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [X_GEN_TAC `x:real^3` THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`ns_pf_phase_W c`; `ns_bF c n`; `abs A0`; `x:real^3`] NS_PF_PHASE_JET2_F) THEN
    MP_TAC(ISPECL [`ns_pf_phase_W c`; `ns_bG c n`; `abs A0`; `x:real^3`] NS_PF_PHASE_JET2_F) THEN
    MP_TAC(ISPECL [`ns_pf_phase_W c`; `ns_bF c n`; `ns_pf_phase_LF c`;
                   `A0 * ns_beps (ns69_h c) n pow 2`; `x:real^3`] NS_PF_PHASE_JET2_DIFF) THEN
    MP_TAC(ISPECL [`ns_pf_phase_W c`; `ns_bG c n`; `ns_pf_phase_LG c`;
                   `A0 * ns_beps (ns69_h c) n pow 2`; `x:real^3`] NS_PF_PHASE_JET2_DIFF) THEN
    ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN TRY(ASM_REAL_ARITH_TAC) THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `abs A0` THEN ASM_SIMP_TAC[] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`x:real^3`; `y:real^3`] THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`ns_pf_phase_W c`; `ns_bF c n`; `abs A0`; `x:real^3`; `y:real^3`] NS_PF_PHASE_JET2_LIP) THEN
  MP_TAC(ISPECL [`ns_pf_phase_W c`; `ns_bG c n`; `abs A0`; `x:real^3`; `y:real^3`] NS_PF_PHASE_JET2_LIP) THEN
  ASM_REWRITE_TAC[] THEN REPEAT STRIP_TAC THEN TRY(ASM_REAL_ARITH_TAC) THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&3 * abs A0 * norm(y - x:real^3)` THEN
  ASM_SIMP_TAC[] THEN REAL_ARITH_TAC);;

(* The cone clause of the leading profiles.                                   *)
let NS_PF_PHASE_CONE = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> ?k. &0 < k /\
             !X eta. ns69_Xa c <= X /\ X <= ns69_Xb c /\ abs eta < &1
                     ==> k <= ns_pv (ns69_Fp c) X eta /\ k <= ns_profa (ns69_Fp c) X eta /\
                         k <= ns_profa (ns69_Fp c) X eta +
                              ns_profbs (ns69_Fp c) (ns69_U c) X eta pow 2 /
                              ns_profa (ns69_Fp c) X eta - &2`,
  GEN_TAC THEN REWRITE_TAC[ns69_fixed] THEN DISCH_THEN(MP_TAC o CONJUNCT1) THEN
  REWRITE_TAC[ns_leading_profiles] THEN
  DISCH_THEN(fun th -> MATCH_ACCEPT_TAC(find (fun th ->
    try let v,b = dest_exists(concl th) in
        fst(dest_var v) <> "Om" && fst(dest_var v) <> "nmap" && fst(dest_var v) <> "zeta" &&
        fst(dest_var v) <> "d0" && can (find_term (fun t -> t = `ns_profa`)) b &&
        not (can (find_term (fun t -> t = `ns_profT0th`)) b)
    with Failure _ -> false) (CONJUNCTS th))));;

(* Bounds of the leading profiles on the active X-range.                      *)
let NS_PF_PHASE_PROFILE_BOUNDS = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> ?m M. &0 < m /\ m <= M /\
           !X eta. ns69_Xa c <= X /\ X <= ns69_Xb c /\ abs eta < &1
                   ==> m <= ns_pv (ns69_Fp c) X eta /\ ns_pv (ns69_Fp c) X eta <= M /\
                       m <= ns_profa (ns69_Fp c) X eta /\ ns_profa (ns69_Fp c) X eta <= M /\
                       abs(ns_profbs (ns69_Fp c) (ns69_U c) X eta) <= M /\
                       m <= ns_profa (ns69_Fp c) X eta +
                            ns_profbs (ns69_Fp c) (ns69_U c) X eta pow 2 /
                            ns_profa (ns69_Fp c) X eta - &2`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `k:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "K")) o
              MATCH_MP NS_PF_PHASE_CONE) THEN
  FIRST_ASSUM(MP_TAC o SPECL [`ns69_Xb c + &1`; `1`] o MATCH_MP NS_PF_PHASE_PROFILE_JETS) THEN
  DISCH_THEN(X_CHOOSE_THEN `A0:real` (LABEL_TAC "PJ")) THEN
  ABBREV_TAC `A = abs A0` THEN
  SUBGOAL_THEN `&0 <= A` ASSUME_TAC THENL [EXPAND_TAC "A" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(&2 * ns69_Xa c)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN
   `!X eta. ns69_Xa c <= X /\ X <= ns69_Xb c /\ abs eta < &1
            ==> abs(ns_pv (ns69_Fp c) X eta) <= A /\ abs(ns_pX (ns69_Fp c) X eta) <= A /\
                abs(ns_pX (ns69_U c) X eta) <= A`
  (LABEL_TAC "B") THENL
   [REPEAT GEN_TAC THEN STRIP_TAC THEN
    USE_THEN "PJ" (MP_TAC o SPECL [`[]:num list`; `vector[X; eta]:real^2`]) THEN
    USE_THEN "PJ" (MP_TAC o SPECL [`[1]`; `vector[X; eta]:real^2`]) THEN
    REWRITE_TAC[ALL; LENGTH; VECTOR_2; iterated_partial] THEN CONV_TAC NUM_REDUCE_CONV THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
    REWRITE_TAC[ns_pv; ns_pX; GSYM NORM_1] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `A0:real` THEN
    ASM_REWRITE_TAC[] THEN EXPAND_TAC "A" THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `Ma = (&2 * ns69_Xb c * A) / k` THEN
  ABBREV_TAC `Mb = (&2 * ns69_Xb c * A) / (sqrt(&2 * ns69_Xa c) * k)` THEN
  SUBGOAL_THEN `&0 <= Ma /\ &0 <= Mb` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Ma"; "Mb"] THEN CONJ_TAC THEN
    REPEAT((MATCH_MP_TAC REAL_LE_MUL ORELSE MATCH_MP_TAC REAL_LE_DIV) THEN CONJ_TAC) THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`k:real`; `k + A + Ma + Mb`] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REMOVE_THEN "K" (MP_TAC o SPECL [`X:real`; `eta:real`]) THEN
  REMOVE_THEN "B" (MP_TAC o SPECL [`X:real`; `eta:real`]) THEN ASM_REWRITE_TAC[] THEN
  REPEAT STRIP_TAC THEN TRY(ASM_REAL_ARITH_TAC) THENL
   [SUBGOAL_THEN `ns_profa (ns69_Fp c) X eta <= Ma` MP_TAC THENL
     [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    EXPAND_TAC "Ma" THEN REWRITE_TAC[ns_profa] THEN
    SUBGOAL_THEN `&0 < ns_pv (ns69_Fp c) X eta` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `--(a * b * c / d) = (a * b * --c) / d`] THEN
    MATCH_MP_TAC NS_PF_PHASE_DIV_LE THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `&2 * X * --ns_pX (ns69_Fp c) X eta <= &2 * ns69_Xb c * A` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 * X * abs(ns_pX (ns69_Fp c) X eta)` THEN
      CONJ_TAC THENL
       [REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
        REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
        REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&2 * ns69_Xb c * A) * k` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC]];
    SUBGOAL_THEN `abs(ns_profbs (ns69_Fp c) (ns69_U c) X eta) <= Mb` MP_TAC THENL
     [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    EXPAND_TAC "Mb" THEN REWRITE_TAC[ns_profbs; ns_profE] THEN
    SUBGOAL_THEN `&0 < sqrt(&2 * X) * ns_pv (ns69_Fp c) X eta` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_ARITH `a * b * c / d = (a * b * c) / d`; REAL_ABS_DIV] THEN
    FIRST_ASSUM(fun th -> REWRITE_TAC[MATCH_MP (REAL_ARITH `&0 < b ==> abs b = b`) th]) THEN
    MATCH_MP_TAC NS_PF_PHASE_DIV_LE THEN
    SUBGOAL_THEN `&0 < sqrt(&2 * ns69_Xa c) * k` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `abs(&2 * X * ns_pX (ns69_U c) X eta) <= &2 * ns69_Xb c * A` ASSUME_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL] THEN REWRITE_TAC[REAL_MUL_ASSOC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `sqrt(&2 * ns69_Xa c) * k <= sqrt(&2 * X) * ns_pv (ns69_Fp c) X eta` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC) THEN
      MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(&2 * ns69_Xb c * A) * sqrt(&2 * ns69_Xa c) * k` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
        ASM_REAL_ARITH_TAC]]]);;

(* The leading shear: R d_R of the leading F and d_R of the leading G in     *)
(* terms of the profile functions a = profa and b = profbs.                  *)
let NS_PF_PHASE_LEAD_SHEAR = prove
 (`!c:ns69ctx x:real^3.
     ns69_fixed c /\ x IN ns_pf_phase_W c /\
     ~(ns_pv (ns69_Fp c) (ns_Xc (ns69_h c) x) (ns_ceta (ns69_h c) x) = &0)
     ==> x$1 * ns_d1 1 (ns_pf_phase_LF c) x =
         --(ns_pf_phase_LF c x * ns_profa (ns69_Fp c) (ns_Xc (ns69_h c) x) (ns_ceta (ns69_h c) x)) /\
         ns_d1 1 (ns_pf_phase_LG c) x =
         ns_pf_phase_LF c x *
         ns_profbs (ns69_Fp c) (ns69_U c) (ns_Xc (ns69_h c) x) (ns_ceta (ns69_h c) x)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_W_BASICS) THEN
  SUBGOAL_THEN `&0 < sqrt(ns69_Xa c) / &2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[SQRT_POS_LT] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (x:real^3)$1 /\ &0 < x$3` STRIP_ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `sqrt(ns69_Xa c) / &2`; `&2 * sqrt(ns69_Xb c) + &1`; `&3`; `&3`;
                 `&1 / &128`; `&64`; `ns69_Fp c`; `--ns_aexp (ns69_h c) - &1 / &2`; `x:real^3`]
         NS_PF_PHASE_LEAD_PD1) THEN
  MP_TAC(ISPECL [`c:ns69ctx`; `sqrt(ns69_Xa c) / &2`; `&2 * sqrt(ns69_Xb c) + &1`; `&3`; `&3`;
                 `&1 / &128`; `&64`; `ns69_U c`; `--ns_aexp (ns69_h c)`; `x:real^3`]
         NS_PF_PHASE_LEAD_PD1) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ns_pf_phase_W]) THEN ASM_REWRITE_TAC[] THEN
  CONV_TAC(ONCE_DEPTH_CONV REAL_RAT_REDUCE_CONV) THEN REWRITE_TAC[] THEN
  REWRITE_TAC[ns_d1; o_DEF; ns_pf_phase_LF; ns_pf_phase_LG] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN
  ABBREV_TAC `q = ns_qs (ns69_h c) x` THEN
  ABBREV_TAC `X = ns_Xc (ns69_h c) x` THEN
  ABBREV_TAC `et = ns_ceta (ns69_h c) x` THEN
  SUBGOAL_THEN `&0 < q` ASSUME_TAC THENL
   [UNDISCH_TAC `x IN ns_pf_phase_wreg (ns69_h c) (sqrt (ns69_Xa c) / &2)
                   (&2 * sqrt (ns69_Xb c) + &1) (&3) (&3) (&1 / &128) (&64)` THEN
    ASM_REWRITE_TAC[NS_PF_PHASE_WREG] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 * X * q = (x:real^3)$1 pow 2` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["X"; "q"] THEN REWRITE_TAC[ns_Xc] THEN
    UNDISCH_TAC `&0 < q` THEN EXPAND_TAC "q" THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  ABBREV_TAC `s = sqrt q` THEN
  SUBGOAL_THEN `&0 < s /\ s pow 2 = q` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
  ABBREV_TAC `t = q rpow (--ns_aexp (ns69_h c))` THEN
  SUBGOAL_THEN `q rpow (--ns_aexp (ns69_h c) - &1 / &2) = t / s` SUBST1_TAC THENL
   [EXPAND_TAC "t" THEN EXPAND_TAC "s" THEN
    REWRITE_TAC[REAL_ARITH `--a - &1 / &2 = --a + --(&1 / &2)`] THEN
    ASM_SIMP_TAC[RPOW_ADD; RPOW_NEG; RPOW_SQRT; REAL_LT_IMP_LE; real_div];
    ALL_TAC] THEN
  REWRITE_TAC[ns_profa; ns_profbs; ns_profE] THEN
  SUBGOAL_THEN `sqrt(&2 * X) = (x:real^3)$1 / s` SUBST1_TAC THENL
   [MATCH_MP_TAC SQRT_UNIQUE THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_DIV] THEN
    UNDISCH_TAC `&2 * X * q = (x:real^3)$1 pow 2` THEN
    UNDISCH_TAC `&0 < s` THEN UNDISCH_TAC `s pow 2 = q` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  UNDISCH_TAC `~(ns_pv (ns69_Fp c) X et = &0)` THEN
  UNDISCH_TAC `&2 * X * q = (x:real^3)$1 pow 2` THEN
  UNDISCH_TAC `&0 < s` THEN UNDISCH_TAC `s pow 2 = q` THEN UNDISCH_TAC `&0 < (x:real^3)$1` THEN
  CONV_TAC REAL_FIELD);;

(* q^(-A-1/2) = q^(-1-h) lies in [1/4, 4] for q in [1/2, 2].                  *)
let NS_PF_PHASE_RPOW_A_BOUNDS = prove
 (`!h q. &0 < h /\ h < &1 /\ &1 / &2 <= q /\ q <= &2
         ==> &1 / &4 <= q rpow (--ns_aexp h - &1 / &2) /\
             q rpow (--ns_aexp h - &1 / &2) <= &4`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `--ns_aexp h - &1 / &2 = --(&1 + h)` SUBST1_TAC THENL
   [REWRITE_TAC[ns_aexp] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < q` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[RPOW_NEG] THEN
  SUBGOAL_THEN `&1 / &4 <= q rpow (&1 + h) /\ q rpow (&1 + h) <= &4` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&1 / &2) rpow (&1 + h)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&1 / &2) rpow &2` THEN CONJ_TAC THENL
         [REWRITE_TAC[RPOW_POW] THEN CONV_TAC REAL_RAT_REDUCE_CONV;
          MATCH_MP_TAC RPOW_MONO_INV THEN ASM_REAL_ARITH_TAC];
        MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 rpow (&1 + h)` THEN CONJ_TAC THENL
       [MATCH_MP_TAC RPOW_LE2 THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&2 rpow &2` THEN CONJ_TAC THENL
         [MATCH_MP_TAC RPOW_MONO_LE THEN ASM_REAL_ARITH_TAC;
          REWRITE_TAC[RPOW_POW] THEN CONV_TAC REAL_RAT_REDUCE_CONV]]];
    ALL_TAC] THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC LAND_CONV [REAL_ARITH `&1 / &4 = inv(&4)`] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC;
    GEN_REWRITE_TAC RAND_CONV [REAL_ARITH `&4 = inv(&1 / &4)`] THEN
    MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC]);;

(* The algebra of the leading label values: phi = qa pv, R F_R = -phi a,      *)
(* G_R = phi b.                                                               *)
let NS_PF_PHASE_LEAD_ALG = prove
 (`!qa pv a b m M.
     &0 < m /\ m <= &1 /\ &1 / &4 <= qa /\ qa <= &4 /\ m <= pv /\ pv <= M /\
     m <= a /\ a <= M /\ abs b <= M /\ m <= a + b pow 2 / a - &2
     ==> m / &4 <= qa * pv /\ qa * pv <= &4 * M /\
         abs(--((qa * pv) * a)) <= &16 * M * M /\ abs((qa * pv) * b) <= &16 * M * M /\
         (m / &4) pow 2 * m * m <= --((qa * pv) * --((qa * pv) * a)) /\
         (m / &4) pow 2 * m * m <=
         (--((qa * pv) * a)) pow 2 + ((qa * pv) * b) pow 2 + &2 * (qa * pv) * --((qa * pv) * a) /\
         (m / &4) pow 2 * m * m <= (--((qa * pv) * a)) pow 2 + ((qa * pv) * b) pow 2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `phi = qa * pv` THEN
  SUBGOAL_THEN `m / &4 <= phi /\ phi <= &4 * M` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "phi" THEN CONJ_TAC THENL
     [SUBGOAL_THEN `m / &4 = (&1 / &4) * m` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < phi /\ &0 < a /\ m <= M` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `phi * a <= (&4 * M) * M /\ abs(phi * b) <= (&4 * M) * M` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_ABS_MUL] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(&4 * M) * M <= &16 * M * M` ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= M * M` MP_TAC THENL [REWRITE_TAC[REAL_LE_SQUARE]; REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(m / &4) pow 2 <= phi pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `m * m <= a * m /\ a * m <= a * (a + b pow 2 / a - &2)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `a * (a + b pow 2 / a - &2) = a pow 2 + b pow 2 - &2 * a` ASSUME_TAC THENL
   [UNDISCH_TAC `&0 < a` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (m / &4) pow 2` ASSUME_TAC THENL [REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
  SUBGOAL_THEN `(m / &4) pow 2 * m * m <= phi pow 2 * (a pow 2 + b pow 2 - &2 * a)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(m / &4) pow 2 * m * m <= phi pow 2 * a` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `m:real` THEN ASM_REWRITE_TAC[] THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(m / &4) pow 2 * m * m <= phi pow 2 * a pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[REAL_POW_2] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= phi pow 2 * b pow 2` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= phi * a` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC);;

(* Leading values at positive active points, with the cone bounds.            *)
let NS_PF_PHASE_LEAD_REP = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> ?m M. &0 < m /\ m <= M /\
           !x. x IN ns_active c /\ &0 < x$1
               ==> x IN ns_pf_phase_W c /\
                   m <= ns_pf_phase_LF c x /\ ns_pf_phase_LF c x <= M /\
                   abs(x$1 * ns_d1 1 (ns_pf_phase_LF c) x) <= M /\
                   abs(ns_d1 1 (ns_pf_phase_LG c) x) <= M /\
                   m <= --(ns_pf_phase_LF c x * (x$1 * ns_d1 1 (ns_pf_phase_LF c) x)) /\
                   m <= (x$1 * ns_d1 1 (ns_pf_phase_LF c) x) pow 2 +
                        ns_d1 1 (ns_pf_phase_LG c) x pow 2 +
                        &2 * ns_pf_phase_LF c x * (x$1 * ns_d1 1 (ns_pf_phase_LF c) x) /\
                   m <= (x$1 * ns_d1 1 (ns_pf_phase_LF c) x) pow 2 +
                        ns_d1 1 (ns_pf_phase_LG c) x pow 2`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `m0:real` (X_CHOOSE_THEN `M0:real` STRIP_ASSUME_TAC) o
              MATCH_MP NS_PF_PHASE_PROFILE_BOUNDS) THEN
  ABBREV_TAC `m1 = min m0 (&1)` THEN
  SUBGOAL_THEN `&0 < m1 /\ m1 <= &1 /\ m1 <= m0` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "m1" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (m1 / &4) pow 2 * m1 * m1 /\ (m1 / &4) pow 2 * m1 * m1 <= m1 / &4`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC];
      REWRITE_TAC[REAL_POW_2; GSYM REAL_MUL_ASSOC] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `m1 * m1 <= &1 * &1 /\ &0 <= m1 * m1` STRIP_ASSUME_TAC THENL
       [CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_MUL2; MATCH_MP_TAC REAL_LE_MUL] THEN
        ASM_REAL_ARITH_TAC;
        ALL_TAC] THEN
      SUBGOAL_THEN `m1 / &4 * m1 * m1 <= &1 * &1 * &1` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`(m1 / &4) pow 2 * m1 * m1`; `&16 * M0 * M0 + &4 * M0 + &1`] THEN
  SUBGOAL_THEN `&0 <= M0 * M0` ASSUME_TAC THENL [REWRITE_TAC[REAL_LE_SQUARE]; ALL_TAC] THEN
  REPEAT(CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
  X_GEN_TAC `x:real^3` THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `x:real^3`] NS_PF_PHASE_ACTIVE_FACTS) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `x IN ns_pf_phase_W c` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PHASE_NEAR_ACTIVE THEN
    MAP_EVERY EXISTS_TAC [`x:real^3`; `&0`] THEN ASM_REWRITE_TAC[REAL_SUB_REFL; REAL_ABS_0] THEN
    ASM_SIMP_TAC[NS_PF_PHASE_E0; REAL_LT_IMP_LE; REAL_LE_REFL];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  UNDISCH_TAC `x IN ns_active c` THEN REWRITE_TAC[ns_active; IN_ELIM_THM] THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`ns_Xc (ns69_h c) x`; `ns_ceta (ns69_h c) x`]) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN MATCH_MP_TAC NS_PF_PHASE_CETA_LT1 THEN ASM_REAL_ARITH_TAC;
    STRIP_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `x:real^3`] NS_PF_PHASE_LEAD_SHEAR) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN SUBST1_TAC) THEN REWRITE_TAC[ns_pf_phase_LF] THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_qs (ns69_h c) x`] NS_PF_PHASE_RPOW_A_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`ns_qs (ns69_h c) x rpow (--ns_aexp (ns69_h c) - &1 / &2)`;
                `ns_pv (ns69_Fp c) (ns_Xc (ns69_h c) x) (ns_ceta (ns69_h c) x)`;
                `ns_profa (ns69_Fp c) (ns_Xc (ns69_h c) x) (ns_ceta (ns69_h c) x)`;
                `ns_profbs (ns69_Fp c) (ns69_U c) (ns_Xc (ns69_h c) x) (ns_ceta (ns69_h c) x)`;
                `m1:real`; `M0:real`] NS_PF_PHASE_LEAD_ALG) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  ASM_REAL_ARITH_TAC);;

print_string "NS_PF_PHASE_F10_LOADED\n";;

(* ========================================================================= *)
(* Fragment f11: bounds of the label data at positive active                 *)
(* representatives for large bands (perturbation of the leading values),    *)
(* rational and field identities, and the bounds of |g0|, lambda0, c0.     *)
(* ========================================================================= *)

(* Perturbation of the polynomial label quantities.                           *)
let NS_PF_PHASE_PERTURB3 = prove
 (`!F0 g1 g2 F1 h1 h2 M d.
     abs F1 <= M /\ abs h1 <= M /\ abs h2 <= M /\ &0 <= d /\ d <= &1 /\
     abs(F0 - F1) <= d /\ abs(g1 - h1) <= d /\ abs(g2 - h2) <= d
     ==> abs(F0 * g1 - F1 * h1) <= (&2 * M + &1) * d /\
         abs((g1 pow 2 + g2 pow 2) - (h1 pow 2 + h2 pow 2)) <= &2 * (&2 * M + &1) * d`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `abs g1 <= M + &1 /\ abs g2 <= M + &1` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`F0:real`; `g1:real`; `F1:real`; `h1:real`; `d:real`; `M + &1`; `M:real`]
         NS_PF_PHASE_ABS_MUL_DIFF_LE) THEN
  MP_TAC(SPECL [`g1:real`; `g1:real`; `h1:real`; `h1:real`; `d:real`; `M + &1`; `M:real`]
         NS_PF_PHASE_ABS_MUL_DIFF_LE) THEN
  MP_TAC(SPECL [`g2:real`; `g2:real`; `h2:real`; `h2:real`; `d:real`; `M + &1`; `M:real`]
         NS_PF_PHASE_ABS_MUL_DIFF_LE) THEN
  ASM_REWRITE_TAC[REAL_POW_2] THEN REAL_ARITH_TAC);;

(* eps^2 is eventually small.                                                 *)
let NS_PF_PHASE_EPS2_SMALL = prove
 (`!h e. &0 < h /\ &0 < e ==> ?N. !n. N <= n ==> ns_beps h n pow 2 <= e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`0`; `&2 * h`; `e:real`] NS_PF_PHASE_POLY_BQ) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `N:num` THEN DISCH_TAC THEN
  X_GEN_TAC `n:num` THEN DISCH_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `n:num`) THEN
  ASM_REWRITE_TAC[real_pow; REAL_MUL_LID] THEN
  MP_TAC(SPEC `n:num` NS_PF_PHASE_BQ) THEN STRIP_TAC THEN
  ASM_SIMP_TAC[ns_beps; REAL_POW_2; GSYM RPOW_ADD] THEN
  REWRITE_TAC[REAL_ARITH `h + h = &2 * h`]);;

(* Bounds of the label data at positive active representatives, large bands. *)
let NS_PF_PHASE_REP_BOUNDS = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> ?m M N. &0 < m /\ m <= M /\
           !n x. N <= n /\ x IN ns_active c /\ &0 < x$1
                 ==> m <= ns_bF c n x /\ ns_bF c n x <= M /\
                     abs((ns_shear c n x)$1) <= M /\ abs((ns_shear c n x)$2) <= M /\
                     m <= --(ns_bF c n x * (ns_shear c n x)$1) /\
                     m <= (ns_shear c n x)$1 pow 2 + (ns_shear c n x)$2 pow 2 +
                          &2 * ns_bF c n x * (ns_shear c n x)$1 /\
                     m <= (ns_shear c n x)$1 pow 2 + (ns_shear c n x)$2 pow 2`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `ms:real` (X_CHOOSE_THEN `Ms:real` (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "L")))) o MATCH_MP NS_PF_PHASE_LEAD_REP) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `A:real` (X_CHOOSE_THEN `N1:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "P"))) o MATCH_MP NS_PF_PHASE_W_POINT) THEN
  ABBREV_TAC `d0 = min (&1) (ms / (&8 * (&2 * Ms + &1)))` THEN
  SUBGOAL_THEN `&0 < Ms` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < d0 /\ d0 <= &1 /\ &8 * (&2 * Ms + &1) * d0 <= ms` STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "d0" THEN
    SUBGOAL_THEN `&0 < &8 * (&2 * Ms + &1)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < ms / (&8 * (&2 * Ms + &1)) /\
                  &8 * (&2 * Ms + &1) * ms / (&8 * (&2 * Ms + &1)) = ms`
    STRIP_ASSUME_TAC THENL
     [ASM_SIMP_TAC[REAL_LT_DIV] THEN
      UNDISCH_TAC `&0 < &8 * (&2 * Ms + &1)` THEN CONV_TAC REAL_FIELD;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `&8 * (&2 * Ms + &1) * ms / (&8 * (&2 * Ms + &1))` THEN CONJ_TAC THENL
     [REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `K0 = (&2 * sqrt(ns69_Xb c) + &1) * A` THEN
  SUBGOAL_THEN `&0 <= K0` ASSUME_TAC THENL
   [EXPAND_TAC "K0" THEN MATCH_MP_TAC REAL_LE_MUL THEN
    ASM_SIMP_TAC[REAL_LE_ADD; REAL_LE_MUL; SQRT_POS_LE; REAL_LT_IMP_LE; REAL_POS] THEN
    MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC REAL_LE_MUL THEN
    REWRITE_TAC[REAL_POS] THEN MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `d0 / (K0 + &1)`] NS_PF_PHASE_EPS2_SMALL) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 <= x ==> &0 < x + &1`]; ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_THEN `N2:num` (LABEL_TAC "E")) THEN
  MAP_EVERY EXISTS_TAC [`ms / &2`; `Ms + &1`; `N1 + N2:num`] THEN
  REPEAT(CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
  MAP_EVERY X_GEN_TAC [`n:num`; `x:real^3`] THEN STRIP_TAC THEN
  REMOVE_THEN "L" (MP_TAC o SPEC `x:real^3`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "P" (MP_TAC o SPEC `n:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `x:real^3` o CONJUNCT1) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REMOVE_THEN "E" (MP_TAC o SPEC `n:num`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; DISCH_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `x:real^3`] NS_PF_PHASE_ACTIVE_R) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `e2 = ns_beps (ns69_h c) n pow 2` THEN
  SUBGOAL_THEN `&0 <= e2` ASSUME_TAC THENL [EXPAND_TAC "e2" THEN REWRITE_TAC[REAL_LE_POW_2]; ALL_TAC] THEN
  SUBGOAL_THEN `K0 * e2 <= d0` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(K0 + &1) * e2` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < K0 + &1` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `e2 <= d0 / (K0 + &1)` THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `d = K0 * e2` THEN
  SUBGOAL_THEN `A * e2 <= d /\ (x:real^3)$1 * A * e2 <= d` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["d"; "K0"] THEN
    SUBGOAL_THEN `&0 <= A * e2` ASSUME_TAC THENL [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
                                                    ALL_TAC] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REWRITE_TAC[] THEN MP_TAC(SPEC `ns69_Xb c` SQRT_POS_LE) THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[ns_shear; VECTOR_2] THEN
  SUBGOAL_THEN `abs((x:real^3)$1 * ns_d1 1 (ns_bF c n) x - x$1 * ns_d1 1 (ns_pf_phase_LF c) x) <= d`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_SUB_LDISTRIB; REAL_ABS_MUL] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `(x:real^3)$1 * A * e2` THEN ASM_REWRITE_TAC[] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`ns_bF c n x`; `(x:real^3)$1 * ns_d1 1 (ns_bF c n) x`; `ns_d1 1 (ns_bG c n) x`;
                `ns_pf_phase_LF c x`; `(x:real^3)$1 * ns_d1 1 (ns_pf_phase_LF c) x`;
                `ns_d1 1 (ns_pf_phase_LG c) x`; `Ms:real`; `d:real`] NS_PF_PHASE_PERTURB3) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= d` ASSUME_TAC THENL
   [EXPAND_TAC "d" THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `(&2 * Ms + &1) * d <= ms / &8` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `(&2 * Ms + &1) * d0` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= Ms * d` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `d <= ms / &8` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC);;

(* Rational bounds behind the label constants lambda0, |c0| and |g0|.        *)
let NS_PF_PHASE_RAT_BOUNDS = prove
 (`!m M u w z.
     &0 < m /\ m <= &1 /\ &1 <= M /\
     m <= u /\ u <= M pow 2 /\ m <= w /\ w <= &2 * M pow 2 /\ m <= z /\ z <= &2 * M pow 2
     ==> m pow 2 / (&2 * M pow 2) <= z /\ z <= (&4 * M pow 4) / m /\
         m pow 2 / (&2 * M pow 2) <= (&2 * u * w) / z /\ (&2 * u * w) / z <= (&4 * M pow 4) / m /\
         m pow 2 / (&2 * M pow 2) <= w / (&2 * u) /\ w / (&2 * u) <= (&4 * M pow 4) / m`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `&1 <= M pow 2 /\ M pow 2 <= M pow 4 /\ &0 < M pow 2` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < u /\ &0 < w /\ &0 < z /\ &0 < &2 * M pow 2` STRIP_ASSUME_TAC THENL
   [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `m pow 2 <= m` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_2] THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `m pow 2 / (&2 * M pow 2) <= m / &2` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PHASE_DIV_LE THEN ASM_REWRITE_TAC[REAL_ARITH `&0 < &2`] THEN
    SUBGOAL_THEN `m pow 2 <= m * M pow 2` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `m:real` THEN ASM_REWRITE_TAC[] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&2 * M pow 2 <= (&4 * M pow 4) / m` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
    SUBGOAL_THEN `(&2 * M pow 2) * m <= (&2 * M pow 2) * &1` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [ASM_REAL_ARITH_TAC;
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC NS_PF_PHASE_DIV_LE THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `m * m <= u * w` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `m pow 2 * z <= m pow 2 * (&2 * M pow 2)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `m pow 2 * (&2 * M pow 2) <= (u * w) * (&2 * M pow 2)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN REWRITE_TAC[REAL_POW_2] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= (u * w) * (&2 * M pow 2)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC NS_PF_PHASE_DIV_LE THEN ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `u * w <= M pow 2 * (&2 * M pow 2)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(&2 * u * w) * m <= (&4 * M pow 4) * m` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
      UNDISCH_TAC `u * w <= M pow 2 * (&2 * M pow 2)` THEN
      REWRITE_TAC[REAL_ARITH `M pow 4 = M pow 2 * M pow 2`] THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(&4 * M pow 4) * m <= (&4 * M pow 4) * z` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC NS_PF_PHASE_DIV_LE THEN ASM_SIMP_TAC[REAL_LT_MUL; REAL_ARITH `&0 < &2`] THEN
    SUBGOAL_THEN `m pow 2 * (&2 * u) <= m * (&2 * M pow 2)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `m * (&2 * M pow 2) <= w * (&2 * M pow 2)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC];
    MATCH_MP_TAC NS_PF_PHASE_DIV_LE THEN ASM_SIMP_TAC[REAL_LT_MUL; REAL_ARITH `&0 < &2`] THEN
    SUBGOAL_THEN `w * m <= (&2 * M pow 2) * (&2 * u)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `(&2 * M pow 2) * (&2 * u) <= (&4 * M pow 4) * (&2 * u)` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]]);;


(* Field identities behind lambda0 and c0 (g1 F0 = -u, |g0|^2 = z = nn^2).   *)
let NS_PF_PHASE_LAM_P_ID = prove
 (`!u z nn. &0 < nn /\ nn pow 2 = z
            ==> --(--(&2 * u) / nn) * (--(&2 * u) / nn + nn) = (&2 * u * (z - &2 * u)) / z`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  UNDISCH_TAC `&0 < nn` THEN CONV_TAC REAL_FIELD);;

let NS_PF_PHASE_LAM_C0_ID = prove
 (`!u w z nn. &0 < u /\ &0 < nn /\ nn pow 2 = z
              ==> ((&2 * u * w) / z) / (--(&2 * u) / nn) pow 2 = w / (&2 * u)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN FIRST_X_ASSUM(SUBST1_TAC o SYM) THEN
  UNDISCH_TAC `&0 < nn` THEN UNDISCH_TAC `&0 < u` THEN CONV_TAC REAL_FIELD);;

(* The label constants |g0|, lambda0 and c0 from the representative bounds.  *)
let NS_PF_PHASE_LAM_BOUNDS = prove
 (`!m M F0 g1 g2 nn lam.
     &0 < m /\ m <= &1 /\ &1 <= M /\
     m <= F0 /\ F0 <= M /\ abs g1 <= M /\ abs g2 <= M /\
     m <= --(F0 * g1) /\ m <= g1 pow 2 + g2 pow 2 + &2 * F0 * g1 /\ m <= g1 pow 2 + g2 pow 2 /\
     nn = sqrt(g1 pow 2 + g2 pow 2) /\
     lam = sqrt(--(&2 * F0 * (g1 / nn)) * (&2 * F0 * (g1 / nn) + nn))
     ==> &0 < nn /\ nn pow 2 = g1 pow 2 + g2 pow 2 /\ ~(F0 * (g1 / nn) = &0) /\
         sqrt(m pow 2 / (&2 * M pow 2)) <= nn /\ nn <= sqrt((&4 * M pow 4) / m) /\
         sqrt(m pow 2 / (&2 * M pow 2)) <= lam /\ lam <= sqrt((&4 * M pow 4) / m) /\
         sqrt(m pow 2 / (&2 * M pow 2)) <= abs(lam / (&2 * F0 * (g1 / nn))) /\
         abs(lam / (&2 * F0 * (g1 / nn))) <= sqrt((&4 * M pow 4) / m) /\
         lam pow 2 = --(&2 * F0 * (g1 / nn)) * (&2 * F0 * (g1 / nn) + nn)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `u = --(F0 * g1)` THEN
  ABBREV_TAC `z = g1 pow 2 + g2 pow 2` THEN
  ABBREV_TAC `w = z + &2 * F0 * g1` THEN
  SUBGOAL_THEN `g1 pow 2 + g2 pow 2 + &2 * F0 * g1 = w` (fun th -> RULE_ASSUM_TAC(REWRITE_RULE[th])) THENL
   [MAP_EVERY EXPAND_TAC ["w"; "z"] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `u <= M pow 2 /\ w <= &2 * M pow 2 /\ z <= &2 * M pow 2` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `abs g1 pow 2 <= M pow 2 /\ abs g2 pow 2 <= M pow 2 /\ abs(F0 * g1) <= M * M`
    MP_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC NS_PF_PHASE_ABS_MUL_LE THEN ASM_REAL_ARITH_TAC];
      REWRITE_TAC[REAL_POW2_ABS] THEN STRIP_TAC] THEN
    MAP_EVERY EXPAND_TAC ["u"; "w"; "z"] THEN REWRITE_TAC[REAL_POW_2] THEN
    RULE_ASSUM_TAC(REWRITE_RULE[REAL_POW_2]) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`m:real`; `M:real`; `u:real`; `w:real`; `z:real`] NS_PF_PHASE_RAT_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[]; STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < z /\ &0 < u /\ &0 < w` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < nn /\ nn pow 2 = z` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&2 * F0 * (g1 / nn) = --(&2 * u) / nn` ASSUME_TAC THENL
   [EXPAND_TAC "u" THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `--(&2 * F0 * (g1 / nn)) * (&2 * F0 * (g1 / nn) + nn) = (&2 * u * w) / z`
  ASSUME_TAC THENL
   [SUBGOAL_THEN `w = z - &2 * u` SUBST1_TAC THENL
     [MAP_EVERY EXPAND_TAC ["w"; "u"] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ASSUME `&2 * F0 * (g1 / nn) = --(&2 * u) / nn`] THEN
    MATCH_MP_TAC NS_PF_PHASE_LAM_P_ID THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (&2 * u * w) / z` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL [ALL_TAC; ASM_REAL_ARITH_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `lam = sqrt((&2 * u * w) / z)` SUBST_ALL_TAC THENL
   [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `~(F0 * g1 = &0)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `abs(sqrt((&2 * u * w) / z) / (&2 * F0 * (g1 / nn))) = sqrt(w / (&2 * u))`
  ASSUME_TAC THENL
   [CONV_TAC SYM_CONV THEN MATCH_MP_TAC SQRT_UNIQUE THEN REWRITE_TAC[REAL_ABS_POS] THEN
    REWRITE_TAC[REAL_POW2_ABS; REAL_POW_DIV] THEN
    SIMP_TAC[SQRT_POW_2; ASSUME `&0 <= (&2 * u * w) / z`] THEN
    REWRITE_TAC[ASSUME `&2 * F0 * (g1 / nn) = --(&2 * u) / nn`] THEN
    MATCH_MP_TAC NS_PF_PHASE_LAM_C0_ID THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[ASSUME `abs(sqrt((&2 * u * w) / z) / (&2 * F0 * (g1 / nn))) = sqrt(w / (&2 * u))`;
              ASSUME `--(&2 * F0 * (g1 / nn)) * (&2 * F0 * (g1 / nn) + nn) = (&2 * u * w) / z`] THEN
  SIMP_TAC[SQRT_POW_2; ASSUME `&0 <= (&2 * u * w) / z`] THEN
  REWRITE_TAC[ASSUME `nn pow 2 = z`; ASSUME `&0 < nn`] THEN
  SUBGOAL_THEN `~(F0 * (g1 / nn) = &0)` (fun th -> REWRITE_TAC[th]) THENL
   [REWRITE_TAC[real_div; REAL_ENTIRE; DE_MORGAN_THM; REAL_INV_EQ_0] THEN
    SUBGOAL_THEN `~(F0 = &0) /\ ~(g1 = &0)` STRIP_ASSUME_TAC THENL
     [ASM_MESON_TAC[REAL_MUL_LZERO; REAL_MUL_RZERO]; ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `nn = sqrt z` SUBST1_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  REPEAT CONJ_TAC THEN MATCH_MP_TAC SQRT_MONO_LE THEN FIRST_ASSUM ACCEPT_TAC);;

print_string "NS_PF_PHASE_F11_LOADED\n";;

(* ========================================================================= *)
(* Fragment f12: the label constants at positive active representatives,    *)
(* large bands: |g0|, F0, lambda0, c0 (NS_PF_PHASE_LABEL_LAM), the unit      *)
(* normal and the corrected wave vector p-tilde (NS_PF_PHASE_PTIL) and the   *)
(* amplitude B_s (NS_PF_PHASE_LABEL_BS).                                    *)
(* ========================================================================= *)

(* Unfolding the label wave data: N = g0 / |g0| and |g0|^2.                  *)
let NS_PF_PHASE_LN_COMPONENTS = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     ns_lN c g lab$1 =
       (ns_shear c (ns_lband lab) (ns69g_x0 g lab))$1 / norm(ns_shear c (ns_lband lab) (ns69g_x0 g lab)) /\
     ns_lN c g lab$2 =
       (ns_shear c (ns_lband lab) (ns69g_x0 g lab))$2 / norm(ns_shear c (ns_lband lab) (ns69g_x0 g lab)) /\
     norm(ns_shear c (ns_lband lab) (ns69g_x0 g lab)) =
       sqrt((ns_shear c (ns_lband lab) (ns69g_x0 g lab))$1 pow 2 +
            (ns_shear c (ns_lband lab) (ns69g_x0 g lab))$2 pow 2) /\
     ns_lK c g lab$1 = --(ns_lN c g lab$2) /\ ns_lK c g lab$2 = ns_lN c g lab$1`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[ns_lN; ns_lK; VECTOR_MUL_COMPONENT; VECTOR_2; vector_norm; DOT_2; REAL_POW_2] THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

(* |g0|, F0, lambda0, c0 at positive active representatives, large bands.    *)
let NS_PF_PHASE_LABEL_LAM = prove
 (`!c:ns69ctx. ns69_fixed c
     ==> ?L1 L2 N. &0 < L1 /\ L1 <= L2 /\
           !(g:ns69geo) lab.
             N <= ns_lband lab /\ ns69g_x0 g lab IN ns_active c /\ &0 < (ns69g_x0 g lab)$1
             ==> &0 < norm(ns_shear c (ns_lband lab) (ns69g_x0 g lab)) /\
                 L1 <= norm(ns_shear c (ns_lband lab) (ns69g_x0 g lab)) /\
                 norm(ns_shear c (ns_lband lab) (ns69g_x0 g lab)) <= L2 /\
                 L1 <= ns_lF0 c g lab /\ ns_lF0 c g lab <= L2 /\
                 abs((ns_shear c (ns_lband lab) (ns69g_x0 g lab))$1) <= L2 /\
                 abs((ns_shear c (ns_lband lab) (ns69g_x0 g lab))$2) <= L2 /\
                 ~(ns_lF0 c g lab * ns_lN c g lab$1 = &0) /\
                 L1 <= ns_llam0 c g lab /\ ns_llam0 c g lab <= L2 /\
                 L1 <= abs(ns_lc0 c g lab) /\ abs(ns_lc0 c g lab) <= L2 /\
                 ns_llam0 c g lab pow 2 =
                 --(&2 * ns_lF0 c g lab * ns_lN c g lab$1) *
                 (&2 * ns_lF0 c g lab * ns_lN c g lab$1 +
                  norm(ns_shear c (ns_lband lab) (ns69g_x0 g lab)))`,
  GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(X_CHOOSE_THEN `m0:real` (X_CHOOSE_THEN `M0:real` (X_CHOOSE_THEN `N:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "R"))))) o
    MATCH_MP NS_PF_PHASE_REP_BOUNDS) THEN
  ABBREV_TAC `m = min m0 (&1)` THEN ABBREV_TAC `M = max M0 (&1)` THEN
  SUBGOAL_THEN `&0 < m /\ m <= &1 /\ m <= m0 /\ &1 <= M /\ M0 <= M` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["m"; "M"] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `L1 = sqrt(m pow 2 / (&2 * M pow 2))` THEN
  ABBREV_TAC `L2 = sqrt((&4 * M pow 4) / m)` THEN
  SUBGOAL_THEN `&0 < M pow 2 /\ &1 <= M pow 2 /\ M pow 2 <= M pow 4` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < L1 /\ L1 <= m /\ M <= L2` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["L1"; "L2"] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC SQRT_POS_LT THEN MATCH_MP_TAC REAL_LT_DIV THEN
      CONJ_TAC THENL [MATCH_MP_TAC REAL_POW_LT; ALL_TAC] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LSQRT THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&0 < x ==> &0 < &2 * x`] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      REWRITE_TAC[REAL_LE_POW_2] THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RSQRT THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN
      SUBGOAL_THEN `M pow 2 * m <= M pow 2 * &1` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`L1:real`; `L2:real`; `N:num`] THEN
  CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:ns69geo`; `lab:num#(int#int#int)#bool`] THEN STRIP_TAC THEN
  REMOVE_THEN "R" (MP_TAC o SPECL [`ns_lband lab`; `ns69g_x0 g lab`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_llam0; ns_lc0; NS_PF_PHASE_LN_COMPONENTS; ns_lF0] THEN
  ABBREV_TAC `F0 = ns_bF c (ns_lband lab) (ns69g_x0 g lab)` THEN
  ABBREV_TAC `g1 = (ns_shear c (ns_lband lab) (ns69g_x0 g lab))$1` THEN
  ABBREV_TAC `g2 = (ns_shear c (ns_lband lab) (ns69g_x0 g lab))$2` THEN
  MP_TAC(SPECL [`m:real`; `M:real`; `F0:real`; `g1:real`; `g2:real`;
                `sqrt(g1 pow 2 + g2 pow 2)`;
                `sqrt(--(&2 * F0 * (g1 / sqrt(g1 pow 2 + g2 pow 2))) *
                      (&2 * F0 * (g1 / sqrt(g1 pow 2 + g2 pow 2)) + sqrt(g1 pow 2 + g2 pow 2)))`]
         NS_PF_PHASE_LAM_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  REPLICATE_TAC 2 (DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC MP_TAC)) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_PHASE_LSIGN = prove
 (`!lab. abs(ns_lsign lab) = &1 /\ ns_lsign lab pow 2 = &1`,
  GEN_TAC THEN REWRITE_TAC[ns_lsign] THEN COND_CASES_TAC THEN REAL_ARITH_TAC);;

(* |B (k - sigma u g / (L nn^2)) - B k| <= |B| u / (L nn) when |g| <= nn.    *)
let NS_PF_PHASE_PTIL_DIFF = prove
 (`!Bs k sg us Ls nn gg.
     abs sg = &1 /\ &0 < us /\ &0 < Ls /\ &0 < nn /\ abs gg <= nn
     ==> abs(Bs * (k - (sg * us / (Ls * nn pow 2)) * gg) - Bs * k) <= abs Bs * us / (Ls * nn)`,
  REPEAT STRIP_TAC THEN
  REWRITE_TAC[REAL_ARITH `Bs * (k - a * g) - Bs * k = --(Bs * a * g)`; REAL_ABS_NEG; REAL_ABS_MUL] THEN
  ASM_REWRITE_TAC[REAL_MUL_LID] THEN
  SUBGOAL_THEN `&0 < Ls * nn pow 2 /\ &0 < Ls * nn` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LT_MUL THEN ASM_SIMP_TAC[REAL_POW_LT]; ALL_TAC] THEN
  SUBGOAL_THEN `abs(us / (Ls * nn pow 2)) = us / (Ls * nn pow 2)` SUBST1_TAC THENL
   [MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> abs x = x`) THEN MATCH_MP_TAC REAL_LE_DIV THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_LMUL THEN REWRITE_TAC[REAL_ABS_POS] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `us / (Ls * nn pow 2) * nn` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_DIV THEN
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    UNDISCH_TAC `&0 < nn` THEN UNDISCH_TAC `&0 < Ls` THEN CONV_TAC REAL_FIELD]);;

(* Unit normal N, K orthogonal to the shear g0, and the corrected wave        *)
(* vector p-tilde: p-tilde . g0 = -sigma B_s u / L_s, |p-tilde - B_s K|       *)
(* <= B_s u / (L_s |g0|).                                                     *)
let NS_PF_PHASE_PTIL = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab.
     &0 < norm(ns_shear c (ns_lband lab) (ns69g_x0 g lab)) /\ &0 < ns_Ls c g lab /\ &0 < us
     ==> ns_lN c g lab$1 pow 2 + ns_lN c g lab$2 pow 2 = &1 /\
         ns_lK c g lab$1 pow 2 + ns_lK c g lab$2 pow 2 = &1 /\
         abs(ns_lK c g lab$1) <= &1 /\ abs(ns_lK c g lab$2) <= &1 /\
         ns_lK c g lab$1 * (ns_shear c (ns_lband lab) (ns69g_x0 g lab))$1 +
         ns_lK c g lab$2 * (ns_shear c (ns_lband lab) (ns69g_x0 g lab))$2 = &0 /\
         ns_lptil c g us lab$1 * (ns_shear c (ns_lband lab) (ns69g_x0 g lab))$1 +
         ns_lptil c g us lab$2 * (ns_shear c (ns_lband lab) (ns69g_x0 g lab))$2 =
         --(ns_lsign lab * ns_lBs c g us lab * us / ns_Ls c g lab) /\
         abs(ns_lptil c g us lab$1 - ns_lBs c g us lab * ns_lK c g lab$1)
           <= abs(ns_lBs c g us lab) * us /
              (ns_Ls c g lab * norm(ns_shear c (ns_lband lab) (ns69g_x0 g lab))) /\
         abs(ns_lptil c g us lab$2 - ns_lBs c g us lab * ns_lK c g lab$2)
           <= abs(ns_lBs c g us lab) * us /
              (ns_Ls c g lab * norm(ns_shear c (ns_lband lab) (ns69g_x0 g lab)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REWRITE_TAC[ns_lptil; VECTOR_MUL_COMPONENT; VECTOR_SUB_COMPONENT] THEN
  RULE_ASSUM_TAC(REWRITE_RULE[NS_PF_PHASE_LN_COMPONENTS]) THEN
  REWRITE_TAC[NS_PF_PHASE_LN_COMPONENTS] THEN
  MP_TAC(SPEC `lab:num#(int#int#int)#bool` NS_PF_PHASE_LSIGN) THEN
  ABBREV_TAC `g1 = (ns_shear c (ns_lband lab) (ns69g_x0 g lab))$1` THEN
  ABBREV_TAC `g2 = (ns_shear c (ns_lband lab) (ns69g_x0 g lab))$2` THEN
  ABBREV_TAC `nn = sqrt(g1 pow 2 + g2 pow 2)` THEN
  ABBREV_TAC `sg = ns_lsign lab` THEN ABBREV_TAC `Bs = ns_lBs c g us lab` THEN
  ABBREV_TAC `Ls = ns_Ls c g lab` THEN STRIP_TAC THEN
  SUBGOAL_THEN `nn pow 2 = g1 pow 2 + g2 pow 2` ASSUME_TAC THENL
   [EXPAND_TAC "nn" THEN MATCH_MP_TAC SQRT_POW_2 THEN
    MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_LE_POW_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `(g1 / nn) pow 2 + (g2 / nn) pow 2 = &1` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_POW_DIV] THEN UNDISCH_TAC `nn pow 2 = g1 pow 2 + g2 pow 2` THEN
    UNDISCH_TAC `&0 < nn` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(g1) <= abs nn /\ abs(g2) <= abs nn` MP_TAC THENL
   [REWRITE_TAC[REAL_LE_SQUARE_ABS] THEN ASM_REWRITE_TAC[] THEN
    MP_TAC(SPEC `g1:real` REAL_LE_POW_2) THEN MP_TAC(SPEC `g2:real` REAL_LE_POW_2) THEN
    REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_ARITH `&0 < nn ==> abs nn = nn`] THEN STRIP_TAC] THEN
  SUBGOAL_THEN `abs(g1 / nn) <= &1 /\ abs(g2 / nn) <= &1` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_ABS_DIV; REAL_ARITH `&0 < nn ==> abs nn = nn`; REAL_LE_LDIV_EQ] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < g1 pow 2 + g2 pow 2` ASSUME_TAC THENL
   [UNDISCH_TAC `nn pow 2 = g1 pow 2 + g2 pow 2` THEN DISCH_THEN(SUBST1_TAC o SYM) THEN
    MATCH_MP_TAC REAL_POW_LT THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THEN
  FIRST [FIRST_ASSUM ACCEPT_TAC;
         ASM_REWRITE_TAC[REAL_ABS_NEG] THEN NO_TAC;
         ASM_REWRITE_TAC[REAL_POW_NEG; ARITH] THEN ASM_REAL_ARITH_TAC;
         REWRITE_TAC[GSYM(ASSUME `nn pow 2 = g1 pow 2 + g2 pow 2`)] THEN
         MATCH_MP_TAC NS_PF_PHASE_PTIL_DIFF THEN ASM_REWRITE_TAC[] THEN NO_TAC;
         UNDISCH_TAC `&0 < g1 pow 2 + g2 pow 2` THEN
         UNDISCH_TAC `&0 < nn` THEN UNDISCH_TAC `&0 < Ls` THEN CONV_TAC REAL_FIELD]);;

(* Bounds of B_s at positive active representatives, large bands.            *)
let NS_PF_PHASE_LABEL_BS = prove
 (`!c:ns69ctx us. ns69_fixed c /\ &0 < us
     ==> ?B1 B2 N. &0 < B1 /\ B1 <= B2 /\
           !(g:ns69geo) lab.
             N <= ns_lband lab /\ ns69g_x0 g lab IN ns_active c /\ &0 < (ns69g_x0 g lab)$1
             ==> B1 <= ns_lBs c g us lab /\ ns_lBs c g us lab <= B2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `L1:real` (X_CHOOSE_THEN `L2:real` (X_CHOOSE_THEN `N:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "L"))))) o
    MATCH_MP NS_PF_PHASE_LABEL_LAM) THEN
  ABBREV_TAC `E = (&1 + us pow 2) rpow (&3 / &2)` THEN
  SUBGOAL_THEN `&1 <= E` ASSUME_TAC THENL
   [EXPAND_TAC "E" THEN MATCH_MP_TAC RPOW_LE_1 THEN
    MP_TAC(SPEC `us:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`sqrt(L1 / (&4 * E))`; `sqrt L2`; `N:num`] THEN
  SUBGOAL_THEN `&0 < L1 / (&4 * E) /\ L1 / (&4 * E) <= L2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 <= E ==> &0 < &4 * E`] THEN
      SUBGOAL_THEN `L2 * &1 <= L2 * (&4 * E)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC SQRT_POS_LT THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  CONJ_TAC THENL [MATCH_MP_TAC SQRT_MONO_LE THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:ns69geo`; `lab:num#(int#int#int)#bool`] THEN STRIP_TAC THEN
  REMOVE_THEN "L" (MP_TAC o SPECL [`g:ns69geo`; `lab:num#(int#int#int)#bool`]) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_PHASE_EPS_K2) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  REWRITE_TAC[ns_lBs] THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `D = ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2` THEN
  SUBGOAL_THEN `ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2 * E = D * E`
  SUBST1_TAC THENL [EXPAND_TAC "D" THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= D * E /\ D * E <= &4 * E` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&1 * &1` THEN CONJ_TAC THENL
       [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC];
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  CONJ_TAC THEN MATCH_MP_TAC SQRT_MONO_LE THENL
   [MATCH_MP_TAC NS_PF_PHASE_DIV_LE THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC;
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 <= x ==> &0 < x`] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `L2 * &1` THEN CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC]]);;

print_string "NS_PF_PHASE_F12_LOADED\n";;

(* ========================================================================= *)
(* Fragment f13: the algebra of the phase estimate (7.9) (NS_PF_PHASE_PHASE_ *)
(* ALG), the band scales (mesh, eps^(1/2) S^2 <= 1, ...), the geometry of a  *)
(* box point of a label (positive representative, segment in W), and the     *)
(* scale bookkeeping T1 - T7 for the bounds C / S.                            *)
(* ========================================================================= *)

(* Norm of a 3-vector bounded by the sum of the absolute components.         *)
let NS_PF_PHASE_NORM3_LE = prove
 (`!(x:real^3). norm x <= abs(x$1) + abs(x$2) + abs(x$3)`,
  GEN_TAC THEN MP_TAC(ISPEC `x:real^3` NORM_LE_L1) THEN
  REWRITE_TAC[DIMINDEX_3; SUM_3]);;

(* The algebra of the phase estimate (7.9): with a = p F_R + pz G_R and      *)
(* a0 = p-tilde . g0 = -sigma B_s u / L_s, the normal is the reference up to  *)
(* the errors of p ~ R0 p-tilde_1, of F_R, G_R between x and x0, of R vs R0 *)
(* and of p-tilde vs B_s K.                                                   *)
let NS_PF_PHASE_PHASE_ALG = prove
 (`!P e1 d r1 x1 R0 pt1 pt2 Bs K1 K2 us sg Ls v eps p pz FR GR FZ GZ FR0 GR0.
     &1 <= P /\ &0 <= e1 /\ &0 <= d /\ &0 < r1 /\ r1 <= x1 /\ abs(x1 - R0) <= d /\
     abs R0 <= P /\ abs pt1 <= P /\ abs pt2 <= P /\ abs Bs <= P /\ &0 < us /\ us <= P /\
     abs sg = &1 /\ &0 < Ls /\ &0 <= v /\ v <= Ls /\ &0 <= eps /\
     abs(p - R0 * pt1) <= e1 /\ pz = pt2 /\
     pt1 * (R0 * FR0) + pt2 * GR0 = --(sg * Bs * us / Ls) /\
     abs(FR - FR0) <= P * d /\ abs(GR - GR0) <= P * d /\
     abs FR <= P /\ abs GR <= P /\ abs FZ <= P /\ abs GZ <= P
     ==> abs((sg * Bs * us / &2 - v * (p * FR + pz * GR)) -
             Bs * (sg * (us / &2 + us * v / Ls))) <= v * (P * e1 + &2 * P pow 3 * d) /\
         abs(p / x1 - Bs * K1) <= (e1 + P * d) / r1 + abs(pt1 - Bs * K1) /\
         abs((pz - eps * v * (p * FZ + pz * GZ)) - Bs * K2) <=
           abs(pt2 - Bs * K2) + eps * v * ((P * P + e1) * P + P * P) /\
         abs(--(p * FR + pz * GR)) <= P * P / Ls + P * e1 + &2 * P pow 3 * d /\
         abs(--(eps * (p * FZ + pz * GZ))) <= eps * ((P * P + e1) * P + P * P)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(SUBST_ALL_TAC o check (fun th -> concl th = `pz:real = pt2`)) THEN
  ABBREV_TAC `a = p * FR + pt2 * GR` THEN
  SUBGOAL_THEN `a - --(sg * Bs * us / Ls) =
                (p - R0 * pt1) * FR + (R0 * pt1) * (FR - FR0) + pt2 * (GR - GR0)` ASSUME_TAC THENL
   [EXPAND_TAC "a" THEN
    UNDISCH_TAC `pt1 * (R0 * FR0) + pt2 * GR0 = --(sg * Bs * us / Ls)` THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(a - --(sg * Bs * us / Ls)) <= P * e1 + &2 * P pow 3 * d` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `abs((p - R0 * pt1) * FR) <= e1 * P /\ abs((R0 * pt1) * (FR - FR0)) <= (P * P) * (P * d) /\
                  abs(pt2 * (GR - GR0)) <= P * (P * d)` STRIP_ASSUME_TAC THENL
     [REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_PF_PHASE_ABS_MUL_LE THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_PF_PHASE_ABS_MUL_LE THEN ASM_REWRITE_TAC[];
      ALL_TAC] THEN
    SUBGOAL_THEN `P * (P * d) <= P pow 3 * d` ASSUME_TAC THENL
     [SUBGOAL_THEN `P pow 3 * d = P * (P * (P * d))` SUBST1_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `(P * P) * (P * d) = P pow 3 * d` ASSUME_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(sg * Bs * us / Ls) <= P * P / Ls` ASSUME_TAC THENL
   [REWRITE_TAC[real_div; REAL_ABS_MUL] THEN ASM_REWRITE_TAC[REAL_MUL_LID] THEN
    SUBGOAL_THEN `abs(inv Ls) = inv Ls /\ abs us = us` (fun th -> REWRITE_TAC[th]) THENL
     [CONJ_TAC THEN MATCH_MP_TAC(REAL_ARITH `&0 <= x ==> abs x = x`) THEN
      ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE];
      ALL_TAC] THEN
    REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs p <= P * P + e1` ASSUME_TAC THENL
   [SUBGOAL_THEN `abs(R0 * pt1) <= P * P` MP_TAC THENL
     [MATCH_MP_TAC NS_PF_PHASE_ABS_MUL_LE THEN ASM_REWRITE_TAC[]; ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(p * FZ + pt2 * GZ) <= (P * P + e1) * P + P * P` ASSUME_TAC THENL
   [SUBGOAL_THEN `abs(p * FZ) <= (P * P + e1) * P /\ abs(pt2 * GZ) <= P * P` MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC NS_PF_PHASE_ABS_MUL_LE THEN ASM_REWRITE_TAC[];
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [SUBGOAL_THEN `(sg * Bs * us / &2 - v * a) - Bs * (sg * (us / &2 + us * v / Ls)) =
                  --(v * (a - --(sg * Bs * us / Ls)))` SUBST1_TAC THENL
     [UNDISCH_TAC `&0 < Ls` THEN CONV_TAC REAL_FIELD; ALL_TAC] THEN
    REWRITE_TAC[REAL_ABS_NEG; REAL_ABS_MUL] THEN
    REWRITE_TAC[MATCH_MP (REAL_ARITH `&0 <= v ==> abs v = v`) (ASSUME `&0 <= v`)] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    FIRST_ASSUM ACCEPT_TAC;
    SUBGOAL_THEN `p / x1 - Bs * K1 = (p - R0 * pt1) / x1 + (pt1 * (R0 - x1)) / x1 + (pt1 - Bs * K1)`
    SUBST1_TAC THENL
     [SUBGOAL_THEN `&0 < x1` MP_TAC THENL [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD]; ALL_TAC] THEN
    SUBGOAL_THEN `abs((p - R0 * pt1) / x1) <= e1 / r1 /\ abs((pt1 * (R0 - x1)) / x1) <= (P * d) / r1`
    MP_TAC THENL
     [CONJ_TAC THEN MATCH_MP_TAC NS_PF_PHASE_ABS_DIV_LE THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC NS_PF_PHASE_ABS_MUL_LE THEN ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    REWRITE_TAC[real_div; REAL_ADD_RDISTRIB] THEN REAL_ARITH_TAC;
    ASM_REWRITE_TAC[] THEN
    SUBGOAL_THEN `abs(eps * v * (p * FZ + pt2 * GZ)) <= eps * v * ((P * P + e1) * P + P * P)`
    MP_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL] THEN
      ASM_SIMP_TAC[REAL_ARITH `&0 <= x ==> abs x = x`] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[] THEN
      FIRST_ASSUM ACCEPT_TAC;
      REAL_ARITH_TAC];
    REWRITE_TAC[REAL_ABS_NEG] THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_ABS_NEG; REAL_ABS_MUL] THEN
    REWRITE_TAC[MATCH_MP (REAL_ARITH `&0 <= x ==> abs x = x`) (ASSUME `&0 <= eps`)] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    FIRST_ASSUM ACCEPT_TAC]);;

(* Copied from ns_pf_labels.ml (NS_PF_LABELS_MESH), renamed.                 *)
let NS_PF_PHASE_MESH = prove
 (`!n. 1 <= n
       ==> &0 < ns_mesh n /\ &1 <= ns_bS n /\ ns_mesh n * ns_bS n pow 3 = &1 /\
           ns_mesh n <= inv(&n)`,
  GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&1 <= &n` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[REAL_OF_NUM_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= ns_bS n` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= ns_bS n pow 3` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE_1 THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_mesh] THEN REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LT_INV THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_MUL_LINV THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_INV2 THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ns_bS; REAL_POW_POW] THEN CONV_TAC NUM_REDUCE_CONV THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN
    MATCH_MP_TAC REAL_POW_MONO THEN ASM_REWRITE_TAC[] THEN ARITH_TAC]);;

(* The band scales are eventually as small as needed.                        *)
let NS_PF_PHASE_SCALES_EV = prove
 (`!h e. &0 < h /\ &0 < e
         ==> ?N. !n. N <= n
                 ==> 6 <= n /\ &1 <= ns_bS n /\ &0 < ns_mesh n /\
                     ns_mesh n * ns_bS n pow 3 = &1 /\
                     ns_beps h n rpow (&1 / &2) * ns_bS n pow 2 <= &1 /\
                     ns_beps h n * ns_bS n pow 2 <= &1 /\
                     &12 * ns_mesh n <= e /\ inv(ns_bS n) <= e`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`4`; `h / &2`; `&1`] NS_PF_PHASE_POLY_BQ) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(X_CHOOSE_THEN `N1:num` (LABEL_TAC "B1"))] THEN
  MP_TAC(SPECL [`4`; `h:real`; `&1`] NS_PF_PHASE_POLY_BQ) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; DISCH_THEN(X_CHOOSE_THEN `N2:num` (LABEL_TAC "B2"))] THEN
  MP_TAC(SPEC `&12 / e` REAL_ARCH_SIMPLE) THEN DISCH_THEN(X_CHOOSE_TAC `N3:num`) THEN
  EXISTS_TAC `N1 + N2 + N3 + 6` THEN X_GEN_TAC `n:num` THEN DISCH_TAC THEN
  SUBGOAL_THEN `1 <= n /\ 6 <= n` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `n:num` NS_PF_PHASE_MESH) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  MP_TAC(SPEC `n:num` NS_PF_PHASE_BQ) THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns_bS n pow 2 = &n pow 4` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bS; REAL_POW_POW] THEN CONV_TAC NUM_REDUCE_CONV; ALL_TAC] THEN
  SUBGOAL_THEN `&12 / e <= &n` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&N3` THEN ASM_REWRITE_TAC[REAL_OF_NUM_LE] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= &n` ASSUME_TAC THENL
   [REWRITE_TAC[REAL_OF_NUM_LE] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `inv(&n) <= e / &12` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `inv(&12 / e)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_INV2 THEN ASM_SIMP_TAC[REAL_LT_DIV; REAL_ARITH `&0 < &12`];
      REWRITE_TAC[REAL_INV_DIV; REAL_LE_REFL]];
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [REWRITE_TAC[ns_beps] THEN ASM_SIMP_TAC[RPOW_RPOW; REAL_LT_IMP_LE] THEN
    ASM_REWRITE_TAC[REAL_ARITH `h * &1 / &2 = h / &2`] THEN ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
    USE_THEN "B1" (MP_TAC o SPEC `n:num`) THEN ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
    REWRITE_TAC[ns_beps] THEN ASM_REWRITE_TAC[] THEN ONCE_REWRITE_TAC[REAL_MUL_SYM] THEN
    USE_THEN "B2" (MP_TAC o SPEC `n:num`) THEN ANTS_TAC THENL [ASM_ARITH_TAC; SIMP_TAC[]];
    ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `inv(&n)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_INV2 THEN REWRITE_TAC[ns_bS] THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_POW_1] THEN MATCH_MP_TAC REAL_POW_MONO THEN
      ASM_REWRITE_TAC[] THEN ARITH_TAC;
      ASM_REAL_ARITH_TAC]]);;

(* Geometry of a box point of a label: the representative is positive, the  *)
(* point and the segment to the representative lie in W, and the distances  *)
(* are O(mesh).                                                               *)
let NS_PF_PHASE_BOX_GEOM = prove
 (`!c:ns69ctx x0:real^3 x:real^3 n a.
     ns69_fixed c /\ x0 IN ns_sbox (&2) n a INTER ns_active c /\ x IN ns_sbox (&2) n a /\
     x IN ns_cdom (ns69_h c) /\ &0 < ns_mesh n /\ &12 * ns_mesh n <= ns_pf_phase_e0 c
     ==> &0 < x0$1 /\ x IN ns_pf_phase_W c /\ x0 IN ns_pf_phase_W c /\
         segment[x0,x] SUBSET ns_pf_phase_W c /\
         (!j. 1 <= j /\ j <= 3 ==> abs(x$j - x0$j) <= &4 * ns_mesh n) /\
         norm(x - x0) <= &12 * ns_mesh n /\ sqrt(ns69_Xa c) / &2 < x$1`,
  REPEAT GEN_TAC THEN REWRITE_TAC[IN_INTER] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_E0) THEN
  SUBGOAL_THEN `!j. 1 <= j /\ j <= 3 ==> abs((x:real^3)$j - (x0:real^3)$j) <= &4 * ns_mesh n`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_PHASE_SBOX_CLOSE THEN
    MAP_EVERY EXISTS_TAC [`a:int#int#int`] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (x:real^3)$1 /\ &0 < x$3` STRIP_ASSUME_TAC THENL
   [UNDISCH_TAC `x IN ns_cdom (ns69_h c)` THEN SIMP_TAC[ns_cdom; IN_ELIM_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < (x0:real^3)$1` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_NOT_LE] THEN DISCH_TAC THEN
    MP_TAC(SPECL [`c:ns69ctx`; `x0:real^3`] NS_PF_PHASE_ACTIVE_RNEG) THEN
    ASM_REWRITE_TAC[REAL_NOT_LT] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `1`) THEN CONV_TAC NUM_REDUCE_CONV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `segment[x0,x] SUBSET ns_pf_phase_W c` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PHASE_SEG_IN_W THEN EXISTS_TAC `&4 * ns_mesh n` THEN
    ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(x:real^3) IN ns_pf_phase_W c /\ (x0:real^3) IN ns_pf_phase_W c` STRIP_ASSUME_TAC THENL
   [ASM_MESON_TAC[SUBSET; ENDS_IN_SEGMENT]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs((x - x0:real^3)$1) + abs((x - x0:real^3)$2) + abs((x - x0:real^3)$3)` THEN
    REWRITE_TAC[NS_PF_PHASE_NORM3_LE; VECTOR_SUB_COMPONENT] THEN
    REPEAT(FIRST_X_ASSUM(fun th -> MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th) THEN
      MP_TAC(SPEC `3` th) THEN
      ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
      DISCH_TAC THEN ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
      DISCH_TAC THEN ANTS_TAC THENL [ARITH_TAC; ALL_TAC] THEN
      DISCH_TAC THEN ASM_REAL_ARITH_TAC) ORELSE ALL_TAC) THEN
    NO_TAC;
    UNDISCH_TAC `(x:real^3) IN ns_pf_phase_W c` THEN
    REWRITE_TAC[ns_pf_phase_W; NS_PF_PHASE_WREG] THEN SIMP_TAC[]]);;

(* Scale bookkeeping for the bounds C / S of Lemma 7.1.                      *)
let NS_PF_PHASE_DIV_S = prove
 (`!x K S. &0 < S /\ S * x <= K ==> x <= K / S`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_LE_RDIV_EQ] THEN ASM_REAL_ARITH_TAC);;

let NS_PF_PHASE_T1 = prove
 (`!S r0 Tg P e1 rt d v.
     &1 <= S /\ &0 < r0 /\ &1 <= Tg /\ &0 <= P /\ &0 <= e1 /\ e1 <= rt /\
     rt * S pow 2 <= &1 /\ &0 <= d /\ d * S pow 3 = &12 /\ &0 <= v /\ v <= &2 * r0 * Tg * S
     ==> v * (P * e1 + &2 * P pow 3 * d) <= (&2 * r0 * Tg * (P + &24 * P pow 3)) / S`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_PHASE_DIV_S THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= P pow 3` ASSUME_TAC THENL [ASM_SIMP_TAC[REAL_POW_LE]; ALL_TAC] THEN
  SUBGOAL_THEN `S * v * (P * e1 + &2 * P pow 3 * d) <=
                S * (&2 * r0 * Tg * S) * (P * rt + &2 * P pow 3 * d)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC(REAL_ARITH `a <= b ==> a + c <= b + c`) THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]];
    ALL_TAC] THEN
  SUBGOAL_THEN `S * (&2 * r0 * Tg * S) * (P * rt + &2 * P pow 3 * d) =
                &2 * r0 * Tg * (P * (rt * S pow 2) + &2 * P pow 3 * ((d * S pow 3) / S))`
  SUBST_ALL_TAC THENL
   [SUBGOAL_THEN `~(S = &0)` MP_TAC THENL [ASM_REAL_ARITH_TAC; CONV_TAC REAL_FIELD]; ALL_TAC] THEN
  SUBGOAL_THEN `(d * S pow 3) / S <= &12` ASSUME_TAC THENL
   [ASM_REWRITE_TAC[] THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 <= S ==> &0 < S`] THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `&2 * r0 * Tg * (P * (rt * S pow 2) + &2 * P pow 3 * ((d * S pow 3) / S))` THEN
  ASM_REWRITE_TAC[] THEN
  REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
  MATCH_MP_TAC(REAL_ARITH `a <= P /\ b <= &24 * Q ==> a + b <= P + &24 * Q`) THEN
  CONJ_TAC THENL
   [GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REWRITE_TAC[];
    SUBGOAL_THEN `&24 * P pow 3 = &2 * P pow 3 * &12` SUBST1_TAC THENL
     [REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
    TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 <= S ==> &0 < S`] THEN ASM_REAL_ARITH_TAC]);;

let NS_PF_PHASE_SCALE_FACTS = prove
 (`!S rt d. &1 <= S /\ &0 <= rt /\ rt * S pow 2 <= &1 /\ &0 <= d /\ d * S pow 3 = &12
            ==> S * rt <= &1 /\ S * d <= &12 /\ S pow 2 * d <= &12`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `S * rt <= rt * S pow 2` ASSUME_TAC THENL
   [SUBGOAL_THEN `rt * S pow 2 = S * (S * rt)` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `S pow 2 * d <= d * S pow 3 /\ S * d <= S pow 2 * d` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `d * S pow 3 = S * (S pow 2 * d)` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POW_LE; REAL_ARITH `&1 <= S ==> &0 <= S`];
      SUBGOAL_THEN `S pow 2 * d = S * (S * d)` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC]];
    ALL_TAC] THEN
  ASM_REAL_ARITH_TAC);;

let NS_PF_PHASE_T2 = prove
 (`!S r1 P e1 rt d q K.
     &1 <= S /\ &0 < r1 /\ &0 <= P /\ &0 <= e1 /\ e1 <= rt /\ rt * S pow 2 <= &1 /\
     &0 <= d /\ d * S pow 3 = &12 /\ q <= K / S
     ==> (e1 + P * d) / r1 + q <= ((&1 + &12 * P) / r1 + K) / S`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`S:real`; `rt:real`; `d:real`] NS_PF_PHASE_SCALE_FACTS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `(e1 + P * d) / r1 <= ((&1 + &12 * P) / r1) / S` MP_TAC THENL
   [MATCH_MP_TAC NS_PF_PHASE_DIV_S THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN
    SUBGOAL_THEN `S * e1 <= &1 /\ P * (S * d) <= P * &12` MP_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `S * rt` THEN ASM_REWRITE_TAC[] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[]];
      REAL_ARITH_TAC];
    REWRITE_TAC[real_div; REAL_ADD_RDISTRIB] THEN UNDISCH_TAC `q <= K / S` THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

let NS_PF_PHASE_T3 = prove
 (`!S r0 Tg eps v Q q K.
     &1 <= S /\ &0 < r0 /\ &1 <= Tg /\ &0 <= eps /\ eps * S pow 2 <= &1 /\
     &0 <= v /\ v <= &2 * r0 * Tg * S /\ &0 <= Q /\ q <= K / S
     ==> q + eps * v * Q <= (K + &2 * r0 * Tg * Q) / S`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `eps * v * Q <= (&2 * r0 * Tg * Q) / S` MP_TAC THENL
   [MATCH_MP_TAC NS_PF_PHASE_DIV_S THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `S * eps * (&2 * r0 * Tg * S) * Q` THEN
    CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC]) THEN
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `S * eps * (&2 * r0 * Tg * S) * Q = (&2 * r0 * Tg * Q) * (eps * S pow 2)`
      SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[] THEN
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC];
    REWRITE_TAC[real_div; REAL_ADD_RDISTRIB] THEN UNDISCH_TAC `q <= K / S` THEN
    REWRITE_TAC[real_div] THEN REAL_ARITH_TAC]);;

let NS_PF_PHASE_T4 = prove
 (`!S r0 P e1 rt d Ls.
     &1 <= S /\ &0 < r0 /\ &0 <= P /\ &0 <= e1 /\ e1 <= rt /\ rt * S pow 2 <= &1 /\
     &0 <= d /\ d * S pow 3 = &12 /\ &2 * r0 * S <= Ls
     ==> P * P / Ls + P * e1 + &2 * P pow 3 * d <= (P * P / (&2 * r0) + P + &24 * P pow 3) / S`,
  REPEAT STRIP_TAC THEN
  MP_TAC(SPECL [`S:real`; `rt:real`; `d:real`] NS_PF_PHASE_SCALE_FACTS) THEN
  ANTS_TAC THENL [ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  MATCH_MP_TAC NS_PF_PHASE_DIV_S THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 * r0 * S` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Ls` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `S * (P * P / Ls) <= P * P / (&2 * r0)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `S * (P * P / (&2 * r0 * S))` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC REAL_EQ_IMP_LE THEN
      SUBGOAL_THEN `&0 < S` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
      UNDISCH_TAC `&0 < r0` THEN CONV_TAC REAL_FIELD];
    ALL_TAC] THEN
  SUBGOAL_THEN `S * (P * e1) <= P /\ S * (&2 * P pow 3 * d) <= &24 * P pow 3` MP_TAC THENL
   [CONJ_TAC THENL
     [SUBGOAL_THEN `S * (P * e1) = P * (S * e1)` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `S * rt` THEN
      ASM_REWRITE_TAC[] THEN MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `S * (&2 * P pow 3 * d) = (&2 * P pow 3) * (S * d)` SUBST1_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `&24 * P pow 3 = (&2 * P pow 3) * &12` SUBST1_TAC THENL
       [REAL_ARITH_TAC; ALL_TAC] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_SIMP_TAC[REAL_POW_LE] THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_SIMP_TAC[REAL_POW_LE] THEN REAL_ARITH_TAC];
    UNDISCH_TAC `S * (P * P / Ls) <= P * P / (&2 * r0)` THEN REAL_ARITH_TAC]);;

let NS_PF_PHASE_T5 = prove
 (`!S eps Q. &1 <= S /\ &0 <= eps /\ eps * S pow 2 <= &1 /\ &0 <= Q ==> eps * Q <= Q / S`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_PHASE_DIV_S THEN
  CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `S * eps <= eps * S pow 2` ASSUME_TAC THENL
   [SUBGOAL_THEN `eps * S pow 2 = S * (S * eps)` SUBST1_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  REWRITE_TAC[REAL_MUL_ASSOC] THEN GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC);;

let NS_PF_PHASE_T6 = prove
 (`!S r0 Ls nn L1 B Bs us.
     &1 <= S /\ &0 < r0 /\ &2 * r0 * S <= Ls /\ &0 < L1 /\ L1 <= nn /\ abs Bs <= B /\ &0 < us
     ==> abs Bs * us / (Ls * nn) <= (B * us / (&2 * r0 * L1)) / S`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < &2 * r0 * S` ASSUME_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < Ls /\ &0 < nn` STRIP_ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 * r0 * S * L1 /\ &2 * r0 * S * L1 <= Ls * nn` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC) THEN
      MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `B * us / (&2 * r0 * S * L1)` THEN CONJ_TAC THENL
   [REWRITE_TAC[real_div; REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REAL_ARITH_TAC;
      ASM_SIMP_TAC[REAL_LE_INV_EQ; REAL_LT_IMP_LE] THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN
      MATCH_MP_TAC REAL_LT_MUL THEN ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REAL_ARITH_TAC];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    SUBGOAL_THEN `&0 < S` MP_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `&0 < r0` THEN UNDISCH_TAC `&0 < L1` THEN CONV_TAC REAL_FIELD]);;

let NS_PF_PHASE_T7 = prove
 (`!S C N0 (x:real^3) (y:real^3).
     &1 <= S /\ &0 <= C /\ norm(x - y) <= C / S /\ norm y <= N0
     ==> abs(x dot x - y dot y) <= (C * (&2 * N0 + C)) / S`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(x:real^3) dot x - (y:real^3) dot y = (x - y) dot (x + y)` SUBST1_TAC THENL
   [REWRITE_TAC[DOT_LSUB; DOT_RADD] THEN REWRITE_TAC[DOT_SYM] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `norm(x - y:real^3) * norm(x + y:real^3)` THEN
  REWRITE_TAC[NORM_CAUCHY_SCHWARZ_ABS] THEN
  SUBGOAL_THEN `C / S <= C` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 <= S ==> &0 < S`] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `norm(x + y:real^3) <= &2 * N0 + C` ASSUME_TAC THENL
   [SUBGOAL_THEN `x + y:real^3 = (x - y) + &2 % y` SUBST1_TAC THENL
     [VECTOR_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `norm(x - y:real^3) + norm(&2 % y:real^3)` THEN
    REWRITE_TAC[NORM_TRIANGLE; NORM_MUL] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(C * (&2 * N0 + C)) / S = (C / S) * (&2 * N0 + C)` SUBST1_TAC THENL
   [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN ASM_REWRITE_TAC[]);;

print_string "NS_PF_PHASE_F13_LOADED\n";;

(* ========================================================================= *)
(* Fragment f14: part (7.9) and (7.11) of Lemma 7.1 (phase normal, its      *)
(* v-derivative and the damping are within C / S of the references,         *)
(* uniformly in the labels for large bands) and the first conjunct of        *)
(* NS_LEMMA_7_1 (NS_PF_PHASE_L71_C1).                                        *)
(* ========================================================================= *)

(* The components of the phase normal and of its v-derivative.               *)
let NS_PF_PHASE_LNORM_COMPS = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab p.
     ns_lnorm c g us lab p$1 =
       ns_lx0 c g us lab - ns_vcoord c g lab (sndcart p) *
       (ns_lp c g us lab * ns_d1 1 (ns_bF c (ns_lband lab)) (fstcart p) +
        ns_lpz c g us lab * ns_d1 1 (ns_bG c (ns_lband lab)) (fstcart p)) /\
     ns_lnorm c g us lab p$2 = ns_lp c g us lab / (fstcart p)$1 /\
     ns_lnorm c g us lab p$3 =
       ns_lpz c g us lab - ns_beps (ns69_h c) (ns_lband lab) * ns_vcoord c g lab (sndcart p) *
       (ns_lp c g us lab * ns_d1 2 (ns_bF c (ns_lband lab)) (fstcart p) +
        ns_lpz c g us lab * ns_d1 2 (ns_bG c (ns_lband lab)) (fstcart p)) /\
     ns_lnormd c g us lab p$1 =
       --(ns_lp c g us lab * ns_d1 1 (ns_bF c (ns_lband lab)) (fstcart p) +
          ns_lpz c g us lab * ns_d1 1 (ns_bG c (ns_lband lab)) (fstcart p)) /\
     ns_lnormd c g us lab p$2 = &0 /\
     ns_lnormd c g us lab p$3 =
       --(ns_beps (ns69_h c) (ns_lband lab) *
          (ns_lp c g us lab * ns_d1 2 (ns_bF c (ns_lband lab)) (fstcart p) +
           ns_lpz c g us lab * ns_d1 2 (ns_bG c (ns_lband lab)) (fstcart p)))`,
  REWRITE_TAC[ns_lnorm; ns_lnormd; ns_pnormal; LET_DEF; LET_END_DEF; VECTOR_3]);;

(* Part (7.9) of Lemma 7.1 at a label with positive representative, uniform  *)
(* in the label for large bands: the normal and its v-derivative.            *)
let NS_PF_PHASE_PART1A = prove
 (`!c:ns69ctx us r0.
     ns69_fixed c /\ &0 < us /\ &0 < r0
     ==> ?C N. &0 <= C /\
           !(g:ns69geo) lab p.
             ns69g_r0 g = r0 /\ N <= ns_lband lab /\
             ns69g_x0 g lab IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) INTER ns_active c /\
             p IN ns_Ecl c g lab /\ fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
             &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab
             ==> norm(ns_lnorm c g us lab p -
                      ns_lBs c g us lab %
                      vector[ns_lslope c g us lab (ns_vcoord c g lab (sndcart p));
                             ns_lK c g lab$1; ns_lK c g lab$2]) +
                 norm(ns_lnormd c g us lab p) <= C / ns_bS (ns_lband lab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_E0) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `A:real` (X_CHOOSE_THEN `N1:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "WP"))) o MATCH_MP NS_PF_PHASE_W_POINT) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `L1:real` (X_CHOOSE_THEN `L2:real` (X_CHOOSE_THEN `N2:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "LL"))))) o
    MATCH_MP NS_PF_PHASE_LABEL_LAM) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `us:real`] NS_PF_PHASE_LABEL_BS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B1:real` (X_CHOOSE_THEN `B2:real` (X_CHOOSE_THEN `N3:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "LB")))))) THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_pf_phase_e0 c`] NS_PF_PHASE_SCALES_EV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `N4:num` (LABEL_TAC "SC")) THEN
  ABBREV_TAC `r1 = sqrt(ns69_Xa c) / &2` THEN
  SUBGOAL_THEN `&0 < r1` ASSUME_TAC THENL
   [EXPAND_TAC "r1" THEN MATCH_MP_TAC REAL_LT_DIV THEN ASM_SIMP_TAC[SQRT_POS_LT] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `P = &1 + &2 * sqrt(ns69_Xb c) + B2 * (&1 + us / (&2 * r0 * L1)) + B2 + us + A` THEN
  SUBGOAL_THEN `&0 <= sqrt(ns69_Xb c) /\ &0 <= us / (&2 * r0 * L1)` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= B2 * (&1 + us / (&2 * r0 * L1))` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&1 <= P` ASSUME_TAC THENL [EXPAND_TAC "P" THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  ABBREV_TAC `Q3 = (P * P + &1) * P + P * P` THEN
  SUBGOAL_THEN `&0 <= Q3` ASSUME_TAC THENL
   [EXPAND_TAC "Q3" THEN MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN TRY(MATCH_MP_TAC REAL_LE_ADD) THEN
    TRY CONJ_TAC THEN TRY(MATCH_MP_TAC REAL_LE_MUL) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ABBREV_TAC `KB = B2 * us / (&2 * r0 * L1)` THEN
  SUBGOAL_THEN `&0 <= KB` ASSUME_TAC THENL
   [EXPAND_TAC "KB" THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `&2 * r0 * ns_Tg * (P + &24 * P pow 3) + ((&1 + &12 * P) / r1 + KB) +
              (KB + &2 * r0 * ns_Tg * Q3) + (P * P / (&2 * r0) + P + &24 * P pow 3) + Q3` THEN
  EXISTS_TAC `N1 + N2 + N3 + N4:num` THEN
  MP_TAC NS_PF_PHASE_TG THEN STRIP_TAC THEN
  SUBGOAL_THEN `&0 <= P pow 3` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC) THEN
    TRY(MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC) THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    TRY(MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC) THEN
    TRY(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    TRY(MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC) THEN
    TRY(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:ns69geo`; `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN
  STRIP_TAC THEN
  REMOVE_THEN "SC" (MP_TAC o SPEC `ns_lband lab`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `fstcart(p:real^(3,2)finite_sum) IN ns_cdom (ns69_h c)` ASSUME_TAC THENL
   [UNDISCH_TAC `p IN ns_Ecl c g lab` THEN SIMP_TAC[ns_Ecl; ns_ldom; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `ns69g_x0 g lab`; `fstcart(p:real^(3,2)finite_sum)`;
                `ns_lband lab`; `ns_lbox lab`] NS_PF_PHASE_BOX_GEOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `x = fstcart(p:real^(3,2)finite_sum)` THEN
  ABBREV_TAC `x0 = ns69g_x0 g lab` THEN
  ABBREV_TAC `n = ns_lband lab` THEN
  REMOVE_THEN "WP" (MP_TAC o SPEC `n:num`) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "WPP") (LABEL_TAC "WPL")) THEN
  USE_THEN "WPP" (fun th -> MP_TAC(MATCH_MP th (ASSUME `x IN ns_pf_phase_W c`))) THEN
  STRIP_TAC THEN
  USE_THEN "WPP" (fun th -> MP_TAC(MATCH_MP th (ASSUME `x0 IN ns_pf_phase_W c`))) THEN
  STRIP_TAC THEN
  USE_THEN "WPL" (fun th -> MP_TAC(MATCH_MP th (ASSUME `segment[x0:real^3,x] SUBSET ns_pf_phase_W c`))) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `x0 IN ns_active c` ASSUME_TAC THENL
   [UNDISCH_TAC `x0 IN ns_sbox (&2) n (ns_lbox lab) INTER ns_active c` THEN SIMP_TAC[IN_INTER];
    ALL_TAC] THEN
  REMOVE_THEN "LL" (MP_TAC o SPECL [`g:ns69geo`; `lab:num#(int#int#int)#bool`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  REMOVE_THEN "LB" (MP_TAC o SPECL [`g:ns69geo`; `lab:num#(int#int#int)#bool`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PHASE_LS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN (ASM_REAL_ARITH_TAC ORELSE ASM_ARITH_TAC); STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < ns_Ls c g lab` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&2 * r0 * ns_bS n` THEN ASM_REWRITE_TAC[] THEN
    REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`] NS_PF_PHASE_PTIL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`] NS_PF_PHASE_LP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `n:num`] NS_PF_PHASE_INV_K) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `n:num`] NS_PF_PHASE_KFREQ) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `x0:real^3`] NS_PF_PHASE_ACTIVE_R) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `lab:num#(int#int#int)#bool` NS_PF_PHASE_LSIGN) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `n:num`] NS_PF_PHASE_BEPS) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  (* the pt bounds *)
  MP_TAC(SPECL [`ns_bS n`; `r0:real`; `ns_Ls c g lab`;
                `norm(ns_shear c n x0)`; `L1:real`; `B2:real`; `ns_lBs c g us lab`; `us:real`]
         NS_PF_PHASE_T6) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_REAL_ARITH_TAC; ASM_REWRITE_TAC[] THEN DISCH_TAC] THEN
  SUBGOAL_THEN `KB / ns_bS n <= KB` ASSUME_TAC THENL
   [ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 <= S ==> &0 < S`] THEN
    GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_lptil c g us lab$1) <= P /\ abs(ns_lptil c g us lab$2) <= P` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `abs(ns_lBs c g us lab * ns_lK c g lab$1) <= B2 /\
                  abs(ns_lBs c g us lab * ns_lK c g lab$2) <= B2` STRIP_ASSUME_TAC THENL
     [REWRITE_TAC[REAL_ABS_MUL] THEN CONJ_TAC THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
      ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `B2 * (&1 + us / (&2 * r0 * L1)) = B2 + KB` ASSUME_TAC THENL
     [EXPAND_TAC "KB" THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
    UNDISCH_TAC `abs(ns_lptil c g us lab$1 - ns_lBs c g us lab * ns_lK c g lab$1)
           <= abs(ns_lBs c g us lab) * us / (ns_Ls c g lab * norm(ns_shear c n x0))` THEN
    UNDISCH_TAC `abs(ns_lptil c g us lab$2 - ns_lBs c g us lab * ns_lK c g lab$2)
           <= abs(ns_lBs c g us lab) * us / (ns_Ls c g lab * norm(ns_shear c n x0))` THEN
    EXPAND_TAC "P" THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_lptil c g us lab$1 * ((x0:real^3)$1 * ns_d1 1 (ns_bF c n) x0) +
                ns_lptil c g us lab$2 * ns_d1 1 (ns_bG c n) x0 =
                --(ns_lsign lab * ns_lBs c g us lab * us / ns_Ls c g lab)` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_lptil c g us lab$1 * (ns_shear c n x0)$1 +
                 ns_lptil c g us lab$2 * (ns_shear c n x0)$2 =
                 --(ns_lsign lab * ns_lBs c g us lab * us / ns_Ls c g lab)` THEN
    REWRITE_TAC[ns_shear; VECTOR_2];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_d1 1 (ns_bF c n) x - ns_d1 1 (ns_bF c n) x0) <= P * (&12 * ns_mesh n) /\
                abs(ns_d1 1 (ns_bG c n) x - ns_d1 1 (ns_bG c n) x0) <= P * (&12 * ns_mesh n)`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `A * norm(x - x0:real^3) <= P * (&12 * ns_mesh n)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[NORM_POS_LE] THEN ASM_REWRITE_TAC[] THEN
      EXPAND_TAC "P" THEN ASM_REAL_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `1` o check (fun th -> try (fst(dest_var(fst(dest_forall(concl th)))) = "i") with Failure _ -> false)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= &12 * ns_mesh n /\ r1 <= (x:real^3)$1 /\
                abs((x:real^3)$1 - (x0:real^3)$1) <= &12 * ns_mesh n /\
                abs((x0:real^3)$1) <= P /\ abs(ns_lBs c g us lab) <= P /\ us <= P /\
                &0 <= ns_beps (ns69_h c) n`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `&0 < ns_mesh n`) THEN MP_TAC(ASSUME `r1 < (x:real^3)$1`) THEN
    MP_TAC(ASSUME `&0 < (x0:real^3)$1`) THEN MP_TAC(ASSUME `(x0:real^3)$1 <= &2 * sqrt(ns69_Xb c)`) THEN
    MP_TAC(ASSUME `&0 < B1`) THEN MP_TAC(ASSUME `B1 <= ns_lBs c g us lab`) THEN
    MP_TAC(ASSUME `ns_lBs c g us lab <= B2`) THEN MP_TAC(ASSUME `&0 < ns_beps (ns69_h c) n`) THEN
    MP_TAC(ASSUME `&0 <= A`) THEN MP_TAC(ASSUME `&0 <= sqrt(ns69_Xb c)`) THEN
    MP_TAC(ASSUME `&0 <= B2 * (&1 + us / (&2 * r0 * L1))`) THEN MP_TAC(ASSUME `&0 < us`) THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `1` o check (fun th -> try (fst(dest_var(fst(dest_forall(concl th)))) = "j") with Failure _ -> false)) THEN
    CONV_TAC NUM_REDUCE_CONV THEN EXPAND_TAC "P" THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_d1 1 (ns_bF c n) x) <= P /\ abs(ns_d1 1 (ns_bG c n) x) <= P /\
                abs(ns_d1 2 (ns_bF c n) x) <= P /\ abs(ns_d1 2 (ns_bG c n) x) <= P`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `A <= P` MP_TAC THENL
     [MP_TAC(ASSUME `&0 <= sqrt(ns69_Xb c)`) THEN MP_TAC(ASSUME `&0 < us`) THEN
      MP_TAC(ASSUME `&0 <= B2 * (&1 + us / (&2 * r0 * L1))`) THEN MP_TAC(ASSUME `&0 < B1`) THEN
      MP_TAC(ASSUME `B1 <= B2`) THEN EXPAND_TAC "P" THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    FIRST_X_ASSUM(fun th ->
      if (try (fst(dest_var(fst(dest_forall(concl th)))) = "i" &&
              can (find_term (fun t -> t = `x:real^3`)) (concl th) &&
              not (can (find_term (fun t -> t = `x0:real^3`)) (concl th))) with Failure _ -> false)
      then MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th) else failwith "not this") THEN
    CONV_TAC NUM_REDUCE_CONV THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`P:real`; `inv(ns_kfreq (ns69_h c) n)`; `&12 * ns_mesh n`; `r1:real`;
                `(x:real^3)$1`; `(x0:real^3)$1`; `ns_lptil c g us lab$1`; `ns_lptil c g us lab$2`;
                `ns_lBs c g us lab`; `ns_lK c g lab$1`; `ns_lK c g lab$2`; `us:real`;
                `ns_lsign lab`; `ns_Ls c g lab`; `ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum))`;
                `ns_beps (ns69_h c) n`; `ns_lp c g us lab`; `ns_lpz c g us lab`;
                `ns_d1 1 (ns_bF c n) x`; `ns_d1 1 (ns_bG c n) x`;
                `ns_d1 2 (ns_bF c n) x`; `ns_d1 2 (ns_bG c n) x`;
                `ns_d1 1 (ns_bF c n) x0`; `ns_d1 1 (ns_bG c n) x0`] NS_PF_PHASE_PHASE_ALG) THEN
  ANTS_TAC THENL
   [SUBGOAL_THEN `ns_lpz c g us lab = ns_lptil c g us lab$2` (fun th -> REWRITE_TAC[th]) THENL
     [REWRITE_TAC[ns_lpz]; ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= inv(ns_kfreq (ns69_h c) n)` (fun th -> REWRITE_TAC[th]) THENL
     [MATCH_MP_TAC REAL_LE_INV THEN MP_TAC(ASSUME `&1 <= ns_kfreq (ns69_h c) n`) THEN
      REAL_ARITH_TAC;
      ALL_TAC] THEN
    REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "PA1") (CONJUNCTS_THEN2 (LABEL_TAC "PA2")
    (CONJUNCTS_THEN2 (LABEL_TAC "PA3") (CONJUNCTS_THEN2 (LABEL_TAC "PA4") (LABEL_TAC "PA5"))))) THEN
  SUBGOAL_THEN `(&12 * ns_mesh n) * ns_bS n pow 3 = &12` ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_MUL_ASSOC; ASSUME `ns_mesh n * ns_bS n pow 3 = &1`] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum)) <= &2 * r0 * ns_Tg * ns_bS n`
  ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `ns_Ls c g lab` THEN CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= inv(ns_kfreq (ns69_h c) n)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_INV THEN MP_TAC(ASSUME `&1 <= ns_kfreq (ns69_h c) n`) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `inv(ns_kfreq (ns69_h c) n) <= &1` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_INV_LE_1 THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`ns_bS n`; `r0:real`; `ns_Tg`; `P:real`; `inv(ns_kfreq (ns69_h c) n)`;
                `ns_beps (ns69_h c) n rpow (&1 / &2)`; `&12 * ns_mesh n`;
                `ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum))`] NS_PF_PHASE_T1) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MP_TAC(ASSUME `&1 <= P`) THEN MP_TAC(ASSUME `&1 < ns_Tg`) THEN REAL_ARITH_TAC;
    DISCH_THEN(LABEL_TAC "T1")] THEN
  MP_TAC(SPECL [`ns_bS n`; `r1:real`; `P:real`; `inv(ns_kfreq (ns69_h c) n)`;
                `ns_beps (ns69_h c) n rpow (&1 / &2)`; `&12 * ns_mesh n`;
                `abs(ns_lptil c g us lab$1 - ns_lBs c g us lab * ns_lK c g lab$1)`; `KB:real`]
         NS_PF_PHASE_T2) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MP_TAC(ASSUME `&1 <= P`) THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `abs(ns_lBs c g us lab) * us / (ns_Ls c g lab * norm(ns_shear c n x0))` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "T2")] THEN
  SUBGOAL_THEN `(P * P + inv(ns_kfreq (ns69_h c) n)) * P + P * P <= Q3` ASSUME_TAC THENL
   [EXPAND_TAC "Q3" THEN MATCH_MP_TAC(REAL_ARITH `a <= b ==> a + c <= b + c`) THEN
    MATCH_MP_TAC REAL_LE_RMUL THEN CONJ_TAC THENL
     [MP_TAC(ASSUME `inv(ns_kfreq (ns69_h c) n) <= &1`) THEN REAL_ARITH_TAC;
      MP_TAC(ASSUME `&1 <= P`) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= (P * P + inv(ns_kfreq (ns69_h c) n)) * P + P * P` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    TRY(MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC) THEN
    TRY(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    TRY(FIRST_ASSUM ACCEPT_TAC) THEN MP_TAC(ASSUME `&1 <= P`) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_beps (ns69_h c) n * ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum)) *
                ((P * P + inv(ns_kfreq (ns69_h c) n)) * P + P * P) <=
                ns_beps (ns69_h c) n * ns_vcoord c g lab (sndcart p) * Q3` (LABEL_TAC "QV") THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_beps (ns69_h c) n * ((P * P + inv(ns_kfreq (ns69_h c) n)) * P + P * P) <=
                ns_beps (ns69_h c) n * Q3` (LABEL_TAC "QE") THENL
   [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  MP_TAC(SPECL [`ns_bS n`; `r0:real`; `ns_Tg`; `ns_beps (ns69_h c) n`;
                `ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum))`; `Q3:real`;
                `abs(ns_lptil c g us lab$2 - ns_lBs c g us lab * ns_lK c g lab$2)`; `KB:real`]
         NS_PF_PHASE_T3) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [MP_TAC(ASSUME `&1 < ns_Tg`) THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `abs(ns_lBs c g us lab) * us / (ns_Ls c g lab * norm(ns_shear c n x0))` THEN
      CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    DISCH_THEN(LABEL_TAC "T3")] THEN
  MP_TAC(SPECL [`ns_bS n`; `r0:real`; `P:real`; `inv(ns_kfreq (ns69_h c) n)`;
                `ns_beps (ns69_h c) n rpow (&1 / &2)`; `&12 * ns_mesh n`; `ns_Ls c g lab`]
         NS_PF_PHASE_T4) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MP_TAC(ASSUME `&1 <= P`) THEN REAL_ARITH_TAC;
    DISCH_THEN(LABEL_TAC "T4")] THEN
  MP_TAC(SPECL [`ns_bS n`; `ns_beps (ns69_h c) n`; `Q3:real`] NS_PF_PHASE_T5) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; DISCH_THEN(LABEL_TAC "T5")] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(abs((ns_lnorm c g us lab p -
                     ns_lBs c g us lab %
                     vector[ns_lslope c g us lab (ns_vcoord c g lab (sndcart p));
                            ns_lK c g lab$1; ns_lK c g lab$2])$1) +
               abs((ns_lnorm c g us lab p -
                     ns_lBs c g us lab %
                     vector[ns_lslope c g us lab (ns_vcoord c g lab (sndcart p));
                            ns_lK c g lab$1; ns_lK c g lab$2])$2) +
               abs((ns_lnorm c g us lab p -
                     ns_lBs c g us lab %
                     vector[ns_lslope c g us lab (ns_vcoord c g lab (sndcart p));
                            ns_lK c g lab$1; ns_lK c g lab$2])$3)) +
              (abs(ns_lnormd c g us lab p$1) + abs(ns_lnormd c g us lab p$2) +
               abs(ns_lnormd c g us lab p$3))` THEN
  CONJ_TAC THENL [MATCH_MP_TAC REAL_LE_ADD2 THEN REWRITE_TAC[NS_PF_PHASE_NORM3_LE]; ALL_TAC] THEN
  REWRITE_TAC[VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT; VECTOR_3; NS_PF_PHASE_LNORM_COMPS] THEN
  REWRITE_TAC[ns_lx0; ns_lslope; ASSUME `fstcart(p:real^(3,2)finite_sum) = x`;
              ASSUME `ns_lband lab = n`; REAL_ABS_0; REAL_ADD_LID] THEN
  MAP_EVERY (fun l -> USE_THEN l MP_TAC)
    ["PA1"; "PA2"; "PA3"; "PA4"; "PA5"; "T1"; "T2"; "T3"; "T4"; "T5"; "QV"; "QE"] THEN
  REWRITE_TAC[real_div] THEN REAL_ARITH_TAC);;

(* Part (7.11) of Lemma 7.1: the damping is close to the reference damping.  *)
let NS_PF_PHASE_PART1B = prove
 (`!c:ns69ctx us r0.
     ns69_fixed c /\ &0 < us /\ &0 < r0
     ==> ?C N. &0 <= C /\
           !(g:ns69geo) lab p.
             ns69g_r0 g = r0 /\ N <= ns_lband lab /\
             ns69g_x0 g lab IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) INTER ns_active c /\
             p IN ns_Ecl c g lab /\ fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
             &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab
             ==> abs(ns_ldamp c g us lab p -
                     ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2 *
                     ns_lBs c g us lab pow 2 *
                     (&1 + ns_lslope c g us lab (ns_vcoord c g lab (sndcart p)) pow 2))
                 <= C / ns_bS (ns_lband lab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_E0) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `us:real`; `r0:real`] NS_PF_PHASE_PART1A) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `N1:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "P1")))) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `us:real`] NS_PF_PHASE_LABEL_BS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B1:real` (X_CHOOSE_THEN `B2:real` (X_CHOOSE_THEN `N2:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "LB")))))) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `L1:real` (X_CHOOSE_THEN `L2:real` (X_CHOOSE_THEN `N3:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "LL"))))) o
    MATCH_MP NS_PF_PHASE_LABEL_LAM) THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_pf_phase_e0 c`] NS_PF_PHASE_SCALES_EV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `N4:num` (LABEL_TAC "SC")) THEN
  ABBREV_TAC `N0 = B2 * (&3 / &2 * us + &2)` THEN
  SUBGOAL_THEN `&0 <= N0` ASSUME_TAC THENL
   [EXPAND_TAC "N0" THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  EXISTS_TAC `&4 * (C1 * (&2 * N0 + C1))` THEN EXISTS_TAC `N1 + N2 + N3 + N4:num` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:ns69geo`; `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN
  STRIP_TAC THEN
  REMOVE_THEN "P1" (MP_TAC o SPECL [`g:ns69geo`; `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`]) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  REMOVE_THEN "SC" (MP_TAC o SPEC `ns_lband lab`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `fstcart(p:real^(3,2)finite_sum) IN ns_cdom (ns69_h c)` ASSUME_TAC THENL
   [UNDISCH_TAC `p IN ns_Ecl c g lab` THEN SIMP_TAC[ns_Ecl; ns_ldom; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `ns69g_x0 g lab`; `fstcart(p:real^(3,2)finite_sum)`;
                `ns_lband lab`; `ns_lbox lab`] NS_PF_PHASE_BOX_GEOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `ns69g_x0 g lab IN ns_active c` ASSUME_TAC THENL
   [UNDISCH_TAC `ns69g_x0 g lab IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) INTER ns_active c` THEN
    SIMP_TAC[IN_INTER];
    ALL_TAC] THEN
  REMOVE_THEN "LL" (MP_TAC o SPECL [`g:ns69geo`; `lab:num#(int#int#int)#bool`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  REMOVE_THEN "LB" (MP_TAC o SPECL [`g:ns69geo`; `lab:num#(int#int#int)#bool`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PHASE_LS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN (ASM_REAL_ARITH_TAC ORELSE ASM_ARITH_TAC); STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < ns_Ls c g lab` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&2 * r0 * ns_bS (ns_lband lab)` THEN
    ASM_REWRITE_TAC[] THEN REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`] NS_PF_PHASE_PTIL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ns69_h c`; `ns_lband lab`] NS_PF_PHASE_EPS_K2) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  MP_TAC(SPEC `lab:num#(int#int#int)#bool` NS_PF_PHASE_LSIGN) THEN STRIP_TAC THEN
  ABBREV_TAC `v = ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum))` THEN
  ABBREV_TAC `s = ns_lslope c g us lab v` THEN
  SUBGOAL_THEN `abs s <= &3 / &2 * us` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[ns_lslope; REAL_ABS_MUL] THEN ASM_REWRITE_TAC[REAL_MUL_LID] THEN
    SUBGOAL_THEN `&0 <= us * v / ns_Ls c g lab /\ us * v / ns_Ls c g lab <= us` MP_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
         [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC];
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID] THEN ASM_REAL_ARITH_TAC];
      MP_TAC(ASSUME `&0 < us`) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `nref = ns_lBs c g us lab % vector[s; ns_lK c g lab$1; ns_lK c g lab$2]:real^3` THEN
  SUBGOAL_THEN `norm(nref:real^3) <= N0` ASSUME_TAC THENL
   [EXPAND_TAC "nref" THEN EXPAND_TAC "N0" THEN REWRITE_TAC[NORM_MUL] THEN
    MATCH_MP_TAC REAL_LE_MUL2 THEN REWRITE_TAC[REAL_ABS_POS; NORM_POS_LE] THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `abs((vector[s; ns_lK c g lab$1; ns_lK c g lab$2]:real^3)$1) +
                abs((vector[s; ns_lK c g lab$1; ns_lK c g lab$2]:real^3)$2) +
                abs((vector[s; ns_lK c g lab$1; ns_lK c g lab$2]:real^3)$3)` THEN
    REWRITE_TAC[NS_PF_PHASE_NORM3_LE; VECTOR_3] THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(nref:real^3) dot nref = ns_lBs c g us lab pow 2 * (&1 + s pow 2)` ASSUME_TAC THENL
   [EXPAND_TAC "nref" THEN REWRITE_TAC[DOT_3; VECTOR_MUL_COMPONENT; VECTOR_3] THEN
    UNDISCH_TAC `ns_lK c g lab$1 pow 2 + ns_lK c g lab$2 pow 2 = &1` THEN
    CONV_TAC REAL_RING;
    ALL_TAC] THEN
  MP_TAC(SPECL [`ns_bS (ns_lband lab)`; `C1:real`; `N0:real`; `ns_lnorm c g us lab p`; `nref:real^3`]
         NS_PF_PHASE_T7) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_TRANS THEN
    EXISTS_TAC `norm(ns_lnorm c g us lab p - nref) + norm(ns_lnormd c g us lab p)` THEN
    REWRITE_TAC[NORM_POS_LE; REAL_LE_ADDR] THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  ASM_REWRITE_TAC[ns_ldamp] THEN
  REWRITE_TAC[REAL_ARITH `a * b * x - a * b * y * z = (a * b) * (x - y * z)`] THEN
  GEN_REWRITE_TAC (RAND_CONV o LAND_CONV) [REAL_ABS_MUL] THEN
  SUBGOAL_THEN `abs(ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2) <= &4`
  MP_TAC THENL
   [MP_TAC(ASSUME `&1 <= ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2`) THEN
    MP_TAC(ASSUME `ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2 <= &4`) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= abs(ns_lnorm c g us lab p dot ns_lnorm c g us lab p -
                          ns_lBs c g us lab pow 2 * (&1 + s pow 2))` MP_TAC THENL
   [REWRITE_TAC[REAL_ABS_POS]; ALL_TAC] THEN
  REWRITE_TAC[real_div] THEN
  SPEC_TAC(`abs(ns_lnorm c g us lab p dot ns_lnorm c g us lab p -
                ns_lBs c g us lab pow 2 * (&1 + s pow 2))`, `X:real`) THEN
  SPEC_TAC(`abs(ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2)`, `E:real`) THEN
  SPEC_TAC(`inv(ns_bS (ns_lband lab))`, `iS:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `&4 * X` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[];
    UNDISCH_TAC `X <= (C1 * (&2 * N0 + C1)) * iS` THEN REAL_ARITH_TAC]);;

(* The first conjunct of NS_LEMMA_7_1: phase normal and damping (7.9).   *)
let NS_PF_PHASE_L71_C1 = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
    ns69_setup c g us
    ==> ns_eventually_g g
          (\g'. ?C. !lab. lab IN ns_labels c g'
             ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g' us lab) /\
                 ~(ns_lp c g' us lab = &0) /\
                 (!p. p IN ns_Ecl c g' lab /\ fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
                      &0 <= ns_vcoord c g' lab (sndcart p) /\
                      ns_vcoord c g' lab (sndcart p) <= ns_Ls c g' lab
                      ==> norm(ns_lnorm c g' us lab p -
                               ns_lBs c g' us lab %
                               vector[ns_lslope c g' us lab (ns_vcoord c g' lab (sndcart p));
                                      ns_lK c g' lab$1; ns_lK c g' lab$2]) +
                          norm(ns_lnormd c g' us lab p)
                          <= C / ns_bS (ns_lband lab) /\
                          abs(ns_ldamp c g' us lab p -
                              ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2 *
                              ns_lBs c g' us lab pow 2 *
                              (&1 + ns_lslope c g' us lab (ns_vcoord c g' lab (sndcart p)) pow 2))
                          <= C / ns_bS (ns_lband lab)))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  SUBGOAL_THEN `4 <= ns69g_n0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `us:real`; `ns69g_r0 g`] NS_PF_PHASE_PART1A) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `N1:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "A")))) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `us:real`; `ns69g_r0 g`] NS_PF_PHASE_PART1B) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C2:real` (X_CHOOSE_THEN `N2:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "B")))) THEN
  REWRITE_TAC[ns_eventually_g] THEN EXISTS_TAC `N1 + N2 + ns69g_n0 g` THEN
  X_GEN_TAC `n1:num` THEN DISCH_TAC THEN
  EXISTS_TAC `C1 + C2` THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `n1:num`; `lab:num#(int#int#int)#bool`]
         NS_PF_PHASE_LABELS_WITH_N0) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lab IN ns_labels c g` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns69g_x0 g lab IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) INTER ns_active c`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ns_geo_base c g` THEN REWRITE_TAC[ns_geo_base] THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 th))))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `ns69g_with_n0 g n1`; `us:real`; `lab:num#(int#int#int)#bool`]
         NS_PF_PHASE_LP) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN
  REMOVE_THEN "A" (MP_TAC o SPECL [`ns69g_with_n0 g n1`; `lab:num#(int#int#int)#bool`;
                                    `p:real^(3,2)finite_sum`]) THEN
  REMOVE_THEN "B" (MP_TAC o SPECL [`ns69g_with_n0 g n1`; `lab:num#(int#int#int)#bool`;
                                    `p:real^(3,2)finite_sum`]) THEN
  ASM_REWRITE_TAC[NS_PF_PHASE_WITH_N0] THEN
  SUBGOAL_THEN `N1 <= ns_lband lab /\ N2 <= ns_lband lab` STRIP_ASSUME_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `&0 < ns_bS (ns_lband lab)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LT THEN REWRITE_TAC[REAL_OF_NUM_LT] THEN
    ASM_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `C1 / ns_bS (ns_lband lab) <= (C1 + C2) / ns_bS (ns_lband lab) /\
                C2 / ns_bS (ns_lband lab) <= (C1 + C2) / ns_bS (ns_lband lab)` MP_TAC THENL
   [CONJ_TAC THEN
    ASM_SIMP_TAC[REAL_LE_DIV2_EQ] THEN ASM_REAL_ARITH_TAC;
    REAL_ARITH_TAC]);;

print_string "NS_PF_PHASE_F14_LOADED\n";;

(* ========================================================================= *)
(* Fragment f15: the moving frame of a label (7.10).  Openness of the chart  *)
(* and label domains, smooth leaves on ns_Edom, smoothness of the phase     *)
(* normal, the frame Bf = bf(n, mu) with mu = B_s c0 sqrt(1 + s^2), its    *)
(* left inverse Bl, the v-derivative of Bf, the torus derivative ns_tdir as *)
(* a Frechet derivative, and cfac d_vt Bf = bfd(n, n', mu, mu1).             *)
(* ========================================================================= *)

(* The chart domain and the open label domain are open.                       *)
let NS_PF_PHASE_CDOM_OPEN = prove
 (`!h. &0 < h /\ h < &1 / &2 ==> open(ns_cdom h)`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `ns_cdom h =
                {x:real^3 | &0 < x$3 /\ ns_pf_phase_gam h x IN
                   {w:real^(3,1)finite_sum | (fstcart w)$1 > &0 /\
                                             drop(sndcart w) > inv(&4) /\ drop(sndcart w) < &4}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_cdom; EXTENSION; IN_ELIM_THM; ns_pf_phase_gam; FSTCART_PASTECART;
                SNDCART_PASTECART; LIFT_DROP; real_gt] THEN MESON_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC NS_PF_PHASE_OPEN_GAM_PREIMAGE THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `{w:real^(3,1)finite_sum | (fstcart w)$1 > &0 /\
                                          drop(sndcart w) > inv(&4) /\ drop(sndcart w) < &4} =
                {w | (\w. lift((fstcart w)$1)) w IN {y:real^1 | y$1 > &0}} INTER
                {w | (\w. lift(drop(sndcart w))) w IN {y:real^1 | y$1 > inv(&4)}} INTER
                {w | (\w. lift(drop(sndcart w))) w IN {y:real^1 | y$1 < &4}}`
  SUBST1_TAC THENL
   [REWRITE_TAC[EXTENSION; IN_INTER; IN_ELIM_THM; GSYM drop; LIFT_DROP] THEN MESON_TAC[];
    ALL_TAC] THEN
  REPEAT(MATCH_MP_TAC OPEN_INTER THEN CONJ_TAC) THEN
  MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  REWRITE_TAC[OPEN_HALFSPACE_COMPONENT_GT; OPEN_HALFSPACE_COMPONENT_LT] THEN GEN_TAC THEN
  MATCH_MP_TAC LINEAR_CONTINUOUS_AT THEN
  REWRITE_TAC[linear] THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[GSYM DROP_EQ; DROP_ADD; DROP_CMUL; LIFT_DROP; SNDCART_ADD; SNDCART_CMUL;
              FSTCART_ADD; FSTCART_CMUL; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT]);;

let NS_PF_PHASE_EDOM_OPEN = prove
 (`!(c:ns69ctx) (g:ns69geo) lab. ns69_fixed c ==> open(ns_Edom c g lab)`,
  REPEAT STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  SUBGOAL_THEN `ns_Edom c g lab = ns_cdom (ns69_h c) PCROSS ns_orect c g (&2 * ns69g_r0 g) lab`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_Edom; ns_ldom; EXTENSION; IN_ELIM_THM; PCROSS] THEN
    MESON_TAC[PASTECART_FST_SND; FSTCART_PASTECART; SNDCART_PASTECART];
    ALL_TAC] THEN
  MATCH_MP_TAC OPEN_PCROSS THEN REWRITE_TAC[NS_PF_PHASE_ORECT_OPEN] THEN
  MATCH_MP_TAC NS_PF_PHASE_CDOM_OPEN THEN ASM_REAL_ARITH_TAC);;

(* Smooth leaves on the open label domain.                                    *)
let NS_PF_PHASE_EDOM_LEAVES = prove
 (`!(c:ns69ctx) (g:ns69geo) lab.
     ns69_fixed c /\ ns_slot_system c g
     ==> open(ns_Edom c g lab) /\
         (!k. smooth_map_on (ns_Edom c g lab) (\q. lift((fstcart q)$k))) /\
         (!i. smooth_map_on (ns_Edom c g lab)
                (\q. lift(ns_d1 i (ns_bF c (ns_lband lab)) (fstcart q)))) /\
         (!i. smooth_map_on (ns_Edom c g lab)
                (\q. lift(ns_d1 i (ns_bG c (ns_lband lab)) (fstcart q)))) /\
         smooth_map_on (ns_Edom c g lab) (\q. lift(ns_vcoord c g lab (sndcart q))) /\
         (!q. q IN ns_Edom c g lab ==> &0 < (fstcart q)$1 /\ ~((fstcart q)$1 = &0) /\
                                      &0 < (fstcart q)$3)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  SUBGOAL_THEN `open(ns_Edom c g lab)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_PF_PHASE_EDOM_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN `!q. q IN ns_Edom c g lab ==> &0 < (fstcart q)$1 /\ &0 < (fstcart q)$3`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_Edom; ns_ldom; ns_cdom; IN_ELIM_THM] THEN SIMP_TAC[]; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_PHASE_SMOOTH_LINEAR THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[linear; FSTCART_ADD; FSTCART_CMUL; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                LIFT_ADD; LIFT_CMUL];
    GEN_TAC THEN
    SUBGOAL_THEN `(\q. lift(ns_d1 i (ns_bF c (ns_lband lab)) (fstcart q))) =
                  partial_derivative i (lift o ns_bF c (ns_lband lab)) o
                  (fstcart:real^(3,2)finite_sum->real^3)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_d1; LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
    EXISTS_TAC `{x:real^3 | &0 < x$1 /\ &0 < x$3}` THEN
    ASM_SIMP_TAC[NS_PF_PHASE_OPEN_TPOS2; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; NS_PF_PHASE_BF_SMOOTH] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_PF_PHASE_SMOOTH_LINEAR THEN ASM_REWRITE_TAC[LINEAR_FSTCART]];
    GEN_TAC THEN
    SUBGOAL_THEN `(\q. lift(ns_d1 i (ns_bG c (ns_lband lab)) (fstcart q))) =
                  partial_derivative i (lift o ns_bG c (ns_lband lab)) o
                  (fstcart:real^(3,2)finite_sum->real^3)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM; ns_d1; LIFT_DROP]; ALL_TAC] THEN
    MATCH_MP_TAC SMOOTH_MAP_ON_COMPOSE_OPEN THEN
    EXISTS_TAC `{x:real^3 | &0 < x$3}` THEN
    ASM_SIMP_TAC[NS_PF_PHASE_OPEN_TPOS; SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; NS_PF_PHASE_BG_SMOOTH] THEN
    CONJ_TAC THENL
     [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM] THEN ASM_SIMP_TAC[];
      MATCH_MP_TAC NS_PF_PHASE_SMOOTH_LINEAR THEN ASM_REWRITE_TAC[LINEAR_FSTCART]];
    MATCH_MP_TAC SMOOTH_MAP_ON_SUBSET THEN
    EXISTS_TAC `{p:real^(3,2)finite_sum | sndcart p IN ns_orect c g (&2 * ns69g_r0 g) lab}` THEN
    ASM_SIMP_TAC[NS_PF_PHASE_VCOORD_SMOOTH] THEN
    REWRITE_TAC[SUBSET; ns_Edom; IN_ELIM_THM] THEN SIMP_TAC[];
    ASM_SIMP_TAC[REAL_LT_IMP_NZ]]);;

(* Smoothness of the phase normal and of its v-derivative on the open label  *)
(* domain.                                                                    *)
let NS_PF_PHASE_LNORM_SMOOTH = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab.
     ns69_fixed c /\ ns_slot_system c g
     ==> (!k. 1 <= k /\ k <= 3
              ==> smooth_map_on (ns_Edom c g lab) (\q. lift(ns_lnorm c g us lab q$k)) /\
                  smooth_map_on (ns_Edom c g lab) (\q. lift(ns_lnormd c g us lab q$k))) /\
         smooth_map_on (ns_Edom c g lab) (ns_lnorm c g us lab) /\
         smooth_map_on (ns_Edom c g lab) (ns_lnormd c g us lab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PHASE_EDOM_LEAVES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!q. q IN ns_Edom c g lab ==> ~((fstcart(q:real^(3,2)finite_sum))$1 = &0)`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `!k. 1 <= k /\ k <= 3
                    ==> smooth_map_on (ns_Edom c g lab) (\q. lift(ns_lnorm c g us lab q$k)) /\
                        smooth_map_on (ns_Edom c g lab) (\q. lift(ns_lnormd c g us lab q$k))`
  ASSUME_TAC THENL
   [REWRITE_TAC[ARITH_RULE `1 <= k /\ k <= 3 <=> k = 1 \/ k = 2 \/ k = 3`] THEN
    REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[NS_PF_PHASE_LNORM_COMPS] THEN
    NS_PF_PHASE_SMOOTH_ASM_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THEN
  GEN_REWRITE_TAC I [MATCH_MP SMOOTH_MAP_ON_COMPONENTWISE (ASSUME `open(ns_Edom c g lab)`)] THEN
  REWRITE_TAC[DIMINDEX_3] THEN ASM_SIMP_TAC[]);;

(* v-derivative of the frame Bf(n(v), mu(v)) along the pulse coordinate, with *)
(* n affine in v (the shape of the phase normal) and mu = B c0 sqrt(1 + s^2). *)
let NS_PF_PHASE_BF_VDERIV = prove
 (`!a1 b1 a2 a3 e b3 Bs c0 sg us Ls v0.
     &0 < Ls
     ==> !i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 2
               ==> ((\v. ns_pf_phase_bf (vector[a1 - v * b1; a2; a3 - e * v * b3]:real^3)
                           (Bs * c0 * sqrt(&1 + (sg * (us / &2 + us * v / Ls)) pow 2))$i$j)
                    has_real_derivative
                    ns_pf_phase_bfd (vector[a1 - v0 * b1; a2; a3 - e * v0 * b3]:real^3)
                      (vector[--b1; &0; --(e * b3)]:real^3)
                      (Bs * c0 * sqrt(&1 + (sg * (us / &2 + us * v0 / Ls)) pow 2))
                      (Bs * c0 * (sg * (us / &2 + us * v0 / Ls)) * (sg * us / Ls) /
                       sqrt(&1 + (sg * (us / &2 + us * v0 / Ls)) pow 2))$i$j) (atreal v0)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 < &1 + (sg * (us / &2 + us * v0 / Ls)) pow 2` ASSUME_TAC THENL
   [MP_TAC(SPEC `sg * (us / &2 + us * v0 / Ls)` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 < sqrt(&1 + (sg * (us / &2 + us * v0 / Ls)) pow 2) /\
                sqrt(&1 + (sg * (us / &2 + us * v0 / Ls)) pow 2) pow 2 =
                &1 + (sg * (us / &2 + us * v0 / Ls)) pow 2` STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(i = 1 \/ i = 2 \/ i = 3) /\ (j = 1 \/ j = 2)` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_pf_phase_bf; ns_pf_phase_bfd; ns_pf_phase_tau; VECTOR_3; VECTOR_2] THEN
  REAL_DIFF_TAC THEN ASM_REWRITE_TAC[] THEN
  POP_ASSUM_LIST(fun ths -> MP_TAC(end_itlist CONJ (filter (fun th ->
    not (is_disj (concl th)) && not (is_eq (concl th) && is_var(lhand(concl th)) && type_of(lhand(concl th)) = `:num`)) ths))) THEN
  CONV_TAC REAL_FIELD);;

(* The torus directions 4, 5 of the lifted chart space.                        *)
let NS_PF_PHASE_PASTECART_TORUS = prove
 (`!v:real^2. pastecart (vec 0:real^3) v =
              v$1 % (basis 4:real^(3,2)finite_sum) + v$2 % basis 5`,
  GEN_TAC THEN REWRITE_TAC[CART_EQ; DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2] THEN
  X_GEN_TAC `i:num` THEN STRIP_TAC THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN
  ASM_SIMP_TAC[pastecart; LAMBDA_BETA; DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_2;
               BASIS_COMPONENT; VEC_COMPONENT; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
               ARITH] THEN
  REAL_ARITH_TAC);;

(* The torus derivative ns_tdir of a differentiable map is its Frechet        *)
(* derivative in the direction (0, v).                                        *)
let NS_PF_PHASE_TDIR_FD = prove
 (`!(G:real^(3,2)finite_sum->real^N) p v.
     G differentiable at p
     ==> ns_tdir v G p = frechet_derivative G (at p) (pastecart (vec 0) v)`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_tdir; partial_derivative; NS_PF_PHASE_PASTECART_TORUS] THEN
  SUBGOAL_THEN `linear(frechet_derivative (G:real^(3,2)finite_sum->real^N) (at p))` ASSUME_TAC THENL
   [ASM_SIMP_TAC[LINEAR_FRECHET_DERIVATIVE]; ALL_TAC] THEN
  ASM_SIMP_TAC[LINEAR_ADD; LINEAR_CMUL]);;

(* The moving frame of a label (7.10): mu(v) = B_s c0 sqrt(1 + s(v)^2), its   *)
(* v-derivative mu1, the frame Bf, its left inverse Bl.                       *)
let ns_pf_phase_mu = new_definition
 `ns_pf_phase_mu (c:ns69ctx) (g:ns69geo) us lab (q:real^(3,2)finite_sum) =
    ns_lBs c g us lab * ns_lc0 c g lab *
    sqrt(&1 + ns_lslope c g us lab (ns_vcoord c g lab (sndcart q)) pow 2)`;;

let ns_pf_phase_mu1 = new_definition
 `ns_pf_phase_mu1 (c:ns69ctx) (g:ns69geo) us lab (q:real^(3,2)finite_sum) =
    ns_lBs c g us lab * ns_lc0 c g lab * ns_lslope c g us lab (ns_vcoord c g lab (sndcart q)) *
    (ns_lsign lab * us / ns_Ls c g lab) /
    sqrt(&1 + ns_lslope c g us lab (ns_vcoord c g lab (sndcart q)) pow 2)`;;

let ns_pf_phase_Bf = new_definition
 `ns_pf_phase_Bf (c:ns69ctx) (g:ns69geo) us lab (q:real^(3,2)finite_sum) =
    ns_pf_phase_bf (ns_lnorm c g us lab q) (ns_pf_phase_mu c g us lab q)`;;

let ns_pf_phase_Bl = new_definition
 `ns_pf_phase_Bl (c:ns69ctx) (g:ns69geo) us lab (q:real^(3,2)finite_sum) =
    ns_pf_phase_bl (ns_lnorm c g us lab q) (ns_pf_phase_mu c g us lab q)`;;

(* Smoothness of mu and of the entries of Bf on the open label domain.        *)
let NS_PF_PHASE_BF_SMOOTH_EDOM = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab.
     ns69_fixed c /\ ns_slot_system c g
     ==> smooth_map_on (ns_Edom c g lab) (\q. lift(ns_pf_phase_mu c g us lab q)) /\
         (!i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 2
                ==> smooth_map_on (ns_Edom c g lab) (\q. lift(ns_pf_phase_Bf c g us lab q$i$j)))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PHASE_EDOM_LEAVES) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`]
         NS_PF_PHASE_LNORM_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!q. q IN ns_Edom c g lab
                    ==> &0 < &1 + (ns_lsign lab * (us * inv(&2) + us * (ns_vcoord c g lab (sndcart q) *
                                                         inv(ns_Ls c g lab)))) pow 2`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN
    MP_TAC(SPEC `ns_lsign lab * (us * inv(&2) + us * (ns_vcoord c g lab (sndcart(q:real^(3,2)finite_sum)) *
                                     inv(ns_Ls c g lab)))` REAL_LE_POW_2) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_Edom c g lab) (\q. lift(ns_pf_phase_mu c g us lab q))` ASSUME_TAC THENL
   [REWRITE_TAC[ns_pf_phase_mu; ns_lslope; real_div] THEN NS_PF_PHASE_SMOOTH_ASM_TAC; ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `!k. smooth_map_on (ns_Edom c g lab) (\q. lift(ns_lnorm c g us lab q$k))` ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COMPONENT THEN ASM_REWRITE_TAC[ETA_AX]; ALL_TAC] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `(i = 1 \/ i = 2 \/ i = 3) /\ (j = 1 \/ j = 2)` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN ASM_REWRITE_TAC[ns_pf_phase_Bf; ns_pf_phase_bf; ns_pf_phase_tau; VECTOR_3; VECTOR_2] THEN
  NS_PF_PHASE_SMOOTH_ASM_TAC);;

(* The torus derivative of the frame: cfac d_vt Bf = bfd(n, n', mu, mu1).     *)
let NS_PF_PHASE_BF_TDIR = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab p.
     ns69_fixed c /\ ns_slot_system c g /\ p IN ns_Edom c g lab /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab)
     ==> !i j. 1 <= i /\ i <= 3 /\ 1 <= j /\ j <= 2
               ==> ns_cfac (ns69_h c) (ns_lband lab) *
                   ns_tdir ns_vt (\q. lift(ns_pf_phase_Bf c g us lab q$i$j)) p$1 =
                   ns_pf_phase_bfd (ns_lnorm c g us lab p) (ns_lnormd c g us lab p)
                     (ns_pf_phase_mu c g us lab p) (ns_pf_phase_mu1 c g us lab p)$i$j`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`]
         NS_PF_PHASE_BF_SMOOTH_EDOM) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`i:num`; `j:num`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\q. lift(ns_pf_phase_Bf c g us lab q$i$j)) differentiable at p` ASSUME_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `ns_Edom c g lab` THEN
    ASM_SIMP_TAC[NS_PF_PHASE_EDOM_OPEN];
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_PHASE_TDIR_FD] THEN REWRITE_TAC[GSYM drop] THEN
  SUBGOAL_THEN `~(ns_cfac (ns69_h c) (ns_lband lab) = &0)` ASSUME_TAC THENL
   [REWRITE_TAC[ns_cfac] THEN MATCH_MP_TAC REAL_LT_IMP_NZ THEN MATCH_MP_TAC REAL_LT_MUL THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN MP_TAC NS_PF_PHASE_TG THEN REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_POS_LT THEN REWRITE_TAC[NS_PF_PHASE_BQ]];
    ALL_TAC] THEN
  ABBREV_TAC `cf = ns_cfac (ns69_h c) (ns_lband lab)` THEN
  ABBREV_TAC `RHS = ns_pf_phase_bfd (ns_lnorm c g us lab p) (ns_lnormd c g us lab p)
                     (ns_pf_phase_mu c g us lab p) (ns_pf_phase_mu1 c g us lab p)$i$j` THEN
  SUBGOAL_THEN `drop(frechet_derivative (\q. lift(ns_pf_phase_Bf c g us lab q$i$j)) (at p)
                       (pastecart (vec 0) ns_vt)) = RHS / cf`
  SUBST1_TAC THENL
   [ALL_TAC; UNDISCH_TAC `~(cf = &0)` THEN CONV_TAC REAL_FIELD] THEN
  MATCH_MP_TAC NS_PF_PHASE_FD_LINE THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `sndcart(p:real^(3,2)finite_sum) IN ns_orect c g (&2 * ns69g_r0 g) lab` ASSUME_TAC THENL
   [UNDISCH_TAC `p IN ns_Edom c g lab` THEN SIMP_TAC[ns_Edom; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`;
                `sndcart(p:real^(3,2)finite_sum)`] NS_PF_PHASE_VCOORD_VT) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `e0:real` STRIP_ASSUME_TAC) THEN
  ABBREV_TAC `x = fstcart(p:real^(3,2)finite_sum)` THEN
  ABBREV_TAC `v0 = ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum))` THEN
  ABBREV_TAC `Phi = \v. ns_pf_phase_bf
       (vector[ns_lx0 c g us lab - v * (ns_lp c g us lab * ns_d1 1 (ns_bF c (ns_lband lab)) x +
                                        ns_lpz c g us lab * ns_d1 1 (ns_bG c (ns_lband lab)) x);
               ns_lp c g us lab / x$1;
               ns_lpz c g us lab - ns_beps (ns69_h c) (ns_lband lab) * v *
               (ns_lp c g us lab * ns_d1 2 (ns_bF c (ns_lband lab)) x +
                ns_lpz c g us lab * ns_d1 2 (ns_bG c (ns_lband lab)) x)]:real^3)
       (ns_lBs c g us lab * ns_lc0 c g lab *
        sqrt(&1 + (ns_lsign lab * (us / &2 + us * v / ns_Ls c g lab)) pow 2))$i$j` THEN
  MATCH_MP_TAC HAS_REAL_DERIVATIVE_TRANSFORM_ATREAL THEN
  EXISTS_TAC `\t. (Phi:real->real) (v0 + t / cf)` THEN EXISTS_TAC `e0:real` THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [X_GEN_TAC `t:real` THEN REWRITE_TAC[REAL_SUB_RZERO] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `t:real`) THEN ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
    SUBGOAL_THEN `p + t % pastecart (vec 0) ns_vt =
                  pastecart x (sndcart(p:real^(3,2)finite_sum) + t % ns_vt)` SUBST1_TAC THENL
     [EXPAND_TAC "x" THEN
      GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [GSYM PASTECART_FST_SND] THEN
      REWRITE_TAC[GSYM PASTECART_CMUL; PASTECART_ADD; VECTOR_MUL_RZERO; VECTOR_ADD_RID];
      ALL_TAC] THEN
    EXPAND_TAC "Phi" THEN
    REWRITE_TAC[LIFT_DROP; ns_pf_phase_Bf; ns_pf_phase_mu; ns_lnorm; ns_pnormal; ns_lslope;
                FSTCART_PASTECART; SNDCART_PASTECART] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `RHS = ns_pf_phase_bfd
            (vector[ns_lx0 c g us lab - v0 * (ns_lp c g us lab * ns_d1 1 (ns_bF c (ns_lband lab)) x +
                                              ns_lpz c g us lab * ns_d1 1 (ns_bG c (ns_lband lab)) x);
                    ns_lp c g us lab / x$1;
                    ns_lpz c g us lab - ns_beps (ns69_h c) (ns_lband lab) * v0 *
                    (ns_lp c g us lab * ns_d1 2 (ns_bF c (ns_lband lab)) x +
                     ns_lpz c g us lab * ns_d1 2 (ns_bG c (ns_lband lab)) x)]:real^3)
            (vector[--(ns_lp c g us lab * ns_d1 1 (ns_bF c (ns_lband lab)) x +
                       ns_lpz c g us lab * ns_d1 1 (ns_bG c (ns_lband lab)) x);
                    &0;
                    --(ns_beps (ns69_h c) (ns_lband lab) *
                       (ns_lp c g us lab * ns_d1 2 (ns_bF c (ns_lband lab)) x +
                        ns_lpz c g us lab * ns_d1 2 (ns_bG c (ns_lband lab)) x))]:real^3)
            (ns_lBs c g us lab * ns_lc0 c g lab *
             sqrt(&1 + (ns_lsign lab * (us / &2 + us * v0 / ns_Ls c g lab)) pow 2))
            (ns_lBs c g us lab * ns_lc0 c g lab * (ns_lsign lab * (us / &2 + us * v0 / ns_Ls c g lab)) *
             (ns_lsign lab * us / ns_Ls c g lab) /
             sqrt(&1 + (ns_lsign lab * (us / &2 + us * v0 / ns_Ls c g lab)) pow 2))$i$j`
  SUBST1_TAC THENL
   [EXPAND_TAC "RHS" THEN
    REWRITE_TAC[ns_lnorm; ns_pnormal; ns_lnormd; LET_DEF; LET_END_DEF; ns_pf_phase_mu;
                ns_pf_phase_mu1; ns_lslope] THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MATCH_MP_TAC(MESON[] `!f a b net. (f has_real_derivative a) net /\ a = b
                                     ==> (f has_real_derivative b) net`) THEN
  EXISTS_TAC
   `ns_pf_phase_bfd
            (vector[ns_lx0 c g us lab - v0 * (ns_lp c g us lab * ns_d1 1 (ns_bF c (ns_lband lab)) x +
                                              ns_lpz c g us lab * ns_d1 1 (ns_bG c (ns_lband lab)) x);
                    ns_lp c g us lab / x$1;
                    ns_lpz c g us lab - ns_beps (ns69_h c) (ns_lband lab) * v0 *
                    (ns_lp c g us lab * ns_d1 2 (ns_bF c (ns_lband lab)) x +
                     ns_lpz c g us lab * ns_d1 2 (ns_bG c (ns_lband lab)) x)]:real^3)
            (vector[--(ns_lp c g us lab * ns_d1 1 (ns_bF c (ns_lband lab)) x +
                       ns_lpz c g us lab * ns_d1 1 (ns_bG c (ns_lband lab)) x);
                    &0;
                    --(ns_beps (ns69_h c) (ns_lband lab) *
                       (ns_lp c g us lab * ns_d1 2 (ns_bF c (ns_lband lab)) x +
                        ns_lpz c g us lab * ns_d1 2 (ns_bG c (ns_lband lab)) x))]:real^3)
            (ns_lBs c g us lab * ns_lc0 c g lab *
             sqrt(&1 + (ns_lsign lab * (us / &2 + us * v0 / ns_Ls c g lab)) pow 2))
            (ns_lBs c g us lab * ns_lc0 c g lab * (ns_lsign lab * (us / &2 + us * v0 / ns_Ls c g lab)) *
             (ns_lsign lab * us / ns_Ls c g lab) /
             sqrt(&1 + (ns_lsign lab * (us / &2 + us * v0 / ns_Ls c g lab)) pow 2))$i$j * inv cf` THEN
  CONJ_TAC THENL [ALL_TAC; REWRITE_TAC[real_div]] THEN
  SUBGOAL_THEN `(\t. (Phi:real->real) (v0 + t / cf)) = Phi o (\t. v0 + t / cf)` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC REAL_DIFF_CHAIN_ATREAL THEN CONJ_TAC THENL
   [MATCH_MP_TAC(MESON[] `!f a b net. (f has_real_derivative a) net /\ a = b
                                       ==> (f has_real_derivative b) net`) THEN
    EXISTS_TAC `inv cf` THEN REWRITE_TAC[] THEN
    REAL_DIFF_TAC THEN UNDISCH_TAC `~(cf = &0)` THEN CONV_TAC REAL_FIELD;
    ALL_TAC] THEN
  REWRITE_TAC[REAL_ARITH `v0 + &0 / cf = v0`] THEN EXPAND_TAC "Phi" THEN
  SUBGOAL_THEN `&0 < ns_Ls c g lab` ASSUME_TAC THENL
   [REWRITE_TAC[ns_Ls] THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
     [REAL_ARITH_TAC; MATCH_MP_TAC REAL_LT_DIV] THEN
    UNDISCH_TAC `ns_slot_system c g` THEN REWRITE_TAC[ns_slot_system] THEN STRIP_TAC THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ns_cband] THEN MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_POW_LT THEN MP_TAC NS_PF_PHASE_TG THEN REAL_ARITH_TAC;
      MATCH_MP_TAC RPOW_POS_LT THEN REWRITE_TAC[NS_PF_PHASE_BQ]];
    ALL_TAC] THEN
  MP_TAC(SPECL [`ns_lx0 c g us lab`;
                `ns_lp c g us lab * ns_d1 1 (ns_bF c (ns_lband lab)) x +
                 ns_lpz c g us lab * ns_d1 1 (ns_bG c (ns_lband lab)) x`;
                `ns_lp c g us lab / (x:real^3)$1`; `ns_lpz c g us lab`; `ns_beps (ns69_h c) (ns_lband lab)`;
                `ns_lp c g us lab * ns_d1 2 (ns_bF c (ns_lband lab)) x +
                 ns_lpz c g us lab * ns_d1 2 (ns_bG c (ns_lband lab)) x`;
                `ns_lBs c g us lab`; `ns_lc0 c g lab`; `ns_lsign lab`; `us:real`; `ns_Ls c g lab`;
                `v0:real`] NS_PF_PHASE_BF_VDERIV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`i:num`; `j:num`]) THEN
  ASM_REWRITE_TAC[]);;

print_string "NS_PF_PHASE_F15_LOADED\n";;

(* ========================================================================= *)
(* Fragment f16: part (7.10) of Lemma 7.1.  The error matrix E of the frame  *)
(* equation, the torus derivative matrix of the frame, lower bound of tau,  *)
(* product and mu1 bounds, the O(mesh) base-coefficient errors, the frame   *)
(* assembly from the reference data, and NS_PF_PHASE_PART2 (frame          *)
(* identities and bounds, uniform for large bands).                         *)
(* ========================================================================= *)

(* The error matrix E of the frame equation (7.10).                           *)
let ns_pf_phase_E = new_definition
 `ns_pf_phase_E (c:ns69ctx) (g:ns69geo) us lab (q:real^(3,2)finite_sum) =
    ns_pf_phase_Bl c g us lab q **
    (ns_Amat (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab)) (fstcart q))
             (ns_lnorm c g us lab q) (ns_lnormd c g us lab q) ** ns_pf_phase_Bf c g us lab q -
     (lambda i j. ns_cfac (ns69_h c) (ns_lband lab) *
                  ns_tdir ns_vt (\q'. lift(ns_pf_phase_Bf c g us lab q'$i$j)) q$1)) -
    (lambda i j. if i = j
                 then (if i = 1 then &1 else --(&1)) * ns_llam0 c g lab /
                      sqrt(&1 + ns_lslope c g us lab (ns_vcoord c g lab (sndcart q)) pow 2)
                 else &0):real^2^2`;;

let NS_PF_PHASE_KMAT_EQ = prove
 (`!(F0:real^3->real) G0 x.
     ns_Kmat F0 G0 x =
     ns_pf_phase_kmat (F0 x) (&2 * F0 x + x$1 * ns_d1 1 F0 x) (ns_d1 1 G0 x)`,
  REWRITE_TAC[ns_Kmat; ns_pf_phase_kmat]);;

(* The torus derivative matrix of the frame equals bfd(n, n', mu, mu1).      *)
let NS_PF_PHASE_BFD_LAMBDA = prove
 (`!(c:ns69ctx) (g:ns69geo) us lab p.
     ns69_fixed c /\ ns_slot_system c g /\ p IN ns_Edom c g lab /\
     ns_clev (ns69_h c) (ns_lband lab) <= ns_ilev (ns69_h c) (ns_lband lab)
     ==> (lambda i j. ns_cfac (ns69_h c) (ns_lband lab) *
                      ns_tdir ns_vt (\q. lift(ns_pf_phase_Bf c g us lab q$i$j)) p$1):real^2^3 =
         ns_pf_phase_bfd (ns_lnorm c g us lab p) (ns_lnormd c g us lab p)
           (ns_pf_phase_mu c g us lab p) (ns_pf_phase_mu1 c g us lab p)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  FIRST_ASSUM(ASSUME_TAC o MATCH_MP NS_PF_PHASE_BF_TDIR) THEN
  SIMP_TAC[CART_EQ; LAMBDA_BETA; DIMINDEX_2; DIMINDEX_3] THEN
  REPEAT STRIP_TAC THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[]);;

(* A lower bound for tau = n2^2 + n3^2 near B (K1, K2) with |K| = 1.          *)
let NS_PF_PHASE_TAU_LOWER = prove
 (`!a b a0 b0 d B B1.
     abs(a - a0) <= d /\ abs(b - b0) <= d /\ a0 pow 2 + b0 pow 2 = B pow 2 /\
     &0 < B1 /\ B1 <= B /\ &0 <= d /\ d <= B1 / &4
     ==> B1 pow 2 / &4 <= a pow 2 + b pow 2`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `a0 pow 2 <= &2 * a pow 2 + &2 * (a - a0) pow 2 /\
                b0 pow 2 <= &2 * b pow 2 + &2 * (b - b0) pow 2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MP_TAC(SPEC `a + (a - a0)` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `b + (b - b0)` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(a - a0) pow 2 <= d pow 2 /\ (b - b0) pow 2 <= d pow 2` STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN ASM_SIMP_TAC[REAL_ARITH `&0 <= d ==> abs d = d`];
    ALL_TAC] THEN
  SUBGOAL_THEN `d pow 2 <= (B1 / &4) pow 2 /\ B1 pow 2 <= B pow 2` STRIP_ASSUME_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_POW_LE2 THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  MP_TAC(SPEC `B1:real` REAL_LE_POW_2) THEN
  UNDISCH_TAC `d pow 2 <= (B1 / &4) pow 2` THEN REWRITE_TAC[REAL_POW_DIV] THEN
  CONV_TAC REAL_RAT_REDUCE_CONV THEN ASM_REAL_ARITH_TAC);;

(* Bounds of a product of three nonnegative factors.                          *)
let NS_PF_PHASE_PROD3_BOUNDS = prove
 (`!a b c a1 b1 c1 a2 b2 c2.
     &0 <= a1 /\ a1 <= a /\ a <= a2 /\ &0 <= b1 /\ b1 <= b /\ b <= b2 /\
     &0 <= c1 /\ c1 <= c /\ c <= c2
     ==> a1 * b1 * c1 <= a * b * c /\ a * b * c <= a2 * b2 * c2`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN CONJ_TAC THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THEN TRY(ASM_REAL_ARITH_TAC) THEN
  TRY(MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC) THEN
  MATCH_MP_TAC REAL_LE_MUL2 THEN ASM_REAL_ARITH_TAC);;

let NS_PF_PHASE_DIV_LE_SELF = prove
 (`!a w. &0 <= a /\ &1 <= w ==> a / w <= a`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&1 <= w ==> &0 < w`] THEN
  GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
  ASM_REWRITE_TAC[]);;

(* The bound |mu1| <= C / S.                                                  *)
let NS_PF_PHASE_MU1_BOUND = prove
 (`!Bs c0 s sg us Ls w B2 L2 r0 S.
     &0 < Bs /\ Bs <= B2 /\ abs c0 <= L2 /\ abs s <= &3 / &2 * us /\ abs sg = &1 /\
     &0 < us /\ &0 < r0 /\ &0 < S /\ &2 * r0 * S <= Ls /\ &1 <= w
     ==> abs(Bs * c0 * s * (sg * us / Ls) / w) <= (B2 * L2 * (&3 / &2 * us) * us / (&2 * r0)) / S`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `&0 < Ls /\ &0 < w /\ &0 < &2 * r0 * S` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < &2 * r0 * S` MP_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
      ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(Bs * c0 * s * (sg * us / Ls) / w) = (Bs * abs c0 * abs s) * ((us / Ls) / w)`
  SUBST1_TAC THENL
   [REWRITE_TAC[REAL_ABS_MUL; REAL_ABS_DIV] THEN ASM_REWRITE_TAC[REAL_MUL_LID] THEN
    ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN REWRITE_TAC[real_div] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`Bs:real`; `abs c0`; `abs s`; `&0`; `&0`; `&0`; `B2:real`; `L2:real`; `&3 / &2 * us`]
         NS_PF_PHASE_PROD3_BOUNDS) THEN
  ANTS_TAC THENL [ASM_REWRITE_TAC[REAL_ABS_POS] THEN ASM_REAL_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `(us / Ls) / w <= us / (&2 * r0 * S)` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `us / Ls` THEN CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_PHASE_DIV_LE_SELF THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC;
      REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
      CONJ_TAC THENL [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_INV2 THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  MATCH_MP_TAC REAL_LE_TRANS THEN
  EXISTS_TAC `(B2 * L2 * &3 / &2 * us) * us / (&2 * r0 * S)` THEN CONJ_TAC THENL
   [MATCH_MP_TAC REAL_LE_MUL2 THEN REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN REWRITE_TAC[REAL_ABS_POS] THEN
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]];
    MATCH_MP_TAC REAL_EQ_IMP_LE THEN
    UNDISCH_TAC `&0 < S` THEN UNDISCH_TAC `&0 < r0` THEN CONV_TAC REAL_FIELD]);;

(* The base-coefficient errors of the frame equation are O(mesh).             *)
let NS_PF_PHASE_KA_BOUND = prove
 (`!A nm mesh iS q x1 x01 FRx FRx0 Fx Fx0 GRx GRx0 C1 D.
     &0 <= A /\ &0 <= q /\ &0 < mesh /\ mesh <= iS /\ &0 <= C1 /\ &0 <= nm /\
     nm <= &12 * mesh /\ abs(x1 - x01) <= &4 * mesh /\ &0 < x01 /\ x01 <= &2 * q /\
     abs FRx <= A /\ abs(Fx - Fx0) <= A * nm /\ abs(FRx - FRx0) <= A * nm /\
     abs(GRx - GRx0) <= A * nm /\ D = C1 + &24 * A + (A + &2 * q) * (&12 * A + &4)
     ==> abs(Fx - Fx0) <= D * iS /\
         abs((&2 * Fx + x1 * FRx) - (&2 * Fx0 + x01 * FRx0)) <= D * iS /\
         abs(GRx - GRx0) <= D * iS`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `A * nm <= &12 * A * iS` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `A * &12 * mesh` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
      SUBGOAL_THEN `A * &12 * mesh <= A * &12 * iS` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
        MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
        REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(x1 * FRx - x01 * FRx0) <= (A + &2 * q) * ((&12 * A + &4) * mesh)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PHASE_ABS_MUL_DIFF_LE THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `&0 <= A * mesh` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
      ASM_REWRITE_TAC[];
      ASM_REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `A * nm` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `A * &12 * mesh` THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REWRITE_TAC[];
        SUBGOAL_THEN `&0 <= A * mesh` MP_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC]]];
    ALL_TAC] THEN
  SUBGOAL_THEN `(A + &2 * q) * ((&12 * A + &4) * mesh) <= ((A + &2 * q) * (&12 * A + &4)) * iS`
  ASSUME_TAC THENL
   [REWRITE_TAC[GSYM REAL_MUL_ASSOC] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
    CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= C1 * iS /\ &0 <= A * iS /\ &0 <= ((A + &2 * q) * (&12 * A + &4)) * iS`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= iS` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REPEAT CONJ_TAC THEN MATCH_MP_TAC REAL_LE_MUL THEN ASM_REWRITE_TAC[] THEN
    MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN ASM_REAL_ARITH_TAC);;

(* The frame of Lemma 7.1 from the reference data: identities and bounds.  *)
let NS_PF_PHASE_FRAME_ASSEMBLY = prove
 (`!M t0 m0. &0 < t0 /\ &0 <= M /\ &0 < m0
     ==> ?L. &0 <= L /\
       !P Bs s K1 K2 f0 ka0 ga0 (n:real^3) (m:real^3) f ka ga d mu mu1 lam.
         &0 < Bs /\ Bs <= M /\ abs s <= M /\ K1 pow 2 + K2 pow 2 = &1 /\
         abs f0 <= M /\ abs ka0 <= M /\ abs ga0 <= M /\
         K1 * (ka0 - &2 * f0) + K2 * ga0 = &0 /\
         t0 <= ns_pf_phase_tau n /\ t0 <= Bs pow 2 /\ &0 <= d /\ d <= &1 /\
         abs(n$1 - Bs * s) <= d /\ abs(n$2 - Bs * K1) <= d /\ abs(n$3 - Bs * K2) <= d /\
         abs(m$1) <= d /\ abs(m$2) <= d /\ abs(m$3) <= d /\
         abs(f - f0) <= d /\ abs(ka - ka0) <= d /\ abs(ga - ga0) <= d /\
         m0 <= abs mu /\ abs mu <= M /\
         mu * (&2 * f0 * K2 / (Bs * (&1 + s pow 2))) = lam /\
         mu pow 2 * (&2 * f0 * K2 / (Bs * (&1 + s pow 2))) = --(Bs * (K2 * ka0 - K1 * ga0)) /\
         abs(n$1) <= P /\ abs(n$2) <= P /\ abs(n$3) <= P
         ==> ns_pf_phase_bl n mu ** ns_pf_phase_bf n mu = mat 1 /\
             onorm(\v. ns_pf_phase_bl n mu ** v) <= &2 * &3 * (inv(&2 * t0) + P / (&2 * m0 * t0)) /\
             onorm(\v. ns_pf_phase_bf n mu ** v) <= &3 * &2 * (&2 * P pow 2 + P * P + M * P) /\
             onorm(\v. (ns_pf_phase_bl n mu **
                        (ns_Amat (ns_pf_phase_kmat f ka ga) n m ** ns_pf_phase_bf n mu -
                         ns_pf_phase_bfd n m mu mu1) -
                        (lambda i j. if i = j then (if i = 1 then &1 else --(&1)) * lam
                                     else &0):real^2^2) ** v)
               <= &2 * &2 * (L * (d + abs mu1))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MP_TAC(SPECL [`M:real`; `t0:real`; `m0:real`] NS_PF_PHASE_FRAME_ERROR) THEN
  ASM_REWRITE_TAC[] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `L:real` THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "FE")) THEN ASM_REWRITE_TAC[] THEN
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  REMOVE_THEN "FE" (MP_TAC o SPECL [`Bs:real`; `s:real`; `K1:real`; `K2:real`; `f0:real`;
    `ka0:real`; `ga0:real`; `n:real^3`; `m:real^3`; `f:real`; `ka:real`; `ga:real`; `d:real`;
    `mu:real`; `mu1:real`; `lam:real`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  REPEAT CONJ_TAC THENL
   [MATCH_MP_TAC NS_PF_PHASE_BL_BF THEN ASM_REAL_ARITH_TAC;
    MATCH_MP_TAC NS_PF_PHASE_BL_ONORM THEN ASM_REWRITE_TAC[];
    MATCH_MP_TAC NS_PF_PHASE_BF_ONORM THEN ASM_REWRITE_TAC[];
    MP_TAC(ISPECL [`ns_pf_phase_bl n mu **
                    (ns_Amat (ns_pf_phase_kmat f ka ga) n m ** ns_pf_phase_bf n mu -
                     ns_pf_phase_bfd n m mu mu1) -
                    (lambda i j. if i = j then (if i = 1 then &1 else --(&1)) * lam
                                 else &0):real^2^2`; `L * (d + abs mu1)`]
           ONORM_LE_MATRIX_COMPONENT) THEN
    REWRITE_TAC[DIMINDEX_2] THEN DISCH_THEN MATCH_MP_TAC THEN ASM_SIMP_TAC[]]);;

(* Part (7.10) of Lemma 7.1 at labels with positive representative, uniform *)
(* for large bands: the frame identities and bounds and the error E.         *)
let NS_PF_PHASE_PART2 = prove
 (`!c:ns69ctx us r0.
     ns69_fixed c /\ &0 < us /\ &0 < r0
     ==> ?C N. &0 <= C /\
           !(g:ns69geo) lab p.
             ns69g_r0 g = r0 /\ ns_slot_system c g /\ N <= ns_lband lab /\
             ns69g_x0 g lab IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) INTER ns_active c /\
             p IN ns_Ecl c g lab /\ fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
             &0 <= ns_vcoord c g lab (sndcart p) /\ ns_vcoord c g lab (sndcart p) <= ns_Ls c g lab
             ==> ns_pf_phase_Bl c g us lab p ** ns_pf_phase_Bf c g us lab p = mat 1 /\
                 onorm(\v. ns_pf_phase_Bl c g us lab p ** v) <= C /\
                 onorm(\v. ns_pf_phase_Bf c g us lab p ** v) <= C /\
                 onorm(\v. ns_pf_phase_E c g us lab p ** v) <= C / ns_bS (ns_lband lab)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_E0) THEN
  MP_TAC NS_PF_PHASE_TG THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `us:real`; `r0:real`] NS_PF_PHASE_PART1A) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C1:real` (X_CHOOSE_THEN `N1:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "P1")))) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `A:real` (X_CHOOSE_THEN `N2:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "WP"))) o MATCH_MP NS_PF_PHASE_W_POINT) THEN
  FIRST_ASSUM(X_CHOOSE_THEN `L1:real` (X_CHOOSE_THEN `L2:real` (X_CHOOSE_THEN `N3:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "LL"))))) o
    MATCH_MP NS_PF_PHASE_LABEL_LAM) THEN
  MP_TAC(SPECL [`c:ns69ctx`; `us:real`] NS_PF_PHASE_LABEL_BS) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `B1:real` (X_CHOOSE_THEN `B2:real` (X_CHOOSE_THEN `N4:num`
    (CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "LB")))))) THEN
  ABBREV_TAC `M = B2 + &3 / &2 * us + &3 * L2 + B2 * L2 * (&1 + &3 / &2 * us) + &1` THEN
  ABBREV_TAC `t0 = B1 pow 2 / &4` THEN ABBREV_TAC `m0 = B1 * L1` THEN
  SUBGOAL_THEN `&0 < t0 /\ &0 <= M /\ &0 < m0 /\ &0 <= B2 * L2 * (&1 + &3 / &2 * us)`
  STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["t0"; "M"; "m0"] THEN
    SUBGOAL_THEN `&0 <= B2 * L2 * (&1 + &3 / &2 * us)` ASSUME_TAC THENL
     [REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    REWRITE_TAC[ASSUME `&0 <= B2 * L2 * (&1 + &3 / &2 * us)`] THEN REPEAT CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LT_DIV THEN CONJ_TAC THENL
       [MATCH_MP_TAC REAL_POW_LT THEN FIRST_ASSUM ACCEPT_TAC; REAL_ARITH_TAC];
      MP_TAC(ASSUME `&0 <= B2 * L2 * (&1 + &3 / &2 * us)`) THEN
      MP_TAC(ASSUME `&0 < B1`) THEN MP_TAC(ASSUME `B1 <= B2`) THEN
      MP_TAC(ASSUME `&0 < L1`) THEN MP_TAC(ASSUME `L1 <= L2`) THEN
      MP_TAC(ASSUME `&0 < us`) THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`M:real`; `t0:real`; `m0:real`] NS_PF_PHASE_FRAME_ASSEMBLY) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `L:real` (CONJUNCTS_THEN2 ASSUME_TAC (LABEL_TAC "FE"))) THEN
  ABBREV_TAC `D = C1 + &24 * A + (A + &2 * sqrt(ns69_Xb c)) * (&12 * A + &4)` THEN
  ABBREV_TAC `M1 = B2 * L2 * (&3 / &2 * us) * us / (&2 * r0)` THEN
  ABBREV_TAC `P1 = B2 * (&1 + &3 / &2 * us) + &1` THEN
  SUBGOAL_THEN `&0 <= sqrt(ns69_Xb c)` ASSUME_TAC THENL
   [MATCH_MP_TAC SQRT_POS_LE THEN ASM_REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= D /\ &0 <= M1 /\ &1 <= P1` STRIP_ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["D"; "M1"; "P1"] THEN REPEAT CONJ_TAC THENL
     [SUBGOAL_THEN `&0 <= (A + &2 * sqrt(ns69_Xb c)) * (&12 * A + &4)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
      REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN TRY(MATCH_MP_TAC REAL_LE_DIV) THEN
      TRY CONJ_TAC THEN TRY(MATCH_MP_TAC REAL_LE_MUL) THEN TRY CONJ_TAC THEN ASM_REAL_ARITH_TAC;
      SUBGOAL_THEN `&0 <= B2 * (&1 + &3 / &2 * us)` MP_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; REAL_ARITH_TAC]];
    ALL_TAC] THEN
  ABBREV_TAC `eps0 = min (ns_pf_phase_e0 c) (min (&1) (B1 / &4) / (D + &1))` THEN
  SUBGOAL_THEN `&0 < eps0 /\ eps0 <= ns_pf_phase_e0 c /\ D * eps0 <= min (&1) (B1 / &4)`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "eps0" THEN
    SUBGOAL_THEN `&0 < min (&1) (B1 / &4)` ASSUME_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
    SUBGOAL_THEN `&0 < min (&1) (B1 / &4) / (D + &1) /\
                  D * (min (&1) (B1 / &4) / (D + &1)) <= min (&1) (B1 / &4)` STRIP_ASSUME_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LT_DIV THEN ASM_REAL_ARITH_TAC;
        SUBGOAL_THEN `D * (min (&1) (B1 / &4) / (D + &1)) =
                      min (&1) (B1 / &4) * (D / (D + &1))` SUBST1_TAC THENL
         [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_ARITH `&0 <= D ==> &0 < D + &1`] THEN REAL_ARITH_TAC];
      ALL_TAC] THEN
    REPEAT CONJ_TAC THENL
     [ASM_REAL_ARITH_TAC; REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_TRANS THEN
      EXISTS_TAC `D * (min (&1) (B1 / &4) / (D + &1))` THEN ASM_REWRITE_TAC[] THEN
      MATCH_MP_TAC REAL_LE_LMUL THEN ASM_REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(SPECL [`ns69_h c`; `eps0:real`] NS_PF_PHASE_SCALES_EV) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(X_CHOOSE_THEN `N5:num` (LABEL_TAC "SC")) THEN
  EXISTS_TAC `&2 * &3 * (inv(&2 * t0) + P1 / (&2 * m0 * t0)) +
              &3 * &2 * (&2 * P1 pow 2 + P1 * P1 + M * P1) + &2 * &2 * L * (D + M1)` THEN
  EXISTS_TAC `N1 + N2 + N3 + N4 + N5:num` THEN
  CONJ_TAC THENL
   [REPEAT(MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC) THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    TRY(MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC) THEN
    TRY(MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_LE_MUL) THEN
    TRY(MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC) THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    TRY(MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC) THEN
    TRY(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    TRY(MATCH_MP_TAC REAL_POW_LE) THEN
    (FIRST_ASSUM ACCEPT_TAC ORELSE REAL_ARITH_TAC ORELSE
     (MP_TAC(ASSUME `&1 <= P1`) THEN MP_TAC(ASSUME `&0 < t0`) THEN MP_TAC(ASSUME `&0 < m0`) THEN
      MP_TAC(ASSUME `&0 <= M`) THEN MP_TAC(ASSUME `&0 <= L`) THEN MP_TAC(ASSUME `&0 <= D`) THEN
      MP_TAC(ASSUME `&0 <= M1`) THEN REAL_ARITH_TAC));
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`g:ns69geo`; `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`] THEN
  STRIP_TAC THEN
  REMOVE_THEN "P1" (MP_TAC o SPECL [`g:ns69geo`; `lab:num#(int#int#int)#bool`; `p:real^(3,2)finite_sum`]) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN ASM_ARITH_TAC; DISCH_TAC] THEN
  REMOVE_THEN "SC" (MP_TAC o SPEC `ns_lband lab`) THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  SUBGOAL_THEN `&12 * ns_mesh (ns_lband lab) <= ns_pf_phase_e0 c` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `eps0:real` THEN CONJ_TAC THEN
    FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `fstcart(p:real^(3,2)finite_sum) IN ns_cdom (ns69_h c)` ASSUME_TAC THENL
   [UNDISCH_TAC `p IN ns_Ecl c g lab` THEN SIMP_TAC[ns_Ecl; ns_ldom; IN_ELIM_THM]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `ns69g_x0 g lab`; `fstcart(p:real^(3,2)finite_sum)`;
                `ns_lband lab`; `ns_lbox lab`] NS_PF_PHASE_BOX_GEOM) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  ABBREV_TAC `x = fstcart(p:real^(3,2)finite_sum)` THEN
  ABBREV_TAC `x0 = ns69g_x0 g lab` THEN
  ABBREV_TAC `n = ns_lband lab` THEN
  REMOVE_THEN "WP" (MP_TAC o SPEC `n:num`) THEN ANTS_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "WPP") (LABEL_TAC "WPL")) THEN
  USE_THEN "WPP" (fun th -> MP_TAC(MATCH_MP th (ASSUME `x IN ns_pf_phase_W c`))) THEN
  STRIP_TAC THEN
  USE_THEN "WPP" (fun th -> MP_TAC(MATCH_MP th (ASSUME `x0 IN ns_pf_phase_W c`))) THEN
  STRIP_TAC THEN
  USE_THEN "WPL" (fun th -> MP_TAC(MATCH_MP th (ASSUME `segment[x0:real^3,x] SUBSET ns_pf_phase_W c`))) THEN
  STRIP_TAC THEN
  SUBGOAL_THEN `x0 IN ns_active c` ASSUME_TAC THENL
   [UNDISCH_TAC `x0 IN ns_sbox (&2) n (ns_lbox lab) INTER ns_active c` THEN SIMP_TAC[IN_INTER];
    ALL_TAC] THEN
  REMOVE_THEN "LL" (MP_TAC o SPECL [`g:ns69geo`; `lab:num#(int#int#int)#bool`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  REMOVE_THEN "LB" (MP_TAC o SPECL [`g:ns69geo`; `lab:num#(int#int#int)#bool`]) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PHASE_LS) THEN
  ASM_REWRITE_TAC[] THEN ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN (ASM_REAL_ARITH_TAC ORELSE ASM_ARITH_TAC); STRIP_TAC] THEN
  SUBGOAL_THEN `&0 < ns_Ls c g lab` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_LTE_TRANS THEN EXISTS_TAC `&2 * r0 * ns_bS n` THEN ASM_REWRITE_TAC[] THEN
    REPEAT(MATCH_MP_TAC REAL_LT_MUL THEN CONJ_TAC) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`] NS_PF_PHASE_PTIL) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  MP_TAC(SPEC `lab:num#(int#int#int)#bool` NS_PF_PHASE_LSIGN) THEN STRIP_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `x0:real^3`] NS_PF_PHASE_ACTIVE_R) THEN ASM_REWRITE_TAC[] THEN
  STRIP_TAC THEN
  ABBREV_TAC `S = ns_bS n` THEN
  ABBREV_TAC `v = ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum))` THEN
  ABBREV_TAC `s = ns_lslope c g us lab v` THEN
  SUBGOAL_THEN `abs s <= &3 / &2 * us` ASSUME_TAC THENL
   [EXPAND_TAC "s" THEN REWRITE_TAC[ns_lslope; REAL_ABS_MUL] THEN ASM_REWRITE_TAC[REAL_MUL_LID] THEN
    SUBGOAL_THEN `&0 <= us * v / ns_Ls c g lab /\ us * v / ns_Ls c g lab <= us` MP_TAC THENL
     [CONJ_TAC THENL
       [MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC THENL
         [ASM_REAL_ARITH_TAC; MATCH_MP_TAC REAL_LE_DIV THEN ASM_REAL_ARITH_TAC];
        GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        CONJ_TAC THENL [ASM_REAL_ARITH_TAC; ALL_TAC] THEN
        ASM_SIMP_TAC[REAL_LE_LDIV_EQ; REAL_MUL_LID]];
      MP_TAC(ASSUME `&0 < us`) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  ABBREV_TAC `w = sqrt(&1 + s pow 2)` THEN
  SUBGOAL_THEN `&0 < w /\ w pow 2 = &1 + s pow 2 /\ &1 <= w /\ w <= &1 + &3 / &2 * us`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 < &1 + s pow 2` ASSUME_TAC THENL
     [MP_TAC(SPEC `s:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC; ALL_TAC] THEN
    EXPAND_TAC "w" THEN
    SIMP_TAC[SQRT_POS_LT; SQRT_POW_2; REAL_LT_IMP_LE; ASSUME `&0 < &1 + s pow 2`] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_RSQRT THEN MP_TAC(SPEC `s:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC;
      MATCH_MP_TAC REAL_LE_LSQRT THEN CONJ_TAC THENL
       [MP_TAC(ASSUME `&0 < us`) THEN REAL_ARITH_TAC; ALL_TAC] THEN
      SUBGOAL_THEN `s pow 2 <= (&3 / &2 * us) pow 2` MP_TAC THENL
       [REWRITE_TAC[GSYM REAL_LE_SQUARE_ABS] THEN
        MP_TAC(ASSUME `abs s <= &3 / &2 * us`) THEN MP_TAC(ASSUME `&0 < us`) THEN REAL_ARITH_TAC;
        ALL_TAC] THEN
      MP_TAC(ASSUME `&0 < us`) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  (* mu and mu1 *)
  SUBGOAL_THEN `ns_pf_phase_mu c g us lab p = ns_lBs c g us lab * ns_lc0 c g lab * w /\
                ns_pf_phase_mu1 c g us lab p =
                ns_lBs c g us lab * ns_lc0 c g lab * s * (ns_lsign lab * us / ns_Ls c g lab) / w`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_pf_phase_mu; ns_pf_phase_mu1] THEN
    REWRITE_TAC[ASSUME `ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum)) = v`;
                ASSUME `ns_lslope c g us lab v = s`; ASSUME `sqrt(&1 + s pow 2) = w`];
    ALL_TAC] THEN
  MP_TAC(SPECL [`ns_lBs c g us lab`; `abs(ns_lc0 c g lab)`; `w:real`; `B1:real`; `L1:real`; `&1`;
                `B2:real`; `L2:real`; `&1 + &3 / &2 * us`] NS_PF_PHASE_PROD3_BOUNDS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MP_TAC(ASSUME `&0 < B1`) THEN MP_TAC(ASSUME `&0 < L1`) THEN REAL_ARITH_TAC;
    STRIP_TAC] THEN
  SUBGOAL_THEN `abs(ns_pf_phase_mu c g us lab p) = ns_lBs c g us lab * abs(ns_lc0 c g lab) * w`
  ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `ns_pf_phase_mu c g us lab p = ns_lBs c g us lab * ns_lc0 c g lab * w`;
                REAL_ABS_MUL] THEN
    SUBGOAL_THEN `abs(ns_lBs c g us lab) = ns_lBs c g us lab /\ abs w = w` (fun th -> REWRITE_TAC[th]) THEN
    CONJ_TAC THEN MATCH_MP_TAC(REAL_ARITH `&0 < x ==> abs x = x`) THENL
     [MP_TAC(ASSUME `&0 < B1`) THEN MP_TAC(ASSUME `B1 <= ns_lBs c g us lab`) THEN REAL_ARITH_TAC;
      FIRST_ASSUM ACCEPT_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `m0 <= abs(ns_pf_phase_mu c g us lab p) /\ abs(ns_pf_phase_mu c g us lab p) <= M`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `abs(ns_pf_phase_mu c g us lab p) = ns_lBs c g us lab * abs(ns_lc0 c g lab) * w`] THEN
    EXPAND_TAC "m0" THEN EXPAND_TAC "M" THEN
    MP_TAC(ASSUME `B1 * L1 * &1 <= ns_lBs c g us lab * abs(ns_lc0 c g lab) * w`) THEN
    MP_TAC(ASSUME `ns_lBs c g us lab * abs(ns_lc0 c g lab) * w <= B2 * L2 * (&1 + &3 / &2 * us)`) THEN
    MP_TAC(ASSUME `&0 < B1`) THEN MP_TAC(ASSUME `B1 <= B2`) THEN MP_TAC(ASSUME `&0 < us`) THEN
    MP_TAC(ASSUME `&0 < L1`) THEN MP_TAC(ASSUME `L1 <= L2`) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_pf_phase_mu1 c g us lab p) <= M1 / S` ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `ns_pf_phase_mu1 c g us lab p =
                ns_lBs c g us lab * ns_lc0 c g lab * s * (ns_lsign lab * us / ns_Ls c g lab) / w`] THEN
    EXPAND_TAC "M1" THEN MATCH_MP_TAC NS_PF_PHASE_MU1_BOUND THEN
    REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           MP_TAC(ASSUME `&0 < B1`) THEN MP_TAC(ASSUME `B1 <= ns_lBs c g us lab`) THEN
           REAL_ARITH_TAC;
           EXPAND_TAC "S" THEN REWRITE_TAC[ns_bS] THEN MATCH_MP_TAC REAL_POW_LT THEN
           REWRITE_TAC[REAL_OF_NUM_LT] THEN ASM_ARITH_TAC];
    ALL_TAC] THEN
  (* the d-bounds *)
  SUBGOAL_THEN `&0 < S` ASSUME_TAC THENL
   [MP_TAC(ASSUME `&1 <= S`) THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_mesh n <= inv S /\ C1 / S <= D / S /\ (A * &12 * ns_mesh n) <= A * &12 * inv S`
  STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `ns_mesh n <= inv S` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `ns_mesh n * S pow 2` THEN CONJ_TAC THENL
       [GEN_REWRITE_TAC LAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC REAL_LE_LMUL THEN
        CONJ_TAC THENL [MP_TAC(ASSUME `&0 < ns_mesh n`) THEN REAL_ARITH_TAC; ALL_TAC] THEN
        MATCH_MP_TAC REAL_POW_LE_1 THEN FIRST_ASSUM ACCEPT_TAC;
        MATCH_MP_TAC REAL_EQ_IMP_LE THEN
        MP_TAC(ASSUME `ns_mesh n * S pow 3 = &1`) THEN MP_TAC(ASSUME `&0 < S`) THEN
        CONV_TAC REAL_FIELD];
      ALL_TAC] THEN
    ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
     [REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_RMUL THEN
      CONJ_TAC THENL
       [EXPAND_TAC "D" THEN MP_TAC(ASSUME `&0 <= A`) THEN MP_TAC(ASSUME `&0 <= sqrt(ns69_Xb c)`) THEN
        SPEC_TAC(`sqrt(ns69_Xb c)`, `q:real`) THEN GEN_TAC THEN REPEAT DISCH_TAC THEN
        SUBGOAL_THEN `&0 <= (A + &2 * q) * (&12 * A + &4)` MP_TAC THENL
         [MATCH_MP_TAC REAL_LE_MUL THEN ASM_REAL_ARITH_TAC; ASM_REAL_ARITH_TAC];
        MATCH_MP_TAC REAL_LE_INV THEN MP_TAC(ASSUME `&0 < S`) THEN REAL_ARITH_TAC];
      REPEAT(MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC) THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      REAL_ARITH_TAC];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_lnorm c g us lab p$1 - ns_lBs c g us lab * s) <= D / S /\
                abs(ns_lnorm c g us lab p$2 - ns_lBs c g us lab * ns_lK c g lab$1) <= D / S /\
                abs(ns_lnorm c g us lab p$3 - ns_lBs c g us lab * ns_lK c g lab$2) <= D / S /\
                abs(ns_lnormd c g us lab p$1) <= D / S /\ abs(ns_lnormd c g us lab p$2) <= D / S /\
                abs(ns_lnormd c g us lab p$3) <= D / S`
  STRIP_ASSUME_TAC THENL
   [ABBREV_TAC `dv = ns_lnorm c g us lab p -
                     ns_lBs c g us lab % vector[s; ns_lK c g lab$1; ns_lK c g lab$2]:real^3` THEN
    SUBGOAL_THEN `ns_lnorm c g us lab p$1 - ns_lBs c g us lab * s = (dv:real^3)$1 /\
                  ns_lnorm c g us lab p$2 - ns_lBs c g us lab * ns_lK c g lab$1 = dv$2 /\
                  ns_lnorm c g us lab p$3 - ns_lBs c g us lab * ns_lK c g lab$2 = dv$3`
    (fun th -> REWRITE_TAC[th]) THENL
     [EXPAND_TAC "dv" THEN REWRITE_TAC[VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT; VECTOR_3];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`dv:real^3`; `1`] COMPONENT_LE_NORM) THEN
    MP_TAC(ISPECL [`dv:real^3`; `2`] COMPONENT_LE_NORM) THEN
    MP_TAC(ISPECL [`dv:real^3`; `3`] COMPONENT_LE_NORM) THEN
    MP_TAC(ISPECL [`ns_lnormd c g us lab p`; `1`] COMPONENT_LE_NORM) THEN
    MP_TAC(ISPECL [`ns_lnormd c g us lab p`; `2`] COMPONENT_LE_NORM) THEN
    MP_TAC(ISPECL [`ns_lnormd c g us lab p`; `3`] COMPONENT_LE_NORM) THEN
    REWRITE_TAC[DIMINDEX_3] THEN CONV_TAC NUM_REDUCE_CONV THEN
    MP_TAC(ASSUME `norm(dv:real^3) + norm(ns_lnormd c g us lab p) <= C1 / S`) THEN
    MP_TAC(ASSUME `C1 / S <= D / S`) THEN
    MP_TAC(ISPEC `dv:real^3` NORM_POS_LE) THEN MP_TAC(ISPEC `ns_lnormd c g us lab p` NORM_POS_LE) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  FIRST_X_ASSUM(fun th ->
    if (try (fst(dest_var(fst(dest_forall(concl th)))) = "i" &&
            can (find_term (fun t -> t = `x0:real^3`)) (concl th) &&
            can (find_term (fun t -> t = `x:real^3`)) (concl th)) with Failure _ -> false)
    then MP_TAC(SPEC `1` th) else failwith "not lip") THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN
  FIRST_X_ASSUM(fun th ->
    if (try (fst(dest_var(fst(dest_forall(concl th)))) = "i" &&
            can (find_term (fun t -> t = `x:real^3`)) (concl th) &&
            not (can (find_term (fun t -> t = `x0:real^3`)) (concl th))) with Failure _ -> false)
    then MP_TAC(SPEC `1` th) THEN MP_TAC(SPEC `2` th) else failwith "not pt") THEN
  CONV_TAC NUM_REDUCE_CONV THEN STRIP_TAC THEN STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `1` o check (fun th -> try (fst(dest_var(fst(dest_forall(concl th)))) = "j") with Failure _ -> false)) THEN
  CONV_TAC NUM_REDUCE_CONV THEN DISCH_TAC THEN
  MP_TAC(SPECL [`A:real`; `norm(x - x0:real^3)`; `ns_mesh n`; `inv S`; `sqrt(ns69_Xb c)`;
                `(x:real^3)$1`; `(x0:real^3)$1`; `ns_d1 1 (ns_bF c n) x`; `ns_d1 1 (ns_bF c n) x0`;
                `ns_bF c n x`; `ns_bF c n x0`; `ns_d1 1 (ns_bG c n) x`; `ns_d1 1 (ns_bG c n) x0`;
                `C1:real`; `D:real`] NS_PF_PHASE_KA_BOUND) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC; MATCH_ACCEPT_TAC NORM_POS_LE;
           CONV_TAC SYM_CONV THEN FIRST_ASSUM ACCEPT_TAC];
    REWRITE_TAC[GSYM real_div] THEN STRIP_TAC] THEN
  (* constants comparisons *)
  SUBGOAL_THEN `B2 <= M /\ &3 / &2 * us <= M /\ &3 * L2 <= M /\ B2 * (&3 / &2 * us) + &1 <= P1 /\
                B2 + &1 <= P1` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `&0 <= B2 * (&3 / &2 * us)` ASSUME_TAC THENL
     [MATCH_MP_TAC REAL_LE_MUL THEN MP_TAC(ASSUME `&0 < B1`) THEN MP_TAC(ASSUME `B1 <= B2`) THEN
      MP_TAC(ASSUME `&0 < us`) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MAP_EVERY EXPAND_TAC ["M"; "P1"] THEN
    MP_TAC(ASSUME `&0 <= B2 * L2 * (&1 + &3 / &2 * us)`) THEN MP_TAC(ASSUME `&0 < B1`) THEN
    MP_TAC(ASSUME `B1 <= B2`) THEN MP_TAC(ASSUME `&0 < us`) THEN MP_TAC(ASSUME `&0 < L1`) THEN
    MP_TAC(ASSUME `L1 <= L2`) THEN MP_TAC(ASSUME `&0 <= B2 * (&3 / &2 * us)`) THEN
    REWRITE_TAC[REAL_ADD_LDISTRIB; REAL_MUL_RID] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= D / S /\ D / S <= &1 /\ D / S <= B1 / &4` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `D / S <= D * eps0` ASSUME_TAC THENL
     [REWRITE_TAC[real_div] THEN MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THEN
      FIRST_ASSUM ACCEPT_TAC;
      ALL_TAC] THEN
    SUBGOAL_THEN `&0 <= D / S` MP_TAC THENL
     [MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MP_TAC(ASSUME `&0 < S`) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ASSUME `D * eps0 <= min (&1) (B1 / &4)`) THEN MP_TAC(ASSUME `D / S <= D * eps0`) THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the representative values *)
  SUBGOAL_THEN `ns_lF0 c g lab = ns_bF c n x0 /\
                (ns_shear c n x0)$1 = (x0:real^3)$1 * ns_d1 1 (ns_bF c n) x0 /\
                (ns_shear c n x0)$2 = ns_d1 1 (ns_bG c n) x0`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ns_lF0; ns_shear; VECTOR_2] THEN
    REWRITE_TAC[ASSUME `ns_lband lab = n`; ASSUME `ns69g_x0 g lab = x0`];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < ns_lBs c g us lab /\ ns_lBs c g us lab <= M /\ abs s <= M /\
                abs(ns_bF c n x0) <= M /\
                abs(&2 * ns_bF c n x0 + (x0:real^3)$1 * ns_d1 1 (ns_bF c n) x0) <= M /\
                abs(ns_d1 1 (ns_bG c n) x0) <= M /\
                ns_lK c g lab$1 * ((&2 * ns_bF c n x0 + (x0:real^3)$1 * ns_d1 1 (ns_bF c n) x0) -
                                   &2 * ns_bF c n x0) +
                ns_lK c g lab$2 * ns_d1 1 (ns_bG c n) x0 = &0`
  STRIP_ASSUME_TAC THENL
   [MP_TAC(ASSUME `&0 < B1`) THEN MP_TAC(ASSUME `B1 <= ns_lBs c g us lab`) THEN
    MP_TAC(ASSUME `ns_lBs c g us lab <= B2`) THEN MP_TAC(ASSUME `B2 <= M`) THEN
    MP_TAC(ASSUME `abs s <= &3 / &2 * us`) THEN MP_TAC(ASSUME `&3 / &2 * us <= M`) THEN
    MP_TAC(ASSUME `L1 <= ns_lF0 c g lab`) THEN MP_TAC(ASSUME `ns_lF0 c g lab <= L2`) THEN
    MP_TAC(ASSUME `abs(ns_shear c n x0$1) <= L2`) THEN MP_TAC(ASSUME `abs(ns_shear c n x0$2) <= L2`) THEN
    MP_TAC(ASSUME `&3 * L2 <= M`) THEN MP_TAC(ASSUME `&0 < L1`) THEN
    MP_TAC(ASSUME `ns_lK c g lab$1 * ns_shear c n x0$1 + ns_lK c g lab$2 * ns_shear c n x0$2 = &0`) THEN
    REWRITE_TAC[ASSUME `ns_lF0 c g lab = ns_bF c n x0`;
                ASSUME `(ns_shear c n x0)$1 = (x0:real^3)$1 * ns_d1 1 (ns_bF c n) x0`;
                ASSUME `(ns_shear c n x0)$2 = ns_d1 1 (ns_bG c n) x0`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `t0 <= ns_pf_phase_tau (ns_lnorm c g us lab p) /\ t0 <= ns_lBs c g us lab pow 2`
  STRIP_ASSUME_TAC THENL
   [EXPAND_TAC "t0" THEN CONJ_TAC THENL
     [REWRITE_TAC[ns_pf_phase_tau] THEN MATCH_MP_TAC NS_PF_PHASE_TAU_LOWER THEN
      MAP_EVERY EXISTS_TAC [`ns_lBs c g us lab * ns_lK c g lab$1`; `ns_lBs c g us lab * ns_lK c g lab$2`;
                            `D / S`; `ns_lBs c g us lab`] THEN
      REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MP_TAC(ASSUME `ns_lK c g lab$1 pow 2 + ns_lK c g lab$2 pow 2 = &1`) THEN CONV_TAC REAL_RING;
      SUBGOAL_THEN `B1 pow 2 <= ns_lBs c g us lab pow 2` MP_TAC THENL
       [MATCH_MP_TAC REAL_POW_LE2 THEN MP_TAC(ASSUME `&0 < B1`) THEN
        MP_TAC(ASSUME `B1 <= ns_lBs c g us lab`) THEN REAL_ARITH_TAC;
        MP_TAC(SPEC `B1:real` REAL_LE_POW_2) THEN REAL_ARITH_TAC]];
    ALL_TAC] THEN
  SUBGOAL_THEN `abs(ns_lnorm c g us lab p$1) <= P1 /\ abs(ns_lnorm c g us lab p$2) <= P1 /\
                abs(ns_lnorm c g us lab p$3) <= P1` STRIP_ASSUME_TAC THENL
   [SUBGOAL_THEN `abs(ns_lBs c g us lab * s) <= B2 * (&3 / &2 * us) /\
                  abs(ns_lBs c g us lab * ns_lK c g lab$1) <= B2 /\
                  abs(ns_lBs c g us lab * ns_lK c g lab$2) <= B2` MP_TAC THENL
     [REPEAT CONJ_TAC THENL
       [MATCH_MP_TAC NS_PF_PHASE_ABS_MUL_LE THEN CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
        MP_TAC(ASSUME `&0 < B1`) THEN MP_TAC(ASSUME `B1 <= ns_lBs c g us lab`) THEN
        MP_TAC(ASSUME `ns_lBs c g us lab <= B2`) THEN REAL_ARITH_TAC;
        ALL_TAC; ALL_TAC] THEN
      GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_RID] THEN MATCH_MP_TAC NS_PF_PHASE_ABS_MUL_LE THEN
      CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
      MP_TAC(ASSUME `&0 < B1`) THEN MP_TAC(ASSUME `B1 <= ns_lBs c g us lab`) THEN
      MP_TAC(ASSUME `ns_lBs c g us lab <= B2`) THEN REAL_ARITH_TAC;
      ALL_TAC] THEN
    MP_TAC(ASSUME `abs(ns_lnorm c g us lab p$1 - ns_lBs c g us lab * s) <= D / S`) THEN
    MP_TAC(ASSUME `abs(ns_lnorm c g us lab p$2 - ns_lBs c g us lab * ns_lK c g lab$1) <= D / S`) THEN
    MP_TAC(ASSUME `abs(ns_lnorm c g us lab p$3 - ns_lBs c g us lab * ns_lK c g lab$2) <= D / S`) THEN
    MP_TAC(ASSUME `D / S <= &1`) THEN MP_TAC(ASSUME `B2 * (&3 / &2 * us) + &1 <= P1`) THEN
    MP_TAC(ASSUME `B2 + &1 <= P1`) THEN MP_TAC(ASSUME `&1 <= P1`) THEN
    MP_TAC(ASSUME `&0 < B1`) THEN MP_TAC(ASSUME `B1 <= B2`) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  (* the reference relations *)
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PHASE_LN_COMPONENTS) THEN
  REWRITE_TAC[ASSUME `ns_lband lab = n`; ASSUME `ns69g_x0 g lab = x0`] THEN STRIP_TAC THEN
  MP_TAC(SPECL [`ns_bF c n x0`; `(ns_shear c n x0)$1`; `(ns_shear c n x0)$2`;
                `norm(ns_shear c n x0)`; `ns_lN c g lab$1`; `ns_lN c g lab$2`;
                `ns_llam0 c g lab`; `ns_lc0 c g lab`; `ns_lBs c g us lab`; `w:real`; `s:real`;
                `ns_pf_phase_mu c g us lab p`] NS_PF_PHASE_REF_RELATIONS) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN
    FIRST [FIRST_ASSUM ACCEPT_TAC;
           UNDISCH_TAC `norm(ns_shear c n x0) =
                        sqrt((ns_shear c n x0)$1 pow 2 + (ns_shear c n x0)$2 pow 2)` THEN
           DISCH_THEN SUBST1_TAC THEN MATCH_MP_TAC SQRT_POW_2 THEN
           MATCH_MP_TAC REAL_LE_ADD THEN REWRITE_TAC[REAL_LE_POW_2] THEN NO_TAC;
           UNDISCH_TAC `ns_llam0 c g lab pow 2 =
                        --(&2 * ns_lF0 c g lab * ns_lN c g lab$1) *
                        (&2 * ns_lF0 c g lab * ns_lN c g lab$1 + norm(ns_shear c n x0))` THEN
           REWRITE_TAC[ASSUME `ns_lF0 c g lab = ns_bF c n x0`] THEN NO_TAC;
           UNDISCH_TAC `~(ns_lF0 c g lab * ns_lN c g lab$1 = &0)` THEN
           REWRITE_TAC[ASSUME `ns_lF0 c g lab = ns_bF c n x0`] THEN NO_TAC;
           REWRITE_TAC[ns_lc0; ASSUME `ns_lF0 c g lab = ns_bF c n x0`] THEN NO_TAC;
           MP_TAC(ASSUME `&0 < ns_lBs c g us lab`) THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "R1") (LABEL_TAC "R2")) THEN
  SUBGOAL_THEN
   `ns_pf_phase_mu c g us lab p *
    (&2 * ns_bF c n x0 * ns_lK c g lab$2 / (ns_lBs c g us lab * (&1 + s pow 2))) =
    ns_llam0 c g lab / w /\
    ns_pf_phase_mu c g us lab p pow 2 *
    (&2 * ns_bF c n x0 * ns_lK c g lab$2 / (ns_lBs c g us lab * (&1 + s pow 2))) =
    --(ns_lBs c g us lab *
       (ns_lK c g lab$2 * (&2 * ns_bF c n x0 + (x0:real^3)$1 * ns_d1 1 (ns_bF c n) x0) -
        ns_lK c g lab$1 * ns_d1 1 (ns_bG c n) x0))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[ASSUME `ns_lK c g lab$2 = ns_lN c g lab$1`;
                ASSUME `ns_lK c g lab$1 = --(ns_lN c g lab$2)`] THEN
    CONJ_TAC THENL [USE_THEN "R1" ACCEPT_TAC; ALL_TAC] THEN
    USE_THEN "R2" MP_TAC THEN
    REWRITE_TAC[ASSUME `(ns_shear c n x0)$1 = (x0:real^3)$1 * ns_d1 1 (ns_bF c n) x0`;
                ASSUME `(ns_shear c n x0)$2 = ns_d1 1 (ns_bG c n) x0`] THEN
    REAL_ARITH_TAC;
    ALL_TAC] THEN
  REMOVE_THEN "FE" (MP_TAC o SPECL [`P1:real`; `ns_lBs c g us lab`; `s:real`; `ns_lK c g lab$1`;
    `ns_lK c g lab$2`; `ns_bF c n x0`;
    `&2 * ns_bF c n x0 + (x0:real^3)$1 * ns_d1 1 (ns_bF c n) x0`; `ns_d1 1 (ns_bG c n) x0`;
    `ns_lnorm c g us lab p`; `ns_lnormd c g us lab p`; `ns_bF c n x`;
    `&2 * ns_bF c n x + (x:real^3)$1 * ns_d1 1 (ns_bF c n) x`; `ns_d1 1 (ns_bG c n) x`;
    `D / S`; `ns_pf_phase_mu c g us lab p`; `ns_pf_phase_mu1 c g us lab p`;
    `ns_llam0 c g lab / w`]) THEN
  ANTS_TAC THENL [REPEAT CONJ_TAC THEN FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "E1") (CONJUNCTS_THEN2 (LABEL_TAC "E2")
    (CONJUNCTS_THEN2 (LABEL_TAC "E3") (LABEL_TAC "E4")))) THEN
  SUBGOAL_THEN `p IN ns_Edom c g lab` ASSUME_TAC THENL
   [MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `lab:num#(int#int#int)#bool`] NS_PF_PHASE_ECL_EDOM) THEN
    ASM_REWRITE_TAC[SUBSET] THEN DISCH_THEN MATCH_MP_TAC THEN FIRST_ASSUM ACCEPT_TAC;
    ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `us:real`; `lab:num#(int#int#int)#bool`;
                `p:real^(3,2)finite_sum`] NS_PF_PHASE_BFD_LAMBDA) THEN
  ANTS_TAC THENL
   [REPEAT CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MATCH_MP_TAC NS_PF_PHASE_CLEV_LE THEN
    REWRITE_TAC[ASSUME `ns_lband lab = n`] THEN
    MP_TAC(ASSUME `&0 < ns69_h c`) THEN MP_TAC(ASSUME `ns69_h c < &1 / &100`) THEN
    REWRITE_TAC[ASSUME `6 <= n`] THEN REAL_ARITH_TAC;
    DISCH_TAC] THEN
  SUBGOAL_THEN
   `ns_pf_phase_E c g us lab p =
    ns_pf_phase_bl (ns_lnorm c g us lab p) (ns_pf_phase_mu c g us lab p) **
    (ns_Amat (ns_pf_phase_kmat (ns_bF c n x) (&2 * ns_bF c n x + (x:real^3)$1 * ns_d1 1 (ns_bF c n) x)
                                (ns_d1 1 (ns_bG c n) x))
             (ns_lnorm c g us lab p) (ns_lnormd c g us lab p) **
     ns_pf_phase_bf (ns_lnorm c g us lab p) (ns_pf_phase_mu c g us lab p) -
     ns_pf_phase_bfd (ns_lnorm c g us lab p) (ns_lnormd c g us lab p)
       (ns_pf_phase_mu c g us lab p) (ns_pf_phase_mu1 c g us lab p)) -
    (lambda i j. if i = j then (if i = 1 then &1 else --(&1)) * ns_llam0 c g lab / w
                 else &0):real^2^2`
  SUBST1_TAC THENL
   [REWRITE_TAC[ns_pf_phase_E] THEN
    FIRST_X_ASSUM(SUBST1_TAC o check (fun th -> try (is_eq(concl th) &&
      can (find_term (fun t -> is_const t && fst(dest_const t) = "ns_tdir")) (lhs(concl th))) with Failure _ -> false)) THEN
    REWRITE_TAC[ns_pf_phase_Bl; ns_pf_phase_Bf; NS_PF_PHASE_KMAT_EQ] THEN
    REWRITE_TAC[ASSUME `fstcart(p:real^(3,2)finite_sum) = x`; ASSUME `ns_lband lab = n`;
                ASSUME `ns_vcoord c g lab (sndcart(p:real^(3,2)finite_sum)) = v`;
                ASSUME `ns_lslope c g us lab v = s`; ASSUME `sqrt(&1 + s pow 2) = w`];
    ALL_TAC] THEN
  REWRITE_TAC[ns_pf_phase_Bl; ns_pf_phase_Bf] THEN
  SUBGOAL_THEN `&0 <= &2 * &3 * (inv(&2 * t0) + P1 / (&2 * m0 * t0)) /\
                &0 <= &3 * &2 * (&2 * P1 pow 2 + P1 * P1 + M * P1) /\
                &0 <= &2 * &2 * L * (D + M1)` STRIP_ASSUME_TAC THENL
   [REPEAT CONJ_TAC THEN REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    TRY(MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC) THEN
    TRY(MATCH_MP_TAC REAL_LE_ADD THEN CONJ_TAC) THEN
    TRY(MATCH_MP_TAC REAL_LE_INV THEN MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    TRY(MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC) THEN
    REPEAT(MATCH_MP_TAC REAL_LE_MUL THEN CONJ_TAC) THEN
    TRY(MATCH_MP_TAC REAL_POW_LE) THEN
    MP_TAC(ASSUME `&1 <= P1`) THEN MP_TAC(ASSUME `&0 < t0`) THEN MP_TAC(ASSUME `&0 < m0`) THEN
    MP_TAC(ASSUME `&0 <= M`) THEN MP_TAC(ASSUME `&0 <= L`) THEN MP_TAC(ASSUME `&0 <= D`) THEN
    MP_TAC(ASSUME `&0 <= M1`) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  REPEAT CONJ_TAC THENL
   [USE_THEN "E1" ACCEPT_TAC;
    USE_THEN "E2" MP_TAC THEN
    MP_TAC(ASSUME `&0 <= &3 * &2 * (&2 * P1 pow 2 + P1 * P1 + M * P1)`) THEN
    MP_TAC(ASSUME `&0 <= &2 * &2 * L * (D + M1)`) THEN REAL_ARITH_TAC;
    USE_THEN "E3" MP_TAC THEN
    MP_TAC(ASSUME `&0 <= &2 * &3 * (inv(&2 * t0) + P1 / (&2 * m0 * t0))`) THEN
    MP_TAC(ASSUME `&0 <= &2 * &2 * L * (D + M1)`) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  USE_THEN "E4" MP_TAC THEN
  SUBGOAL_THEN `L * (D / S + abs(ns_pf_phase_mu1 c g us lab p)) <= L * (D + M1) / S` MP_TAC THENL
   [MATCH_MP_TAC REAL_LE_TRANS THEN EXISTS_TAC `L * (D / S + M1 / S)` THEN CONJ_TAC THENL
     [MATCH_MP_TAC REAL_LE_LMUL THEN CONJ_TAC THENL [FIRST_ASSUM ACCEPT_TAC; ALL_TAC] THEN
      MP_TAC(ASSUME `abs(ns_pf_phase_mu1 c g us lab p) <= M1 / S`) THEN REAL_ARITH_TAC;
      REWRITE_TAC[real_div] THEN REAL_ARITH_TAC];
    ALL_TAC] THEN
  MP_TAC(ASSUME `&0 <= &2 * &3 * (inv(&2 * t0) + P1 / (&2 * m0 * t0))`) THEN
  MP_TAC(ASSUME `&0 <= &3 * &2 * (&2 * P1 pow 2 + P1 * P1 + M * P1)`) THEN
  MP_TAC(ASSUME `&0 < S`) THEN
  SPEC_TAC(`&2 * &3 * (inv(&2 * t0) + P1 / (&2 * m0 * t0))`, `X1:real`) THEN
  SPEC_TAC(`&3 * &2 * (&2 * P1 pow 2 + P1 * P1 + M * P1)`, `X2:real`) THEN
  REPEAT GEN_TAC THEN REPEAT DISCH_TAC THEN
  SUBGOAL_THEN `(X1 + X2 + &2 * &2 * L * (D + M1)) / S = X1 / S + X2 / S + &2 * &2 * (L * (D + M1) / S)`
  SUBST1_TAC THENL [REWRITE_TAC[real_div] THEN REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `&0 <= X1 / S /\ &0 <= X2 / S` MP_TAC THENL
   [CONJ_TAC THEN MATCH_MP_TAC REAL_LE_DIV THEN CONJ_TAC THEN TRY(FIRST_ASSUM ACCEPT_TAC) THEN
    MP_TAC(ASSUME `&0 < S`) THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  UNDISCH_TAC `L * (D / S + abs(ns_pf_phase_mu1 c g us lab p)) <= L * (D + M1) / S` THEN
  FIRST_X_ASSUM(MP_TAC o check (fun th -> try (fst(dest_const(fst(strip_comb(lhand(concl th))))) = "onorm") with Failure _ -> false)) THEN
  REAL_ARITH_TAC);;

print_string "NS_PF_PHASE_F16_LOADED\n";;

(* ========================================================================= *)
(* Fragment f17: the second conjunct of NS_LEMMA_7_1 (moving frames) and    *)
(* NS_LEMMA_7_1 itself.                                                      *)
(* ========================================================================= *)

(* The second conjunct of NS_LEMMA_7_1: the moving frame (7.10).         *)
let NS_PF_PHASE_L71_C2 = prove
 (`!(c:ns69ctx) (g:ns69geo) us.
    ns69_setup c g us
    ==> ns_eventually_g g
          (\g'. ?C. !lab. lab IN ns_labels c g'
             ==> ?(Bf:real^(3,2)finite_sum->real^2^3) (Bl:real^(3,2)finite_sum->real^3^2)
                  (E:real^(3,2)finite_sum->real^2^2).
                   !p. p IN ns_Ecl c g' lab /\ fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
                       &0 <= ns_vcoord c g' lab (sndcart p) /\
                       ns_vcoord c g' lab (sndcart p) <= ns_Ls c g' lab
                       ==> transp(Bf p) ** ns_lnorm c g' us lab p = vec 0 /\
                           Bl p ** Bf p = mat 1 /\ onorm(\v. Bl p ** v) <= C /\
                           Bl p ** (ns_Amat (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab))
                                                     (fstcart p))
                                            (ns_lnorm c g' us lab p) (ns_lnormd c g' us lab p) ** Bf p -
                                    (lambda i j. ns_cfac (ns69_h c) (ns_lband lab) *
                                                 ns_tdir ns_vt (\q. lift(Bf q$i$j)) p$1)) =
                           (lambda i j. if i = j
                                        then (if i = 1 then &1 else --(&1)) *
                                             ns_llam0 c g' lab /
                                             sqrt(&1 + ns_lslope c g' us lab
                                                         (ns_vcoord c g' lab (sndcart p)) pow 2)
                                        else &0) + E p /\
                           onorm(\v. E p ** v) <= C / ns_bS (ns_lband lab))`,
  REPEAT GEN_TAC THEN REWRITE_TAC[ns69_setup] THEN STRIP_TAC THEN
  FIRST_ASSUM(STRIP_ASSUME_TAC o MATCH_MP NS_PF_PHASE_FIXED_BASICS) THEN
  SUBGOAL_THEN `&0 < ns69g_r0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_slot_system c g` THEN SIMP_TAC[ns_slot_system]; ALL_TAC] THEN
  SUBGOAL_THEN `4 <= ns69g_n0 g` ASSUME_TAC THENL
   [UNDISCH_TAC `ns_geo_base c g` THEN SIMP_TAC[ns_geo_base]; ALL_TAC] THEN
  MP_TAC(SPECL [`c:ns69ctx`; `us:real`; `ns69g_r0 g`] NS_PF_PHASE_PART2) THEN
  ASM_REWRITE_TAC[] THEN
  DISCH_THEN(X_CHOOSE_THEN `C:real` (X_CHOOSE_THEN `N:num` (CONJUNCTS_THEN2 ASSUME_TAC
    (LABEL_TAC "A")))) THEN
  REWRITE_TAC[ns_eventually_g] THEN EXISTS_TAC `N + ns69g_n0 g` THEN
  X_GEN_TAC `n1:num` THEN DISCH_TAC THEN
  EXISTS_TAC `C:real` THEN X_GEN_TAC `lab:num#(int#int#int)#bool` THEN DISCH_TAC THEN
  MP_TAC(SPECL [`c:ns69ctx`; `g:ns69geo`; `n1:num`; `lab:num#(int#int#int)#bool`]
         NS_PF_PHASE_LABELS_WITH_N0) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN
  SUBGOAL_THEN `lab IN ns_labels c g` ASSUME_TAC THENL
   [FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns69g_x0 g lab IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) INTER ns_active c`
  ASSUME_TAC THENL
   [UNDISCH_TAC `ns_geo_base c g` THEN REWRITE_TAC[ns_geo_base] THEN
    DISCH_THEN(fun th -> MATCH_MP_TAC(CONJUNCT1(CONJUNCT2(CONJUNCT2(CONJUNCT2 th))))) THEN
    ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN `ns_slot_system c (ns69g_with_n0 g n1)` ASSUME_TAC THENL
   [MATCH_MP_TAC NS_PF_PHASE_SLOT_WITH_N0 THEN ASM_REWRITE_TAC[] THEN ASM_ARITH_TAC; ALL_TAC] THEN
  MAP_EVERY EXISTS_TAC [`ns_pf_phase_Bf c (ns69g_with_n0 g n1) us lab`;
                        `ns_pf_phase_Bl c (ns69g_with_n0 g n1) us lab`;
                        `ns_pf_phase_E c (ns69g_with_n0 g n1) us lab`] THEN
  X_GEN_TAC `p:real^(3,2)finite_sum` THEN STRIP_TAC THEN
  REMOVE_THEN "A" (MP_TAC o SPECL [`ns69g_with_n0 g n1`; `lab:num#(int#int#int)#bool`;
                                    `p:real^(3,2)finite_sum`]) THEN
  ASM_REWRITE_TAC[NS_PF_PHASE_WITH_N0] THEN
  ANTS_TAC THENL [ASM_ARITH_TAC; STRIP_TAC] THEN
  ASM_REWRITE_TAC[] THEN CONJ_TAC THENL
   [REWRITE_TAC[ns_pf_phase_Bf; NS_PF_PHASE_BF_ORTH]; ALL_TAC] THEN
  REWRITE_TAC[ns_pf_phase_E; MATRIX_SUB_ADD2]);;

(* Lemma 7.1 of the paper.                                                   *)
let NS_LEMMA_7_1 = prove
 (`(!(c:ns69ctx) (g:ns69geo) us.
    ns69_setup c g us
    ==> ns_eventually_g g
          (\g'. ?C. !lab. lab IN ns_labels c g'
             ==> integer(ns_kfreq (ns69_h c) (ns_lband lab) * ns_lp c g' us lab) /\
                 ~(ns_lp c g' us lab = &0) /\
                 (!p. p IN ns_Ecl c g' lab /\ fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
                      &0 <= ns_vcoord c g' lab (sndcart p) /\
                      ns_vcoord c g' lab (sndcart p) <= ns_Ls c g' lab
                      ==> norm(ns_lnorm c g' us lab p -
                               ns_lBs c g' us lab %
                               vector[ns_lslope c g' us lab (ns_vcoord c g' lab (sndcart p));
                                      ns_lK c g' lab$1; ns_lK c g' lab$2]) +
                          norm(ns_lnormd c g' us lab p)
                          <= C / ns_bS (ns_lband lab) /\
                          abs(ns_ldamp c g' us lab p -
                              ns_beps (ns69_h c) (ns_lband lab) * ns_kfreq (ns69_h c) (ns_lband lab) pow 2 *
                              ns_lBs c g' us lab pow 2 *
                              (&1 + ns_lslope c g' us lab (ns_vcoord c g' lab (sndcart p)) pow 2))
                          <= C / ns_bS (ns_lband lab)))) /\
 (!(c:ns69ctx) (g:ns69geo) us.
    ns69_setup c g us
    ==> ns_eventually_g g
          (\g'. ?C. !lab. lab IN ns_labels c g'
             ==> ?(Bf:real^(3,2)finite_sum->real^2^3) (Bl:real^(3,2)finite_sum->real^3^2)
                  (E:real^(3,2)finite_sum->real^2^2).
                   !p. p IN ns_Ecl c g' lab /\ fstcart p IN ns_sbox (&2) (ns_lband lab) (ns_lbox lab) /\
                       &0 <= ns_vcoord c g' lab (sndcart p) /\
                       ns_vcoord c g' lab (sndcart p) <= ns_Ls c g' lab
                       ==> transp(Bf p) ** ns_lnorm c g' us lab p = vec 0 /\
                           Bl p ** Bf p = mat 1 /\ onorm(\v. Bl p ** v) <= C /\
                           Bl p ** (ns_Amat (ns_Kmat (ns_bF c (ns_lband lab)) (ns_bG c (ns_lband lab))
                                                     (fstcart p))
                                            (ns_lnorm c g' us lab p) (ns_lnormd c g' us lab p) ** Bf p -
                                    (lambda i j. ns_cfac (ns69_h c) (ns_lband lab) *
                                                 ns_tdir ns_vt (\q. lift(Bf q$i$j)) p$1)) =
                           (lambda i j. if i = j
                                        then (if i = 1 then &1 else --(&1)) *
                                             ns_llam0 c g' lab /
                                             sqrt(&1 + ns_lslope c g' us lab
                                                         (ns_vcoord c g' lab (sndcart p)) pow 2)
                                        else &0) + E p /\
                           onorm(\v. E p ** v) <= C / ns_bS (ns_lband lab)))`,
  REWRITE_TAC[NS_PF_PHASE_L71_C1; NS_PF_PHASE_L71_C2]);;

print_string "NS_PF_PHASE_F17_LOADED\n";;

