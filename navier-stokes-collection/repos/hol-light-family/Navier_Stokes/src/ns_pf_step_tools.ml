(* ========================================================================= *)
(* File ns_pf_step_tools.ml: shared tools of the cycle steps:                *)
(*   NS_PF_TOOLS_AXI_MEAN     rotation-equivariant fields equal their mean;  *)
(*   NS_PF_TOOLS_GRES_EQUIV   the graph residual is rotation equivariant;    *)
(*   NS_PF_TOOLS_AMEAN_FLAT   angular means of flat fields are flat;         *)
(* and, in ns_pf_step_meanup.ml, which builds on them,                       *)
(*   NS_PF_TOOLS_MEAN_UPDATE_R  the (R) update of a mean update.             *)
(*                                                                           *)
(* Fragment f0: rotations about the axis and the angular mean of            *)
(* equivariant fields.                                                       *)
(* ========================================================================= *)

needs "src/ns_pf_cycle_core.ml";;

prioritize_real();;

type_invention_error := true;;

let NS_PF_TOOLS_COS_SIN = prove
 (`!t. cos t pow 2 + sin t pow 2 = &1`,
  MESON_TAC[SIN_CIRCLE; REAL_ADD_SYM]);;

let NS_PF_TOOLS_ROT_FST = prove
 (`!cc ss (z:real^(3,1)finite_sum). fstcart(ns_rot cc ss z) = ns_rot3 cc ss (fstcart z)`,
  REWRITE_TAC[ns_rot; ns_rot3; FSTCART_PASTECART]);;

let NS_PF_TOOLS_ROT_SND = prove
 (`!cc ss (z:real^(3,1)finite_sum). sndcart(ns_rot cc ss z) = sndcart z`,
  REWRITE_TAC[ns_rot; SNDCART_PASTECART]);;

(* The cylindrical components are rotation invariant.                       *)
let NS_PF_TOOLS_CYLC_ROT3 = prove
 (`!cc ss (x:real^3) (v:real^3).
     cc pow 2 + ss pow 2 = &1 ==> ns_cylc (ns_rot3 cc ss x) (ns_rot3 cc ss v) = ns_cylc x v`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(ns_rot3 cc ss x)$1 pow 2 + (ns_rot3 cc ss x)$2 pow 2 = (x:real^3)$1 pow 2 + x$2 pow 2`
  ASSUME_TAC THENL
   [REWRITE_TAC[ns_rot3; VECTOR_3] THEN UNDISCH_TAC `cc pow 2 + ss pow 2 = &1` THEN CONV_TAC REAL_RING;
    ALL_TAC] THEN
  REWRITE_TAC[ns_cylc; ns_er; ns_eth] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_rot3; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; DOT_3; VECTOR_MUL_COMPONENT] THEN
  UNDISCH_TAC `cc pow 2 + ss pow 2 = &1` THEN CONV_TAC REAL_RING);;

(* Completeness of the cylindrical frame off the axis.                       *)
let NS_PF_TOOLS_CYL2CART_CYLC = prove
 (`!(x:real^3) (v:real^3). &0 < x$1 pow 2 + x$2 pow 2 ==> ns_cyl2cart x (ns_cylc x v) = v`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `inv(sqrt((x:real^3)$1 pow 2 + x$2 pow 2)) pow 2 * (x$1 pow 2 + x$2 pow 2) = &1` MP_TAC THENL
   [REWRITE_TAC[REAL_POW_INV] THEN ASM_SIMP_TAC[SQRT_POW_2; REAL_LT_IMP_LE] THEN
    MATCH_MP_TAC REAL_MUL_LINV THEN ASM_SIMP_TAC[REAL_LT_IMP_NZ];
    ALL_TAC] THEN
  REWRITE_TAC[ns_cylc; ns_cyl2cart; ns_er; ns_eth; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3;
              DOT_3; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN CONV_TAC REAL_RING);;

(* On the axis the frame degenerates to the axial direction.                *)
let NS_PF_TOOLS_CYL2CART_CYLC_AXIS = prove
 (`!(x:real^3) (v:real^3).
     x$1 pow 2 + x$2 pow 2 = &0 ==> ns_cyl2cart x (ns_cylc x v) = (v$3) % basis 3`,
  REPEAT STRIP_TAC THEN
  ASM_REWRITE_TAC[ns_cylc; ns_cyl2cart; ns_er; ns_eth; SQRT_0; REAL_INV_0; VECTOR_MUL_LZERO;
                  VECTOR_3; VECTOR_MUL_RZERO; VECTOR_ADD_LID]);;

(* A vector fixed by the quarter turn has no horizontal part.               *)
let NS_PF_TOOLS_ROT3_QUARTER = prove
 (`!v:real^3. ns_rot3 (&0) (&1) v = v ==> v = (v$3) % basis 3`,
  GEN_TAC THEN REWRITE_TAC[ns_rot3; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_MUL_COMPONENT] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN REAL_ARITH_TAC);;

(* NS_PF_TOOLS_AXI_MEAN: a rotation-equivariant lifted field equals its      *)
(* angular mean.                                                             *)
let NS_PF_TOOLS_AXI_MEAN = prove
 (`!(V:real^(3,1)finite_sum->real^2->real^3).
    (!cc ss z y. cc pow 2 + ss pow 2 = &1 ==> V (ns_rot cc ss z) y = ns_rot3 cc ss (V z y))
    ==> !z y. ns_amean V z y = V z y`,
  GEN_TAC THEN DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`z:real^(3,1)finite_sum`; `y:real^2`] THEN
  REWRITE_TAC[ns_amean] THEN
  SUBGOAL_THEN
   `!s:real^1. ns_cylc (fstcart (ns_rot (cos(drop s)) (sin(drop s)) z))
                       ((V:real^(3,1)finite_sum->real^2->real^3) (ns_rot (cos(drop s)) (sin(drop s)) z) y) =
               ns_cylc (fstcart z) (V z y)`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN ASM_SIMP_TAC[NS_PF_TOOLS_COS_SIN; NS_PF_TOOLS_ROT_FST; NS_PF_TOOLS_CYLC_ROT3];
    ALL_TAC] THEN
  SUBGOAL_THEN `&0 < &2 * pi` ASSUME_TAC THENL [MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[INTEGRAL_CONST] THEN
  SUBGOAL_THEN `content(interval[lift(&0),lift(&2 * pi)]) = &2 * pi` SUBST1_TAC THENL
   [SIMP_TAC[CONTENT_1; LIFT_DROP; REAL_LE_MUL; REAL_POS; PI_POS_LE] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[VECTOR_MUL_ASSOC; REAL_MUL_LINV; REAL_LT_IMP_NZ; VECTOR_MUL_LID] THEN
  ASM_CASES_TAC `&0 < (fstcart (z:real^(3,1)finite_sum))$1 pow 2 + (fstcart z)$2 pow 2` THENL
   [ASM_SIMP_TAC[NS_PF_TOOLS_CYL2CART_CYLC]; ALL_TAC] THEN
  SUBGOAL_THEN `(fstcart (z:real^(3,1)finite_sum))$1 pow 2 + (fstcart z)$2 pow 2 = &0` ASSUME_TAC THENL
   [MP_TAC(SPEC `(fstcart (z:real^(3,1)finite_sum))$1` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `(fstcart (z:real^(3,1)finite_sum))$2` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_TOOLS_CYL2CART_CYLC_AXIS] THEN CONV_TAC SYM_CONV THEN
  MATCH_MP_TAC NS_PF_TOOLS_ROT3_QUARTER THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`&0`; `&1`; `z:real^(3,1)finite_sum`; `y:real^2`]) THEN
  ANTS_TAC THENL [REAL_ARITH_TAC; ALL_TAC] THEN
  SUBGOAL_THEN `ns_rot (&0) (&1) (z:real^(3,1)finite_sum) = z` (fun th -> REWRITE_TAC[th]) THENL
   [UNDISCH_TAC `(fstcart (z:real^(3,1)finite_sum))$1 pow 2 + (fstcart z)$2 pow 2 = &0` THEN
    DISCH_THEN(fun th -> MP_TAC(MATCH_MP (REAL_ARITH `a pow 2 + b pow 2 = &0 /\ &0 <= a pow 2 /\ &0 <= b pow 2
                                                      ==> a pow 2 = &0 /\ b pow 2 = &0`)
                                  (CONJ th (CONJ (SPEC `(fstcart (z:real^(3,1)finite_sum))$1` REAL_LE_POW_2)
                                                 (SPEC `(fstcart (z:real^(3,1)finite_sum))$2` REAL_LE_POW_2))))) THEN
    REWRITE_TAC[REAL_POW_EQ_0; ARITH] THEN STRIP_TAC THEN
    REWRITE_TAC[ns_rot] THEN GEN_REWRITE_TAC RAND_CONV [GSYM PASTECART_FST_SND] THEN
    AP_THM_TAC THEN AP_TERM_TAC THEN
    ASM_REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN REAL_ARITH_TAC;
    MESON_TAC[]]);;

(* ========================================================================= *)
(* Fragment f1: graph partials of a rotated field (chain rule through the   *)
(* rotation of the point, with the phase gradient rotating along).           *)
(* ========================================================================= *)

let NS_PF_TOOLS_BASIS31 = prove
 (`fstcart(basis 1:real^(3,1)finite_sum) = basis 1 /\
   fstcart(basis 2:real^(3,1)finite_sum) = basis 2 /\
   fstcart(basis 3:real^(3,1)finite_sum) = basis 3 /\
   fstcart(basis 4:real^(3,1)finite_sum) = vec 0 /\
   sndcart(basis 1:real^(3,1)finite_sum) = vec 0 /\
   sndcart(basis 2:real^(3,1)finite_sum) = vec 0 /\
   sndcart(basis 3:real^(3,1)finite_sum) = vec 0 /\
   sndcart(basis 4:real^(3,1)finite_sum) = basis 1`,
  REWRITE_TAC[CART_EQ; DIMINDEX_3; DIMINDEX_1; FORALL_3; FORALL_1] THEN
  SIMP_TAC[fstcart; sndcart; LAMBDA_BETA; DIMINDEX_3; DIMINDEX_1; ARITH; BASIS_COMPONENT;
           DIMINDEX_FINITE_SUM; VEC_COMPONENT]);;

let NS_PF_TOOLS_ROT_BASIS = prove
 (`!cc ss. ns_rot cc ss (basis 1:real^(3,1)finite_sum) = cc % basis 1 + ss % basis 2 /\
           ns_rot cc ss (basis 2:real^(3,1)finite_sum) = --ss % basis 1 + cc % basis 2 /\
           ns_rot cc ss (basis 3:real^(3,1)finite_sum) = basis 3 /\
           ns_rot cc ss (basis 4:real^(3,1)finite_sum) = basis 4`,
  REPEAT GEN_TAC THEN ONCE_REWRITE_TAC[PASTECART_EQ] THEN
  REWRITE_TAC[NS_PF_TOOLS_ROT_FST; NS_PF_TOOLS_ROT_SND; FSTCART_ADD; FSTCART_CMUL; SNDCART_ADD;
              SNDCART_CMUL; NS_PF_TOOLS_BASIS31; VECTOR_MUL_RZERO; VECTOR_ADD_RID] THEN
  REWRITE_TAC[ns_rot3; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT; VEC_COMPONENT] THEN
  SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN REAL_ARITH_TAC);;

(* The phase gradient of the rotated point.                                  *)
let NS_PF_TOOLS_YGRAD_ROT = prove
 (`!h cc ss (z:real^(3,1)finite_sum).
     cc pow 2 + ss pow 2 = &1
     ==> ns_ygrad h 1 z = cc % ns_ygrad h 1 (ns_rot cc ss z) + ss % ns_ygrad h 2 (ns_rot cc ss z) /\
         ns_ygrad h 2 z = --ss % ns_ygrad h 1 (ns_rot cc ss z) + cc % ns_ygrad h 2 (ns_rot cc ss z) /\
         ns_ygrad h 3 (ns_rot cc ss z) = ns_ygrad h 3 z /\
         ns_ygrad h 4 (ns_rot cc ss z) = ns_ygrad h 4 z`,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC[ns_ygrad; NS_PF_CORE_RR2_ROT; ARITH] THEN
  REWRITE_TAC[NS_PF_TOOLS_ROT_FST; ns_rot3; VECTOR_3; VECTOR_MUL_ASSOC; GSYM VECTOR_ADD_RDISTRIB] THEN
  AP_THM_TAC THEN AP_TERM_TAC THEN REWRITE_TAC[real_div] THEN
  UNDISCH_TAC `cc pow 2 + ss pow 2 = &1` THEN CONV_TAC REAL_RING);;

let NS_PF_TOOLS_RT_LINEAR = prove
 (`!cc ss. linear (\w:real^((3,1)finite_sum,2)finite_sum.
                     pastecart (ns_rot cc ss (fstcart w)) (sndcart w))`,
  REPEAT GEN_TAC THEN MATCH_MP_TAC LINEAR_PASTECART THEN REWRITE_TAC[LINEAR_SNDCART; ETA_AX] THEN
  SUBGOAL_THEN `(\w:real^((3,1)finite_sum,2)finite_sum. ns_rot cc ss (fstcart w)) = ns_rot cc ss o fstcart`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  MATCH_MP_TAC LINEAR_COMPOSE THEN REWRITE_TAC[LINEAR_FSTCART] THEN
  REWRITE_TAC[linear; ns_rot; FSTCART_ADD; FSTCART_CMUL; SNDCART_ADD; SNDCART_CMUL; PASTECART_ADD;
              GSYM PASTECART_CMUL] THEN
  REPEAT STRIP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

(* Graph partials of F(rot z, y) in terms of those of F at the rotated point. *)
let NS_PF_TOOLS_GP_FWD = prove
 (`!h cc ss (Fa:real^(3,1)finite_sum->real^2->real^N) (z:real^(3,1)finite_sum) (y:real^2).
     cc pow 2 + ss pow 2 = &1 /\
     (\w. Fa (fstcart w) (sndcart w)) differentiable (at (pastecart (ns_rot cc ss z) y))
     ==> ns_gpartial h 1 (\z y. Fa (ns_rot cc ss z) y) z y =
         cc % ns_gpartial h 1 Fa (ns_rot cc ss z) y + ss % ns_gpartial h 2 Fa (ns_rot cc ss z) y /\
         ns_gpartial h 2 (\z y. Fa (ns_rot cc ss z) y) z y =
         --ss % ns_gpartial h 1 Fa (ns_rot cc ss z) y + cc % ns_gpartial h 2 Fa (ns_rot cc ss z) y /\
         ns_gpartial h 3 (\z y. Fa (ns_rot cc ss z) y) z y = ns_gpartial h 3 Fa (ns_rot cc ss z) y /\
         ns_gpartial h 4 (\z y. Fa (ns_rot cc ss z) y) z y = ns_gpartial h 4 Fa (ns_rot cc ss z) y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  ABBREV_TAC `Fj = \w:real^((3,1)finite_sum,2)finite_sum. (Fa:real^(3,1)finite_sum->real^2->real^N) (fstcart w) (sndcart w)` THEN
  ABBREV_TAC `Rt = \w:real^((3,1)finite_sum,2)finite_sum. pastecart (ns_rot cc ss (fstcart w)) (sndcart w)` THEN
  SUBGOAL_THEN `(\w:real^((3,1)finite_sum,2)finite_sum.
                   (\z y. (Fa:real^(3,1)finite_sum->real^2->real^N) (ns_rot cc ss z) y) (fstcart w) (sndcart w)) =
                (Fj:real^((3,1)finite_sum,2)finite_sum->real^N) o Rt` ASSUME_TAC THENL
   [MAP_EVERY EXPAND_TAC ["Fj"; "Rt"] THEN REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART];
    ALL_TAC] THEN
  SUBGOAL_THEN `linear (Rt:real^((3,1)finite_sum,2)finite_sum->real^((3,1)finite_sum,2)finite_sum)` ASSUME_TAC THENL
   [EXPAND_TAC "Rt" THEN REWRITE_TAC[NS_PF_TOOLS_RT_LINEAR]; ALL_TAC] THEN
  SUBGOAL_THEN `(Rt:real^((3,1)finite_sum,2)finite_sum->real^((3,1)finite_sum,2)finite_sum) (pastecart z y) =
                pastecart (ns_rot cc ss z) y` ASSUME_TAC THENL
   [EXPAND_TAC "Rt" THEN REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART]; ALL_TAC] THEN
  SUBGOAL_THEN `((Fj:real^((3,1)finite_sum,2)finite_sum->real^N) o
                 (Rt:real^((3,1)finite_sum,2)finite_sum->real^((3,1)finite_sum,2)finite_sum) has_derivative
                 (frechet_derivative Fj (at (pastecart (ns_rot cc ss z) y)) o Rt))
                (at (pastecart (z:real^(3,1)finite_sum) (y:real^2)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DIFF_CHAIN_AT THEN ASM_SIMP_TAC[HAS_DERIVATIVE_LINEAR] THEN
    ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS];
    ALL_TAC] THEN
  SUBGOAL_THEN `((Fj:real^((3,1)finite_sum,2)finite_sum->real^N) o
                 (Rt:real^((3,1)finite_sum,2)finite_sum->real^((3,1)finite_sum,2)finite_sum))
                differentiable (at (pastecart (z:real^(3,1)finite_sum) (y:real^2)))`
  ASSUME_TAC THENL [ASM_MESON_TAC[differentiable]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `\z y. (Fa:real^(3,1)finite_sum->real^2->real^N) (ns_rot cc ss z) y`]
         NS_PF_GRAPH_GPARTIAL_EQ) THEN
  DISCH_THEN(MP_TAC o GEN `i:num` o SPECL [`i:num`; `pastecart (z:real^(3,1)finite_sum) (y:real^2)`]) THEN
  ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP FRECHET_DERIVATIVE_AT th)]) THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  MP_TAC(ISPECL [`h:real`; `Fa:real^(3,1)finite_sum->real^2->real^N`] NS_PF_GRAPH_GPARTIAL_EQ) THEN
  DISCH_THEN(MP_TAC o GEN `i:num` o SPECL [`i:num`; `pastecart (ns_rot cc ss (z:real^(3,1)finite_sum)) (y:real^2)`]) THEN
  ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
  DISCH_THEN(fun th -> REWRITE_TAC[th]) THEN
  SUBGOAL_THEN `linear (frechet_derivative (Fj:real^((3,1)finite_sum,2)finite_sum->real^N)
                         (at (pastecart (ns_rot cc ss z) y)))` ASSUME_TAC THENL
   [ASM_MESON_TAC[FRECHET_DERIVATIVE_WORKS; has_derivative]; ALL_TAC] THEN
  REWRITE_TAC[o_THM] THEN
  SUBGOAL_THEN `!v. (Rt:real^((3,1)finite_sum,2)finite_sum->real^((3,1)finite_sum,2)finite_sum)
                      (pastecart (basis 1:real^(3,1)finite_sum) v) = pastecart (ns_rot cc ss (basis 1)) v /\
                    Rt (pastecart (basis 2:real^(3,1)finite_sum) v) = pastecart (ns_rot cc ss (basis 2)) v /\
                    Rt (pastecart (basis 3:real^(3,1)finite_sum) v) = pastecart (ns_rot cc ss (basis 3)) v /\
                    Rt (pastecart (basis 4:real^(3,1)finite_sum) v) = pastecart (ns_rot cc ss (basis 4)) v`
  (fun th -> REWRITE_TAC[th]) THENL
   [EXPAND_TAC "Rt" THEN REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART]; ALL_TAC] THEN
  MP_TAC(SPECL [`h:real`; `cc:real`; `ss:real`; `z:real^(3,1)finite_sum`] NS_PF_TOOLS_YGRAD_ROT) THEN
  ASM_REWRITE_TAC[] THEN STRIP_TAC THEN ASM_REWRITE_TAC[NS_PF_TOOLS_ROT_BASIS] THEN
  REWRITE_TAC[GSYM PASTECART_ADD; PASTECART_CMUL] THEN
  FIRST_X_ASSUM(fun th -> if is_comb(concl th) && fst(strip_comb(concl th)) = `linear:(real^((3,1)finite_sum,2)finite_sum->real^N)->bool`
                          then REWRITE_TAC[MATCH_MP LINEAR_ADD th; MATCH_MP LINEAR_CMUL th] else NO_TAC));;

(* ========================================================================= *)
(* Fragment f2: rotation equivariance of graph partials and of the graph    *)
(* residual (NS_PF_TOOLS_GRES_EQUIV).                                         *)
(* ========================================================================= *)

(* A fixed linear map commutes with graph partials.                          *)
let NS_PF_TOOLS_GP_LINMAP = prove
 (`!h (L:real^N->real^P) (U:real^(3,1)finite_sum->real^2->real^N) i (z:real^(3,1)finite_sum) (y:real^2).
     linear L /\ (\w. U (fstcart w) (sndcart w)) differentiable (at (pastecart z y))
     ==> ns_gpartial h i (\z y. L (U z y)) z y = L (ns_gpartial h i U z y)`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `Uj = \w:real^((3,1)finite_sum,2)finite_sum. (U:real^(3,1)finite_sum->real^2->real^N) (fstcart w) (sndcart w)` THEN
  SUBGOAL_THEN `(\w:real^((3,1)finite_sum,2)finite_sum. (\z y. (L:real^N->real^P) (U z y)) (fstcart w) (sndcart w)) =
                L o (Uj:real^((3,1)finite_sum,2)finite_sum->real^N)` ASSUME_TAC THENL
   [EXPAND_TAC "Uj" THEN REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `((L:real^N->real^P) o (Uj:real^((3,1)finite_sum,2)finite_sum->real^N) has_derivative
                 (L o frechet_derivative Uj (at (pastecart z y)))) (at (pastecart (z:real^(3,1)finite_sum) (y:real^2)))`
  ASSUME_TAC THENL
   [MATCH_MP_TAC DIFF_CHAIN_AT THEN ASM_SIMP_TAC[HAS_DERIVATIVE_LINEAR] THEN
    ASM_REWRITE_TAC[GSYM FRECHET_DERIVATIVE_WORKS];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `\z y. (L:real^N->real^P) ((U:real^(3,1)finite_sum->real^2->real^N) z y)`; `i:num`;
                 `pastecart (z:real^(3,1)finite_sum) (y:real^2)`] NS_PF_GRAPH_GPARTIAL_EQ) THEN
  MP_TAC(ISPECL [`h:real`; `U:real^(3,1)finite_sum->real^2->real^N`; `i:num`;
                 `pastecart (z:real^(3,1)finite_sum) (y:real^2)`] NS_PF_GRAPH_GPARTIAL_EQ) THEN
  ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN DISCH_THEN SUBST1_TAC THEN
  ANTS_TAC THENL [ASM_MESON_TAC[differentiable]; ALL_TAC] THEN DISCH_THEN SUBST1_TAC THEN
  FIRST_ASSUM(fun th -> REWRITE_TAC[GSYM(MATCH_MP FRECHET_DERIVATIVE_AT th)]) THEN REWRITE_TAC[o_THM]);;

(* Linear combinations of two fields.                                        *)
let NS_PF_TOOLS_GP_COMB2 = prove
 (`!h a b (U:real^(3,1)finite_sum->real^2->real^N) V i (z:real^(3,1)finite_sum) (y:real^2).
     (\w. U (fstcart w) (sndcart w)) differentiable (at (pastecart z y)) /\
     (\w. V (fstcart w) (sndcart w)) differentiable (at (pastecart z y))
     ==> ns_gpartial h i (\z y. a % U z y + b % V z y) z y =
         a % ns_gpartial h i U z y + b % ns_gpartial h i V z y`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `(\w. (\z y. a % (U:real^(3,1)finite_sum->real^2->real^N) z y) (fstcart w) (sndcart w))
                  differentiable (at (pastecart z y)) /\
                (\w. (\z y. b % (V:real^(3,1)finite_sum->real^2->real^N) z y) (fstcart w) (sndcart w))
                  differentiable (at (pastecart (z:real^(3,1)finite_sum) (y:real^2)))`
  STRIP_ASSUME_TAC THENL
   [REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC DIFFERENTIABLE_CMUL THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `\z y. a % (U:real^(3,1)finite_sum->real^2->real^N) z y`;
                 `\z y. b % (V:real^(3,1)finite_sum->real^2->real^N) z y`; `i:num`;
                 `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_CORE_GP_ADD) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MP_TAC(ISPECL [`h:real`; `\x:real^N. a % x`; `U:real^(3,1)finite_sum->real^2->real^N`; `i:num`;
                 `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_TOOLS_GP_LINMAP) THEN
  MP_TAC(ISPECL [`h:real`; `\x:real^N. b % x`; `V:real^(3,1)finite_sum->real^2->real^N`; `i:num`;
                 `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_TOOLS_GP_LINMAP) THEN
  ASM_REWRITE_TAC[LINEAR_SCALING] THEN
  REPEAT(DISCH_THEN SUBST1_TAC) THEN REWRITE_TAC[]);;

(* First-order graph partials of a field transforming by a linear map L     *)
(* under the rotation of the point.                                          *)
let NS_PF_TOOLS_GP_EQUIV1 = prove
 (`!h cc ss (L:real^N->real^N) (U:real^(3,1)finite_sum->real^2->real^N)
    (S:real^((3,1)finite_sum,2)finite_sum->bool) (z:real^(3,1)finite_sum) (y:real^2).
     cc pow 2 + ss pow 2 = &1 /\ linear L /\ open S /\ pastecart z y IN S /\
     (!z' y'. pastecart z' y' IN S ==> U (ns_rot cc ss z') y' = L (U z' y')) /\
     (\w. U (fstcart w) (sndcart w)) differentiable (at (pastecart z y)) /\
     (\w. U (fstcart w) (sndcart w)) differentiable (at (pastecart (ns_rot cc ss z) y))
     ==> ns_gpartial h 1 U (ns_rot cc ss z) y =
         cc % L (ns_gpartial h 1 U z y) - ss % L (ns_gpartial h 2 U z y) /\
         ns_gpartial h 2 U (ns_rot cc ss z) y =
         ss % L (ns_gpartial h 1 U z y) + cc % L (ns_gpartial h 2 U z y) /\
         ns_gpartial h 3 U (ns_rot cc ss z) y = L (ns_gpartial h 3 U z y) /\
         ns_gpartial h 4 U (ns_rot cc ss z) y = L (ns_gpartial h 4 U z y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!i. ns_gpartial h i (\z y. (U:real^(3,1)finite_sum->real^2->real^N) (ns_rot cc ss z) y) z y =
                    (L:real^N->real^N) (ns_gpartial h i U z y)` (LABEL_TAC "loc") THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`h:real`; `\z y. (L:real^N->real^N) ((U:real^(3,1)finite_sum->real^2->real^N) z y)`;
                   `\z y. (U:real^(3,1)finite_sum->real^2->real^N) (ns_rot cc ss z) y`; `i:num`;
                   `S:real^((3,1)finite_sum,2)finite_sum->bool`; `z:real^(3,1)finite_sum`; `y:real^2`]
           NS_PF_CORE_GP_LOCAL) THEN
    ASM_SIMP_TAC[NS_PF_TOOLS_GP_LINMAP] THEN
    DISCH_THEN(fun th -> CONV_TAC SYM_CONV THEN MATCH_MP_TAC th) THEN CONJ_TAC THENL
     [X_GEN_TAC `w:real^((3,1)finite_sum,2)finite_sum` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
      CONV_TAC SYM_CONV THEN FIRST_X_ASSUM MATCH_MP_TAC THEN ASM_REWRITE_TAC[PASTECART_FST_SND];
      ALL_TAC] THEN
    REWRITE_TAC[] THEN
    SUBGOAL_THEN `(\w:real^((3,1)finite_sum,2)finite_sum. (L:real^N->real^N)
                     ((U:real^(3,1)finite_sum->real^2->real^N) (fstcart w) (sndcart w))) =
                  L o (\w. U (fstcart w) (sndcart w))` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC DIFFERENTIABLE_CHAIN_AT THEN ASM_SIMP_TAC[DIFFERENTIABLE_LINEAR];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `cc:real`; `ss:real`; `U:real^(3,1)finite_sum->real^2->real^N`;
                 `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_TOOLS_GP_FWD) THEN
  ASM_REWRITE_TAC[] THEN USE_THEN "loc" (fun th -> REWRITE_TAC[th]) THEN STRIP_TAC THEN
  ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CART_EQ; VECTOR_ADD_COMPONENT; VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT;
              VECTOR_NEG_COMPONENT] THEN
  REPEAT STRIP_TAC THEN UNDISCH_TAC `cc pow 2 + ss pow 2 = &1` THEN CONV_TAC REAL_RING);;

let NS_PF_TOOLS_ROT3_LINEAR = prove
 (`!cc ss. linear (ns_rot3 cc ss)`,
  REWRITE_TAC[linear; ns_rot3; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
              VECTOR_MUL_COMPONENT] THEN REAL_ARITH_TAC);;

(* Solving the rotation of a pair.                                           *)
let NS_PF_TOOLS_SOLVE2 = prove
 (`!cc ss (a:real^N) b X Y.
     cc pow 2 + ss pow 2 = &1 /\ X = cc % a + ss % b /\ Y = --ss % a + cc % b
     ==> a = cc % X - ss % Y /\ b = ss % X + cc % Y`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[CART_EQ; VECTOR_ADD_COMPONENT; VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REPEAT STRIP_TAC THEN UNDISCH_TAC `cc pow 2 + ss pow 2 = &1` THEN CONV_TAC REAL_RING);;

(* Smooth joint fields are differentiable at each point of an open set.     *)
let NS_PF_TOOLS_JOINT_DIFF = prove
 (`!(U:real^(3,1)finite_sum->real^2->real^N) (S:real^((3,1)finite_sum,2)finite_sum->bool) z y.
     open S /\ smooth_map_on S (\w. U (fstcart w) (sndcart w)) /\ pastecart z y IN S
     ==> (\w. U (fstcart w) (sndcart w)) differentiable (at (pastecart z y))`,
  MESON_TAC[SMOOTH_MAP_ON_DIFFERENTIABLE]);;

(* The graph partials of a smooth field on an off-axis open set are smooth.  *)
let NS_PF_TOOLS_GP_SMOOTH = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^N) i (S:real^((3,1)finite_sum,2)finite_sum->bool).
     open S /\ (!w. w IN S ==> &0 < ns_rr2 (fstcart w)) /\
     smooth_map_on S (\w. U (fstcart w) (sndcart w))
     ==> smooth_map_on S (\w. ns_gpartial h i U (fstcart w) (sndcart w))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`h:real`; `U:real^(3,1)finite_sum->real^2->real^N`; `i:num`;
                 `S:real^((3,1)finite_sum,2)finite_sum->bool`] NS_PF_GRAPH_GPARTIAL_SMOOTH_ON) THEN
  ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `S INTER {w:real^((3,1)finite_sum,2)finite_sum | &0 < ns_rr2 (fstcart w)} = S`
  (fun th -> REWRITE_TAC[th]) THEN ASM SET_TAC[]);;

(* The graph Laplacian of an equivariant field is equivariant.              *)
let NS_PF_TOOLS_LAP_EQUIV = prove
 (`!h cc ss (U:real^(3,1)finite_sum->real^2->real^3) (S:real^((3,1)finite_sum,2)finite_sum->bool)
    (z:real^(3,1)finite_sum) (y:real^2).
     cc pow 2 + ss pow 2 = &1 /\ open S /\
     (!w. w IN S ==> pastecart (ns_rot cc ss (fstcart w)) (sndcart w) IN S) /\
     (!w. w IN S ==> &0 < ns_rr2 (fstcart w)) /\
     smooth_map_on S (\w. U (fstcart w) (sndcart w)) /\
     (!z' y'. pastecart z' y' IN S ==> U (ns_rot cc ss z') y' = ns_rot3 cc ss (U z' y')) /\
     pastecart z y IN S
     ==> vsum(1..3) (\j. ns_gpartial h j (ns_gpartial h j U) (ns_rot cc ss z) y) =
         ns_rot3 cc ss (vsum(1..3) (\j. ns_gpartial h j (ns_gpartial h j U) z y))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  SUBGOAL_THEN `!z' y'. pastecart z' y' IN S ==> pastecart (ns_rot cc ss z') (y':real^2) IN S`
  (LABEL_TAC "inv") THENL
   [REPEAT STRIP_TAC THEN FIRST_X_ASSUM(MP_TAC o SPEC `pastecart (z':real^(3,1)finite_sum) (y':real^2)` o
      check (fun th -> can (find_term (fun t -> t = `ns_rot`)) (concl th) && is_forall(concl th) &&
                       not (can (find_term (fun t -> t = `ns_rot3`)) (concl th)))) THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j. smooth_map_on S (\w. ns_gpartial h j (U:real^(3,1)finite_sum->real^2->real^3)
                                                         (fstcart w) (sndcart w))` (LABEL_TAC "Ts") THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_TOOLS_GP_SMOOTH THEN ASM_REWRITE_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!z' y'. pastecart z' y' IN S
            ==> ns_gpartial h 1 (U:real^(3,1)finite_sum->real^2->real^3) (ns_rot cc ss z') y' =
                cc % ns_rot3 cc ss (ns_gpartial h 1 U z' y') + --ss % ns_rot3 cc ss (ns_gpartial h 2 U z' y') /\
                ns_gpartial h 2 U (ns_rot cc ss z') y' =
                ss % ns_rot3 cc ss (ns_gpartial h 1 U z' y') + cc % ns_rot3 cc ss (ns_gpartial h 2 U z' y') /\
                ns_gpartial h 3 U (ns_rot cc ss z') y' = ns_rot3 cc ss (ns_gpartial h 3 U z' y')`
  (LABEL_TAC "E1U") THENL
   [REPEAT GEN_TAC THEN DISCH_TAC THEN
    MP_TAC(ISPECL [`h:real`; `cc:real`; `ss:real`; `ns_rot3 cc ss`; `U:real^(3,1)finite_sum->real^2->real^3`;
                   `S:real^((3,1)finite_sum,2)finite_sum->bool`; `z':real^(3,1)finite_sum`; `y':real^2`]
           NS_PF_TOOLS_GP_EQUIV1) THEN
    ANTS_TAC THENL
     [ASM_REWRITE_TAC[NS_PF_TOOLS_ROT3_LINEAR] THEN CONJ_TAC THEN MATCH_MP_TAC NS_PF_TOOLS_JOINT_DIFF THEN
      EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_SIMP_TAC[];
      SIMP_TAC[VECTOR_ARITH `a % (x:real^3) - b % y = a % x + --b % y`]];
    ALL_TAC] THEN
  SUBGOAL_THEN `!j z' y'. pastecart z' y' IN S
                ==> (\w. ns_gpartial h j (U:real^(3,1)finite_sum->real^2->real^3) (fstcart w) (sndcart w))
                      differentiable (at (pastecart z' y'))` (LABEL_TAC "Td") THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_TOOLS_JOINT_DIFF THEN
    EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_SIMP_TAC[];
    ALL_TAC] THEN
  (* the third direction: T3 is equivariant *)
  SUBGOAL_THEN `ns_gpartial h 3 (ns_gpartial h 3 (U:real^(3,1)finite_sum->real^2->real^3)) (ns_rot cc ss z) y =
                ns_rot3 cc ss (ns_gpartial h 3 (ns_gpartial h 3 U) z y)` ASSUME_TAC THENL
   [MP_TAC(ISPECL [`h:real`; `cc:real`; `ss:real`; `ns_rot3 cc ss`;
                   `ns_gpartial h 3 (U:real^(3,1)finite_sum->real^2->real^3)`;
                   `S:real^((3,1)finite_sum,2)finite_sum->bool`; `z:real^(3,1)finite_sum`; `y:real^2`]
           NS_PF_TOOLS_GP_EQUIV1) THEN
    ASM_SIMP_TAC[NS_PF_TOOLS_ROT3_LINEAR];
    ALL_TAC] THEN
  (* the horizontal directions: local identification of T1 o R and T2 o R *)
  SUBGOAL_THEN
   `!k. ns_gpartial h k (\z y. ns_gpartial h 1 (U:real^(3,1)finite_sum->real^2->real^3) (ns_rot cc ss z) y) z y =
        cc % ns_rot3 cc ss (ns_gpartial h k (ns_gpartial h 1 U) z y) +
        --ss % ns_rot3 cc ss (ns_gpartial h k (ns_gpartial h 2 U) z y) /\
        ns_gpartial h k (\z y. ns_gpartial h 2 U (ns_rot cc ss z) y) z y =
        ss % ns_rot3 cc ss (ns_gpartial h k (ns_gpartial h 1 U) z y) +
        cc % ns_rot3 cc ss (ns_gpartial h k (ns_gpartial h 2 U) z y)`
  (LABEL_TAC "loc") THENL
   [GEN_TAC THEN
    SUBGOAL_THEN `!a b. ns_gpartial h k
                    (\z y. a % ns_rot3 cc ss (ns_gpartial h 1 (U:real^(3,1)finite_sum->real^2->real^3) z y) +
                           b % ns_rot3 cc ss (ns_gpartial h 2 U z y)) z y =
                  a % ns_rot3 cc ss (ns_gpartial h k (ns_gpartial h 1 U) z y) +
                  b % ns_rot3 cc ss (ns_gpartial h k (ns_gpartial h 2 U) z y)` (LABEL_TAC "comb") THENL
     [REPEAT GEN_TAC THEN
      MP_TAC(ISPECL [`h:real`; `a:real`; `b:real`;
                     `\z y. ns_rot3 cc ss (ns_gpartial h 1 (U:real^(3,1)finite_sum->real^2->real^3) z y)`;
                     `\z y. ns_rot3 cc ss (ns_gpartial h 2 (U:real^(3,1)finite_sum->real^2->real^3) z y)`;
                     `k:num`; `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_TOOLS_GP_COMB2) THEN
      REWRITE_TAC[] THEN ANTS_TAC THENL
       [CONJ_TAC THEN
        MATCH_MP_TAC(REWRITE_RULE[o_DEF] (ISPECL [`f:real^((3,1)finite_sum,2)finite_sum->real^3`;
                                                  `ns_rot3 cc ss`] DIFFERENTIABLE_CHAIN_AT)) THEN
        ASM_SIMP_TAC[DIFFERENTIABLE_LINEAR; NS_PF_TOOLS_ROT3_LINEAR];
        DISCH_THEN SUBST1_TAC] THEN
      MP_TAC(ISPECL [`h:real`; `ns_rot3 cc ss`; `ns_gpartial h 1 (U:real^(3,1)finite_sum->real^2->real^3)`;
                     `k:num`; `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_TOOLS_GP_LINMAP) THEN
      MP_TAC(ISPECL [`h:real`; `ns_rot3 cc ss`; `ns_gpartial h 2 (U:real^(3,1)finite_sum->real^2->real^3)`;
                     `k:num`; `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_TOOLS_GP_LINMAP) THEN
      ASM_SIMP_TAC[NS_PF_TOOLS_ROT3_LINEAR; ETA_AX];
      ALL_TAC] THEN
    CONJ_TAC THENL
     [MP_TAC(ISPECL [`h:real`;
                     `\z y. cc % ns_rot3 cc ss (ns_gpartial h 1 (U:real^(3,1)finite_sum->real^2->real^3) z y) +
                            --ss % ns_rot3 cc ss (ns_gpartial h 2 U z y)`;
                     `\z y. ns_gpartial h 1 (U:real^(3,1)finite_sum->real^2->real^3) (ns_rot cc ss z) y`;
                     `k:num`; `S:real^((3,1)finite_sum,2)finite_sum->bool`; `z:real^(3,1)finite_sum`; `y:real^2`]
             NS_PF_CORE_GP_LOCAL);
      MP_TAC(ISPECL [`h:real`;
                     `\z y. ss % ns_rot3 cc ss (ns_gpartial h 1 (U:real^(3,1)finite_sum->real^2->real^3) z y) +
                            cc % ns_rot3 cc ss (ns_gpartial h 2 U z y)`;
                     `\z y. ns_gpartial h 2 (U:real^(3,1)finite_sum->real^2->real^3) (ns_rot cc ss z) y`;
                     `k:num`; `S:real^((3,1)finite_sum,2)finite_sum->bool`; `z:real^(3,1)finite_sum`; `y:real^2`]
             NS_PF_CORE_GP_LOCAL)] THEN
    USE_THEN "comb" (fun th -> REWRITE_TAC[th]) THEN
    DISCH_THEN(fun th -> CONV_TAC SYM_CONV THEN MATCH_MP_TAC th) THEN ASM_REWRITE_TAC[] THEN
    (CONJ_TAC THENL
      [X_GEN_TAC `w:real^((3,1)finite_sum,2)finite_sum` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
       USE_THEN "E1U" (MP_TAC o SPECL [`fstcart(w:real^((3,1)finite_sum,2)finite_sum)`;
                                        `sndcart(w:real^((3,1)finite_sum,2)finite_sum)`]) THEN
       REWRITE_TAC[PASTECART_FST_SND] THEN
       DISCH_THEN(MP_TAC o C MP (ASSUME `(w:real^((3,1)finite_sum,2)finite_sum) IN S`)) THEN SIMP_TAC[];
       REWRITE_TAC[] THEN MATCH_MP_TAC DIFFERENTIABLE_ADD THEN CONJ_TAC THEN
       MATCH_MP_TAC DIFFERENTIABLE_CMUL THEN
       MATCH_MP_TAC(REWRITE_RULE[o_DEF] (ISPECL [`f:real^((3,1)finite_sum,2)finite_sum->real^3`;
                                                 `ns_rot3 cc ss`] DIFFERENTIABLE_CHAIN_AT)) THEN
       ASM_SIMP_TAC[DIFFERENTIABLE_LINEAR; NS_PF_TOOLS_ROT3_LINEAR]]);
    ALL_TAC] THEN
  (* forward chain rule for T1 and T2 at z *)
  MP_TAC(ISPECL [`h:real`; `cc:real`; `ss:real`; `ns_gpartial h 1 (U:real^(3,1)finite_sum->real^2->real^3)`;
                 `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_TOOLS_GP_FWD) THEN
  MP_TAC(ISPECL [`h:real`; `cc:real`; `ss:real`; `ns_gpartial h 2 (U:real^(3,1)finite_sum->real^2->real^3)`;
                 `z:real^(3,1)finite_sum`; `y:real^2`] NS_PF_TOOLS_GP_FWD) THEN
  ASM_SIMP_TAC[] THEN USE_THEN "loc" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f21") (CONJUNCTS_THEN2 (LABEL_TAC "f22") (K ALL_TAC))) THEN
  DISCH_THEN(CONJUNCTS_THEN2 (LABEL_TAC "f11") (CONJUNCTS_THEN2 (LABEL_TAC "f12") (K ALL_TAC))) THEN
  SUBGOAL_THEN
   `ns_gpartial h 1 (ns_gpartial h 1 (U:real^(3,1)finite_sum->real^2->real^3)) (ns_rot cc ss z) y =
    cc % (cc % ns_rot3 cc ss (ns_gpartial h 1 (ns_gpartial h 1 U) z y) +
          --ss % ns_rot3 cc ss (ns_gpartial h 1 (ns_gpartial h 2 U) z y)) -
    ss % (cc % ns_rot3 cc ss (ns_gpartial h 2 (ns_gpartial h 1 U) z y) +
          --ss % ns_rot3 cc ss (ns_gpartial h 2 (ns_gpartial h 2 U) z y))` (LABEL_TAC "a11") THENL
   [MP_TAC(ISPECL [`cc:real`; `ss:real`;
                   `ns_gpartial h 1 (ns_gpartial h 1 (U:real^(3,1)finite_sum->real^2->real^3)) (ns_rot cc ss z) y`;
                   `ns_gpartial h 2 (ns_gpartial h 1 (U:real^(3,1)finite_sum->real^2->real^3)) (ns_rot cc ss z) y`;
                   `cc % ns_rot3 cc ss (ns_gpartial h 1 (ns_gpartial h 1 (U:real^(3,1)finite_sum->real^2->real^3)) z y) +
                    --ss % ns_rot3 cc ss (ns_gpartial h 1 (ns_gpartial h 2 U) z y)`;
                   `cc % ns_rot3 cc ss (ns_gpartial h 2 (ns_gpartial h 1 (U:real^(3,1)finite_sum->real^2->real^3)) z y) +
                    --ss % ns_rot3 cc ss (ns_gpartial h 2 (ns_gpartial h 2 U) z y)`]
          NS_PF_TOOLS_SOLVE2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `ns_gpartial h 2 (ns_gpartial h 2 (U:real^(3,1)finite_sum->real^2->real^3)) (ns_rot cc ss z) y =
    ss % (ss % ns_rot3 cc ss (ns_gpartial h 1 (ns_gpartial h 1 U) z y) +
          cc % ns_rot3 cc ss (ns_gpartial h 1 (ns_gpartial h 2 U) z y)) +
    cc % (ss % ns_rot3 cc ss (ns_gpartial h 2 (ns_gpartial h 1 U) z y) +
          cc % ns_rot3 cc ss (ns_gpartial h 2 (ns_gpartial h 2 U) z y))` (LABEL_TAC "a22") THENL
   [MP_TAC(ISPECL [`cc:real`; `ss:real`;
                   `ns_gpartial h 1 (ns_gpartial h 2 (U:real^(3,1)finite_sum->real^2->real^3)) (ns_rot cc ss z) y`;
                   `ns_gpartial h 2 (ns_gpartial h 2 (U:real^(3,1)finite_sum->real^2->real^3)) (ns_rot cc ss z) y`;
                   `ss % ns_rot3 cc ss (ns_gpartial h 1 (ns_gpartial h 1 (U:real^(3,1)finite_sum->real^2->real^3)) z y) +
                    cc % ns_rot3 cc ss (ns_gpartial h 1 (ns_gpartial h 2 U) z y)`;
                   `ss % ns_rot3 cc ss (ns_gpartial h 2 (ns_gpartial h 1 (U:real^(3,1)finite_sum->real^2->real^3)) z y) +
                    cc % ns_rot3 cc ss (ns_gpartial h 2 (ns_gpartial h 2 U) z y)`]
          NS_PF_TOOLS_SOLVE2) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; ALL_TAC] THEN
    SIMP_TAC[];
    ALL_TAC] THEN
  REWRITE_TAC[VSUM_3] THEN USE_THEN "a11" SUBST1_TAC THEN USE_THEN "a22" SUBST1_TAC THEN
  FIRST_X_ASSUM(fun th -> if is_eq(concl th) &&
      can (find_term (fun t -> t = `3`)) (lhs(concl th)) &&
      lhs(concl th) = `ns_gpartial h 3 (ns_gpartial h 3 (U:real^(3,1)finite_sum->real^2->real^3)) (ns_rot cc ss z) y`
      then SUBST1_TAC th else NO_TAC) THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; ns_rot3; VECTOR_3; VECTOR_ADD_COMPONENT;
              VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT; VECTOR_NEG_COMPONENT] THEN
  UNDISCH_TAC `cc pow 2 + ss pow 2 = &1` THEN CONV_TAC REAL_RING);;

(* Rotation equivariance of the graph residual.                             *)
let NS_PF_TOOLS_GRES_EQUIV = prove
 (`!h (U:real^(3,1)finite_sum->real^2->real^3) (P:real^(3,1)finite_sum->real^2->real^1)
    (S:real^((3,1)finite_sum,2)finite_sum->bool).
    open S /\
    (!cc ss w. cc pow 2 + ss pow 2 = &1 /\ w IN S
               ==> pastecart (ns_rot cc ss (fstcart w)) (sndcart w) IN S) /\
    (!w. w IN S ==> &0 < ns_rr2 (fstcart w)) /\
    smooth_map_on S (\w. U (fstcart w) (sndcart w)) /\
    smooth_map_on S (\w. P (fstcart w) (sndcart w)) /\
    (!cc ss z y. cc pow 2 + ss pow 2 = &1 /\ pastecart z y IN S
                 ==> U (ns_rot cc ss z) y = ns_rot3 cc ss (U z y) /\ P (ns_rot cc ss z) y = P z y)
    ==> !cc ss z y. cc pow 2 + ss pow 2 = &1 /\ pastecart z y IN S
                    ==> ns_gresidual h U P (ns_rot cc ss z) y = ns_rot3 cc ss (ns_gresidual h U P z y)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN
  MAP_EVERY X_GEN_TAC [`cc:real`; `ss:real`; `z:real^(3,1)finite_sum`; `y:real^2`] THEN STRIP_TAC THEN
  SUBGOAL_THEN `!w. w IN S ==> pastecart (ns_rot cc ss (fstcart w)) (sndcart w) IN
                               (S:real^((3,1)finite_sum,2)finite_sum->bool)` ASSUME_TAC THENL
   [ASM_SIMP_TAC[]; ALL_TAC] THEN
  SUBGOAL_THEN `pastecart (ns_rot cc ss z) (y:real^2) IN (S:real^((3,1)finite_sum,2)finite_sum->bool)`
  ASSUME_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPEC `pastecart (z:real^(3,1)finite_sum) (y:real^2)`) THEN
    ASM_REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART];
    ALL_TAC] THEN
  SUBGOAL_THEN `!z' y'. pastecart z' y' IN S
                ==> (U:real^(3,1)finite_sum->real^2->real^3) (ns_rot cc ss z') y' = ns_rot3 cc ss (U z' y') /\
                    (P:real^(3,1)finite_sum->real^2->real^1) (ns_rot cc ss z') y' = P z' y'`
  ASSUME_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `cc:real`; `ss:real`; `ns_rot3 cc ss`; `U:real^(3,1)finite_sum->real^2->real^3`;
                 `S:real^((3,1)finite_sum,2)finite_sum->bool`; `z:real^(3,1)finite_sum`; `y:real^2`]
         NS_PF_TOOLS_GP_EQUIV1) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[NS_PF_TOOLS_ROT3_LINEAR] THEN CONJ_TAC THEN MATCH_MP_TAC NS_PF_TOOLS_JOINT_DIFF THEN
    EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    STRIP_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `cc:real`; `ss:real`; `\x:real^1. x`; `P:real^(3,1)finite_sum->real^2->real^1`;
                 `S:real^((3,1)finite_sum,2)finite_sum->bool`; `z:real^(3,1)finite_sum`; `y:real^2`]
         NS_PF_TOOLS_GP_EQUIV1) THEN
  ANTS_TAC THENL
   [ASM_SIMP_TAC[LINEAR_ID] THEN CONJ_TAC THEN MATCH_MP_TAC NS_PF_TOOLS_JOINT_DIFF THEN
    EXISTS_TAC `S:real^((3,1)finite_sum,2)finite_sum->bool` THEN ASM_REWRITE_TAC[];
    REWRITE_TAC[] THEN STRIP_TAC] THEN
  MP_TAC(ISPECL [`h:real`; `cc:real`; `ss:real`; `U:real^(3,1)finite_sum->real^2->real^3`;
                 `S:real^((3,1)finite_sum,2)finite_sum->bool`; `z:real^(3,1)finite_sum`; `y:real^2`]
         NS_PF_TOOLS_LAP_EQUIV) THEN
  ANTS_TAC THENL [ASM_SIMP_TAC[]; DISCH_TAC] THEN
  REWRITE_TAC[ns_gresidual] THEN ASM_REWRITE_TAC[] THEN
  SUBGOAL_THEN `(U:real^(3,1)finite_sum->real^2->real^3) (ns_rot cc ss z) y = ns_rot3 cc ss (U z y)`
  SUBST1_TAC THENL [ASM_SIMP_TAC[]; ALL_TAC] THEN
  REWRITE_TAC[VSUM_3] THEN ASM_REWRITE_TAC[] THEN
  SIMP_TAC[CART_EQ; DIMINDEX_3; FORALL_3; LAMBDA_BETA; ARITH] THEN ASM_REWRITE_TAC[] THEN
  REWRITE_TAC[ns_rot3; VECTOR_3; VECTOR_ADD_COMPONENT; VECTOR_SUB_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  SIMP_TAC[LAMBDA_BETA; DIMINDEX_3; ARITH] THEN ASM_REWRITE_TAC[DROP_ADD; DROP_SUB; DROP_CMUL] THEN
  UNDISCH_TAC `cc pow 2 + ss pow 2 = &1` THEN CONV_TAC REAL_RING);;

print_string "NS_PF_TOOLS_F2_LOADED\n";;

(* ========================================================================= *)
(* Fragment f3: the angular mean of a flat field is flat                     *)
(* (NS_PF_TOOLS_AMEAN_FLAT).  The physical angular mean is the rotation      *)
(* average (1/2pi) int R_(-t) F(R_t z) dt (also on the axis); derivatives    *)
(* pass under the integral, and derivatives of F o R_t are bounded uniformly *)
(* in t by those of F (qq is rotation invariant).                            *)
(* ========================================================================= *)

let NS_PF_TOOLS_QQ_ROT = prove
 (`!h cc ss (z:real^(3,1)finite_sum). ns_qq h (ns_rot cc ss z) = ns_qq h z`,
  REWRITE_TAC[ns_qq; NS_PF_TOOLS_ROT_FST; NS_PF_TOOLS_ROT_SND; ns_rot3; VECTOR_3]);;

let NS_PF_TOOLS_LD_ROT = prove
 (`!h qb cc ss (z:real^(3,1)finite_sum).
     z IN ns_local_domain h qb ==> ns_rot cc ss z IN ns_local_domain h qb`,
  REWRITE_TAC[ns_local_domain; IN_ELIM_THM; NS_PF_TOOLS_QQ_ROT; NS_PF_TOOLS_ROT_SND]);;

let NS_PF_TOOLS_ROT_LINEAR = prove
 (`!cc ss. linear (ns_rot cc ss)`,
  REPEAT GEN_TAC THEN
  REWRITE_TAC[linear; ns_rot; FSTCART_ADD; FSTCART_CMUL; SNDCART_ADD; SNDCART_CMUL; PASTECART_ADD;
              GSYM PASTECART_CMUL] THEN
  REPEAT STRIP_TAC THEN AP_THM_TAC THEN AP_TERM_TAC THEN
  REWRITE_TAC[CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT] THEN
  REAL_ARITH_TAC);;

(* Partial derivatives of a rotated function.                                *)
let NS_PF_TOOLS_PD_ROT = prove
 (`!(H:real^(3,1)finite_sum->real^N) cc ss (z:real^(3,1)finite_sum).
     H differentiable (at (ns_rot cc ss z))
     ==> partial_derivative 1 (\z. H(ns_rot cc ss z)) z =
         cc % partial_derivative 1 H (ns_rot cc ss z) + ss % partial_derivative 2 H (ns_rot cc ss z) /\
         partial_derivative 2 (\z. H(ns_rot cc ss z)) z =
         --ss % partial_derivative 1 H (ns_rot cc ss z) + cc % partial_derivative 2 H (ns_rot cc ss z) /\
         partial_derivative 3 (\z. H(ns_rot cc ss z)) z = partial_derivative 3 H (ns_rot cc ss z) /\
         partial_derivative 4 (\z. H(ns_rot cc ss z)) z = partial_derivative 4 H (ns_rot cc ss z)`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(\z. (H:real^(3,1)finite_sum->real^N) (ns_rot cc ss z)) = H o ns_rot cc ss` SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
  SUBGOAL_THEN `!i. partial_derivative i ((H:real^(3,1)finite_sum->real^N) o ns_rot cc ss) z =
                    frechet_derivative H (at (ns_rot cc ss z)) (ns_rot cc ss (basis i))`
  (fun th -> REWRITE_TAC[th]) THENL
   [GEN_TAC THEN
    MP_TAC(ISPECL [`i:num`; `ns_rot cc ss`; `H:real^(3,1)finite_sum->real^N`; `z:real^(3,1)finite_sum`]
           PARTIAL_DERIVATIVE_CHAIN) THEN
    ASM_SIMP_TAC[DIFFERENTIABLE_LINEAR; NS_PF_TOOLS_ROT_LINEAR; PARTIAL_DERIVATIVE_LINEAR];
    ALL_TAC] THEN
  SUBGOAL_THEN `linear (frechet_derivative (H:real^(3,1)finite_sum->real^N) (at (ns_rot cc ss z)))`
  ASSUME_TAC THENL [ASM_MESON_TAC[FRECHET_DERIVATIVE_WORKS; has_derivative]; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_TOOLS_ROT_BASIS; LINEAR_ADD; LINEAR_CMUL; partial_derivative]);;

(* basis i of the product space for i inside the first factor.              *)
let NS_PF_TOOLS_BASIS_PASTE = prove
 (`!i. 1 <= i /\ i <= dimindex(:M)
       ==> pastecart (basis i:real^M) (vec 0:real^N) = basis i`,
  REPEAT STRIP_TAC THEN ONCE_REWRITE_TAC[PASTECART_EQ] THEN
  REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
  SIMP_TAC[CART_EQ; fstcart; sndcart; LAMBDA_BETA; BASIS_COMPONENT; VEC_COMPONENT;
           DIMINDEX_FINITE_SUM] THEN
  CONJ_TAC THEN X_GEN_TAC `j:num` THEN STRIP_TAC THENL
   [SUBGOAL_THEN `j <= dimindex(:M) + dimindex(:N)` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[BASIS_COMPONENT; DIMINDEX_FINITE_SUM];
    SUBGOAL_THEN `1 <= j + dimindex(:M) /\ j + dimindex(:M) <= dimindex(:M) + dimindex(:N) /\
                  ~(j + dimindex(:M) = i)` STRIP_ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
    ASM_SIMP_TAC[BASIS_COMPONENT; DIMINDEX_FINITE_SUM]]);;

(* Flatness on the local domain (the (R) bound), as a predicate.             *)
let ns_pf_tools_flat = new_definition
 `ns_pf_tools_flat h qb (H:real^(3,1)finite_sum->real^N) <=>
    !l N. ALL (\i. 1 <= i /\ i <= 4) l
          ==> ?C. !z. z IN ns_local_domain h qb
                      ==> norm(iterated_partial l H z) <= C * ns_qq h z pow N`;;

let NS_PF_TOOLS_FLAT_PD = prove
 (`!h qb (H:real^(3,1)finite_sum->real^N) k.
     ns_pf_tools_flat h qb H /\ 1 <= k /\ k <= 4 ==> ns_pf_tools_flat h qb (partial_derivative k H)`,
  REWRITE_TAC[ns_pf_tools_flat] THEN REPEAT STRIP_TAC THEN
  FIRST_X_ASSUM(MP_TAC o SPECL [`APPEND l [k:num]`; `N:num`]) THEN
  ASM_REWRITE_TAC[ALL_APPEND; ALL; ITERATED_PARTIAL_APPEND; iterated_partial]);;

let NS_PF_TOOLS_ROT_SMOOTH = prove
 (`!h qb (H:real^(3,1)finite_sum->real^N) cc ss.
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_local_domain h qb) H
     ==> smooth_map_on (ns_local_domain h qb) (\z. H(ns_rot cc ss z))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`ns_local_domain h qb`; `ns_local_domain h qb`; `ns_rot cc ss`;
                 `H:real^(3,1)finite_sum->real^N`] SMOOTH_MAP_ON_COMPOSE_OPEN) THEN
  ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN; o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN CONJ_TAC THENL
   [REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; NS_PF_TOOLS_LD_ROT];
    MATCH_MP_TAC NS_PF_CORE_SM_LINEAR THEN ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN; NS_PF_TOOLS_ROT_LINEAR]]);;

(* A bound with some constant holds with a nonnegative constant.             *)
let NS_PF_TOOLS_BOUND_ABS = prove
 (`!x C q. x <= C * q /\ &0 <= q ==> x <= abs C * q`,
  REPEAT STRIP_TAC THEN TRANS_TAC REAL_LE_TRANS `C * q` THEN ASM_REWRITE_TAC[] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

(* Derivatives of the rotated functions are flat uniformly in the angle.     *)
let NS_PF_TOOLS_ROTFLAT = prove
 (`!h qb. &0 < h /\ h < &1 / &2
   ==> !l. ALL (\i. 1 <= i /\ i <= 4) l
           ==> !H:real^(3,1)finite_sum->real^N.
                 smooth_map_on (ns_local_domain h qb) H /\ ns_pf_tools_flat h qb H
                 ==> !N. ?C. !t z. z IN ns_local_domain h qb
                                   ==> norm(iterated_partial l (\z. H(ns_rot (cos t) (sin t) z)) z)
                                       <= C * ns_qq h z pow N`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `open(ns_local_domain h qb)` ASSUME_TAC THENL [ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN `!z:real^(3,1)finite_sum. z IN ns_local_domain h qb ==> &0 <= ns_qq h z` ASSUME_TAC THENL
   [REWRITE_TAC[ns_local_domain; IN_ELIM_THM] THEN REPEAT STRIP_TAC THEN
    MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC NS_PF_SB_QQ_POS THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!n l. LENGTH l = n /\ ALL (\i. 1 <= i /\ i <= 4) l
          ==> !H:real^(3,1)finite_sum->real^N.
                smooth_map_on (ns_local_domain h qb) H /\ ns_pf_tools_flat h qb H
                ==> !N. ?C. !t z. z IN ns_local_domain h qb
                                  ==> norm(iterated_partial l (\z. H(ns_rot (cos t) (sin t) z)) z)
                                      <= C * ns_qq h z pow N`
  (fun th -> MESON_TAC[th]) THEN
  INDUCT_TAC THENL
   [REWRITE_TAC[LENGTH_EQ_NIL] THEN REPEAT STRIP_TAC THEN ASM_REWRITE_TAC[iterated_partial] THEN
    UNDISCH_TAC `ns_pf_tools_flat h qb (H:real^(3,1)finite_sum->real^N)` THEN
    REWRITE_TAC[ns_pf_tools_flat] THEN DISCH_THEN(MP_TAC o SPECL [`[]:num list`; `N:num`]) THEN
    REWRITE_TAC[ALL; iterated_partial] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN
    DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`t:real`; `z:real^(3,1)finite_sum`] THEN DISCH_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `ns_rot (cos t) (sin t) (z:real^(3,1)finite_sum)`) THEN
    ASM_SIMP_TAC[NS_PF_TOOLS_LD_ROT; NS_PF_TOOLS_QQ_ROT];
    ALL_TAC] THEN
  X_GEN_TAC `l:num list` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l:num list = [])` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `LENGTH (l:num list) = SUC n` THEN ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `l:num list` APPEND_BUTLAST_LAST) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `l0 = BUTLAST (l:num list)` THEN ABBREV_TAC `i = LAST (l:num list)` THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALL_APPEND; ALL; LENGTH_APPEND; LENGTH]) THEN
  SUBGOAL_THEN `LENGTH (l0:num list) = n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l0:num list`) THEN ASM_REWRITE_TAC[] THEN DISCH_TAC THEN
  X_GEN_TAC `H:real^(3,1)finite_sum->real^N` THEN STRIP_TAC THEN X_GEN_TAC `N:num` THEN
  REWRITE_TAC[ITERATED_PARTIAL_APPEND; iterated_partial] THEN
  SUBGOAL_THEN `!k. smooth_map_on (ns_local_domain h qb) (partial_derivative k (H:real^(3,1)finite_sum->real^N)) /\
                    (1 <= k /\ k <= 4 ==> ns_pf_tools_flat h qb (partial_derivative k H))` ASSUME_TAC THENL
   [GEN_TAC THEN ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE; NS_PF_TOOLS_FLAT_PD]; ALL_TAC] THEN
  SUBGOAL_THEN
   `!k. 1 <= k /\ k <= 4
        ==> ?C. !t z. z IN ns_local_domain h qb
                      ==> norm(iterated_partial l0
                                (\z. partial_derivative k (H:real^(3,1)finite_sum->real^N)
                                       (ns_rot (cos t) (sin t) z)) z)
                          <= abs C * ns_qq h z pow N` (LABEL_TAC "ih") THENL
   [REPEAT STRIP_TAC THEN
    FIRST_X_ASSUM(MP_TAC o SPEC `partial_derivative k (H:real^(3,1)finite_sum->real^N)` o
      check (fun th -> is_forall(concl th) && can (find_term (fun t -> t = `l0:num list`)) (concl th))) THEN
    ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `N:num`) THEN MATCH_MP_TAC MONO_EXISTS THEN
    X_GEN_TAC `C:real` THEN REPEAT STRIP_TAC THEN MATCH_MP_TAC NS_PF_TOOLS_BOUND_ABS THEN
    ASM_SIMP_TAC[REAL_POW_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!t z. z IN ns_local_domain h qb
     ==> (H:real^(3,1)finite_sum->real^N) differentiable (at (ns_rot (cos t) (sin t) z))`
  ASSUME_TAC THENL
   [REPEAT STRIP_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN
    EXISTS_TAC `ns_local_domain h qb` THEN ASM_SIMP_TAC[NS_PF_TOOLS_LD_ROT];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `!k1 k2. 1 <= k1 /\ k1 <= 4 /\ 1 <= k2 /\ k2 <= 4
      ==> ?C. !a b t z. abs a <= &1 /\ abs b <= &1 /\ z IN ns_local_domain h qb
                        ==> norm(iterated_partial l0
                                  (\z. a % partial_derivative k1 (H:real^(3,1)finite_sum->real^N)
                                                  (ns_rot (cos t) (sin t) z) +
                                       b % partial_derivative k2 H (ns_rot (cos t) (sin t) z)) z)
                            <= C * ns_qq h z pow N` (LABEL_TAC "comb") THENL
   [REPEAT STRIP_TAC THEN
    USE_THEN "ih" (MP_TAC o SPEC `k1:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `C1:real`)] THEN
    USE_THEN "ih" (MP_TAC o SPEC `k2:num`) THEN
    ANTS_TAC THENL [ASM_REWRITE_TAC[]; DISCH_THEN(X_CHOOSE_TAC `C2:real`)] THEN
    EXISTS_TAC `abs C1 + abs C2` THEN
    MAP_EVERY X_GEN_TAC [`a:real`; `b:real`; `t:real`; `z:real^(3,1)finite_sum`] THEN STRIP_TAC THEN
    MP_TAC(ISPECL [`l0:num list`; `ns_local_domain h qb`;
                   `\z. a % partial_derivative k1 (H:real^(3,1)finite_sum->real^N) (ns_rot (cos t) (sin t) z)`;
                   `\z. b % partial_derivative k2 (H:real^(3,1)finite_sum->real^N) (ns_rot (cos t) (sin t) z)`;
                   `z:real^(3,1)finite_sum`] NS_FL_ITERATED_PARTIAL_ADD) THEN
    REWRITE_TAC[] THEN ANTS_TAC THENL
     [ASM_REWRITE_TAC[] THEN CONJ_TAC THEN MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN
      ASM_SIMP_TAC[NS_PF_TOOLS_ROT_SMOOTH];
      DISCH_THEN SUBST1_TAC] THEN
    MP_TAC(ISPECL [`l0:num list`; `ns_local_domain h qb`; `a:real`;
                   `\z. partial_derivative k1 (H:real^(3,1)finite_sum->real^N) (ns_rot (cos t) (sin t) z)`]
           NS_PF_CLASSES_ITERATED_PARTIAL_CMUL) THEN
    MP_TAC(ISPECL [`l0:num list`; `ns_local_domain h qb`; `b:real`;
                   `\z. partial_derivative k2 (H:real^(3,1)finite_sum->real^N) (ns_rot (cos t) (sin t) z)`]
           NS_PF_CLASSES_ITERATED_PARTIAL_CMUL) THEN
    REWRITE_TAC[] THEN ASM_SIMP_TAC[NS_PF_TOOLS_ROT_SMOOTH] THEN REPEAT(DISCH_THEN(K ALL_TAC)) THEN
    TRANS_TAC REAL_LE_TRANS
      `abs a * norm(iterated_partial l0 (\z. partial_derivative k1 (H:real^(3,1)finite_sum->real^N)
                                                (ns_rot (cos t) (sin t) z)) z) +
       abs b * norm(iterated_partial l0 (\z. partial_derivative k2 H (ns_rot (cos t) (sin t) z)) z)` THEN
    CONJ_TAC THENL [REWRITE_TAC[GSYM NORM_MUL; NORM_TRIANGLE]; ALL_TAC] THEN
    REWRITE_TAC[REAL_ADD_RDISTRIB] THEN MATCH_MP_TAC REAL_LE_ADD2 THEN CONJ_TAC THEN
    GEN_REWRITE_TAC RAND_CONV [GSYM REAL_MUL_LID] THEN MATCH_MP_TAC REAL_LE_MUL2 THEN
    ASM_SIMP_TAC[REAL_ABS_POS; NORM_POS_LE];
    ALL_TAC] THEN
  SUBGOAL_THEN `i = 1 \/ i = 2 \/ i = 3 \/ i = 4` MP_TAC THENL
   [ASM_ARITH_TAC; ALL_TAC] THEN
  STRIP_TAC THEN FIRST_X_ASSUM SUBST_ALL_TAC THENL
   [USE_THEN "comb" (MP_TAC o SPECL [`1`; `2`]);
    USE_THEN "comb" (MP_TAC o SPECL [`1`; `2`]);
    USE_THEN "comb" (MP_TAC o SPECL [`3`; `3`]);
    USE_THEN "comb" (MP_TAC o SPECL [`4`; `4`])] THEN
  REWRITE_TAC[ARITH] THEN MATCH_MP_TAC MONO_EXISTS THEN X_GEN_TAC `C:real` THEN
  DISCH_TAC THEN MAP_EVERY X_GEN_TAC [`t:real`; `z:real^(3,1)finite_sum`] THEN DISCH_TAC THENL
   [FIRST_X_ASSUM(MP_TAC o SPECL [`cos t`; `sin t`; `t:real`; `z:real^(3,1)finite_sum`]);
    FIRST_X_ASSUM(MP_TAC o SPECL [`--(sin t)`; `cos t`; `t:real`; `z:real^(3,1)finite_sum`]);
    FIRST_X_ASSUM(MP_TAC o SPECL [`&1`; `&0`; `t:real`; `z:real^(3,1)finite_sum`]);
    FIRST_X_ASSUM(MP_TAC o SPECL [`&1`; `&0`; `t:real`; `z:real^(3,1)finite_sum`])] THEN
  ASM_REWRITE_TAC[COS_BOUND; SIN_BOUND; REAL_ABS_NEG; REAL_ABS_NUM; REAL_LE_REFL; REAL_POS] THEN
  MATCH_MP_TAC(REAL_ARITH `a = b ==> a <= c ==> b <= c`) THEN AP_TERM_TAC THEN
  MATCH_MP_TAC NS_FL_ITERATED_PARTIAL_LOCAL THEN EXISTS_TAC `ns_local_domain h qb` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  ASM_SIMP_TAC[NS_PF_TOOLS_PD_ROT; VECTOR_MUL_LID; VECTOR_MUL_LZERO; VECTOR_ADD_RID]);;

(* Iterated partials of a slice in the first-factor directions are the       *)
(* joint iterated partials.                                                   *)
let NS_PF_TOOLS_SLICE_ITER = prove
 (`!(W:real^((3,1)finite_sum,1)finite_sum->bool) (V:real^(3,1)finite_sum->bool) (t:real^1).
     open W /\ open V /\ (!z. z IN V ==> pastecart z t IN W)
     ==> !l. ALL (\i. 1 <= i /\ i <= 4) l
             ==> !(G:real^((3,1)finite_sum,1)finite_sum->real^N). smooth_map_on W G
                 ==> !z. z IN V
                         ==> iterated_partial l (\z. G(pastecart z t)) z = iterated_partial l G (pastecart z t)`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN LIST_INDUCT_TAC THEN REWRITE_TAC[iterated_partial; ALL] THEN
  STRIP_TAC THEN X_GEN_TAC `G:real^((3,1)finite_sum,1)finite_sum->real^N` THEN DISCH_TAC THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  SUBGOAL_THEN `smooth_map_on W (iterated_partial t' (G:real^((3,1)finite_sum,1)finite_sum->real^N))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[SMOOTH_MAP_ON_ITERATED_PARTIAL]; ALL_TAC] THEN
  TRANS_TAC EQ_TRANS
   `partial_derivative h (\z. iterated_partial t' (G:real^((3,1)finite_sum,1)finite_sum->real^N)
                                (pastecart z t)) z` THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC PARTIAL_DERIVATIVE_LOCAL_OPEN THEN EXISTS_TAC `V:real^(3,1)finite_sum->bool` THEN
    ASM_SIMP_TAC[];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\z (t:real^1). iterated_partial t' (G:real^((3,1)finite_sum,1)finite_sum->real^N)
                                    (pastecart z t)`;
                 `z:real^(3,1)finite_sum`; `t:real^1`; `h:num`] NS_PF_GRAPH_SLICE_PD) THEN
  REWRITE_TAC[PASTECART_FST_SND; ETA_AX] THEN
  ANTS_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_DIFFERENTIABLE THEN EXISTS_TAC `W:real^((3,1)finite_sum,1)finite_sum->bool` THEN
    ASM_SIMP_TAC[];
    DISCH_THEN SUBST1_TAC] THEN
  REWRITE_TAC[partial_derivative] THEN AP_TERM_TAC THEN MATCH_MP_TAC NS_PF_TOOLS_BASIS_PASTE THEN
  ASM_REWRITE_TAC[DIMINDEX_FINITE_SUM; DIMINDEX_3; DIMINDEX_1] THEN ASM_ARITH_TAC);;

(* Derivatives pass under the parametric integral (all orders).             *)
let NS_PF_TOOLS_PARAM_ITER = prove
 (`!(V:real^(3,1)finite_sum->bool) (W:real^((3,1)finite_sum,1)finite_sum->bool) a b.
     open V /\ open W /\ (!z t. z IN V /\ t IN interval[a,b] ==> pastecart z t IN W)
     ==> !n l. LENGTH l = n /\ ALL (\i. 1 <= i /\ i <= 4) l
               ==> !(G:real^((3,1)finite_sum,1)finite_sum->real^N). smooth_map_on W G
                   ==> !z. z IN V
                           ==> iterated_partial l (\z. integral (interval[a,b]) (\t. G(pastecart z t))) z =
                               integral (interval[a,b]) (\t. iterated_partial l G (pastecart z t))`,
  REPEAT GEN_TAC THEN STRIP_TAC THEN INDUCT_TAC THENL
   [SIMP_TAC[LENGTH_EQ_NIL; iterated_partial]; ALL_TAC] THEN
  X_GEN_TAC `l:num list` THEN STRIP_TAC THEN
  SUBGOAL_THEN `~(l:num list = [])` ASSUME_TAC THENL
   [DISCH_TAC THEN UNDISCH_TAC `LENGTH (l:num list) = SUC n` THEN ASM_REWRITE_TAC[LENGTH] THEN ARITH_TAC;
    ALL_TAC] THEN
  MP_TAC(ISPEC `l:num list` APPEND_BUTLAST_LAST) THEN ASM_REWRITE_TAC[] THEN
  ABBREV_TAC `l0 = BUTLAST (l:num list)` THEN ABBREV_TAC `i = LAST (l:num list)` THEN
  DISCH_THEN(SUBST_ALL_TAC o SYM) THEN
  RULE_ASSUM_TAC(REWRITE_RULE[ALL_APPEND; ALL; LENGTH_APPEND; LENGTH]) THEN
  SUBGOAL_THEN `LENGTH (l0:num list) = n` ASSUME_TAC THENL [ASM_ARITH_TAC; ALL_TAC] THEN
  X_GEN_TAC `G:real^((3,1)finite_sum,1)finite_sum->real^N` THEN DISCH_TAC THEN
  X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  REWRITE_TAC[ITERATED_PARTIAL_APPEND; iterated_partial] THEN
  SUBGOAL_THEN `smooth_map_on W (partial_derivative i (G:real^((3,1)finite_sum,1)finite_sum->real^N))`
  ASSUME_TAC THENL [ASM_SIMP_TAC[SMOOTH_MAP_ON_PARTIAL_DERIVATIVE]; ALL_TAC] THEN
  FIRST_X_ASSUM(MP_TAC o SPEC `l0:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `partial_derivative i (G:real^((3,1)finite_sum,1)finite_sum->real^N)`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(fun th -> REWRITE_TAC[GSYM(MATCH_MP th (ASSUME `(z:real^(3,1)finite_sum) IN V`))]) THEN
  MATCH_MP_TAC NS_FL_ITERATED_PARTIAL_LOCAL THEN EXISTS_TAC `V:real^(3,1)finite_sum->bool` THEN
  ASM_REWRITE_TAC[] THEN X_GEN_TAC `w:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  MP_TAC(ISPECL [`V:real^(3,1)finite_sum->bool`; `W:real^((3,1)finite_sum,1)finite_sum->bool`; `a:real^1`; `b:real^1`;
                 `G:real^((3,1)finite_sum,1)finite_sum->real^N`] NS_PARAM_INTEGRAL_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPECL [`w:real^(3,1)finite_sum`; `i:num`] o CONJUNCT2) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  MATCH_MP_TAC INTEGRAL_EQ THEN X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(ISPECL [`W:real^((3,1)finite_sum,1)finite_sum->bool`; `V:real^(3,1)finite_sum->bool`; `t:real^1`]
         NS_PF_TOOLS_SLICE_ITER) THEN
  ASM_SIMP_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `[i:num]`) THEN ASM_REWRITE_TAC[ALL] THEN
  DISCH_THEN(MP_TAC o SPEC `G:real^((3,1)finite_sum,1)finite_sum->real^N`) THEN
  ASM_SIMP_TAC[iterated_partial]);;

(* Joint smoothness of (z,t) |-> R_(-t) F(R_t z).                            *)
let NS_PF_TOOLS_OPEN_FSTPRE = prove
 (`!(S:real^(3,1)finite_sum->bool). open S ==> open {w:real^((3,1)finite_sum,1)finite_sum | fstcart w IN S}`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC CONTINUOUS_OPEN_PREIMAGE_UNIV THEN
  ASM_SIMP_TAC[LINEAR_CONTINUOUS_AT; LINEAR_FSTCART]);;

let NS_PF_TOOLS_SM_COMPONENT = prove
 (`!s (f:real^M->real^N) k. open s /\ smooth_map_on s f ==> smooth_map_on s (\x. lift(f x$k))`,
  REPEAT STRIP_TAC THEN
  MP_TAC(ISPECL [`s:real^M->bool`; `f:real^M->real^N`; `\v:real^N. lift(v$k)`] SMOOTH_MAP_ON_LINEAR_O) THEN
  ASM_REWRITE_TAC[LINEAR_LIFT_COMPONENT; o_DEF]);;

let NS_PF_TOOLS_GROT_SMOOTH = prove
 (`!h qb (F0:real^(3,1)finite_sum->real^3).
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_local_domain h qb) F0
     ==> smooth_map_on {w:real^((3,1)finite_sum,1)finite_sum | fstcart w IN ns_local_domain h qb}
           (\w. ns_rot3 (cos(drop(sndcart w))) (--(sin(drop(sndcart w))))
                  (F0(ns_rot (cos(drop(sndcart w))) (sin(drop(sndcart w))) (fstcart w))))`,
  REPEAT STRIP_TAC THEN
  ABBREV_TAC `Wd = {w:real^((3,1)finite_sum,1)finite_sum | fstcart w IN ns_local_domain h qb}` THEN
  SUBGOAL_THEN `open(ns_local_domain h qb) /\ open(Wd:real^((3,1)finite_sum,1)finite_sum->bool)`
  STRIP_ASSUME_TAC THENL
   [ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN] THEN EXPAND_TAC "Wd" THEN
    MATCH_MP_TAC NS_PF_TOOLS_OPEN_FSTPRE THEN ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on Wd (\w:real^((3,1)finite_sum,1)finite_sum. lift(cos(drop(sndcart w)))) /\
                smooth_map_on Wd (\w:real^((3,1)finite_sum,1)finite_sum. lift(sin(drop(sndcart w))))`
  STRIP_ASSUME_TAC THENL
   [CONJ_TAC THENL [MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_COS; MATCH_MP_TAC SMOOTH_MAP_ON_LIFT_SIN] THEN
    ASM_SIMP_TAC[NS_PF_CORE_SM_LINEAR; LINEAR_SNDCART];
    ALL_TAC] THEN
  SUBGOAL_THEN `!k. smooth_map_on Wd (\w:real^((3,1)finite_sum,1)finite_sum. lift((fstcart(fstcart w))$k))`
  ASSUME_TAC THENL
   [GEN_TAC THEN MATCH_MP_TAC NS_PF_CORE_SM_LINEAR THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[linear; FSTCART_ADD; FSTCART_CMUL; VECTOR_ADD_COMPONENT; VECTOR_MUL_COMPONENT;
                LIFT_ADD; LIFT_CMUL];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on Wd (\w:real^((3,1)finite_sum,1)finite_sum.
       ns_rot (cos(drop(sndcart w))) (sin(drop(sndcart w))) (fstcart w))` ASSUME_TAC THENL
   [REWRITE_TAC[ns_rot] THEN MATCH_MP_TAC SMOOTH_MAP_ON_PASTECART_OPEN THEN ASM_REWRITE_TAC[] THEN
    CONJ_TAC THENL
     [MATCH_MP_TAC NS_PF_SB_SMOOTH_VECTOR3 THEN ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN
      FIRST [MATCH_MP_TAC NS_PF_CYCLE_SM_SUB; MATCH_MP_TAC NS_PF_CYCLE_SM_ADD; ALL_TAC] THEN
      ASM_REWRITE_TAC[] THEN REPEAT CONJ_TAC THEN MATCH_MP_TAC NS_PF_SB_SM_MUL THEN ASM_REWRITE_TAC[];
      MATCH_MP_TAC NS_PF_CORE_SM_LINEAR THEN ASM_REWRITE_TAC[] THEN
      SUBGOAL_THEN `(\w:real^((3,1)finite_sum,1)finite_sum. sndcart(fstcart w)) = sndcart o fstcart`
      SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
      MATCH_MP_TAC LINEAR_COMPOSE THEN REWRITE_TAC[LINEAR_FSTCART; LINEAR_SNDCART]];
    ALL_TAC] THEN
  SUBGOAL_THEN
   `smooth_map_on Wd (\w:real^((3,1)finite_sum,1)finite_sum.
       (F0:real^(3,1)finite_sum->real^3) (ns_rot (cos(drop(sndcart w))) (sin(drop(sndcart w))) (fstcart w)))`
  ASSUME_TAC THENL
   [MP_TAC(ISPECL [`Wd:real^((3,1)finite_sum,1)finite_sum->bool`; `ns_local_domain h qb`;
                   `\w:real^((3,1)finite_sum,1)finite_sum.
                      ns_rot (cos(drop(sndcart w))) (sin(drop(sndcart w))) (fstcart w)`;
                   `F0:real^(3,1)finite_sum->real^3`] SMOOTH_MAP_ON_COMPOSE_OPEN) THEN
    ASM_REWRITE_TAC[o_DEF] THEN DISCH_THEN MATCH_MP_TAC THEN
    EXPAND_TAC "Wd" THEN REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; NS_PF_TOOLS_LD_ROT];
    ALL_TAC] THEN
  REWRITE_TAC[ns_rot3] THEN MATCH_MP_TAC NS_PF_SB_SMOOTH_VECTOR3 THEN ASM_REWRITE_TAC[] THEN
  REPEAT CONJ_TAC THEN
  FIRST [MATCH_MP_TAC NS_PF_CYCLE_SM_SUB; MATCH_MP_TAC NS_PF_CYCLE_SM_ADD; ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_TOOLS_SM_COMPONENT] THEN REPEAT CONJ_TAC THEN
  MATCH_MP_TAC NS_PF_SB_SM_MUL THEN ASM_SIMP_TAC[NS_PF_TOOLS_SM_COMPONENT] THEN
  REWRITE_TAC[LIFT_NEG] THEN MATCH_MP_TAC SMOOTH_MAP_ON_NEG_OPEN THEN ASM_REWRITE_TAC[]);;

let NS_PF_TOOLS_ROT3_INV = prove
 (`!cc ss (w:real^3). cc pow 2 + ss pow 2 = &1 ==> ns_rot3 cc ss (ns_rot3 cc (--ss) w) = w`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[ns_rot3; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN
  UNDISCH_TAC `cc pow 2 + ss pow 2 = &1` THEN CONV_TAC REAL_RING);;

let NS_PF_TOOLS_CYL2CART_CMUL = prove
 (`!(x:real^3) a (c:real^3). ns_cyl2cart x (a % c) = a % ns_cyl2cart x c`,
  REWRITE_TAC[ns_cyl2cart; VECTOR_MUL_COMPONENT] THEN VECTOR_ARITH_TAC);;

let NS_PF_TOOLS_TWOPI_CONTENT = prove
 (`content(interval[lift(&0),lift(&2 * pi)]) = &2 * pi`,
  SIMP_TAC[CONTENT_1; LIFT_DROP; REAL_LE_MUL; REAL_POS; PI_POS_LE] THEN REAL_ARITH_TAC);;

let NS_PF_TOOLS_COS_HAS = prove
 (`((\t:real^1. lift(cos(drop t))) has_integral vec 0) (interval[lift(&0),lift(&2 * pi)]) /\
   ((\t:real^1. lift(sin(drop t))) has_integral vec 0) (interval[lift(&0),lift(&2 * pi)])`,
  CONJ_TAC THEN MATCH_MP_TAC HAS_INTEGRAL_EQ THENL
   [EXISTS_TAC `\s:real^1. lift(Re(Cx(&1) * cexp(ii * Cx(&1 * drop s))))`;
    EXISTS_TAC `\s:real^1. lift(Re(--ii * cexp(ii * Cx(&1 * drop s))))`] THEN
  (CONJ_TAC THENL
    [X_GEN_TAC `s:real^1` THEN DISCH_TAC THEN REWRITE_TAC[] THEN AP_TERM_TAC THEN
     REWRITE_TAC[REAL_MUL_LID; CEXP_EULER; GSYM CX_COS; GSYM CX_SIN; COMPLEX_MUL_LID] THEN
     TRY(SUBGOAL_THEN `!a b. --ii * (Cx a + ii * Cx b) = Cx b - ii * Cx a` (fun th -> REWRITE_TAC[th]) THENL
         [REPEAT GEN_TAC THEN MP_TAC COMPLEX_POW_II_2 THEN CONV_TAC COMPLEX_RING; ALL_TAC]) THEN
     REWRITE_TAC[RE_ADD; RE_SUB; RE_CX; RE_MUL_II; IM_CX] THEN REAL_ARITH_TAC;
     MATCH_MP_TAC NS_PF_CORE_RE_ANGULAR_HAS THEN REWRITE_TAC[INTEGER_CLOSED] THEN REAL_ARITH_TAC]));;

(* The rotation average of a fixed vector is its axial part.                  *)
let NS_PF_TOOLS_ROT3_AVG = prove
 (`!w:real^3. ((\t:real^1. ns_rot3 (cos(drop t)) (--(sin(drop t))) w) has_integral
               ((&2 * pi) % (w$3 % basis 3))) (interval[lift(&0),lift(&2 * pi)])`,
  GEN_TAC THEN
  SUBGOAL_THEN
   `(\t:real^1. ns_rot3 (cos(drop t)) (--(sin(drop t))) w) =
    (\t. ((\y:real^1. drop y % vector[(w:real^3)$1; w$2; &0]) o (\t. lift(cos(drop t)))) t +
         ((\y:real^1. drop y % vector[w$2; --(w$1); &0]) o (\t. lift(sin(drop t)))) t +
         (\t. w$3 % basis 3:real^3) t)`
  SUBST1_TAC THENL
   [REWRITE_TAC[FUN_EQ_THM; o_THM; LIFT_DROP] THEN GEN_TAC THEN
    REWRITE_TAC[ns_rot3; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3; VECTOR_ADD_COMPONENT;
                VECTOR_MUL_COMPONENT] THEN
    SIMP_TAC[BASIS_COMPONENT; DIMINDEX_3; ARITH] THEN REAL_ARITH_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `(&2 * pi) % ((w:real^3)$3 % basis 3:real^3) =
                (\y:real^1. drop y % vector[w$1; w$2; &0]) (vec 0) +
                (\y:real^1. drop y % vector[w$2; --(w$1); &0]) (vec 0) +
                content(interval[lift(&0),lift(&2 * pi)]) % (w$3 % basis 3)` SUBST1_TAC THENL
   [REWRITE_TAC[DROP_VEC; VECTOR_MUL_LZERO; VECTOR_ADD_LID; NS_PF_TOOLS_TWOPI_CONTENT]; ALL_TAC] THEN
  MATCH_MP_TAC HAS_INTEGRAL_ADD THEN CONJ_TAC THENL
   [MP_TAC(ISPECL [`\t:real^1. lift(cos(drop t))`; `vec 0:real^1`; `interval[lift(&0),lift(&2 * pi)]`;
                   `\y:real^1. drop y % (vector[(w:real^3)$1; w$2; &0]:real^3)`] HAS_INTEGRAL_LINEAR) THEN
    REWRITE_TAC[NS_PF_TOOLS_COS_HAS; ETA_AX] THEN ANTS_TAC THENL
     [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC; REWRITE_TAC[]];
    MATCH_MP_TAC HAS_INTEGRAL_ADD THEN CONJ_TAC THENL
     [MP_TAC(ISPECL [`\t:real^1. lift(sin(drop t))`; `vec 0:real^1`; `interval[lift(&0),lift(&2 * pi)]`;
                     `\y:real^1. drop y % (vector[(w:real^3)$2; --(w$1); &0]:real^3)`] HAS_INTEGRAL_LINEAR) THEN
      REWRITE_TAC[NS_PF_TOOLS_COS_HAS; ETA_AX] THEN ANTS_TAC THENL
       [REWRITE_TAC[linear; DROP_ADD; DROP_CMUL] THEN VECTOR_ARITH_TAC; REWRITE_TAC[]];
      REWRITE_TAC[ETA_AX; HAS_INTEGRAL_CONST]]]);;

let NS_PF_TOOLS_ROT_AXIS = prove
 (`!cc ss (z:real^(3,1)finite_sum).
     (fstcart z)$1 pow 2 + (fstcart z)$2 pow 2 = &0 ==> ns_rot cc ss z = z`,
  REPEAT GEN_TAC THEN DISCH_TAC THEN
  SUBGOAL_THEN `(fstcart (z:real^(3,1)finite_sum))$1 pow 2 = &0 /\ (fstcart z)$2 pow 2 = &0` MP_TAC THENL
   [MP_TAC(SPEC `(fstcart (z:real^(3,1)finite_sum))$1` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `(fstcart (z:real^(3,1)finite_sum))$2` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
    REWRITE_TAC[REAL_POW_EQ_0; ARITH] THEN STRIP_TAC] THEN
  ONCE_REWRITE_TAC[PASTECART_EQ] THEN REWRITE_TAC[NS_PF_TOOLS_ROT_FST; NS_PF_TOOLS_ROT_SND] THEN
  ASM_REWRITE_TAC[ns_rot3; CART_EQ; DIMINDEX_3; FORALL_3; VECTOR_3] THEN REAL_ARITH_TAC);;

(* The rotated slices are continuous, hence integrable, in the angle.        *)
let NS_PF_TOOLS_GSLICE_INTEGRABLE = prove
 (`!h qb (F0:real^(3,1)finite_sum->real^3) (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_local_domain h qb) F0 /\ z IN ns_local_domain h qb
     ==> (\t. ns_rot3 (cos(drop t)) (--(sin(drop t))) (F0 (ns_rot (cos(drop t)) (sin(drop t)) z)))
           integrable_on interval[lift(&0),lift(&2 * pi)]`,
  REPEAT STRIP_TAC THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
  MP_TAC(ISPECL [`h:real`; `qb:real`; `F0:real^(3,1)finite_sum->real^3`] NS_PF_TOOLS_GROT_SMOOTH) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o MATCH_MP SMOOTH_MAP_ON_CONTINUOUS) THEN DISCH_TAC THEN
  SUBGOAL_THEN
   `(\t:real^1. ns_rot3 (cos(drop t)) (--(sin(drop t))) ((F0:real^(3,1)finite_sum->real^3)
                  (ns_rot (cos(drop t)) (sin(drop t)) z))) =
    (\w:real^((3,1)finite_sum,1)finite_sum. ns_rot3 (cos(drop(sndcart w))) (--(sin(drop(sndcart w))))
          (F0 (ns_rot (cos(drop(sndcart w))) (sin(drop(sndcart w))) (fstcart w)))) o (\t. pastecart z t)`
  SUBST1_TAC THENL [REWRITE_TAC[FUN_EQ_THM; o_THM; FSTCART_PASTECART; SNDCART_PASTECART]; ALL_TAC] THEN
  MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
   [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
    FIRST_X_ASSUM(MATCH_MP_TAC o MATCH_MP (REWRITE_RULE[IMP_CONJ] CONTINUOUS_ON_SUBSET)) THEN
    ASM_REWRITE_TAC[SUBSET; FORALL_IN_IMAGE; IN_ELIM_THM; FSTCART_PASTECART]]);;

(* The physical angular mean as a rotation average (axis included).          *)
let NS_PF_TOOLS_AMEAN_REP = prove
 (`!h qb (V:real^(3,1)finite_sum->real^2->real^3) (z:real^(3,1)finite_sum).
     &0 < h /\ h < &1 / &2 /\ smooth_map_on (ns_local_domain h qb) (ns_phys h V) /\
     z IN ns_local_domain h qb
     ==> ns_phys h (ns_amean V) z =
         inv(&2 * pi) %
         integral (interval[lift(&0),lift(&2 * pi)])
           (\t. ns_rot3 (cos(drop t)) (--(sin(drop t)))
                  (ns_phys h V (ns_rot (cos(drop t)) (sin(drop t)) z)))`,
  REPEAT STRIP_TAC THEN
  SUBGOAL_THEN `!t:real^1. (V:real^(3,1)finite_sum->real^2->real^3)
                             (ns_rot (cos(drop t)) (sin(drop t)) z) (ns_yph h (ns_mer z)) =
                           ns_phys h V (ns_rot (cos(drop t)) (sin(drop t)) z)` ASSUME_TAC THENL
   [GEN_TAC THEN REWRITE_TAC[ns_phys] THEN SIMP_TAC[NS_PF_CORE_MER_ROT; NS_PF_TOOLS_COS_SIN]; ALL_TAC] THEN
  GEN_REWRITE_TAC LAND_CONV [ns_phys] THEN REWRITE_TAC[ns_amean] THEN ASM_REWRITE_TAC[NS_PF_TOOLS_ROT_FST] THEN
  ABBREV_TAC `F0 = ns_phys h (V:real^(3,1)finite_sum->real^2->real^3)` THEN
  SUBGOAL_THEN `&0 < &2 * pi` ASSUME_TAC THENL [MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
  ASM_CASES_TAC `&0 < (fstcart (z:real^(3,1)finite_sum))$1 pow 2 + (fstcart z)$2 pow 2` THENL
   [SUBGOAL_THEN
     `!t:real^1. ns_cylc (ns_rot3 (cos(drop t)) (sin(drop t)) (fstcart z))
                         ((F0:real^(3,1)finite_sum->real^3) (ns_rot (cos(drop t)) (sin(drop t)) z)) =
                 ns_cylc (fstcart z) (ns_rot3 (cos(drop t)) (--(sin(drop t)))
                                       (F0 (ns_rot (cos(drop t)) (sin(drop t)) z)))`
    (fun th -> REWRITE_TAC[th]) THENL
     [GEN_TAC THEN
      MP_TAC(ISPECL [`cos(drop t)`; `sin(drop t)`; `fstcart(z:real^(3,1)finite_sum)`;
                     `ns_rot3 (cos(drop t)) (--(sin(drop t)))
                        ((F0:real^(3,1)finite_sum->real^3) (ns_rot (cos(drop t)) (sin(drop t)) z))`]
             NS_PF_TOOLS_CYLC_ROT3) THEN
      SIMP_TAC[NS_PF_TOOLS_COS_SIN; NS_PF_TOOLS_ROT3_INV];
      ALL_TAC] THEN
    MP_TAC(ISPECL [`\t. ns_rot3 (cos(drop t)) (--(sin(drop t)))
                          ((F0:real^(3,1)finite_sum->real^3) (ns_rot (cos(drop t)) (sin(drop t)) z))`;
                   `interval[lift(&0),lift(&2 * pi)]`; `ns_cylc (fstcart(z:real^(3,1)finite_sum))`]
           INTEGRAL_LINEAR) THEN
    ANTS_TAC THENL
     [REWRITE_TAC[NS_PF_CORE_CYLC_LINEAR] THEN EXPAND_TAC "F0" THEN
      MATCH_MP_TAC NS_PF_TOOLS_GSLICE_INTEGRABLE THEN MAP_EVERY EXISTS_TAC [`h:real`; `qb:real`] THEN
      ASM_REWRITE_TAC[];
      REWRITE_TAC[o_DEF] THEN DISCH_THEN SUBST1_TAC] THEN
    ASM_SIMP_TAC[NS_PF_TOOLS_CYL2CART_CMUL; NS_PF_TOOLS_CYL2CART_CYLC];
    ALL_TAC] THEN
  SUBGOAL_THEN `(fstcart (z:real^(3,1)finite_sum))$1 pow 2 + (fstcart z)$2 pow 2 = &0` ASSUME_TAC THENL
   [MP_TAC(SPEC `(fstcart (z:real^(3,1)finite_sum))$1` REAL_LE_POW_2) THEN
    MP_TAC(SPEC `(fstcart (z:real^(3,1)finite_sum))$2` REAL_LE_POW_2) THEN ASM_REAL_ARITH_TAC;
    ALL_TAC] THEN
  ASM_SIMP_TAC[NS_PF_TOOLS_ROT_AXIS] THEN
  SUBGOAL_THEN `!cc ss. ns_rot3 cc ss (fstcart (z:real^(3,1)finite_sum)) = fstcart z`
  (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT GEN_TAC THEN REWRITE_TAC[GSYM NS_PF_TOOLS_ROT_FST] THEN ASM_SIMP_TAC[NS_PF_TOOLS_ROT_AXIS];
    ALL_TAC] THEN
  REWRITE_TAC[INTEGRAL_CONST; NS_PF_TOOLS_TWOPI_CONTENT] THEN
  ASM_SIMP_TAC[NS_PF_TOOLS_CYL2CART_CMUL; NS_PF_TOOLS_CYL2CART_CYLC_AXIS] THEN
  MP_TAC(SPEC `(F0:real^(3,1)finite_sum->real^3) z` NS_PF_TOOLS_ROT3_AVG) THEN
  DISCH_THEN(SUBST1_TAC o MATCH_MP INTEGRAL_UNIQUE) THEN
  SUBGOAL_THEN `ns_cylc (fstcart (z:real^(3,1)finite_sum)) ((F0:real^(3,1)finite_sum->real^3) z)$3 =
                (F0 z)$3` SUBST1_TAC THENL [REWRITE_TAC[ns_cylc; VECTOR_3]; ALL_TAC] THEN
  REWRITE_TAC[VECTOR_MUL_ASSOC] THEN ASM_SIMP_TAC[REAL_MUL_LINV; REAL_LT_IMP_NZ; VECTOR_MUL_LID]);;

let NS_PF_TOOLS_ROT3_NORM = prove
 (`!cc ss (v:real^3). cc pow 2 + ss pow 2 = &1 ==> norm(ns_rot3 cc ss v) = norm v`,
  REPEAT STRIP_TAC THEN REWRITE_TAC[NORM_EQ; ns_rot3; DOT_3; VECTOR_3] THEN
  UNDISCH_TAC `cc pow 2 + ss pow 2 = &1` THEN CONV_TAC REAL_RING);;

(* NS_PF_TOOLS_AMEAN_FLAT: the angular mean of a flat field is flat.         *)
let NS_PF_TOOLS_AMEAN_FLAT = prove
 (`!h qb (V:real^(3,1)finite_sum->real^2->real^3).
    &0 < h /\ h < &1 / &2 /\
    smooth_map_on (ns_local_domain h qb) (ns_phys h V) /\
    (!l N. ALL (\i. 1 <= i /\ i <= 4) l
           ==> ?C. !z. z IN ns_local_domain h qb
                       ==> norm(iterated_partial l (ns_phys h V) z) <= C * ns_qq h z pow N)
    ==> smooth_map_on (ns_local_domain h qb) (ns_phys h (ns_amean V)) /\
        (!l N. ALL (\i. 1 <= i /\ i <= 4) l
               ==> ?C. !z. z IN ns_local_domain h qb
                           ==> norm(iterated_partial l (ns_phys h (ns_amean V)) z) <= C * ns_qq h z pow N)`,
  REPEAT GEN_TAC THEN
  DISCH_THEN(CONJUNCTS_THEN2 ASSUME_TAC (CONJUNCTS_THEN2 ASSUME_TAC
    (CONJUNCTS_THEN2 (LABEL_TAC "sm") (LABEL_TAC "fl")))) THEN
  ABBREV_TAC `G = \w:real^((3,1)finite_sum,1)finite_sum.
                    ns_rot3 (cos(drop(sndcart w))) (--(sin(drop(sndcart w))))
                      (ns_phys h (V:real^(3,1)finite_sum->real^2->real^3)
                         (ns_rot (cos(drop(sndcart w))) (sin(drop(sndcart w))) (fstcart w)))` THEN
  ABBREV_TAC `Wd = {w:real^((3,1)finite_sum,1)finite_sum | fstcart w IN ns_local_domain h qb}` THEN
  SUBGOAL_THEN `open(ns_local_domain h qb)` (LABEL_TAC "F1") THENL
   [ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN]; ALL_TAC] THEN
  SUBGOAL_THEN `open(Wd:real^((3,1)finite_sum,1)finite_sum->bool)` (LABEL_TAC "F2") THENL
   [EXPAND_TAC "Wd" THEN MATCH_MP_TAC NS_PF_TOOLS_OPEN_FSTPRE THEN ASM_SIMP_TAC[NS_LOC_DOMAIN_OPEN];
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on Wd (G:real^((3,1)finite_sum,1)finite_sum->real^3)` (LABEL_TAC "F3") THENL
   [MAP_EVERY EXPAND_TAC ["Wd"; "G"] THEN MATCH_MP_TAC NS_PF_TOOLS_GROT_SMOOTH THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ETA_AX] THEN USE_THEN "sm" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `!w t. w IN ns_local_domain h qb /\ t IN interval[lift(&0),lift(&2 * pi)]
                      ==> pastecart w t IN (Wd:real^((3,1)finite_sum,1)finite_sum->bool)` (LABEL_TAC "F4") THENL
   [EXPAND_TAC "Wd" THEN REWRITE_TAC[IN_ELIM_THM; FSTCART_PASTECART] THEN SIMP_TAC[]; ALL_TAC] THEN
  MP_TAC(ISPECL [`ns_local_domain h qb`; `Wd:real^((3,1)finite_sum,1)finite_sum->bool`;
                 `lift(&0)`; `lift(&2 * pi)`; `G:real^((3,1)finite_sum,1)finite_sum->real^3`]
         NS_PARAM_INTEGRAL_SMOOTH) THEN
  ANTS_TAC THENL
   [USE_THEN "F1" (fun t1 -> USE_THEN "F2" (fun t2 -> USE_THEN "F3" (fun t3 -> USE_THEN "F4" (fun t4 ->
      REWRITE_TAC[t1; t2; t3; t4]))));
    DISCH_THEN(LABEL_TAC "F5" o CONJUNCT1)] THEN
  SUBGOAL_THEN `!z. z IN ns_local_domain h qb
                ==> ns_phys h (ns_amean (V:real^(3,1)finite_sum->real^2->real^3)) z =
                    inv(&2 * pi) %
                    integral (interval[lift(&0),lift(&2 * pi)])
                      (\t. (G:real^((3,1)finite_sum,1)finite_sum->real^3) (pastecart z t))` (LABEL_TAC "rep") THENL
   [REPEAT STRIP_TAC THEN EXPAND_TAC "G" THEN REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
    MATCH_MP_TAC NS_PF_TOOLS_AMEAN_REP THEN EXISTS_TAC `qb:real` THEN ASM_REWRITE_TAC[] THEN
    REWRITE_TAC[ETA_AX] THEN USE_THEN "sm" ACCEPT_TAC;
    ALL_TAC] THEN
  SUBGOAL_THEN `smooth_map_on (ns_local_domain h qb)
                  (\z. inv(&2 * pi) % integral (interval[lift(&0),lift(&2 * pi)])
                                        (\t. (G:real^((3,1)finite_sum,1)finite_sum->real^3) (pastecart z t)))`
  (LABEL_TAC "F6") THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_CMUL_OPEN THEN USE_THEN "F1" (fun th -> REWRITE_TAC[th]) THEN
    USE_THEN "F5" ACCEPT_TAC;
    ALL_TAC] THEN
  CONJ_TAC THENL
   [MATCH_MP_TAC SMOOTH_MAP_ON_EQ_OPEN THEN
    EXISTS_TAC `\z. inv(&2 * pi) % integral (interval[lift(&0),lift(&2 * pi)])
                                     (\t. (G:real^((3,1)finite_sum,1)finite_sum->real^3) (pastecart z t))` THEN
    USE_THEN "F1" (fun th -> REWRITE_TAC[th]) THEN USE_THEN "F6" (fun th -> REWRITE_TAC[th]) THEN
    REPEAT STRIP_TAC THEN CONV_TAC SYM_CONV THEN USE_THEN "rep" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  MAP_EVERY X_GEN_TAC [`l:num list`; `N:num`] THEN DISCH_TAC THEN
  MP_TAC(INST_TYPE [`:3`,`:N`] (ISPECL [`h:real`; `qb:real`] NS_PF_TOOLS_ROTFLAT)) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `ns_phys h (V:real^(3,1)finite_sum->real^2->real^3)`) THEN
  ANTS_TAC THENL
   [USE_THEN "sm" (fun th -> REWRITE_TAC[th]) THEN REWRITE_TAC[ns_pf_tools_flat] THEN
    USE_THEN "fl" ACCEPT_TAC;
    ALL_TAC] THEN
  DISCH_THEN(X_CHOOSE_TAC `C:real` o SPEC `N:num`) THEN
  EXISTS_TAC `abs C` THEN X_GEN_TAC `z:real^(3,1)finite_sum` THEN DISCH_TAC THEN
  SUBGOAL_THEN `&0 <= ns_qq h z pow N` ASSUME_TAC THENL
   [MATCH_MP_TAC REAL_POW_LE THEN MATCH_MP_TAC REAL_LT_IMP_LE THEN MATCH_MP_TAC NS_PF_SB_QQ_POS THEN
    UNDISCH_TAC `(z:real^(3,1)finite_sum) IN ns_local_domain h qb` THEN
    ASM_SIMP_TAC[ns_local_domain; IN_ELIM_THM];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`l:num list`; `ns_local_domain h qb`;
                 `ns_phys h (ns_amean (V:real^(3,1)finite_sum->real^2->real^3))`;
                 `\z. inv(&2 * pi) % integral (interval[lift(&0),lift(&2 * pi)])
                                       (\t. (G:real^((3,1)finite_sum,1)finite_sum->real^3) (pastecart z t))`;
                 `z:real^(3,1)finite_sum`] NS_FL_ITERATED_PARTIAL_LOCAL) THEN
  ANTS_TAC THENL
   [USE_THEN "F1" (fun th -> REWRITE_TAC[th]) THEN ASM_REWRITE_TAC[] THEN
    USE_THEN "rep" (fun th -> SIMP_TAC[th]);
    DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(ISPECL [`l:num list`; `ns_local_domain h qb`; `inv(&2 * pi)`;
                 `\z. integral (interval[lift(&0),lift(&2 * pi)])
                        (\t. (G:real^((3,1)finite_sum,1)finite_sum->real^3) (pastecart z t))`]
         NS_PF_CLASSES_ITERATED_PARTIAL_CMUL) THEN
  ANTS_TAC THENL
   [USE_THEN "F1" (fun th -> REWRITE_TAC[th]) THEN USE_THEN "F5" ACCEPT_TAC;
    DISCH_THEN(MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
  MP_TAC(INST_TYPE [`:3`,`:N`] (ISPECL [`ns_local_domain h qb`; `Wd:real^((3,1)finite_sum,1)finite_sum->bool`;
                 `lift(&0)`; `lift(&2 * pi)`] NS_PF_TOOLS_PARAM_ITER)) THEN
  ANTS_TAC THENL
   [USE_THEN "F1" (fun t1 -> USE_THEN "F2" (fun t2 -> USE_THEN "F4" (fun t4 -> REWRITE_TAC[t1; t2; t4])));
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPECL [`LENGTH (l:num list)`; `l:num list`]) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN(MP_TAC o SPEC `G:real^((3,1)finite_sum,1)finite_sum->real^3`) THEN
  USE_THEN "F3" (fun th -> REWRITE_TAC[th]) THEN DISCH_THEN(MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN
  ASM_REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC THEN
  SUBGOAL_THEN `&0 < &2 * pi` ASSUME_TAC THENL [MP_TAC PI_POS THEN REAL_ARITH_TAC; ALL_TAC] THEN
  REWRITE_TAC[NORM_MUL; REAL_ABS_INV] THEN
  ASM_SIMP_TAC[REAL_ARITH `&0 < x ==> abs x = x`] THEN
  SUBGOAL_THEN `!a b. inv(&2 * pi) * a <= b <=> a <= b * (&2 * pi)` (fun th -> REWRITE_TAC[th]) THENL
   [REPEAT GEN_TAC THEN GEN_REWRITE_TAC (LAND_CONV o LAND_CONV) [REAL_MUL_SYM] THEN
    REWRITE_TAC[GSYM real_div] THEN ASM_SIMP_TAC[REAL_LE_LDIV_EQ];
    ALL_TAC] THEN
  MP_TAC(ISPECL [`\t. iterated_partial l (G:real^((3,1)finite_sum,1)finite_sum->real^3) (pastecart z t)`;
                 `lift(&0)`; `lift(&2 * pi)`;
                 `integral (interval[lift(&0),lift(&2 * pi)])
                    (\t. iterated_partial l (G:real^((3,1)finite_sum,1)finite_sum->real^3) (pastecart z t))`;
                 `abs C * ns_qq h z pow N`] HAS_INTEGRAL_BOUND) THEN
  REWRITE_TAC[NS_PF_TOOLS_TWOPI_CONTENT] THEN DISCH_THEN MATCH_MP_TAC THEN
  ASM_SIMP_TAC[REAL_LE_MUL; REAL_ABS_POS] THEN CONJ_TAC THENL
   [REWRITE_TAC[GSYM HAS_INTEGRAL_INTEGRAL] THEN MATCH_MP_TAC INTEGRABLE_CONTINUOUS THEN
    SUBGOAL_THEN `(\t. iterated_partial l (G:real^((3,1)finite_sum,1)finite_sum->real^3) (pastecart z t)) =
                  iterated_partial l G o (\t. pastecart z t)` SUBST1_TAC THENL
     [REWRITE_TAC[FUN_EQ_THM; o_THM]; ALL_TAC] THEN
    MATCH_MP_TAC CONTINUOUS_ON_COMPOSE THEN CONJ_TAC THENL
     [MATCH_MP_TAC CONTINUOUS_ON_PASTECART THEN REWRITE_TAC[CONTINUOUS_ON_CONST; CONTINUOUS_ON_ID];
      MATCH_MP_TAC CONTINUOUS_ON_SUBSET THEN EXISTS_TAC `Wd:real^((3,1)finite_sum,1)finite_sum->bool` THEN
      CONJ_TAC THENL
       [MATCH_MP_TAC SMOOTH_MAP_ON_CONTINUOUS THEN MATCH_MP_TAC SMOOTH_MAP_ON_ITERATED_PARTIAL THEN
        USE_THEN "F2" (fun t2 -> USE_THEN "F3" (fun t3 -> REWRITE_TAC[t2; t3]));
        REWRITE_TAC[SUBSET; FORALL_IN_IMAGE] THEN X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN
        USE_THEN "F4" MATCH_MP_TAC THEN ASM_REWRITE_TAC[]]];
    ALL_TAC] THEN
  X_GEN_TAC `t:real^1` THEN DISCH_TAC THEN REWRITE_TAC[] THEN
  MP_TAC(INST_TYPE [`:3`,`:N`] (ISPECL [`Wd:real^((3,1)finite_sum,1)finite_sum->bool`; `ns_local_domain h qb`; `t:real^1`]
         NS_PF_TOOLS_SLICE_ITER)) THEN
  ANTS_TAC THENL
   [USE_THEN "F1" (fun t1 -> USE_THEN "F2" (fun t2 -> REWRITE_TAC[t1; t2])) THEN
    REPEAT STRIP_TAC THEN USE_THEN "F4" MATCH_MP_TAC THEN ASM_REWRITE_TAC[];
    ALL_TAC] THEN
  DISCH_THEN(MP_TAC o SPEC `l:num list`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(MP_TAC o SPEC `G:real^((3,1)finite_sum,1)finite_sum->real^3`) THEN
  USE_THEN "F3" (fun th -> REWRITE_TAC[th]) THEN
  DISCH_THEN(MP_TAC o SPEC `z:real^(3,1)finite_sum`) THEN ASM_REWRITE_TAC[] THEN
  DISCH_THEN(SUBST1_TAC o SYM) THEN
  EXPAND_TAC "G" THEN REWRITE_TAC[FSTCART_PASTECART; SNDCART_PASTECART] THEN
  MP_TAC(ISPECL [`l:num list`; `ns_local_domain h qb`;
                 `\z. ns_phys h (V:real^(3,1)finite_sum->real^2->real^3) (ns_rot (cos(drop t)) (sin(drop t)) z)`;
                 `ns_rot3 (cos(drop t)) (--(sin(drop t)))`; `z:real^(3,1)finite_sum`]
         NS_FL_ITERATED_PARTIAL_LINEAR) THEN
  ANTS_TAC THENL
   [ASM_REWRITE_TAC[NS_PF_TOOLS_ROT3_LINEAR] THEN MATCH_MP_TAC NS_PF_TOOLS_ROT_SMOOTH THEN
    ASM_REWRITE_TAC[] THEN REWRITE_TAC[ETA_AX] THEN USE_THEN "sm" ACCEPT_TAC;
    REWRITE_TAC[] THEN DISCH_THEN SUBST1_TAC] THEN
  SIMP_TAC[NS_PF_TOOLS_ROT3_NORM; REAL_ARITH `c pow 2 + (--s) pow 2 = c pow 2 + s pow 2`;
           NS_PF_TOOLS_COS_SIN] THEN
  TRANS_TAC REAL_LE_TRANS `C * ns_qq h z pow N` THEN ASM_SIMP_TAC[] THEN
  MATCH_MP_TAC REAL_LE_RMUL THEN ASM_REWRITE_TAC[] THEN REAL_ARITH_TAC);;

print_string "NS_PF_TOOLS_F3_LOADED\n";;

