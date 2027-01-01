# Notes on the paper, the Clay problem text, and the Lean formalization

This file records what the HOL Light formalization found in its three sources:

- the paper: OpenAI, "Finite time blowup for Navier-Stokes" (166 pages, PDF of 2026-09-08);
- the Clay problem text: C. L. Fefferman, "Existence and smoothness of the Navier-Stokes equation",
  with its errata;
- the Lean formalization: openai/NavierStokesAndEuler at commit
  f9e8bc5b38b6e212696e8a30e3e91517af887bbd.

Conventions:

- Paper locations give the section, equation or result number, and the PDF page.
- Lean locations are file:line in that commit, relative to the directory NavierStokes/.
- HOL locations are theorem names and files src/<name>.ml of this repository.
- "Comparator closure" means the files imported by NavierStokes/ComparatorSolution.lean, which proves the
  Lean's Clay (C) and (D) theorems (609 files). "PaperResults closure" means the files imported by
  NavierStokes/PaperResults.lean. The repository root NavierStokes.lean imports both.
- Each note has an ID (P1, P2, ...) and one of four kinds:
  - gap: a fact used later but not stated, or a step asserted without argument;
  - imprecision: an inexact wording, condition or quantifier that does no harm;
  - typo;
  - cross-reference error.
- The Lean notes in Section 5 have IDs L1, L2, ...

## Summary

- No claimed mathematical error in the paper survived checking (Section 1).
- The notes are P1-P35:

  | kind | paper | Clay text | total |
  |---|---|---|---|
  | gap | 16 (P1-P16) | 1 (P34) | 17 |
  | imprecision | 16 (P17-P32) | 0 | 16 |
  | typo | 0 | 0 | 0 |
  | cross-reference error | 1 (P33) | 1 (P35) | 2 |

- The HOL development closes every gap in one of three ways:
  - by a stronger statement, proved from the paper's own construction;
  - by a proof of the missing step;
  - by a route that avoids the step.

  None of the gaps affects the main results.
- The gaps with the most effect on the formal statements:
  - Theorem 4.6 does not state properties that later sections use: the explicit flat weight, the
    terminal collar and a uniform analytic collar (P1, P2).
  - Proposition 5.5 does not state the base potential and its exterior gauge, or the bounds on the base
    that Section 9.5 uses (P7, P8).
  - The compatibility of the band charts in Sections 8-9 is argued only in outline (P10).
  - The density step in Lemma 6.2 is left out (P9).

## 1. Claimed errors

No claimed mathematical error in the paper survived checking.

- Three apparent errors in the proof of Lemma 10.5 (Section 10.3, PDF pp. 122-123) were artifacts of the
  PDF-to-text conversion.
  - pdftotext writes a superscript before a subscript, so phi_R^8 becomes "φ8R", which reads like
    phi_{8R}. This made the cutoff scales look inconsistent, an interpolation inequality look reversed,
    and an identity look false.
  - On the PDF, the proof uses powers of one cutoff, and every step is correct:
    - chi_R = phi_R^8, A_R = (int chi_R |grad w|^2)^(1/2) and B_R = ||phi_R^4 w||_6;
    - (10.17): B_R <= C ||grad(phi_R^4 w)||_2 <= C (A_R + R^-1 ||w||_2);
    - |grad chi_R| <= C R^-1 phi_R^7, since grad phi_R^8 = 8 phi_R^7 grad phi_R;
    - ||phi_R^3 w||_3 <= ||phi_R^2 w||_3 <= B_R^(1/2) ||w||_2^(1/2), since 0 <= phi_R <= 1;
    - phi_R^2 |w| = (phi_R^4 |w|)^(1/2) |w|^(1/2).
  - The Lean and the HOL proof of Lemma 10.5 (NS_R3_COMPARISON) use the same single-cutoff scheme.
- (10.19) (p. 123) reads R^-1 [(B+1) B^(1/2) + R^(-3/4) B^(3/4)], consistent with the rest of the
  proof. The Lean's flux bound has the same R^(-7/4) B^(3/4) term.
- Several apparent typos are also artifacts of the text extraction; the PDF is correct in each case:
  - (A.19), p. 133, which reads Amp^2 K_b - (1 - e^-26)/4;
  - the middle term (r'K - r'^2 K_r') f_r' of (A.54), p. 142;
  - d_r = 2((1+h) rho_g - h kappa_s) in (6.2), p. 63;
  - h_sigma ~ c_i sqrt(L_s) ~ S_*^(-1/2) in the proof of Proposition 7.5, p. 83;
  - xi = sqrt X in Lemma 5.1, p. 47;
  - the layout of (5.11), p. 49;
  - the closures in (6.13), p. 65, whose overlines the text loses;
  - the fraktur operators of (6.4), p. 63;
  - the arithmetic of (B.11), p. 146.
- Remarks on Lemma 10.5 (not errors):
  - It relies on Calderon-Zygmund L^p bounds for Riesz transforms, cited to Stein [20].
  - It works almost everywhere in t.
  - It is stated at viscosity one.
  - HOL takes a real-variable route that needs only an L^2 bound for a regularized Riesz operator, which
    it proves. NS_R3_COMPARISON holds at every t in [0, T] and every nu > 0.
  - The Lean works at nu = 1 on the open time interval. It avoids Calderon-Zygmund by letting the Riesz
    transforms act only on Schwartz test functions.

Passages that the formalization re-derived and found correct:

- Section 10.3 (Lemma 10.5):
  - (10.15) and the energy identity (pp. 121-123); the HOL identity, which is general in nu, is twice the
    paper's at nu = 1;
  - the conservative form and its signs, and the H^-s claims (pp. 121-122);
  - the Riesz multipliers, Delta pi_* and the kernel bound, including ||K_R||_{4/3}^{4/3} <= C R^-1 and
    the Young step (pp. 121-123);
  - (10.17)-(10.19) and the transport bound (pp. 122-123);
  - the Young example and the Gronwall formula (p. 123).
- Sections 4-5 and Appendices A-C:
  - Lemma 4.7 and Lemma A.2 (pp. 34, 127-128);
  - (5.28) (p. 57) and Proposition 5.3 (pp. 55-56);
  - Lemma 4.11 = C.1, with (C.5), (C.6), the regimes of (C.9) and (4.37) (pp. 39, 158-160);
  - the numbers in (A.19) (p. 133);
  - the constants of the pulse cone: sup(-2R^2 + 2.41R) = 0.726 < 0.74 and
    sup(-3.5R^2 + 4.82R) = 1.659 < 1.68 (p. 136);
  - (B.3) and (B.11) (pp. 145-146): the cubic 1 - t/2 + t^2/12 - t^3/144 is decreasing, its value at
    t = 2.05 is 305719/1152000 (about 0.2654), and the tail ratio t/((n+1)(n+2)) is below 1 from n = 4 on;
  - Propositions B.3 and B.5, Lemma B.4, Corollary B.6 and (B.32) of Lemma B.7 (pp. 148-154).
- Sections 6-9:
  - (6.7), where the constant 1/6 works (p. 64);
  - c_0^2 = (v_s - 2)/2 and lambda_0^2 = 2 a F_0^2 (1 - 2/v_s) in Section 7.1 (p. 74);
  - the area element |det(v_r, v_t)| = 1 + b_g^2 of (7.27) (p. 82);
  - Propositions 7.5 and 7.6 (pp. 82-84);
  - the remaining radial residual in the proof of Lemma 9.8 (p. 114), which is the flat A_0 term of
    Proposition 8.3, with P the first defect;
  - Step 4 of the proof of Proposition 9.9, against (4.25) and (4.29) (p. 116).

## 2. Gaps

### P1. Theorem 4.6(iv): the flat weight is abstract
- Location: Theorem 4.6(iv), (4.27), Section 4.4, p. 33; its proof, Section 4.6, p. 44; uses in (6.23)
  (Section 6.4, p. 69), in the proof of Lemma 8.2 (p. 91) and in the stress primitive of the proof of
  Proposition 9.3 (pp. 104-105).
- Kind: gap.
- Description:
  - Theorem 4.6(iv) asserts only an abstract smooth weight zeta, flat at both edges, with
    |T0| >= c zeta and |d^alpha T0| <= C zeta delta^-m.
  - Sections 6-9 use the explicit form (6.23), zeta = exp(-a_a/log^2(X/Xa) - a_b/log^2(Xb/X)). Section 6.4
    says "it may be written". Two uses depend on it:
    - in Lemma 8.2, s -> e^(-a_a/s^2) s^(-B) is increasing for small s;
    - in Proposition 9.3, int_0^delta s^-M e^(-a/s^2) <= C delta^(3-M) e^(-a/delta^2).
  - A weight with bumps also satisfies (iv), and for such a weight the integral of zeta from Xa to X is not
    bounded by zeta(X) delta^-d.
  - The proof of (iv) constructs the explicit weight zeta = exp(-c_a/y_a^2 - 4/y_b^2). So the theorem as
    stated is weaker than what is used, and the proof supplies what is needed.
- HOL: NS_THEOREM_4_6X_STATEMENT (src/ns_iface46x.ml) states Theorem 4.6 with the explicit weight (6.23)
  (definitions ns_flatw and ns_delta). NS_BP46_THEOREM_4_6X proves it.
- Lean: uses explicit weights (WeightedRadialPrimitive.lean:33, zeta; FlatCutoff.lean:26, edge).

### P2. Theorem 4.6: the terminal collar and a uniform analytic collar
- Location:
  - Theorem 4.6(i) and (iv), Section 4.4, pp. 32-33;
  - Lemma 4.9, (4.32), and Proposition 4.10(i), Section 4.5, p. 36;
  - Step 1 of the proof of Lemma 5.1, p. 47;
  - (5.13), p. 50; (5.43), p. 60;
  - Corollary B.6, p. 153.
- Kind: gap.
- Description: Section 5 uses two properties of the leading profile that Theorem 4.6 does not state.
  - The terminal collar, (A.12) and (4.32): T0 = e^(-4/y_b^2) y_b^(-+3) b near Xb. Theorem 4.6(iv) gives
    only c zeta <= |T0| <= C zeta delta^-m, from which (5.13) and (5.43) near Xb do not follow.
  - A uniform analytic collar.
    - Theorem 4.6(i) and Proposition 4.10(i) give eta-analyticity on one common complex neighbourhood.
    - Step 1 of the proof of Lemma 5.1 cites Theorem 4.6 for "bounded holomorphic coefficients and sources
      throughout 0 <= xi <= a", that is, bounds uniform in X.
    - Corollary B.6 states such bounds, but Theorem 4.6 does not carry them.
  - The paper's own proofs supply both properties.
- HOL:
  - NS_THEOREM_4_6X_STATEMENT (src/ns_iface46x.ml) adds both properties, besides the explicit weight of
    P1. The terminal collar is the predicate ns_p55_terminal and the uniform collar ns_p55_uniform_collar.
  - It also adds U(0,0) <> 0, which HOL's statement of Proposition 5.5 uses for the axis velocity; by
    (B.1), U(0,0) = j0 > 0.
  - NS_BP46_THEOREM_4_6X proves the strengthened statement, and Proposition 5.5 is proved for profiles
    with these properties (NS_P55_BASE_FIELD).
- Lean: the profile is a record chosen by Classical.choice (FinalSlowBase.lean:619, ProfileData;
  :634, actualProfile).

### P3. Lemma 4.8(iii): the cone on a transition interval
- Location: Lemma 4.8(iii), Section 4.5, p. 35; the proof of Proposition A.4, App. A.5, p. 135.
- Kind: gap.
- Description: The admissible cone on the transition into the constant-slope interval, which Lemma
  4.8(iii) includes, is asserted rather than argued. The missing step is easy: there b_s = 0 and
  a = 2 - 2l > 2.
- HOL: NS_LEMMA_4_8 proves Lemma 4.8. The cone estimates of Proposition A.4 are NS_T46L49R_CONE_A,
  NS_T46L49R_CONE_B and NS_T46L49R_CONE_C.
- Lean: proved in OutgoingNegativeSlopeCone.lean:75 (true_from_transition); the module documentation calls
  it "the missing transition interval". That file is in the PaperResults closure only, imported through
  PaperAdditionalResults. Whether the comparator closure needs only a relaxed cone there was not checked.

### P4. Lemma 5.1: the even-function descent
- Location: Lemma 5.1 and Step 3 of its proof, Section 5.1, pp. 47-49.
- Kind: gap.
- Description:
  - Step 3 obtains smoothness in X = xi^2 from even parity in xi through "Taylor's formula ... to every
    finite order". This only sketches the descent of even smooth functions (Whitney's theorem).
  - Step 1 also uses the cut, moment-corrected lower orders of Lemma 5.2 ("including their cutoffs and
    moment corrections"). So the two lemmas form one joint induction, although the paper presents them as
    separate results.
- HOL:
  - Two-sided smoothness at X = 0 comes from a smooth extension (src/ns_time_ext.ml), with no parity or
    Whitney descent.
  - The inner hierarchy is built uncut, as in the Lean (NS_LEMMA_5_1, src/ns_p55_l51.ml). This is
    consistent with the paper, because the corrections are supported to the right of the inner rectangle.
- Lean:
  - proves the descent (EvenSmoothDescent.lean:399, contDiffOn_descent_local);
  - builds the whole inner hierarchy uncut and cuts later, which Volterra causality allows
    (SlowRecursion.lean:1283, exists_local_slow_hierarchy).

### P5. Lemma 5.2, Steps 4 and 5
- Location: Lemma 5.2, (5.19) and (5.21), Section 5.2, p. 53; Step 5, p. 54.
- Kind: gap.
- Description:
  - Step 4 needs a careful extraction of coefficients and a domination argument for the subtracted n = 1
    integral, and the integration constant of T_1 depends on the order-0 moment identity. The paper does
    not spell these out.
  - In Step 5, "each derivative adds only a finite inverse power of delta_b" leaves out the supremum
    estimate along the backward integral.
- HOL:
  - Lemma 5.2 is NS_P55L52_LEMMA_5_2_UNIF (src/ns_p55_l52.ml), and the supremum estimate is
    NS_P55L52_FLAT_SUP.
  - The lemma is stated with the parameter regularity that it "retains" from Lemma 5.1 (p. 50):
    smoothness on a uniform strip, with uniform jets. This is the predicate ns_p55l52_unif
    (src/ns_p55_unif.ml), and Lemma 5.1 is proved in that form as NS_LEMMA_5_1_UNIF.
- Lean: not recorded.

### P6. Lemma 5.4: the coefficient bound for the slow residual
- Location: remark after the proof of Lemma 5.4, Section 5.4, p. 59.
- Kind: gap.
- Description: "On the common annular stress support, the cylindrical coefficients and each of their
  prescribed Cartesian derivatives are bounded by a fixed negative power of q." The claim is correct but
  not derived, and only X >= X0 is needed, not an annulus.
- HOL: NS_P55L54_SDIV_JET (src/ns_p55_l54.ml) proves it with a class of r-monomials
  c x1^a x2^b r^-(a+b+k), with weight k <= 1, which is closed under differentiation. Its jets are bounded by
  C max(1, 1/r)^(n+m), and 1/r <= (2 q X0)^(-1/2) where the stresses live.
- Lean: the generic summation theorem takes the coefficient bound as a hypothesis (hcoeff in
  GenericSummationRealization.lean:75, Result.flat_residual_of_raw_bounds; PaperResults closure only).

### P7. Proposition 5.5: the base potential and its exterior gauge
- Location:
  - Proposition 5.5, (5.41)-(5.44), Section 5.5, p. 60;
  - the Stokes streamfunctions (5.27), Section 5.4, p. 56;
  - Theorem 3.1(iii), (3.5), Section 3.4, p. 15;
  - Steps 2 and 4 of the proof of Proposition 9.9, Section 9.5, pp. 115-116;
  - Section 10.1, (10.1), p. 117.
- Kind: gap.
- Description:
  - Theorem 3.1(iii) needs a vector potential with A = 0 for X >= Xext. The proof of Proposition 9.9 and
    Section 10.1 take it from the construction behind Proposition 5.5: the Stokes streamfunctions S_n of
    (5.27), summed with the cutoffs chi(c_n q) "used in Proposition 5.5", vanish in the exterior because of
    the zero total axial moments (4.28) and (5.10).
  - Proposition 5.5 states neither the potentials nor the cutoff schedule nor this vanishing. The velocity
    alone does not determine the potential.
- HOL:
  - NS_PROPOSITION_5_5_STATEMENT (src/ns_base_iface.ml) exports the base vector potential A_B and the
    azimuthal field B_B with u_B = curl A_B + B_B. It also exports E_B = 0 for X >= Xb and the axis
    velocity.
  - NS_P55_BASE_FIELD (src/ns_p55_asm.ml) proves A_B = 0 for X >= Xe, for some Xe >= Xb and all t < 1,
    from the construction itself. By (5.27), A_n is a multiple of the radial average A_X(U_n). That average
    vanishes beyond X_p for n >= 1 by (5.12), and beyond Xv for n = 0, since M = X A_X(U) = 0 there. So
    Xe = Xb works.
- Lean: moves the axial part of the base potential into the direct field (LocalPotentialRebundle.lean:26-33
  and :180, exterior; PaperResults closure only).

### P8. Proposition 5.5 and bounds on the base as q -> 0
- Location: Step 1 of the proof of Proposition 9.9, Section 9.5, pp. 114-115; Proposition 5.5, (5.42),
  p. 60.
- Kind: gap.
- Description: Step 1 bounds the derivatives of the fixed base for all q -> 0 ("derivatives through order m
  are bounded by C_m q^-K_m (1 + |log q|) P_m"). Proposition 5.5 gives only (5.42), on a fixed rectangle
  [Xlo, Xhi] with Xlo > 0.
- HOL: the stage-0 hypotheses are required only on X-windows, which suffices because the increments are
  supported in the shell. Lemma 9.8 (NS_LEMMA_9_8) derives the window bounds for the base pressure from
  the residual identity.
- Lean: the corresponding stage bounds hold on the whole domain for velocity and pressure
  (WholeDomainPhysicalStageTheorem.lean:92, physical_stage_estimates; PaperResults closure only).

### P9. Lemma 6.2: Haar compatibility from characters
- Location: Step 1 of the proof of Lemma 6.2, (6.19), Section 6.3, p. 67.
- Kind: gap.
- Description: "Haar compatibility can be checked on Fourier characters" proves (6.19) only for
  trigonometric polynomials. Extending it to continuous f needs the density of trigonometric polynomials,
  or a uniqueness argument, which the paper does not state.
- HOL: NS_LEMMA_6_2 (src/ns_pf_torus.ml) avoids density.
  - It factors J_g = [[1,0],[-2,7]] [[2,1],[0,1]] [[1,0],[1,1]] into shears and scalings and applies
    Fubini and the one-dimensional periodic substitution.
  - NS_PF_TORUS_JPOW_HAAR gives the invariance under powers of J_g.
  - The deck count is an explicit 14-point fibre.
- Lean: has no single lemma. The 14^Delta lift count is in the PaperResults closure only
  (TorusCoverDegree.lean:296, card_liftedRectangles), and the comparator closure sums over lattice copies
  (TorusAverages.lean:77, torusCovering_measurePreserving).

### P10. Compatibility of the band charts
- Location:
  - Lemma 8.8 and the rank update, Section 8.6, pp. 98-99;
  - Section 8.7, pp. 99-100;
  - Step 2 of the proof of Proposition 9.6, p. 109 ("these definitions agree between charts");
  - Step 3 of that proof, p. 110.
- Kind: gap.
- Description: The paper argues this compatibility only in outline, through the physical definitions and
  the Fourier covariance (8.23).
  - The rank update reads a band's mean update in a neighbouring chart, so it assumes that the charts of
    different bands are compatible.
  - In Step 2 the band definitions are asserted to agree between charts.
  - In Step 3, Delta v and gamma_d are given band by band, while the correction state needs one global
    lifted field.
- HOL: proves the compatibility.
  - Section 8.7: NS_PF_RANKUPD_DEFECT_COMPAT, NS_PF_RANKUPD_TE_VIEW and NS_PF_RANKUPD_PM_RECON
    (src/ns_pf_rankupd_views.ml). They are proved for fields that are periodic and continuous on the chart
    slices, with regularity on the union of the chart regions.
  - Step 3: band compatibility comes from
    - the uniqueness of the torus inverse (NS_TI_UNIQUE);
    - the invariance of the torus measure under powers of J_g (NS_PF_TORUS_JPOW_HAAR);
    - J_g v_t = T_g v_t;
    - the exponent identities for c_n and Q.

    Then the bands are glued (NS_PF_S3_TINV_COMPAT, NS_PF_S3_L86_GLUE).
  - Step 2: the gluing across band charts is NS_PF_S2_SG_VIEW.
  - The constants for the profile derivatives, which must be uniform as T -> 0, come from the
    q-coordinates of Lemma 8.2 (NS_PF_RADIAL_COEFF_BOUND).
- Lean: has no band charts; it works with physical fields only.

### P11. Proposition 9.5: the residual of the base at the axis
- Location: Proposition 9.5 and its proof, Section 9.3, pp. 106-107; Definition 9.4, p. 106.
- Kind: gap.
- Description: The initial state must satisfy the residual decomposition of Definition 9.4 (through
  Proposition 9.3) also for the residual of the fixed base, including on the axis. This holds by
  axisymmetry, but the paper does not say so.
- HOL: proved in the initialization (NS_PF_SI_OLD_R, src/ns_pf_step_init.ml). The initial state carries
  the harmonics +-1 and +-2, because the self-interaction of the primary waves lives at +-2.
- Lean: the initial residual block is band-limited to 2 (ActualInitialization.lean:290,
  initialResidualBlock_band).

### P12. Lemma A.2: smoothness at the edges eta = +-1
- Location: Lemma A.2, App. A.1, p. 127.
- Kind: gap.
- Description: Lemma A.2 asserts that its solution is smooth in eta on the closed interval K = [-1, 1]. At
  eta = +-1 this needs a one-sided implicit function theorem or an extension of the data. The paper does
  not discuss this.
- HOL: profiles are smooth maps on open sets.
  - The one-sided regularity at eta = +-1 is replaced by bounds uniform on |eta| < 1. Where a derivative
    at eta = +-1 is needed, it is taken within [-1, 1] (NS_BP_PETA_LINE).
  - In the same convention, the heat factor H of Lemma A.6, which the paper gives as smooth from the right
    at Z = 0, is extended past Z = 0 by a Borel extension (NS_T46L49_HEAT_EXT, src/ns_t46_l49x_heat.ml).
- Lean:
  - In the comparator closure, Lemma A.2 is only a Banach fixed point without parameter smoothness
    (MomentRepair.lean:206, exists_unique_small_correction). The smooth-branch versions are in the
    PaperResults closure only (for example ClosedIntervalMomentRepair.lean:151).
  - For H, the Lean takes the same route as HOL (HeatProfileExtension.lean).

### P13. Proposition A.4: a cancellation hidden in (A.26)-(A.27)
- Location: App. A.5, (A.23), p. 133; (A.26)-(A.27), p. 135.
- Kind: gap.
- Description: The bound on N_s through N_s' + N_s = S_n, with a pressure source O(E^2 |eta|) "by (A.23)",
  is correct. It hides an exact cancellation, 5 P*^2 + T_2 - 2 C_p = int (A T_m)^2 theta^2, which keeps
  x rho_2 bounded out to e^(y_ps).
- HOL: makes N_s fully explicit on the window (NS_T46A4C_NM_WIN, src/ns_t46_a4c.ml).
- Lean: not recorded.

### P14. Proposition A.4: the pressure bound on the pulse
- Location: App. A.5, p. 136 ("The pressure normalized to vanish at radial infinity and its first eta
  derivative are O(E^2)").
- Kind: gap.
- Description: The bound |Pi|, |Pi_eta| <= C P^2 on the pulse is asserted without derivation.
- HOL: derives it from Pi_0 = -int F^2, a tail majorant and Lagrange interpolation, inside the pulse cone
  NS_T46L49R_CONE_B (src/ns_t46_a4d.ml). The proof is first order, through the exact identity
  beta u + v = R_b, instead of the twice-expanded convolution (A.28). The constants are explicit but cruder
  (e^146 where the paper has e^26).
- Lean: the pulse cone is PulseCone.lean:1885 (actual_pulse_cone). Its treatment of this bound is not
  recorded.

### P15. Proposition A.4: the exterior transition
- Location: App. A.5, the paragraph on profile interpolation and exterior transition, (A.31), p. 136.
- Kind: gap.
- Description: Two steps are not justified.
  - "The angular source is -l - h + theta f c_eta, so Q_s >= c lambda": a positive source alone gives no
    lower bound without a starting value.
  - The bound on |S_eta|/X needs S_eta(oo) = 0, and the paper does not say why it holds.
- HOL:
  - integrates (x^2 F Q_m)' = x F src forward from X_s, starting from Q_m(X_s) > 0, which the pulse cone
    NS_T46L49R_CONE_B provides. The backward formulas suffer catastrophic cancellation.
  - proves S_eta = Pi_eta = 0 beyond X_1 from eta-independence (NS_T46L49R_CONE_C, src/ns_t46_a4e.ml).
- Lean: not recorded.

### P16. Proposition A.10: hypotheses not listed
- Location: Proposition A.10, App. A.7, p. 142; (A.17), p. 132.
- Kind: gap.
- Description: The proposition is stated "under the regular axis and exact moment hypotheses of Lemma
  A.8". Its proof also needs the smallness of Propositions A.4 and A.7: (A.17), and -Z H'/H < h/4 for
  large XR.
- HOL: NS_T46L49_A10 (src/ns_t46_l49x.ml) assumes the properties of the prepared outer family (ns_l49_ext)
  together with the edge hypotheses (ns_l49_edge_hyp), so this smallness is part of its hypotheses.
- Lean: proves the cone by an exact equivalence rather than a large-amplitude limit
  (TerminalEdgeFactor.lean:1659, profile_true_cone).

## 3. Imprecisions and cross-reference errors

No typo in the paper is recorded. The apparent typos were text-extraction artifacts (Section 1).

### P17. Theorem 1.1 and the initial rest period
- Location: Theorem 1.1, Section 1, p. 1; Proposition 10.1, (10.2), Section 10.1, p. 117; proof of
  Corollary 10.6, Section 10.5, p. 125.
- Kind: imprecision.
- Description:
  - The introduction says that compact support also yields the construction on T^3 (Corollary 10.6).
  - The proof of Corollary 10.6 also uses that "the original fields and force vanish on an interval after
    their initial time", so that the compressed fields are smooth across t_0. For u and p this initial
    rest period comes from Proposition 10.1, (10.2); the printed Theorem 1.1 does not state it.
- HOL: Theorem 1.1 is stated with blowup candidates (ns_blowup_candidate, src/ns_spacetime.ml), which
  require u = p = 0 for t <= t0, for some t0 > 0. So NS_THEOREM_1_1 and NS_THEOREM_1_1_FULL are slightly
  stronger than the printed theorem on this point.
- Lean: proved as a separate theorem, theorem_1_1_with_initial_rest (R3/Theorem.lean:26), with u = p = 0
  for |t| <= 3/8.

### P18. Proposition 4.2: "the equations for vanishing leading residual stress"
- Location: Proposition 4.2 and (4.13), Section 4.1, p. 27.
- Kind: imprecision.
- Description: The proposition calls (4.13) "the equations for vanishing leading residual stress". Only the
  direction T0 = 0 => (4.13) is proved and used. The converse, that (4.13) forces T0 = 0, would need
  uniqueness of the axis-regular solutions of (4.9).
- HOL: NS_PROP_4_2 proves the direction that the construction uses: the tangential residuals are minus the
  cylindrical divergences of the stress. In the proof of Theorem 4.6, the condition on [0, Xa] is
  T0 = 0, from which (4.13) follows.
- Lean: the residual identity is LeadingStress.lean:571 (navierStokesResidual_tangential).

### P19. Lemma 4.4: derivatives at the joining radius
- Location: proof of Lemma 4.4, Section 4.2, p. 29.
- Kind: imprecision.
- Description: The proof argues: "The profiles agree on a radial interval, so their radial derivatives also
  agree." At X = Xh the profiles agree on one side only. So the radial derivatives there agree only because
  the profiles are differentiable at Xh. The same holds for the eta-derivatives at eta = +-1.
- HOL: NS_T46L44_PD_AGREE, uniqueness of the derivative on the closed box [Xh, X+1] x [-1, 1]. The
  integrability hypotheses of HOL's Lemma 4.4(i) are what the paper presupposes when it says that "the
  five integrals in (4.15) define smooth functions".
- Lean: not recorded.

### P20. Results stated or proved twice
- Location:
  - Theorem 4.6 (Section 4.4, pp. 32-34), proved in Section 4.6 (pp. 39-45) and again through
    Propositions C.2 and C.3 (pp. 161-165);
  - Lemma 4.11 (p. 38) = Lemma C.1 (p. 158);
  - Proposition 4.10, Section 4.5, pp. 36-38.
- Kind: imprecision.
- Description:
  - Theorem 4.6 has two proofs, and Lemma 4.11 = C.1 is stated twice.
  - Proposition 4.10 interleaves its quantifiers, and Xan is shrunk later.
- HOL: formalizes each argument once.
  - Theorem 4.6 follows Steps 1-4 of Section 4.6, with the radial modulation of Proposition C.2
    (NS_BP_MODULATION, src/ns_t46_mod.ml), in src/ns_t46_asm.ml.
  - Lemma 4.11 = C.1 is NS_LEMMA_4_11.
  - NS_PROP_4_10 has an explicit quantifier order.
- Lean: has no literal Theorem 4.6. Its profile is a record (P2).

### P21. Section 4.5: the C^k norm
- Location: Section 4.5, before Lemma 4.7, p. 34; Lemma A.2, (A.3), p. 127.
- Kind: imprecision.
- Description: With the norm ||f||_{C^k} = max_{j <= k} sup |d_eta^j f|, multiplication is
  submultiplicative only up to a factor 2^k. This does no harm, since Lemma A.2 measures beta_k and kappa_k
  as operator and bilinear norms on C^k.
- HOL: NS_LEMMA_4_7 (src/ns_t46_l47.ml) does not use the C^k Banach algebra. It uses a pointwise Banach
  fixed point, the smooth inverse function theorem (src/ns_smooth.ml) and an induction on the derivative
  order.
- Lean: contracts in the C^k Banach algebra, like the paper.

### P22. Lemma 4.8: the displayed smallness of h
- Location: Lemma 4.8, Section 4.5, p. 35.
- Kind: imprecision.
- Description: The displayed condition 0 < h < min{1/100, lambda, e^-Td} is a property of the chosen h. It
  is necessary but not sufficient for the construction ((A.6)). This does no harm, because h is existential
  in Theorems 3.1 and 4.6.
- HOL: the parameters are chosen existentially, with the smallness that the proof needs (NS_LEMMA_4_8,
  NS_LEMMA_4_9).
- Lean: requires h <= lambda 10^-5, 2h < lambda, h <= 10^-3 and P* >= exp(e^Md + 11) + 1.

### P23. Section 4.6, Step 2, and Proposition C.2: log X and the integer N
- Location: (4.38), Section 4.6, p. 41; proof of Proposition C.2, (C.12), App. C.2, p. 161.
- Kind: imprecision.
- Description:
  - A and B are extended by zero and evaluated at phi = N log X, which is undefined for X <= 0. This does
    no harm, since A = B = 0 for X <= Xm + delta.
  - "For an integer N >= 1": integrality is never used.
- HOL: NS_T46MOD_GLUE (src/ns_t46_mod.ml) glues the smooth composition on {X > 0} with the zero region,
  and N is real.
- Lean: localizedF also takes N real (ModulatedHistories.lean:355).

### P24. (5.18): the range of validity
- Location: (5.18), Section 5.2, p. 52.
- Kind: imprecision.
- Description: (5.18) is stated on the reserved patch I_mean. Its own argument gives it on
  [sup I_pos, oo), and the mean-patch clause needs that form.
- HOL: uses it on [sup I_pos, oo) (src/ns_p55_l52.ml).
- Lean: not recorded.

### P25. (5.35): an absorbed constant
- Location: Lemma 5.4, (5.35), Section 5.4, p. 58.
- Kind: imprecision.
- Description: (5.35) absorbs the constant 4 (3 from the curl, 1 from B) into
  2^-J q^(g_(J+1)/2 - ell'_m). This needs q <= 1/2, which holds since a_J >= a_1 > 1/q0 >= 1.
- HOL: the loss is explicit, ell'(m) = L(m+1) + 2 (NS_LEMMA_5_4, src/ns_p55_l54.ml).
- Lean: not recorded.

### P26. (6.3)-(6.4): the restriction r > 0
- Location: (6.3)-(6.4), Section 6.1, p. 63.
- Kind: imprecision.
- Description: The evaluation map and the operators d_r + d_r r^(d_r - 1) L_abs are correct for r > 0.
  The paper leaves this restriction implicit.
- HOL: second derivatives are taken on the open set {r > 0} (src/ns_pf_graph.ml).
- Lean: not recorded.

### P27. Lemma 6.1: the compact range of R needs a large first band
- Location: Section 6.2 before Lemma 6.1, p. 65; (6.14), p. 66.
- Kind: imprecision.
- Description: "On these supports, R lies in a fixed compact subinterval of (0, oo)" needs the mesh boxes to
  stay away from R = 0, that is, a large first band l0. The paper says only "if all bands have l >= l0" at
  (6.14).
- HOL: NS_PF_LABELS_LEMMA_6_1_LARGE (src/ns_pf_labels.ml) proves Lemma 6.1 for every geometry whose first
  band is above an explicit threshold N. The construction chooses its first band above N.
- Lean: uses explicit centers, closed sup-norm rectangles and an explicit 2250-colour palette
  (SlotGeometry.lean:410, exists_oriented_slots).

### P28. Informal definitions and a meta-statement in Sections 6-9
- Location: Definitions 6.4 and 6.5, Section 6.4, pp. 69-71; Proposition 9.3, Section 9.2, pp. 103-105;
  Lemma 9.7, Section 9.4, pp. 111-112.
- Kind: imprecision.
- Description:
  - Definitions 6.4-6.5 (the classes M_alpha, S_alpha and W_alpha) are informal about the "applicable
    common torus", about descent and about uniformity.
  - Proposition 9.3 is a meta-statement over arbitrary sequences of operations.
  - The derivative-count bookkeeping of Lemma 9.7 is informal.
- HOL:
  - The classes are definitions: ns_mcls, ns_scls, ns_wcls and ns_wcls_cut (src/ns_sec69_base.ml).
    Periodicity is required only on each band's chart domain.
  - The cut wave class carries a chart-local descent condition (ns_cdesc): a label's amplitude is invariant
    under the torus shifts of every band n with |n - l| <= 2 at points whose physical location lies in
    chart n. This is stronger than the paper's common-torus bookkeeping.
  - Proposition 9.3 is replaced by the explicit invariant ns_cstate, with one preservation lemma per
    operation (NS_PF_STEP_INIT, NS_PF_STEP_1 to NS_PF_STEP_4).
  - Classes of every derivative order make the bookkeeping of Lemma 9.7 unnecessary.
- Lean: makes the same choices: Frechet-jet classes (WeightedClasses.lean:107-122), an explicit invariant
  (CorrectionStep.lean:9408, CycleAnalyticInvariant) and classes of every order.

### P29. Proposition 9.5: "cancels ... exactly"
- Location: proof of Proposition 9.5, Section 9.3, p. 107; the same identity in Step 2 of the proof of
  Proposition 9.6, p. 109.
- Kind: imprecision.
- Description: The primary covariance "cancels the order-zero auxiliary radial-tangential stress tensor
  exactly, ... because the squared partition functions sum to one". The squared slow partition sums to one
  only from band n0 + 2 on; in the first two bands it is incomplete.
- HOL: the exact covariance identity is proved for bands n >= n0 + 2. The bands n0 and n0 + 1 are absorbed
  by a finite-band estimate: NS_PF_BST_MCLS_FINBAND in the initialization and NS_PF_S2_MCLS_RAISE in Step
  2. The class obtained is stronger than needed.
- Lean: not recorded.

### P30. Proposition B.5: one integration suffices
- Location: proof of Proposition B.5, App. B.6, p. 152.
- Kind: imprecision.
- Description: The proof says the moment and pressure differences lie in e_a y^6 C^oo "after their
  additional integration". One application of Lemma A.9 suffices. The deviation integrands are already
  flat-weighted and smooth, one step gives the factor y^3, and that is enough for the factorization (B.30).
- HOL: NS_T46P410B_FACTOR (src/ns_t46_p410fac.ml). It compares the constructed profile at X with the
  stress-free natural profile at psi(X), and never uses the reference profile of (B.26)-(B.29).
- Lean: not recorded.

### P31. Corollary B.6: locality of later modifications
- Location: Corollary B.6, App. B.6, p. 153.
- Kind: imprecision.
- Description: The statement that "all subsequent profile modifications are supported strictly to the
  right" is used to transfer the analytic collar to the final profile. The locality argument is left
  implicit.
- HOL: NS_T46P410B_COLLAR_CONN (src/ns_t46_p410colconn.ml) transfers the collar where the constructed and
  natural profiles agree (X < X0 e^(t_1) <= 12).
- Lean: not recorded.

### P32. Notation collisions
- Location: Sections 5-9 and Appendices B-C.
- Kind: imprecision.
- Description: Several symbols carry more than one meaning:
  - K, T0, q_*, gamma, H, B, P, M and L in Sections 6-9;
  - X_b = 100 in Appendix B;
  - X_+- in Section 5.2 and in Appendix C;
  - Pi_0, E_0, U_0, F, kappa and lambda.
- HOL: uses distinct names, for example Fp for the profile F.
- Lean: not recorded.

### P33. Proposition 9.6, Step 3: the source of F_ax
- Location: Step 3 of the proof of Proposition 9.6, Section 9.3, p. 110.
- Kind: cross-reference error.
- Description: F_ax is called "the flat axial reconstruction remainder from Lemma 8.6". It comes from
  Lemma 8.2, (8.7)-(8.8): Delta gamma - gamma_d = -A_1 gamma_d, which is flat because the Y-mean of
  gamma_d is 0.
- HOL: NS_PF_S3_ROW3 (src/ns_pf_step3.ml) uses NS_LEMMA_8_2 with e = 1.
- Lean: not recorded.

### Remarks: points that need care, which the paper handles
These are not issues in the paper, but a formal treatment has to respect them.
- Zero torus means:
  - A zero mean over the auxiliary torus does not force a quantity to vanish, or to be small, after
    restriction to the phase graph.
  - The paper never uses that implication. Its average-only improvements, (7.26), (7.30), Proposition 8.4,
    Corollary 8.5, (9.11) and Step 2 of Proposition 9.6, are used together with the exact temporal
    inverse of Lemma 8.6.
  - The one place where a zero mean gives smallness after restriction is (8.8). There the proof
    integrates by parts along the phase path and states that no estimate uniform in p is asserted.
  - HOL's invariant ns_cstate bounds the full E_theta and E_z, as Definition 9.4 does, not only their
    torus means.
  - The Lean proves the counterexample (L9).
- Smooth square roots in Lemma 4.11 = C.1: where the variance rho_l vanishes, smoothness rests on the
  exact root sqrt(rho) = zeta_L sqrt(v* - v_s) of (C.9) and the signed square root of V, as the paper
  proves (p. 160).
  - The Lean's SmoothLoop.lean (module documentation, line 16) states parameter smoothness through the
    amplitude, "avoiding an incorrect claim of smoothness of the square root at zero variance".
  - HOL's NS_LEMMA_4_11 uses a construction in which the variance is exactly mu^2 R, with R >= 1/4 and mu
    explicit.
- Uniqueness in Lemma 8.6: the uniqueness of the torus inverse rests on the completeness of the
  trigonometric system and on v_t . k <> 0 for k <> 0, which (6.7) gives.
  - HOL proves the uniqueness (NS_TI_UNIQUE, src/ns_torus_inv.ml).
  - The Lean defines the inverse as an explicit multiplier and does not prove uniqueness (L9).

## 4. The Clay problem text

### P34. Alternative (D) and the periodic pressure
- Location: Fefferman's statement (D) with conditions (8)-(11), and the errata at the end of the text.
- Kind: gap (the official errata close it).
- Description:
  - The errata require that the pressure also be periodic in (D): p(x + e_j, t) = p(x, t).
  - Without this condition the pressure could grow linearly in x, which amounts to an extra spatially
    uniform force. The uniqueness step of Corollary 10.6 (p. 126, "periodic integration removes both the
    transport and pressure terms") would then fail.
- HOL: NS_BREAKDOWN_PERIODIC_STATEMENT (src/ns_statement.ml) requires the pressure of a competitor to be
  periodic. The uniqueness step is NS_PERIODIC_UNIQUENESS (src/ns_periodic_uniq.ml). The independent
  formalization of (D) from Fefferman's text (audit/clay_blind.ml) is proved equivalent
  (NS_CLAY_D_EQUIV_BLIND, audit/ns_clay_equiv.ml).
- Lean: proves the errata version as well, as does the paper's Corollary 10.6.

### P35. The errata cite equation numbers two below the text
- Location: the errata at the end of Fefferman's text.
- Kind: cross-reference error.
- Description: The erratum's "Eqn (10)" (the weak formulation) is the text's (12). So the erratum's "Eqn
  (8)", where the periodic pressure condition is to be added, is the text's (10), the periodicity of u.
- HOL: nothing to do. The periodic pressure requirement is unambiguous, and the HOL statement, the paper and
  the Lean all prove the errata version.
- Lean: as for HOL.

## 5. Notes on the Lean formalization

These notes come from reading the Lean source at the pinned commit. The Lean checks were not re-run for
this comparison.

### L1. Scope and checks
- NavierStokes/ has 816 files and 429,279 lines.
- The comparator closure, which contains everything the Lean's Clay (C) and (D) theorems use, has 609 files
  and 382,514 lines.
- NavierStokes/ contains no sorry.
- formalization.yaml and ComparatorChallenges/NavierStokes.json permit only the axioms propext,
  Quot.sound and Classical.choice.
- ComparatorSolution.lean ends with #print axioms for the two theorems.
- The reference statements are in ComparatorChallenges/NavierStokes.lean (outside NavierStokes/), and an
  independent copy of the definitions is in ComparatorDefinitions.lean.
- In results.tsv, a Lean declaration marked [paper] is in the PaperResults closure only, one marked
  [unused] is in neither closure, and an unmarked one is in the comparator closure. The column lean_route
  says whether the Lean counterpart of a result is on the comparator path ("comparator closure", 70 rows),
  takes a different route there ("different route", 10), is in the PaperResults closure only (2), or has
  no separate counterpart (2: Definitions 3.2 and 3.3).

### L2. The stage-estimate inputs are constructed
- ActualCandidateAssembly.estimates (ActualCandidateAssembly.lean:1090) applies
  GluedStageEstimates.actualStageEstimates to constructed representations and physical data
  (representations and physicalData, defined in the same file).
- The closed theorems selected_witness (:1177) and selected_candidate (:1183) follow.
- So the Lean's (C) and (D) do not rest on external stage-estimate inputs.

### L3. Theorem 3.1 in the Lean
- The comparator closure does not prove Theorem 3.1 as printed. It contains neither the exterior formula
  of 3.1(iii), nor the O(q^N) bound on X-windows, nor the ray growth (iv). Instead it uses finite-stage
  estimates (MixedCandidateAssembly.lean:29, StageEstimates) and axial blowup at the origin
  (FinalSlowBase.lean:372, axis_tendsto).
- The PaperResults closure contains the unconditional LocalPaper.local_theorem (LocalPaperTheorem.lean:179,
  "The complete local theorem, with no finite-stage or schedule hypotheses"). Its Properties include
  all-order residual flatness, the heat exterior, angular growth and compatible endpoint extensions.
- LocalPaperHeat.lean:40 (Properties.exterior_heat_equation) states the radial heat equation
  -K_tau = K_rr + K_r/r - K/r^2 for all tau > 0 and r > 0.
- Both files are in the import closures of NavierStokes/PaperResults.lean and of the repository root,
  but not in the smaller comparator closure.
- In HOL, Theorem 3.1 with the heat equation is NS_THEOREM_3_1_HEAT (src/ns_thm31_heat.ml).

### L4. Where the Lean repairs or deviates from the paper
- Lemma 10.5: Riesz transforms act only on Schwartz test functions, with Holder L^(6/5) x L^6 for the
  local term. This avoids Calderon-Zygmund bounds and changes the flux envelope.
- It also:
  - proves the transition cone of Lemma 4.8 (P3), in the PaperResults closure only;
  - uses tighter thresholds (P22);
  - uses explicit weights (P1);
  - rebundles the base potential (P7), in the PaperResults closure only;
  - uses an explicit cycle invariant and classes of every order (P28);
  - builds an uncut inner hierarchy and proves the even-function descent (P4).
- The repository also contains a first R^3 pressure route (40 files, about 6.6K lines) that neither root
  imports.

### L5. The exponent ledger
- ExponentLedger.lean:304 (all_stage_arithmetic) is not linked by name to the invariant
  CycleAnalyticInvariant (CorrectionStep.lean:9408), where the exponents 17/25, 19/10 and 9/10 appear as
  literals. This is a consistency risk, not an error.
- In HOL, the ledger NS_LEDGER (src/ns_sec69_asm.ml) is proved from the exponent definitions ns_Bexp,
  ns_Cexp and ns_Hexp.

### L6. The comparator closure and the PaperResults closure
- BaseWitnessClosure.lean is in neither closure.
- theorem_1_1_with_dissipation is R3/Theorem.lean:66.
- Several literal Appendix A and B files are in the PaperResults closure only: AppendixHeatResults,
  AppendixJoiningResults, ReferenceEndpointRate, ReferenceUniformStocks and TerminalEdgePaper.
- In the comparator closure, Lemma A.2 is only MomentRepair.exists_unique_small_correction
  (MomentRepair.lean:206), without parameter smoothness (P12).
- Appendix B:
  - The comparator closure proves the axis bounds for h, j0 <= 10^-3.
  - The printed range h <= 1/100, j0 <= 1/20 is the structure NaturalAxisRange.Parameters, which is in
    the comparator closure, and it is only partly checked.
  - The explicit bound (B.11), 305719/1152000 <= f0 <= 1, is AxisModelBounds.lean, in the PaperResults
    closure only.
  - HOL needs one admissible h for Theorem 4.6. Its Theorem 4.6 has 0 < h < 1/100.

### L7. Theorem 4.6(iii): the closed annulus
- Theorem 4.6(iii) states a uniform cone margin on the closed annulus [Xa, Xb] x [-1, 1], and Section 7
  uses it there (p. 74).
- The Lean proves the cone only pointwise on the open annulus (LeadingStressWeights.lean:453, FullTrueCone),
  plus factorizations at the edges.
- HOL states and proves the margin on the closed annulus (NS_THEOREM_4_6_STATEMENT, NS_BP_THEOREM_4_6).

### L8. Derivative counts and stage estimates
- Lemma 8.2: the Lean needs m + 6p torus derivatives, where the paper counts m + p + 3
  (UniformFourierAlias.lean:864, exactAlias_finiteJets).
- Lemma 8.6, (8.19): the Lean's inverse loses five derivatives (SmoothFamilyTorusInverse.lean:865). The
  paper and HOL (NS_TI_INVERSE) lose four.
- Lemma 9.8, (9.18): the Lean uses the gain hj/10, with no flat term and no log factor, and bounds the
  residual only eventually near (1, 0) (GluedStageEstimates.lean:684 and :727). Its increment j+1 is the
  paper's stage j.
- (6.31): the Lean's W.W in M holds without the temporal-cutoff hypothesis of (6.31)
  (WeightedClasses.lean:413, WaveClass.bilinear_mean).
- Classes of every derivative order make all of these harmless.

### L9. Other observations
- GraphRestriction.lean, in neither closure, proves zero_mean_does_not_force_zero (:145). Its witness is
  cos(y1 - gamma(x)1) (:101-102): a zero auxiliary mean on the torus does not force zero after restriction
  to the graph (see the remarks at the end of Section 3).
- Torus inverse: the Lean defines it as an explicit multiplier and never proves its uniqueness.
  TorusInverse.lean:586 (zero_mean_series_has_smooth_inverse) assumes that the input is already a rapidly
  decaying Fourier series.
- Adjacency: SlotColoring.lean:116 (Adj) has the band-index bound |l - l'| <= 4 as a field of the
  adjacency relation, as in the paper's interaction graph (proof of Lemma 6.1, p. 65). HOL derives the
  bound from overlapping supports.
- The Lean has no band charts (P10).
- Lemma 5.1: the Lean keeps the parameter neighbourhood fixed across orders, which is stronger. HOL lets it
  shrink with the order, which the paper allows.
- (B.3): the Lean proves the smoothness of phi_s only on the window, via a complex primitive. HOL proves it
  on all of R.
