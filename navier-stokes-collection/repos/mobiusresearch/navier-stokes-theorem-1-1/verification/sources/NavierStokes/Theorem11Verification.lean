/-
Copyright 2026. Licensed under the Apache License, Version 2.0.

Verification extension for Theorem 1.1 of OpenAI, Finite Time Blowup for
Navier–Stokes (PDF SHA-256 in the accompanying provenance record).
This derives a stronger public theorem from the construction at upstream commit
8937a8f4cbc7abaab5e9e97d1cc7f5d2319d9538. It adds the positive-time force cutoff,
uniform energy assembly, spatial viscosity scaling and nonexistence conclusion.
It is not an independent construction of the singular solution.
-/
import NavierStokes.R3.ProblemStatement
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic
import NavierStokes.R3ActualCandidate
import NavierStokes.R3.CompactEnergy
import NavierStokes.R3.WholeSpaceUniqueness


noncomputable section
open Set MeasureTheory
open scoped ContDiff
open NavierStokes.ProblemStatement
namespace Theorem11Verification

def spatialScale {V : Type*} [SMul ℝ V] (a b : ℝ) (g : SpaceTime → V) : SpaceTime → V :=
  fun z => a • g (z.1, b • z.2)

theorem scale_time (a b : ℝ) (u : VelocityField) (t : ℝ) (x : Space) :
    temporalDerivative (spatialScale a b u) t x = a • temporalDerivative u t (b • x) := by
  unfold temporalDerivative spatialScale
  rw [← Pi.smul_def, fderiv_const_smul_field]
  rfl

theorem scale_space (a b : ℝ) (u : VelocityField) (t : ℝ) (x : Space) :
    spatialDerivative (spatialScale a b u) t x = (a*b) • spatialDerivative u t (b • x) := by
  unfold spatialDerivative spatialScale
  rw [← Pi.smul_def, fderiv_const_smul_field]
  simp only [Pi.smul_apply]
  rw [fderiv_comp_smul b (f := fun y => u (t,y))]
  simp only [smul_smul]

theorem scale_divergence (a b : ℝ) (u : VelocityField) (t : ℝ) (x : Space) :
    spatialDivergence (spatialScale a b u) t x = (a*b) * spatialDivergence u t (b • x) := by
  simp [spatialDivergence, scale_space, Finset.mul_sum]

theorem scale_advection (a b : ℝ) (u : VelocityField) (t : ℝ) (x : Space) :
    advection (spatialScale a b u) t x = (a*a*b) • advection u t (b • x) := by
  simp [advection, scale_space, spatialScale, smul_smul, mul_comm, mul_left_comm]

theorem scale_gradient (a b : ℝ) (p : PressureField) (t : ℝ) (x : Space) :
    pressureGradient (spatialScale a b p) t x = (a*b) • pressureGradient p t (b • x) := by
  unfold pressureGradient spatialScale
  simp only [← Pi.smul_def, fderiv_const_smul_field, Pi.smul_apply]
  simp only [fderiv_comp_smul b (f := fun y => p (t,y))]
  simp [smul_smul, Finset.smul_sum]

theorem scale_laplacian (a b : ℝ) (u : VelocityField) (t : ℝ) (x : Space) :
    spatialLaplacian (spatialScale a b u) t x = (a*b*b) • spatialLaplacian u t (b • x) := by
  simp only [spatialLaplacian, scale_space, smul_apply]
  simp only [← Pi.smul_def, fderiv_const_smul_field, Pi.smul_apply]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_comp_smul b (f := fun y => spatialDerivative u t y (coordinateVector i))]
  simp [smul_smul]

theorem scale_residual (ν a : ℝ) (ha : a ≠ 0) (u : VelocityField) (p : PressureField)
    (t : ℝ) (x : Space) :
    NavierStokesR3.ProblemStatement.navierStokesResidual (a^2*ν)
      (spatialScale a a⁻¹ u) (spatialScale (a^2) a⁻¹ p) t x =
      a • NavierStokesR3.ProblemStatement.navierStokesResidual ν u p t (a⁻¹ • x) := by
  simp only [NavierStokesR3.ProblemStatement.navierStokesResidual, scale_time,
    scale_advection, scale_laplacian, scale_gradient, smul_add, smul_sub, smul_smul]
  congr 2 <;> congr 1 <;> field_simp

theorem scale_smooth {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : SpaceTime → V} {times : Set ℝ} (hg : ContDiffOn ℝ ∞ g (times ×ˢ univ))
    (a b : ℝ) : ContDiffOn ℝ ∞ (spatialScale a b g) (times ×ˢ univ) := by
  have hm : ContDiff ℝ ∞ (fun z : SpaceTime => (z.1, b • z.2)) := by fun_prop
  exact (hg.comp hm.contDiffOn (fun z hz => ⟨hz.1, mem_univ _⟩)).const_smul a

theorem scale_energy {u : VelocityField} {times : Set ℝ}
    (hu : NavierStokesR3.ProblemStatement.UniformFiniteEnergy times u)
    (a b : ℝ) (hb : b ≠ 0) :
    NavierStokesR3.ProblemStatement.UniformFiniteEnergy times (spatialScale a b u) := by
  obtain ⟨E,hE,he⟩ := hu
  let c : ℝ := a^2 * |(b ^ Module.finrank ℝ Space)⁻¹|
  have hc : 0 ≤ c := mul_nonneg (sq_nonneg a) (abs_nonneg _)
  refine ⟨c*E, mul_nonneg hc hE, ?_⟩
  intro t ht
  have hn : (fun x => ‖spatialScale a b u (t,x)‖^2) =
      (fun x => a^2 * ‖u (t,b • x)‖^2) := by
    funext x
    simp [spatialScale, norm_smul, mul_pow, sq_abs]
  constructor
  · change Integrable (fun x : Space => ‖spatialScale a b u (t,x)‖^2) volume
    rw [hn]
    exact ((integrable_comp_smul_iff volume (fun x : Space => ‖u (t,x)‖^2) hb).2 (he t ht).1).const_mul _
  · change (1/2:ℝ) * (∫ x, ‖spatialScale a b u (t,x)‖^2) ≤ c*E
    rw [hn, integral_const_mul, Measure.integral_comp_smul volume (fun x : Space => ‖u (t,x)‖^2) b]
    have hh := mul_le_mul_of_nonneg_left (he t ht).2 hc
    change c * ((1/2:ℝ) * (∫ x, ‖u (t,x)‖^2)) ≤ c*E at hh
    simpa only [c, smul_eq_mul, mul_assoc, mul_left_comm, mul_comm] using hh


theorem scale_candidate {ν : ℝ} {u f : VelocityField} {p : PressureField}
    {K : Set Space} (h : NavierStokesR3.ProblemStatement.CandidateProperties ν u p f K)
    (a : ℝ) (ha : 0 < a) :
    NavierStokesR3.ProblemStatement.CandidateProperties (a^2*ν)
      (spatialScale a a⁻¹ u) (spatialScale (a^2) a⁻¹ p)
      (spatialScale a a⁻¹ f) ((fun x => a • x) '' K) := by
  have hK : IsCompact ((fun x => a • x) '' K) :=
    h.support_compact.image (by fun_prop)
  have supp {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
      (g : SpaceTime → V) (b : ℝ) (t : ℝ)
      (hs : tsupport (fun x => g (t,x)) ⊆ K) :
      tsupport (fun x => spatialScale b a⁻¹ g (t,x)) ⊆ (fun x => a • x) '' K := by
    apply closure_minimal _ hK.isClosed
    intro x hx
    have hg : g (t, a⁻¹ • x) ≠ 0 := by
      intro hz
      exact hx (by simp [spatialScale,hz])
    exact ⟨a⁻¹ • x, hs (subset_closure hg), by simp [smul_smul, ha.ne']⟩
  have hfs : tsupport (spatialScale a a⁻¹ f) ⊆
      (fun z : SpaceTime => (z.1, a • z.2)) '' tsupport f := by
    apply closure_minimal _ ((h.force_support.1.image (by fun_prop)).isClosed)
    intro z hz
    have hg : f (z.1, a⁻¹ • z.2) ≠ 0 := by
      intro he
      exact hz (by simp [spatialScale,he])
    exact ⟨(z.1,a⁻¹ • z.2), subset_closure hg, by simp [smul_smul,ha.ne']⟩
  refine ⟨scale_smooth h.velocity_smooth a a⁻¹,
    scale_smooth h.pressure_smooth (a^2) a⁻¹, hK,
    (fun t ht => supp u a t (h.velocity_support t ht)),
    (fun t ht => supp p (a^2) t (h.pressure_support t ht)),
    ?_, ?_, ?_, ?_, ?_, scale_energy h.energy_bounded a a⁻¹ (inv_ne_zero ha.ne'), ?_⟩
  · have hm : ContDiff ℝ ∞ (fun z : SpaceTime => (z.1, a⁻¹ • z.2)) := by fun_prop
    exact (h.force_smooth.comp hm).const_smul a
  · refine ⟨(h.force_support.1.image (by fun_prop)).of_isClosed_subset isClosed_closure hfs, ?_⟩
    intro z hz
    obtain ⟨w,hw,he⟩ := hfs hz
    have hw0 := (h.force_support.2 hw).1
    change 0 < z.1 ∧ z.2 ∈ (univ : Set Space)
    exact ⟨by rw [← he]; exact hw0, mem_univ _⟩
  · intro x
    simp [spatialScale,h.zero_initial_velocity]
  · intro t ht x
    rw [scale_divergence, h.divergence_free t ht]
    simp
  · intro t ht x
    rw [scale_residual ν a ha.ne', h.navier_stokes t ht]
    rfl
  · intro M hM δ hδ
    obtain ⟨t,x,ht,hnear,hlarge⟩ := h.speed_unbounded (M/a) (div_pos hM ha) δ hδ
    refine ⟨t,a • x,ht,hnear,?_⟩
    simp only [spatialScale, smul_smul, inv_mul_cancel₀ ha.ne', one_smul,
      norm_smul, Real.norm_eq_abs, abs_of_pos ha]
    exact (div_lt_iff₀ ha).mp hlarge |>.trans_eq (mul_comm _ _)

theorem scale_global {ν : ℝ} {f : VelocityField}
    (v : NavierStokesR3.ProblemStatement.GlobalFiniteEnergySolution ν f)
    (a : ℝ) (ha : a ≠ 0) :
    Nonempty (NavierStokesR3.ProblemStatement.GlobalFiniteEnergySolution (a^2*ν)
      (spatialScale a a⁻¹ f)) := by
  refine ⟨⟨spatialScale a a⁻¹ v.velocity, spatialScale (a^2) a⁻¹ v.pressure,
    scale_smooth v.velocity_smooth a a⁻¹, scale_smooth v.pressure_smooth (a^2) a⁻¹,
    ?_, ?_, ?_, scale_energy v.energy_bounded a a⁻¹ (inv_ne_zero ha)⟩⟩
  · intro x
    simp [spatialScale,v.zero_initial_velocity]
  · intro t ht x
    rw [scale_divergence, v.divergence_free t ht]; simp
  · intro t ht x
    rw [scale_residual ν a ha, v.navier_stokes t ht]; rfl

theorem scale_inverse {V : Type*} [MulAction ℝ V] (g : SpaceTime → V)
    (a : ℝ) (ha : a ≠ 0) :
    spatialScale a⁻¹ (a⁻¹)⁻¹ (spatialScale a a⁻¹ g) = g := by
  funext z
  simp [spatialScale, smul_smul, ha]

end Theorem11Verification


set_option maxHeartbeats 4000000
noncomputable section
open Set Filter
open scoped Topology ContDiff
open NavierStokes.ProblemStatement
namespace Theorem11Verification
open NavierStokes.R3CompactCandidate

def timeBump : ContDiffBump (5 / 8 : ℝ) where
  rIn := 3 / 8
  rOut := 1 / 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

def positiveForce (f : VelocityField) : VelocityField :=
  fun z => timeBump z.1 • compactForce f z

theorem positiveForce_smooth {f : VelocityField} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (positiveForce f) :=
  (timeBump.contDiff.comp contDiff_fst).smul
    ((outerCutoff_smooth.comp contDiff_snd).smul hf)

theorem positiveForce_support (f : VelocityField) :
    NavierStokesR3.ProblemStatement.CompactPositiveTimeSupport (positiveForce f) := by
  have hs : tsupport (positiveForce f) ⊆ Icc (1 / 8 : ℝ) (9 / 8) ×ˢ outerSupport := by
    apply closure_minimal _ (isClosed_Icc.prod outerSupport_compact.isClosed)
    intro z hz
    change positiveForce f z ≠ 0 at hz
    have ht : dist z.1 (5 / 8 : ℝ) < 1 / 2 := by
      by_contra hn
      have he : timeBump z.1 = 0 := timeBump.zero_of_le_dist (le_of_not_gt hn)
      exact hz (by simp [positiveForce, he])
    refine ⟨?_, ?_⟩
    · rw [Real.dist_eq, abs_lt] at ht
      constructor <;> linarith
    · by_contra hn
      exact hz (by simp [positiveForce, compactForce, outerCutoff_zero_outside hn])
  exact ⟨(isCompact_Icc.prod outerSupport_compact).of_isClosed_subset isClosed_closure hs,
    fun z hz => ⟨by have := (hs hz).1.1; change 0 < z.1; linarith, mem_univ _⟩⟩

theorem early_residual_zero (A B : VelocityField) (P : PressureField)
    {t : ℝ} (ht : 0 < t) (hsmall : t < 1 / 4) (x : Space) :
    navierStokesResidual (velocity A B) (pressure P) t x = 0 := by
  have hn : {z : SpaceTime | |z.1| < 3 / 8} ∈ 𝓝 (t, x) :=
    (isOpen_lt (continuous_fst.abs) continuous_const).mem_nhds (by
      change |t| < 3 / 8
      rw [abs_of_pos ht]; linarith)
  apply NavierStokes.ResidualRegularity.residual_eq_zero_of_eventually_zero (z := (t, x))
  · filter_upwards [hn] with z hz
    exact NavierStokes.TimeLocalization.activatedVelocity_zero_early _ hz.le _
  · filter_upwards [hn] with z hz
    exact NavierStokes.TimeLocalization.activatedPressure_zero_early _ hz.le _

theorem positiveForce_eq {A B : VelocityField} {P : PressureField} {f : VelocityField}
    (h : Properties (velocity A B) (pressure P) (compactForce f))
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (x : Space) :
    positiveForce f (t, x) = compactForce f (t, x) := by
  by_cases he : t < 1 / 4
  · have hz : compactForce f (t, x) = 0 :=
      (h.navier_stokes t ht x).symm.trans (early_residual_zero A B P ht.1 he x)
    simp [positiveForce, hz]
  · have hb : timeBump t = 1 := timeBump.one_of_mem_closedBall (by
      change dist t (5 / 8 : ℝ) ≤ 3 / 8
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [le_of_not_gt he, ht.2])
    simp [positiveForce, hb]

theorem strong_candidate_of_localized {A B : VelocityField} {P : PressureField}
    {f : VelocityField}
    (h : Properties (velocity A B) (pressure P) (compactForce f))
    (hf : ContDiff ℝ ∞ f) :
    ∃ K : Set Space, NavierStokesR3.ProblemStatement.CandidateProperties 1
      (velocity A B) (pressure P) (positiveForce f) K := by
  let K := NavierStokes.SpatialLocalization.supportCylinder
  have hK : IsCompact K := NavierStokes.SpatialLocalization.isCompact_supportCylinder
  have hu : ∀ t ∈ Ico (0 : ℝ) 1, tsupport (fun x => velocity A B (t, x)) ⊆ K := by
    intro t ht
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    exact hx (velocity_supported A B t x hn)
  have hp : ∀ t ∈ Ico (0 : ℝ) 1, tsupport (fun x => pressure P (t, x)) ⊆ K := by
    intro t ht
    apply closure_minimal _ hK.isClosed
    intro x hx
    by_contra hn
    exact hx (pressure_supported P t x hn)
  have heq : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
      navierStokesResidual (velocity A B) (pressure P) t x = positiveForce f (t, x) := by
    intro t ht x
    rw [positiveForce_eq h ht x]
    exact h.navier_stokes t ht x
  refine ⟨K, h.velocity_smooth, h.pressure_smooth, hK, hu, hp,
    positiveForce_smooth hf, positiveForce_support f, h.zero_initial_velocity,
    h.divergence_free, ?_, ?_, h.speed_unbounded⟩
  · simpa only [NavierStokesR3.ProblemStatement.residual_at_viscosity_one] using heq
  · exact NavierStokesR3.CompactEnergy.uniform_finite_energy hK h.velocity_smooth
      h.pressure_smooth hu (positiveForce_smooth hf) (positiveForce_support f).1
      h.zero_initial_velocity (fun t ht => h.divergence_free t ⟨ht.1.le, ht.2⟩) heq

theorem candidate_viscosity_one : NavierStokesR3.ProblemStatement.candidateStatement 1 := by
  obtain ⟨a, _, ea, eb, ep, forcing, hc, hf, _⟩ :=
    NavierStokes.ActualCandidateAssembly.selected_witness
  obtain ⟨K, hK⟩ := strong_candidate_of_localized (of_localized_fields hc) hf
  exact ⟨_, _, _, K, hK⟩

theorem candidate_excludes_global {u f : VelocityField} {p : PressureField} {K : Set Space}
    (h : NavierStokesR3.ProblemStatement.CandidateProperties 1 u p f K) :
    ¬Nonempty (NavierStokesR3.ProblemStatement.GlobalFiniteEnergySolution 1 f) := by
  rintro ⟨v⟩
  have heq := NavierStokesR3.WholeSpaceUniqueness.candidate_global_agrees_before_one h v
  have hsub : Icc (0 : ℝ) 1 ×ˢ K ⊆ futureDomain := fun _ hz => ⟨hz.1.1, mem_univ _⟩
  obtain ⟨M,hM⟩ := (isCompact_Icc.prod h.support_compact).exists_bound_of_continuousOn
    (v.velocity_smooth.continuousOn.mono hsub)
  have hpos : 0 < max M 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨t,x,ht,_,hlarge⟩ := h.speed_unbounded (max M 1) hpos 1 zero_lt_one
  have hx : x ∈ K := by
    by_contra hn
    have hz : u (t,x) = 0 := by
      by_contra hne
      exact hn (h.velocity_support t ⟨ht.1.le,ht.2⟩ (subset_closure hne))
    rw [hz, norm_zero] at hlarge
    exact (not_lt_of_ge hpos.le) hlarge
  have hb := hM (t,x) ⟨⟨ht.1.le,ht.2.le⟩,hx⟩
  rw [heq t ⟨ht.1.le,ht.2⟩ x] at hlarge
  exact (not_lt_of_ge (hb.trans (le_max_left M 1))) hlarge

theorem theorem_1_1_viscosity_one :
    ∃ u p f K, NavierStokesR3.ProblemStatement.CandidateProperties 1 u p f K ∧
      ¬Nonempty (NavierStokesR3.ProblemStatement.GlobalFiniteEnergySolution 1 f) := by
  obtain ⟨u,p,f,K,h⟩ := candidate_viscosity_one
  exact ⟨u,p,f,K,h,candidate_excludes_global h⟩

end Theorem11Verification

namespace Theorem11Verification

theorem theorem_1_1 : NavierStokesR3.ProblemStatement.breakdownStatement := by
  intro ν hν
  obtain ⟨u,p,f,K,h,hn⟩ := theorem_1_1_viscosity_one
  let a := Real.sqrt ν
  have ha : 0 < a := Real.sqrt_pos.2 hν
  have ha2 : a^2 = ν := Real.sq_sqrt hν.le
  have hc := scale_candidate h a ha
  have hvisc : a^2 * (1:ℝ) = ν := by simpa using ha2
  rw [hvisc] at hc
  refine ⟨_,_,_,_,hc,?_⟩
  rintro ⟨v⟩
  have hv := scale_global v a⁻¹ (inv_ne_zero ha.ne')
  have hi : (a⁻¹)^2 * ν = 1 := by rw [← ha2]; field_simp
  rw [hi, scale_inverse f a ha.ne'] at hv
  exact hn hv

end Theorem11Verification
#print axioms Theorem11Verification.theorem_1_1
