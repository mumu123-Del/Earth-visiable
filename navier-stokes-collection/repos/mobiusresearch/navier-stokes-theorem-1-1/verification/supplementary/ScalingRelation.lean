import NavierStokes.ComparatorBridge
import Mathlib.Tactic
noncomputable section
open NavierStokes.ProblemStatement
open NavierStokes.ComparatorBridge
namespace Theorem11ScalingRelation

theorem velocity (a : ℝ) (ha : a ≠ 0) (u : VelocityField) (t : ℝ) (x : Space) :
    a⁻¹ • rescale (a^2) (a^2) u ((a⁻¹)^2*t, a⁻¹ • x) = a • u (t,a⁻¹ • x) := by
  have ht : a^2 * ((a⁻¹)^2*t) = t := by field_simp
  have hc : a⁻¹ * a^2 = a := by field_simp
  simp only [rescale, ht, smul_smul, hc]

theorem pressure (a : ℝ) (ha : a ≠ 0) (p : PressureField) (t : ℝ) (x : Space) :
    (a⁻¹)^2 • rescale ((a^2)^2) (a^2) p ((a⁻¹)^2*t, a⁻¹ • x) = a^2 • p (t,a⁻¹ • x) := by
  have ht : a^2 * ((a⁻¹)^2*t) = t := by field_simp
  have hc : (a⁻¹)^2 * (a^2)^2 = a^2 := by field_simp
  simp only [rescale, ht, smul_smul, hc]

theorem force (a : ℝ) (ha : a ≠ 0) (f : VelocityField) (t : ℝ) (x : Space) :
    (a⁻¹)^3 • rescale ((a^2)^2) (a^2) f ((a⁻¹)^2*t, a⁻¹ • x) = a • f (t,a⁻¹ • x) := by
  have ht : a^2 * ((a⁻¹)^2*t) = t := by field_simp
  have hc : (a⁻¹)^3 * (a^2)^2 = a := by field_simp
  simp only [rescale, ht, smul_smul, hc]

#print axioms velocity
#print axioms pressure
#print axioms force
end Theorem11ScalingRelation
