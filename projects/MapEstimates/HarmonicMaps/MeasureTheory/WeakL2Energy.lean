/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.MeasureTheory.QuadraticEnergy
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Weighted lower semicontinuity of weak L² energy

A bounded nonnegative measurable weight preserves lower semicontinuity for a
finite family of weakly convergent L² functions. Weak convergence is tested by
every continuous linear functional. The proof specializes the genuine quadratic
lower-semicontinuity theorem in DifferentialGeometry and sums its conclusions.
-/
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace MeasureTheory
variable {P X ι : Type*} [MeasurableSpace P] {μ : Measure P}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [Fintype ι]

/-- Weighted energy is lower semicontinuous under coordinatewise weak L² convergence. -/
theorem integral_weight_mul_sum_norm_sq_le_liminf_of_weak
    (u : ℕ → ι → Lp X 2 μ) (v : ι → Lp X 2 μ)
    (hu : ∀ a (F : Lp X 2 μ →L[ℝ] ℝ),
      Tendsto (fun i => F (u i a)) atTop (𝓝 (F (v a))))
    {φ : P → ℝ} (hφ : AEStronglyMeasurable φ μ)
    (hφ₀ : ∀ᵐ x ∂μ, 0 ≤ φ x) {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖φ x‖ ≤ C) :
    (∫ x, φ x * ∑ a, ‖v a x‖ ^ 2 ∂μ) ≤
      liminf (fun i => ∫ x, φ x * ∑ a, ‖u i a x‖ ^ 2 ∂μ) atTop := by
  let B : P → X →L[ℝ] X →L[ℝ] ℝ := fun x => φ x • innerSL ℝ
  have hB : AEStronglyMeasurable B μ := hφ.smul_const _
  have hBC : ∀ᵐ x ∂μ, ‖B x‖ ≤ C := by
    filter_upwards [hC] with x hx
    apply (B x).opNorm_le_bound (le_trans (norm_nonneg _) hx)
    intro z
    apply (B x z).opNorm_le_bound
      (mul_nonneg ((norm_nonneg _).trans hx) (norm_nonneg _))
    intro w
    change ‖φ x * inner ℝ z w‖ ≤ _
    rw [norm_mul]
    calc
      ‖φ x‖ * ‖inner ℝ z w‖ ≤ ‖φ x‖ * (‖z‖ * ‖w‖) := by
        gcongr
        exact norm_inner_le_norm _ _
      _ ≤ C * ‖z‖ * ‖w‖ := by rw [mul_assoc]; gcongr
  have hpos : ∀ᵐ x ∂μ, ∀ z, 0 ≤ B x z z := by
    filter_upwards [hφ₀] with x hx
    intro z
    change 0 ≤ φ x * inner ℝ z z
    rw [real_inner_self_eq_norm_sq]
    exact mul_nonneg hx (sq_nonneg ‖z‖)
  have hval (x : P) (z : X) : B x z z = φ x * ‖z‖ ^ 2 := by
    change φ x * inner ℝ z z = _
    rw [real_inner_self_eq_norm_sq]
  have heq (z : ι → Lp X 2 μ) (x : P) :
      (∑ a, B x (z a x) (z a x)) = φ x * ∑ a, ‖z a x‖ ^ 2 := by
    simp only [hval, Finset.mul_sum]
  simpa only [heq] using
    integral_sum_quadratic_le_liminf_of_weak B hB hBC hpos u v hu
end MeasureTheory
