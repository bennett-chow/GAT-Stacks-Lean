/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.MeasureTheory.QuadraticEnergy
import Mathlib.Analysis.InnerProductSpace.LinearMap

/-!
# Lower semicontinuity of directional energies

Pairing weak L² fields with a fixed bounded measurable direction gives a
nonnegative quadratic energy. The direction may depend on position.
-/
open MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section
namespace MeasureTheory
variable {P X ι : Type*} [MeasurableSpace P] {μ : Measure P}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [Fintype ι]

/-- Directional energy is weakly lower semicontinuous for bounded measurable directions. -/
theorem integral_sum_inner_sq_le_liminf_of_weak
    (u : ℕ → ι → Lp X 2 μ) (v : ι → Lp X 2 μ)
    (hu : ∀ a (F : Lp X 2 μ →L[ℝ] ℝ),
      Tendsto (fun i => F (u i a)) atTop (𝓝 (F (v a))))
    {W : P → X} (hW : AEStronglyMeasurable W μ)
    {C : ℝ} (hC : ∀ᵐ x ∂μ, ‖W x‖ ≤ C) :
    (∫ x, ∑ a, (inner ℝ (v a x) (W x)) ^ 2 ∂μ) ≤
      liminf (fun i => ∫ x, ∑ a, (inner ℝ (u i a x) (W x)) ^ 2 ∂μ) atTop := by
  let B : P → X →L[ℝ] X →L[ℝ] ℝ := fun x =>
    (innerSL ℝ (W x)).smulRight (innerSL ℝ (W x))
  have hcont : Continuous (fun w : X =>
      (innerSL ℝ w).smulRight (innerSL ℝ w)) :=
    isBoundedBilinearMap_smulRight.continuous.comp
      ((innerSL ℝ).continuous.prodMk (innerSL ℝ).continuous)
  have hB : AEStronglyMeasurable B μ := hcont.comp_aestronglyMeasurable hW
  have hval (x : P) (z w : X) : B x z w = inner ℝ z (W x) * inner ℝ w (W x) := by
    change inner ℝ (W x) z * inner ℝ (W x) w = _
    rw [real_inner_comm (W x) z, real_inner_comm (W x) w]
  have hBC : ∀ᵐ x ∂μ, ‖B x‖ ≤ C ^ 2 := by
    filter_upwards [hC] with x hx
    have hC₀ : 0 ≤ C := (norm_nonneg _).trans hx
    apply (B x).opNorm_le_bound (sq_nonneg C)
    intro z
    apply (B x z).opNorm_le_bound (mul_nonneg (sq_nonneg C) (norm_nonneg z))
    intro w
    rw [hval, norm_mul]
    calc
      _ ≤ (‖z‖ * ‖W x‖) * (‖w‖ * ‖W x‖) := by
        exact mul_le_mul (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
          (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ (‖z‖ * C) * (‖w‖ * C) := by gcongr
      _ = C ^ 2 * ‖z‖ * ‖w‖ := by ring
  have hpos : ∀ᵐ x ∂μ, ∀ z, 0 ≤ B x z z := Eventually.of_forall fun x z => by
    rw [hval]
    exact mul_self_nonneg _
  have heq (z : ι → Lp X 2 μ) (x : P) :
      (∑ a, B x (z a x) (z a x)) = ∑ a, (inner ℝ (z a x) (W x)) ^ 2 := by
    simp only [hval, pow_two]
  simpa only [heq] using
    integral_sum_quadratic_le_liminf_of_weak B hB hBC hpos u v hu
end MeasureTheory
