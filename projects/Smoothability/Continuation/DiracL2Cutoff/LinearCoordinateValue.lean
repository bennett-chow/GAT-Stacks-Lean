import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Smoothability.Analysis.LpTwoNormIntegral
import Mathlib.Tactic.Linarith

/-! Value-only estimates under the unchanged fixed fiber map and isometric
chiral subtype inclusion. No derivative or H1 norm occurs in these statements. -/
noncomputable section
open MeasureTheory
namespace Smoothability.SpinSpinCCompatibility

section Fiber
variable {A F G W : Type*}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The actual fixed fiber map contributes its operator norm; the target
subtype inclusion contributes no distortion. -/
theorem coordinate_embedding_value_sq_le
    (e : F →ₗᵢ[ℝ] W) (U : G →L[ℝ] W)
    {f : A → G} {g : A → F} (h : ∀ y, e (g y) = U (f y)) (x : A) :
    ‖g x‖ ^ 2 ≤ ‖U‖ ^ 2 * ‖f x‖ ^ 2 := by
  have hv : ‖g x‖ ≤ ‖U‖ * ‖f x‖ := by
    rw [← e.norm_map, h]
    exact U.le_opNorm _
  have hv2 := (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr hv
  simpa only [mul_pow] using hv2

/-- Integrate the same value-only estimate against the same actual measure. -/
theorem integral_coordinate_embedding_value_le [MeasurableSpace A] {μ : Measure A}
    (e : F →ₗᵢ[ℝ] W) (U : G →L[ℝ] W)
    {f : A → G} {g : A → F} (h : ∀ y, e (g y) = U (f y))
    (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ y, ‖g y‖ ^ 2 ∂μ) ≤ ‖U‖ ^ 2 * ∫ y, ‖f y‖ ^ 2 ∂μ := by
  rw [← integral_const_mul]
  apply integral_mono
    (hg.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
    ((hf.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).const_mul _)
  exact coordinate_embedding_value_sq_le e U h
end Fiber

/-- A genuine squared integral bound controls the norm of the same L2 class.
The slightly larger constant avoids any auxiliary choice of square roots. -/
theorem valueL2_norm_le_of_integral_bound
    {A F : Type*} [MeasurableSpace A] [NormedAddCommGroup F]
    {μ : Measure A} {f : A → F} (hf : MemLp f 2 μ)
    (C N : ℝ) (hC : 0 ≤ C) (hN : 0 ≤ N)
    (h : (∫ x, ‖f x‖ ^ 2 ∂μ) ≤ C * N ^ 2) :
    ‖hf.toLp f‖ ≤ (1 + C) * N := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by linarith) hN)).mp
  have hsq : ‖hf.toLp f‖ ^ 2 ≤ C * N ^ 2 := by
    rw [MemLp.norm_toLp_sq_integral]
    exact h
  nlinarith [mul_nonneg hC (sq_nonneg N), mul_nonneg (sq_nonneg C) (sq_nonneg N)]

end Smoothability.SpinSpinCCompatibility
