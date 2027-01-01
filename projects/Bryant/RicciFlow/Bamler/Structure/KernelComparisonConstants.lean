/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Structure.KernelProfile

/-!
# The time threshold in the conjugate-measure comparison

The threshold depends only on dimension and the scalar-deficit parameter,
is positive, less than one, and continuous. Weight exponents enter only
through the separate ratio prescribed by Bamler III.
-/

noncomputable section
open scoped NNReal

namespace RicciFlow.Bamler.Structure

/-- A continuous time threshold with room in the Gaussian-tail estimate. -/
def kernelComparisonTimeScale (n : ℕ) (A : ℝ) : ℝ :=
  1 / (64 * ((kernelProfileLipschitz n 1 (-A) : ℝ) ^ 2 + 1))

/-- The comparison time threshold is strictly positive. -/
theorem kernelComparisonTimeScale_pos (n : ℕ) (A : ℝ) :
    0 < kernelComparisonTimeScale n A := by
  unfold kernelComparisonTimeScale
  positivity

/-- The comparison time threshold is less than one for every scalar parameter. -/
theorem kernelComparisonTimeScale_lt_one (n : ℕ) (A : ℝ) :
    kernelComparisonTimeScale n A < 1 := by
  unfold kernelComparisonTimeScale
  apply (div_lt_one (by positivity)).mpr
  nlinarith only [sq_nonneg (kernelProfileLipschitz n 1 (-A) : ℝ)]

/-- The threshold has the continuous dependence required by the source convention. -/
theorem continuous_kernelComparisonTimeScale (n : ℕ) :
    Continuous (kernelComparisonTimeScale n) := by
  unfold kernelComparisonTimeScale kernelProfileLipschitz
  change Continuous (fun A : ℝ ↦ 1 /
    (64 * (((2 / Real.sqrt 1 + Real.sqrt ((n : ℝ) / (2 * 1) - -A)) / 2) ^ 2 + 1)))
  apply Continuous.div continuous_const
    (continuous_const.mul (((continuous_const.add
      ((continuous_const.sub continuous_neg).sqrt)).div_const 2).pow 2 |>.add continuous_const))
  intro A
  change 64 * (((2 / Real.sqrt 1 + Real.sqrt ((n : ℝ) / (2 * 1) - -A)) / 2) ^ 2 + 1) ≠ 0
  positivity

/-- The chosen threshold ensures the required Gaussian exponent dominance. -/
theorem kernelComparisonTimeScale_bound (n : ℕ) (A : ℝ) :
    32 * (kernelProfileLipschitz n 1 (-A) : ℝ) ^ 2 *
      kernelComparisonTimeScale n A ≤ 1 := by
  unfold kernelComparisonTimeScale
  rw [mul_one_div]
  apply (div_le_one (by positivity)).mpr
  nlinarith only [sq_nonneg (kernelProfileLipschitz n 1 (-A) : ℝ)]

/-- The weight ratio cancels the reciprocal exponent ratio in the tail bound. -/
theorem kernelComparisonTimeScale_weight_bound
    (n : ℕ) (A : ℝ) {α₀ α₁ : ℝ} (hα : α₁ < α₀) (hα₀ : α₀ < 1) :
    32 * (((1 - α₀) / (1 - α₁)) / (1 - (1 - α₀) / (1 - α₁))) *
      (kernelProfileLipschitz n 1 (-A) : ℝ) ^ 2 *
      (kernelComparisonTimeScale n A * (α₀ - α₁) / (1 - α₀)) ≤ 1 := by
  have hp₀ : 0 < 1 - α₀ := sub_pos.mpr hα₀
  have hp₁ : 0 < 1 - α₁ := sub_pos.mpr (hα.trans hα₀)
  have hd : 1 - (1 - α₀) / (1 - α₁) ≠ 0 :=
    (sub_pos.mpr ((div_lt_one hp₁).mpr (by linarith only [hα]))).ne'
  have hr : ((1 - α₀) / (1 - α₁)) / (1 - (1 - α₀) / (1 - α₁)) *
      ((α₀ - α₁) / (1 - α₀)) = 1 := by
    field_simp [ne_of_gt (sub_pos.mpr hα)]
    ring
  calc
    _ = 32 * (kernelProfileLipschitz n 1 (-A) : ℝ) ^ 2 *
        kernelComparisonTimeScale n A *
        (((1 - α₀) / (1 - α₁)) / (1 - (1 - α₀) / (1 - α₁)) *
          ((α₀ - α₁) / (1 - α₀))) := by ring
    _ = 32 * (kernelProfileLipschitz n 1 (-A) : ℝ) ^ 2 *
        kernelComparisonTimeScale n A := by rw [hr, mul_one]
    _ ≤ 1 := kernelComparisonTimeScale_bound n A

end RicciFlow.Bamler.Structure
