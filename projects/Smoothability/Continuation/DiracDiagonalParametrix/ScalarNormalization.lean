import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! Exact four-dimensional Gaussian normalization. -/
namespace Real

/-- Multiplication by t squared removes precisely the four-dimensional Gaussian singularity. -/
theorem sq_mul_gaussian4 {t : ℝ} (ht : 0 < t) :
    t ^ 2 * (4 * Real.pi * t) ^ (-2 : ℝ) = (4 * Real.pi) ^ (-2 : ℝ) := by
  rw [rpow_neg (by positivity : 0 ≤ 4 * Real.pi * t), rpow_two,
    rpow_neg (by positivity : 0 ≤ 4 * Real.pi), rpow_two]
  field_simp

end Real
