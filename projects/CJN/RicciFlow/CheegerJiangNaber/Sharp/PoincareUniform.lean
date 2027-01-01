/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerJiangNaber.Sharp.ScalarDefect
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.HyperbolicDimension

/-! Uniformity of the scalar-defect Poincare coefficient on the curvature
scale δr ≤ 1, derived from actual hyperbolic model-volume comparison. -/

noncomputable section

namespace CheegerJiangNaber
open DifferentialGeometry Geometry.Riemannian.VolumeComparison

/-- A dimension-only Poincare coefficient for the triple-ball convention. -/
def scalarDefectPoincareConstant (n : ℕ) : ℝ :=
  8 * (2 : ℝ) ^ (n - 1) * (3 : ℝ) ^ n * Real.exp (5 * ((n - 1 : ℕ) : ℝ))

/-- The uniform coefficient is positive, including in the low-dimensional cases. -/
theorem scalarDefectPoincareConstant_pos (n : ℕ) : 0 < scalarDefectPoincareConstant n := by
  unfold scalarDefectPoincareConstant
  positivity

/-- The actual Poincare factor is bounded by a fixed dimension constant times
r² whenever the radius is no larger than the inverse curvature scale. -/
theorem scalarDefectPoincareFactor_le (n : ℕ) (hn : 1 ≤ n) {δ r : ℝ}
    (hδ : 0 ≤ δ) (hr : 0 < r) (hscale : δ * r ≤ 1) :
    scalarDefectPoincareFactor n δ r ≤ scalarDefectPoincareConstant n * r ^ 2 := by
  let N : ℝ := ((n - 1 : ℕ) : ℝ)
  have hN : 0 ≤ N := Nat.cast_nonneg _
  have hexp (a : ℝ) (ha : 0 ≤ a) : Real.exp (δ * N * (a * r)) ≤ Real.exp (a * N) := by
    apply Real.exp_le_exp.mpr
    have hb := mul_le_mul_of_nonneg_left hscale (mul_nonneg ha hN)
    nlinarith only [hb]
  have hratio := hyperbolicRadialVolume_ratio_le_power (n - 1) hδ hr
    (show r ≤ 3 * r by linarith)
  rw [Nat.sub_add_cancel hn, show 3 * r / r = 3 by field_simp] at hratio
  have hratio' : hyperbolicRadialVolume δ (n - 1) (3 * r) /
      hyperbolicRadialVolume δ (n - 1) r ≤ Real.exp (3 * N) * (3 : ℝ) ^ n :=
    hratio.trans (mul_le_mul_of_nonneg_right (hexp 3 (by norm_num)) (by positivity))
  have hexp2 := hexp 2 (by norm_num)
  calc
    scalarDefectPoincareFactor n δ r ≤
        8 * r ^ 2 * ((2 : ℝ) ^ (n - 1) * Real.exp (2 * N)) *
          (Real.exp (3 * N) * (3 : ℝ) ^ n) := by
      unfold scalarDefectPoincareFactor
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp2 (by positivity)) (by positivity))
        hratio' (le_of_lt (div_pos (hyperbolicRadialVolume_pos hδ (by positivity))
          (hyperbolicRadialVolume_pos hδ hr))) (by positivity)
    _ = scalarDefectPoincareConstant n * r ^ 2 := by
      calc
        _ = (8 * (2 : ℝ) ^ (n - 1) * (3 : ℝ) ^ n) *
            (Real.exp (2 * N) * Real.exp (3 * N)) * r ^ 2 := by ring
        _ = _ := by
          rw [← Real.exp_add, show 2 * N + 3 * N = 5 * N by ring]
          rfl

end CheegerJiangNaber
