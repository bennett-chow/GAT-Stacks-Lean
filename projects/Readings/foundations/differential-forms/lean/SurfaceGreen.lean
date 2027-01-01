/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # The boundary integral of a one-form on an oriented rectangle -/
noncomputable section
open Set MeasureTheory
open scoped Interval
namespace RicciFlow.Geometry.SurfaceGreen

-- BEGIN READER rectangle_boundary
theorem rectangle_boundary (P Q : ℝ × ℝ → ℝ) (dP dQ : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℝ)
    (a b : ℝ × ℝ) (hab : a ≤ b) (hP : ContinuousOn P (Icc a b)) (hQ : ContinuousOn Q (Icc a b))
    (hdP : ∀ z ∈ Ioo a.1 b.1 ×ˢ Ioo a.2 b.2, HasFDerivAt P (dP z) z)
    (hdQ : ∀ z ∈ Ioo a.1 b.1 ×ˢ Ioo a.2 b.2, HasFDerivAt Q (dQ z) z)
    (hi : IntegrableOn (fun z => dQ z (1, 0) - dP z (0, 1)) (Icc a b)) :
    (∫ z in Icc a b, dQ z (1, 0) - dP z (0, 1)) =
      ((∫ x in a.1..b.1, P (x, a.2)) + ∫ y in a.2..b.2, Q (b.1, y)) -
        (∫ x in a.1..b.1, P (x, b.2)) - ∫ y in a.2..b.2, Q (a.1, y) := by
  have hg := integral_divergence_prod_Icc_of_hasFDerivAt_of_le Q (fun z => -P z)
    dQ (fun z => -(dP z)) a b hab hQ hP.neg hdQ (fun z hz => (hdP z hz).neg)
    (by simpa only [neg_apply, ← sub_eq_add_neg] using hi)
  simp only [neg_apply, ← sub_eq_add_neg, intervalIntegral.integral_neg] at hg
  rw [hg]
  ring
-- END READER rectangle_boundary

-- BEGIN READER positive_boundary_direction
theorem positive_boundary_direction :
    Matrix.det (!![0, (1 : ℝ); -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
  norm_num [Matrix.det_fin_two]
-- END READER positive_boundary_direction

-- BEGIN READER planar_circle_integral
theorem planar_circle_integral (R : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi), R ^ 2 * Real.cos θ ^ 2) = Real.pi * R ^ 2 := by
  rw [intervalIntegral.integral_const_mul, integral_cos_sq]
  rw [Real.sin_two_pi, Real.sin_zero]
  ring
-- END READER planar_circle_integral

end RicciFlow.Geometry.SurfaceGreen
