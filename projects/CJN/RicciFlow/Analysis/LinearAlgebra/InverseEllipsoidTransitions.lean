/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.LinearAlgebra.InverseEllipsoids
import RicciFlow.Analysis.LinearAlgebra.EuclideanMatrixTransitions

/-! Transfer coordinate-displacement estimates through correctly ordered matrix transitions. -/

noncomputable section
open Set WithLp
open scoped Matrix.Norms.Operator
namespace Matrix

/-- A bound for the correctly ordered transition transfers a transformed
coordinate-displacement estimate into membership of the new inverse ellipsoid.
The translation and strict radius budget are explicit. -/
theorem mem_inverseEllipsoid_of_transition_error {k : ℕ}
    (A B : Matrix (Fin k) (Fin k) ℝ) (hA : A.det ≠ 0) (hB : B.det ≠ 0)
    {η b r : ℝ} (htransition : ‖A * B⁻¹ - 1‖ ≤ η)
    (z w : EuclideanSpace ℝ (Fin k))
    (hdisplacement : ‖B.toEuclideanLin (w - z)‖ ≤ b)
    (hbudget : (1 + (k : ℝ) * η) * b < r) : w ∈ inverseEllipsoid A z r := by
  have hη : 0 ≤ η := (norm_nonneg _).trans htransition
  have hfactor : 0 ≤ 1 + (k : ℝ) * η := by positivity
  exact (mem_inverseEllipsoid_iff A hA z w r).mpr
    (((norm_toEuclideanLin_le_of_transition_error A B hB htransition (w - z)).trans
      (mul_le_mul_of_nonneg_left hdisplacement hfactor)).trans_lt hbudget)

end Matrix
