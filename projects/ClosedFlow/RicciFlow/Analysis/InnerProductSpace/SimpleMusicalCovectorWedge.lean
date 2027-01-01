/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.ExteriorPower
import DifferentialGeometry.Tensor.Alternating.Wedge

/-! # Covector wedges of canonical simple musical forms

The actual covector wedge prepends the inner covector with determinant normalization.

The convention is Chow–Chow, *Lectures on Differential Geometry*, GSM245,
`tex/chow-lecture08.tex`, subsection “Differential forms on manifolds”, the displayed
normalized `Alt`, wedge, and simple-wedge determinant formulas (lines 258–308).
The Ricci-flow consumer is Bamler, arXiv:2009.03243v2, §17.2, `eq_omega_l_def`;
the determinant norm identity occurs in the proof of `Lem_transformation_estimates`.
This is a pointwise covector identity, including empty and dependent families.
-/

set_option autoImplicit false
noncomputable section
open scoped BigOperators RealInnerProductSpace

namespace exteriorPower

/-- The actual inner covector wedge prepends a vector to the canonical simple musical form. -/
theorem covectorWedge_musicalEquiv_ιMulti
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    (n : ℕ) (u : V) (v : Fin n → V) :
    ContinuousAlternatingMap.covectorWedge (innerSL ℝ u)
      (musicalEquiv n (ιMulti ℝ n v)) =
    musicalEquiv (n + 1) (ιMulti ℝ (n + 1) (Fin.cons u v)) := by
  ext w
  change ContinuousAlternatingMap.uncurryFin
    ((innerSL ℝ u).smulRight (musicalEquiv n (ιMulti ℝ n v))) w = _
  rw [ContinuousAlternatingMap.uncurryFin_apply, musicalEquiv_ιMulti_apply,
    Matrix.det_succ_column_zero]
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousAlternatingMap.smul_apply,
    smul_eq_mul, Matrix.of_apply, Fin.cons_zero]
  apply Finset.sum_congr rfl
  intro j _
  have hdet : musicalEquiv n (ιMulti ℝ n v) (j.removeNth w) =
      (Matrix.submatrix
        (Matrix.of fun r c : Fin (n + 1) => ⟪(Fin.cons u v : Fin (n + 1) → V) c, w r⟫)
        j.succAbove Fin.succ).det := by
    rw [musicalEquiv_ιMulti_apply]
    rfl
  rw [hdet]
  simp [zsmul_eq_mul, mul_assoc]

end exteriorPower
