/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! # Operator norms of symmetric real bilinear forms -/

namespace ContinuousLinearMap

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A diagonal quadratic bound controls the full operator norm of a symmetric
real bilinear form with the same constant. -/
theorem norm_le_of_symmetric_diagonal_bound (B : V →L[ℝ] V →L[ℝ] ℝ)
    (hsym : ∀ u v, B u v = B v u) {C : ℝ} (hC : 0 ≤ C)
    (hdiag : ∀ u, |B u u| ≤ C * ‖u‖ ^ 2) : ‖B‖ ≤ C := by
  apply opNorm_le_of_unit_norm hC
  intro u hu
  apply opNorm_le_of_unit_norm hC
  intro v hv
  have hp : 4 * B u v = B (u+v) (u+v) - B (u-v) (u-v) := by
    simp only [map_add, map_sub, add_apply, sub_apply, hsym v u]
    ring
  have hpar := parallelogram_law_with_norm ℝ u v
  rw [hu, hv] at hpar
  have hb := (abs_sub (B (u+v) (u+v)) (B (u-v) (u-v))).trans
    (add_le_add (hdiag (u+v)) (hdiag (u-v)))
  rw [← hp, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hb
  rw [Real.norm_eq_abs]
  nlinarith

end ContinuousLinearMap
