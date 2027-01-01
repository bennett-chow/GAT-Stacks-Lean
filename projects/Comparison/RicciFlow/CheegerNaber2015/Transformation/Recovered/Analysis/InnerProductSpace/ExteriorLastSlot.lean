/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.Analysis.InnerProductSpace.ExteriorGramError
import Mathlib.LinearAlgebra.Alternating.Uncurry.Fin

/-! Exact original last-slot ordering and scaling for the canonical exterior product. -/
noncomputable section
namespace exteriorPower
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {n : ℕ}

/-- Moving the last vector to the first slot preserves the norm of the actual
exterior product, including a degenerate or empty preceding frame. -/
theorem norm_ιMulti_snoc_eq_norm_ιMulti_cons (u : Fin n → E) (w : E) :
    ‖ιMulti ℝ (n + 1) (Fin.snoc u w)‖ =
      ‖ιMulti ℝ (n + 1) (Fin.cons w u)‖ := by
  have h := congrArg norm ((ιMulti ℝ (n + 1)).map_insertNth (Fin.last n) w u)
  simpa [Matrix.vecCons, norm_zsmul ℝ] using h

omit [FiniteDimensional ℝ E] in
/-- Scaling the distinguished original vector scales the actual exterior product. -/
theorem ιMulti_cons_smul (u : Fin n → E) (w : E) (s : ℝ) :
    ιMulti ℝ (n + 1) (Fin.cons (s • w) u) =
      s • ιMulti ℝ (n + 1) (Fin.cons w u) := by
  rw [← Fin.update_cons_zero (α := fun _ : Fin (n + 1) => E) w u (s • w),
    (ιMulti ℝ (n + 1)).map_update_smul, Fin.update_cons_zero]

/-- A positive last-coordinate scale multiplies the original exterior norm by
that same scalar, with the last-slot ordering used by the correction matrix. -/
theorem norm_ιMulti_snoc_smul (u : Fin n → E) (w : E) {s : ℝ} (hs : 0 ≤ s) :
    ‖ιMulti ℝ (n + 1) (Fin.snoc u (s • w))‖ =
      s * ‖ιMulti ℝ (n + 1) (Fin.snoc u w)‖ := by
  rw [norm_ιMulti_snoc_eq_norm_ιMulti_cons, ιMulti_cons_smul, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg hs, norm_ιMulti_snoc_eq_norm_ιMulti_cons]
end exteriorPower
