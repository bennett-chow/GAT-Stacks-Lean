/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.LinearAlgebra.Hadamard
import Mathlib.Analysis.InnerProductSpace.ExteriorPower

/-! Metric exterior-product bounds with the canonical Gram-determinant norm. -/
noncomputable section
open Finset

/-- The metric norm of a decomposable exterior product is at most the product
of the vector norms, with no independence hypothesis or factorial constant. -/
theorem exteriorPower.norm_ιMulti_le_prod_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {n : ℕ} (v : Fin n → E) :
    ‖exteriorPower.ιMulti ℝ n v‖ ≤ ∏ i, ‖v i‖ := by
  have h := (Matrix.posSemidef_gram ℝ v).det_le_prod_diag
  rw [← exteriorPower.inner_ιMulti_self, real_inner_self_eq_norm_sq] at h
  have heq : (∏ i, (Matrix.gram ℝ v) i i) = (∏ i, ‖v i‖) ^ 2 := by
    simp only [Matrix.gram_apply, real_inner_self_eq_norm_sq, prod_pow]
  rw [heq] at h
  exact (sq_le_sq₀ (norm_nonneg _) (prod_nonneg fun i _ => norm_nonneg _)).mp h
