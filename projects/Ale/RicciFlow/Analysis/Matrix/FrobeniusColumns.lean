/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted for new contributions by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import RicciFlow.Analysis.Matrix.LyapunovEstimate

/-! # Frobenius norm as the full column norm

This is the exact Hilbert--Schmidt column formula, with no conversion through
the operator norm and no dimension-dependent factor.
-/

open scoped Matrix.Norms.L2Operator
namespace Matrix
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The squared Frobenius norm is the sum of squared norms of all columns. -/
theorem frobeniusNorm_sq_eq_sum_norm_columns (A : Matrix n n ℝ) :
    frobeniusNorm A ^ 2 =
      ∑ k, ‖toEuclideanCLM (𝕜 := ℝ) A (EuclideanSpace.single k 1)‖ ^ 2 := by
  rw [frobeniusNorm_sq, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  rw [EuclideanSpace.real_norm_sq_eq]
  congr 1
  funext j
  congr 1
  change A j k = (A *ᵥ Pi.single k 1) j
  simp [mulVec, dotProduct, Pi.single_apply]

/-- The Frobenius norm is exactly the L2 norm of the column vector norms. -/
theorem frobeniusNorm_eq_sqrt_sum_norm_columns (A : Matrix n n ℝ) :
    frobeniusNorm A =
      Real.sqrt (∑ k, ‖toEuclideanCLM (𝕜 := ℝ) A (EuclideanSpace.single k 1)‖ ^ 2) := by
  rw [← frobeniusNorm_sq_eq_sum_norm_columns, Real.sqrt_sq (frobeniusNorm_nonneg _)]

end Matrix
