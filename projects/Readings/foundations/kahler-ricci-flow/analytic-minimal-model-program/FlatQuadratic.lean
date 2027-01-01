/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.FlatDeterminant
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Matrix.Block

/-! # Admissibility of a block with a flat direction

Separate the value on a vector into the spatial part and a single norm
square. In particular the spatial block may be degenerate.
-/

namespace Matrix

variable {n : ℕ}

/-- The real quadratic value of a complex matrix. The Hermitian
application tests all complex vectors. -/
noncomputable def chartValue {ι : Type*} [Fintype ι] (G : Matrix ι ι ℂ) (v : ι → ℂ) : ℝ :=
  (star v ⬝ᵥ (G *ᵥ v)).re

/-- Compute the quadratic value of the enlarged matrix on an
arbitrary vector. -/
theorem chartValue_adjoinFlat (G : Matrix (Fin n) (Fin n) ℂ) (c : ℝ)
    (v : Fin n ⊕ Unit → ℂ) :
    (G.adjoinFlat c).chartValue v =
      G.chartValue (v ∘ Sum.inl) + c * ‖v (.inr ())‖ ^ 2 := by
  rw [chartValue, adjoinFlat, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add]
  rw [dotProduct, Fintype.sum_sum_type, Complex.add_re, chartValue, dotProduct]
  congr 1
  simp [mulVec, dotProduct, Complex.mul_re, Complex.mul_im, Complex.sq_norm, Complex.normSq_apply]
  ring

/-- Pointwise admissibility is preserved when the added coefficient
is nonnegative. -/
theorem chartValue_adjoinFlat_nonneg {G : Matrix (Fin n) (Fin n) ℂ}
    (hg : ∀ x, 0 ≤ G.chartValue x) {c : ℝ} (hc : 0 ≤ c) (v : Fin n ⊕ Unit → ℂ) :
    0 ≤ (G.adjoinFlat c).chartValue v := by
  rw [chartValue_adjoinFlat]
  exact add_nonneg (hg _) (mul_nonneg hc (sq_nonneg _))

end Matrix
