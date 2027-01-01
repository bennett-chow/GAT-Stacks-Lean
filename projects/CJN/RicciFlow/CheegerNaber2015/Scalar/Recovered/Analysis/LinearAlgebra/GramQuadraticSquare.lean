/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.LinearAlgebra.GramBounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Square error of every unit quadratic form is controlled by actual entry errors. -/
noncomputable section
open Finset
namespace Matrix

/-- For a unit coefficient vector, the squared quadratic error from the
identity is bounded by the sum of the squared entry errors. Symmetry is not
required, and the unit-vector hypothesis makes the size-zero case harmless. -/
theorem quadratic_error_sq_le_sum_entry_sq {k : ℕ}
    (A : Matrix (Fin k) (Fin k) ℝ) (c : Fin k → ℝ) (hc : ∑ i, c i ^ 2 = 1) :
    (c ⬝ᵥ (A *ᵥ c) - 1) ^ 2 ≤ ∑ i, ∑ j, (A i j - if i = j then 1 else 0) ^ 2 := by
  have hweights : (∑ p : Fin k × Fin k, (c p.1 * c p.2) ^ 2) = 1 := by
    simp only [Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum, hc, mul_one]
  have hsum : c ⬝ᵥ (A *ᵥ c) - 1 =
      ∑ p : Fin k × Fin k, (c p.1 * c p.2) * (A p.1 p.2 - if p.1 = p.2 then 1 else 0) := by
    have hid : c ⬝ᵥ ((1 : Matrix (Fin k) (Fin k) ℝ) *ᵥ c) = 1 := by
      simpa only [one_mulVec, dotProduct, ← pow_two] using hc
    conv_lhs => rw [← hid, ← dotProduct_sub, ← sub_mulVec]
    simp only [dotProduct, mulVec, Fintype.sum_prod_type, Matrix.sub_apply,
      Matrix.one_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  have hh := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin k × Fin k))
    (fun p => c p.1 * c p.2) (fun p => A p.1 p.2 - if p.1 = p.2 then 1 else 0)
  rw [hweights, one_mul, ← hsum] at hh
  simpa only [Fintype.sum_prod_type] using hh
end Matrix
