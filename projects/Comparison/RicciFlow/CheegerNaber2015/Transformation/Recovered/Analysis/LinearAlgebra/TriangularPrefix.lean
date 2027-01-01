/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Algebra.BigOperators.Fin

/-! Leading coordinates of a lower triangular matrix action. -/
namespace Matrix
open Finset
variable {R : Type*} [NonUnitalNonAssocSemiring R] {l k : ℕ}

/-- A lower triangular matrix acts on the first coordinates through its
leading principal block. The statement includes the empty block. -/
theorem IsLowerTriangular.mulVec_castLE {A : Matrix (Fin k) (Fin k) R}
    (hA : A.IsLowerTriangular) (h : l ≤ k) (v : Fin k → R) :
    (A.submatrix (Fin.castLE h) (Fin.castLE h)) *ᵥ (v ∘ Fin.castLE h) =
      (A *ᵥ v) ∘ Fin.castLE h := by
  funext a
  apply Fintype.sum_of_injective (Fin.castLE h) (Fin.castLE_injective h)
  · intro b hb
    have hlb : l ≤ b.val := by
      by_contra hn
      have hbl : b.val < l := Nat.lt_of_not_ge hn
      exact hb ⟨⟨b.val, hbl⟩, rfl⟩
    have hab : Fin.castLE h a < b := by
      change a.val < b.val
      exact a.isLt.trans_le hlb
    change A (Fin.castLE h a) b * v b = 0
    exact (congrArg (fun z : R => z * v b) (hA hab)).trans (zero_mul _)
  · intro b
    rfl
end Matrix
