/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Algebra.Lie.Basic

/-! # Changing the sign in a Lie algebra identification

A linear equivalence reversing the bracket sign becomes a genuine Lie
equivalence after negation. This preserves the specified underlying map,
rather than choosing an unrelated identification of the Lie algebras.
-/

namespace LinearEquiv
variable {R L K : Type*} [CommRing R]
  [LieRing L] [LieAlgebra R L] [LieRing K] [LieAlgebra R K]

/-- Negating a linear equivalence with opposite bracket sign produces an
actual Lie equivalence. -/
def toLieEquivOfNegBracket (A : L ≃ₗ[R] K)
    (hA : ∀ x y, A ⁅x, y⁆ = -⁅A x, A y⁆) : L ≃ₗ⁅R⁆ K :=
  { A.trans (LinearEquiv.neg R) with
    map_lie' := by
      intro x y
      change -A ⁅x, y⁆ = ⁅-A x, -A y⁆
      simp only [hA, neg_neg, neg_lie, lie_neg] }

/-- The Lie equivalence is exactly the negative specified linear map. -/
@[simp]
theorem toLieEquivOfNegBracket_apply (A : L ≃ₗ[R] K)
    (hA : ∀ x y, A ⁅x, y⁆ = -⁅A x, A y⁆) (x : L) :
    A.toLieEquivOfNegBracket hA x = -A x := rfl

end LinearEquiv
