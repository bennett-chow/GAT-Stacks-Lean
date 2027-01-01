/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.BinaryTetrahedralRealization

/-! # The explicit shared central sign in the Hurwitz unit model -/

namespace BinaryTetrahedral

open scoped Quaternion

/-- The negative identity in the actual finite Hurwitz-unit group. -/
def centralSign : Group := ⟨unit 1, ⟨1, rfl⟩⟩

theorem centralSign_sq : centralSign ^ 2 = 1 := by decide +kernel

theorem centralSign_commute (g : Group) : Commute centralSign g := by
  have h : ∀ g : Group, centralSign * g = g * centralSign := by decide +kernel
  exact h g

/-- The specified rational unit realizes the actual negative real quaternion. -/
theorem representation_centralSign : (representation centralSign : ℍ) = -1 := by
  rw [representation_coe]
  ext <;> norm_num [centralSign, unit, coordinates]

end BinaryTetrahedral
