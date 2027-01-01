/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.GroupTheory.Subgroup.Center

/-! # The distinguished central sign in a generalized quaternion group -/

namespace QuaternionGroup

/-- The half-period rotation squares to the identity, including the degenerate parameter. -/
theorem a_half_sq (n : ℕ) : (a (n : ZMod (2 * n))) ^ 2 = 1 := by
  rw [pow_two, a_mul_a]
  change a ((n : ZMod (2 * n)) + (n : ZMod (2 * n))) = a (0 : ZMod (2 * n))
  congr 1
  rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]

/-- The half-period rotation commutes with every element. -/
theorem a_half_commute (n : ℕ) (g : QuaternionGroup n) : Commute (a n) g := by
  have hneg : -(n : ZMod (2 * n)) = n := by
    apply neg_eq_of_add_eq_zero_left
    rw [← Nat.cast_add, ← two_mul, ZMod.natCast_self]
  cases g with
  | a j => exact congrArg a (add_comm _ _)
  | xa j =>
    change xa (j - (n : ZMod (2 * n))) = xa (j + (n : ZMod (2 * n)))
    rw [sub_eq_add_neg, hneg]

/-- The distinguished sign belongs to the center; no full-center classification is asserted. -/
theorem a_half_mem_center (n : ℕ) : a (n : ZMod (2 * n)) ∈ Subgroup.center (QuaternionGroup n) := by
  exact Subgroup.mem_center_iff.mpr (fun g => (a_half_commute n g).eq.symm)

end QuaternionGroup
