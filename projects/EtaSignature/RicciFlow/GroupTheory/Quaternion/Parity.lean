/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Algebra.Group.TypeTags.Hom

/-! # QuaternionGroup constructions for finite effective actions -/

namespace QuaternionGroup

/-- The rotation/off-circle character of the generalized quaternion group. -/
def parity (n : ℕ) : QuaternionGroup n →* Multiplicative (ZMod 2) where
  toFun
    | .a _ => Multiplicative.ofAdd 0
    | .xa _ => Multiplicative.ofAdd 1
  map_one' := rfl
  map_mul' x y := by
    cases x <;> cases y
    all_goals first | rfl | (change (0 : ZMod 2) = 1 + 1; decide)

end QuaternionGroup
