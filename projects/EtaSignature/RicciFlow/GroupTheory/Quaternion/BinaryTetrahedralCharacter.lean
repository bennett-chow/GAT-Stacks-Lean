/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.BinaryTetrahedral
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Algebra.Group.TypeTags.Finite

/-! # The canonical cubic character of the Hurwitz units

The quotient by the eight coordinate units is cyclic of order three. We fix the
character sending `(1+i+j+k)/2` to the residue one. On half-integral units the
sign of the product of the four coordinates distinguishes its two nonzero fibers.
-/

namespace BinaryTetrahedral

open scoped Quaternion

private def cubicValue (g : Group) : ZMod 3 :=
  let q := (g.val : ℍ[ℚ])
  let p := q.re * q.imI * q.imJ * q.imK
  if p = 0 then 0 else if 0 < p then 1 else 2

/-- The actual cubic character, normalized by the positive half-integral unit. -/
def cubicCharacter : Group →* Multiplicative (ZMod 3) where
  toFun g := Multiplicative.ofAdd (cubicValue g)
  map_one' := by decide +kernel
  map_mul' := by
    have hm : ∀ g h : Group, cubicValue (g * h) = cubicValue g + cubicValue h := by
      decide +kernel
    intro g h
    exact congrArg Multiplicative.ofAdd (hm g h)

/-- The character is onto the full cubic residue group. -/
theorem cubicCharacter_surjective : Function.Surjective cubicCharacter := by
  change ∀ y : Multiplicative (ZMod 3), ∃ g : Group, cubicCharacter g = y
  decide +kernel

/-- The chosen positive half-integral unit fixes the character convention. -/
theorem cubicCharacter_positive_half (g : Group)
    (h : (g.val : ℍ[ℚ]) = ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩) :
    cubicCharacter g = Multiplicative.ofAdd (1 : ZMod 3) := by
  change Multiplicative.ofAdd (cubicValue g) = _
  simp only [cubicValue, h]
  decide +kernel

/-- The character kernel consists exactly of the eight coordinate quaternion units. -/
theorem cubicCharacter_eq_one_iff (g : Group) :
    cubicCharacter g = 1 ↔
      (g.val : ℍ[ℚ]).re = 0 ∨ (g.val : ℍ[ℚ]).re = 1 ∨ (g.val : ℍ[ℚ]).re = -1 := by
  have h : ∀ g : Group, cubicCharacter g = 1 ↔
      (g.val : ℍ[ℚ]).re = 0 ∨ (g.val : ℍ[ℚ]).re = 1 ∨ (g.val : ℍ[ℚ]).re = -1 := by
    decide +kernel
  exact h g

/-- The kernel elements have quaternion period four. -/
theorem pow_four_of_cubicCharacter_eq_one (g : Group) (h : cubicCharacter g = 1) :
    g ^ 4 = 1 := by
  have hp : ∀ g : Group, cubicCharacter g = 1 → g ^ 4 = 1 := by decide +kernel
  exact hp g h

/-- The nonzero character fibers have exactly the two half-integral real parts. -/
theorem re_eq_half_of_cubicCharacter_ne_one (g : Group) (h : cubicCharacter g ≠ 1) :
    (g.val : ℍ[ℚ]).re = 1 / 2 ∨ (g.val : ℍ[ℚ]).re = -(1 / 2) := by
  have hp : ∀ g : Group, cubicCharacter g ≠ 1 →
      (g.val : ℍ[ℚ]).re = 1 / 2 ∨ (g.val : ℍ[ℚ]).re = -(1 / 2) := by decide +kernel
  exact hp g h

/-- The nonzero character fibers have quaternion period six. -/
theorem pow_six_of_cubicCharacter_ne_one (g : Group) (h : cubicCharacter g ≠ 1) :
    g ^ 6 = 1 := by
  have hp : ∀ g : Group, cubicCharacter g ≠ 1 → g ^ 6 = 1 := by decide +kernel
  exact hp g h

end BinaryTetrahedral
