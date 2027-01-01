/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.Algebra.Module.Basic

/-! # The two generators of an infinite cyclic additive group -/

public section

namespace AddCommGroup

/-- Two generators identifying an additive group with the integers differ by sign. -/
theorem eq_or_eq_neg_of_bijective_zsmul {A : Type*} [AddCommGroup A] (u v : A)
    (hu : Function.Bijective (fun z : ℤ => z • u))
    (hv : Function.Bijective (fun z : ℤ => z • v)) : v = u ∨ v = -u := by
  obtain ⟨k, rfl⟩ := hu.surjective v
  obtain ⟨l, hl⟩ := hv.surjective u
  have hkl : l * k = 1 := hu.injective (by simpa only [mul_smul, one_smul] using hl)
  rcases Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm k l ▸ hkl) with hk | hk
  · exact Or.inl (by simp [hk])
  · exact Or.inr (by simp [hk])

end AddCommGroup
