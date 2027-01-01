/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Star.Unitary
import Mathlib.Data.Fintype.EquivFin

/-! # The binary tetrahedral group as the 24 rational Hurwitz units

This finite group inherits genuine quaternion multiplication and star inverse.
The eight coordinate units and sixteen half-integral units are enumerated
explicitly. Equality and enumeration use rational arithmetic throughout.
-/

open scoped Quaternion

namespace BinaryTetrahedral

local instance : DecidableEq ℍ[ℚ] := (Quaternion.equivProd ℚ).decidableEq

/-- The eight signed coordinate units followed by the sixteen independent half signs. -/
def coordinates : Fin 24 → ℍ[ℚ] := ![
  ⟨1, 0, 0, 0⟩,
  ⟨-1, 0, 0, 0⟩,
  ⟨0, 1, 0, 0⟩,
  ⟨0, -1, 0, 0⟩,
  ⟨0, 0, 1, 0⟩,
  ⟨0, 0, -1, 0⟩,
  ⟨0, 0, 0, 1⟩,
  ⟨0, 0, 0, -1⟩,
  ⟨1/2, 1/2, 1/2, 1/2⟩,
  ⟨1/2, 1/2, 1/2, -1/2⟩,
  ⟨1/2, 1/2, -1/2, 1/2⟩,
  ⟨1/2, 1/2, -1/2, -1/2⟩,
  ⟨1/2, -1/2, 1/2, 1/2⟩,
  ⟨1/2, -1/2, 1/2, -1/2⟩,
  ⟨1/2, -1/2, -1/2, 1/2⟩,
  ⟨1/2, -1/2, -1/2, -1/2⟩,
  ⟨-1/2, 1/2, 1/2, 1/2⟩,
  ⟨-1/2, 1/2, 1/2, -1/2⟩,
  ⟨-1/2, 1/2, -1/2, 1/2⟩,
  ⟨-1/2, 1/2, -1/2, -1/2⟩,
  ⟨-1/2, -1/2, 1/2, 1/2⟩,
  ⟨-1/2, -1/2, 1/2, -1/2⟩,
  ⟨-1/2, -1/2, -1/2, 1/2⟩,
  ⟨-1/2, -1/2, -1/2, -1/2⟩]

private theorem coordinates_unitary : ∀ i, coordinates i ∈ unitary ℍ[ℚ] := by
  change ∀ i, star (coordinates i) * coordinates i = 1 ∧
    coordinates i * star (coordinates i) = 1
  decide +kernel

/-- A listed rational unit quaternion. -/
def unit (i : Fin 24) : unitary ℍ[ℚ] := ⟨coordinates i, coordinates_unitary i⟩

/-- The exact finite list of Hurwitz units. -/
def carrier : Finset (unitary ℍ[ℚ]) := Finset.univ.image unit

private theorem mul_closed : ∀ i j : Fin 24, ∃ k : Fin 24, unit i * unit j = unit k := by
  decide +kernel

private theorem inv_closed : ∀ i : Fin 24, ∃ j : Fin 24, (unit i)⁻¹ = unit j := by
  decide +kernel

/-- The actual binary tetrahedral subgroup of rational unit quaternions. -/
def subgroup : Subgroup (unitary ℍ[ℚ]) where
  carrier := Set.range unit
  one_mem' := ⟨0, rfl⟩
  mul_mem' := by
    rintro a b ⟨i, rfl⟩ ⟨j, rfl⟩
    obtain ⟨k, hk⟩ := mul_closed i j
    exact ⟨k, hk.symm⟩
  inv_mem' := by
    rintro a ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := inv_closed i
    exact ⟨j, hj.symm⟩

/-- The computable group of 24 Hurwitz units. -/
abbrev Group := subgroup

instance instDecidableEq : DecidableEq Group := inferInstanceAs (DecidableEq subgroup)

instance instFintype : Fintype Group := Fintype.ofFinset carrier (by
    intro q
    change q ∈ Finset.univ.image unit ↔ ∃ i, unit i = q
    simp only [Finset.mem_image, Finset.mem_univ, true_and])

/-- The enumeration has exactly 24 distinct quaternions. -/
theorem card : Fintype.card Group = 24 := by decide +kernel

/-- Membership is exactly membership in the stated coordinate list. -/
theorem mem_subgroup_iff (q : unitary ℍ[ℚ]) :
    q ∈ subgroup ↔ ∃ i : Fin 24, (q : ℍ[ℚ]) = coordinates i := by
  change (∃ i, unit i = q) ↔ _
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, Subtype.ext hi.symm⟩

end BinaryTetrahedral
