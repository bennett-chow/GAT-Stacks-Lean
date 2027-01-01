/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Algebra.Quaternion
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.QuadraticAlgebra.Defs
import Mathlib.Data.Fintype.EquivFin

/-! # The binary octahedral group in exact quadratic coordinates

The 24 Hurwitz units and the 24 signed two-coordinate units are actual unit
quaternions over the rational quadratic algebra with distinguished root square two.
-/

open scoped Quaternion

namespace BinaryOctahedral

local instance : DecidableEq ℍ[QuadraticAlgebra ℚ 2 0] :=
  (Quaternion.equivProd _).decidableEq

/-- The 24 Hurwitz units followed by the signed pairs of entries ±√2/2.
Array lookup avoids the pinned vector notation's eager recursive evaluation. -/
def coordinates (i : Fin 48) : ℍ[QuadraticAlgebra ℚ 2 0] :=
  (#[
  ⟨⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨1, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-1, 0⟩⟩,
  ⟨⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨1/2, 0⟩⟩,
  ⟨⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨-1/2, 0⟩⟩,
  ⟨⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨-1/2, 0⟩, ⟨1/2, 0⟩⟩,
  ⟨⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨-1/2, 0⟩, ⟨-1/2, 0⟩⟩,
  ⟨⟨1/2, 0⟩, ⟨-1/2, 0⟩, ⟨1/2, 0⟩, ⟨1/2, 0⟩⟩,
  ⟨⟨1/2, 0⟩, ⟨-1/2, 0⟩, ⟨1/2, 0⟩, ⟨-1/2, 0⟩⟩,
  ⟨⟨1/2, 0⟩, ⟨-1/2, 0⟩, ⟨-1/2, 0⟩, ⟨1/2, 0⟩⟩,
  ⟨⟨1/2, 0⟩, ⟨-1/2, 0⟩, ⟨-1/2, 0⟩, ⟨-1/2, 0⟩⟩,
  ⟨⟨-1/2, 0⟩, ⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨1/2, 0⟩⟩,
  ⟨⟨-1/2, 0⟩, ⟨1/2, 0⟩, ⟨1/2, 0⟩, ⟨-1/2, 0⟩⟩,
  ⟨⟨-1/2, 0⟩, ⟨1/2, 0⟩, ⟨-1/2, 0⟩, ⟨1/2, 0⟩⟩,
  ⟨⟨-1/2, 0⟩, ⟨1/2, 0⟩, ⟨-1/2, 0⟩, ⟨-1/2, 0⟩⟩,
  ⟨⟨-1/2, 0⟩, ⟨-1/2, 0⟩, ⟨1/2, 0⟩, ⟨1/2, 0⟩⟩,
  ⟨⟨-1/2, 0⟩, ⟨-1/2, 0⟩, ⟨1/2, 0⟩, ⟨-1/2, 0⟩⟩,
  ⟨⟨-1/2, 0⟩, ⟨-1/2, 0⟩, ⟨-1/2, 0⟩, ⟨1/2, 0⟩⟩,
  ⟨⟨-1/2, 0⟩, ⟨-1/2, 0⟩, ⟨-1/2, 0⟩, ⟨-1/2, 0⟩⟩,
  ⟨⟨0, 1/2⟩, ⟨0, 1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 1/2⟩, ⟨0, -1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, -1/2⟩, ⟨0, 1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, -1/2⟩, ⟨0, -1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 1/2⟩, ⟨0, 0⟩, ⟨0, 1/2⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 1/2⟩, ⟨0, 0⟩, ⟨0, -1/2⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, -1/2⟩, ⟨0, 0⟩, ⟨0, 1/2⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, -1/2⟩, ⟨0, 0⟩, ⟨0, -1/2⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1/2⟩⟩,
  ⟨⟨0, 1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1/2⟩⟩,
  ⟨⟨0, -1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1/2⟩⟩,
  ⟨⟨0, -1/2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1/2⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, 1/2⟩, ⟨0, 1/2⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, 1/2⟩, ⟨0, -1/2⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, -1/2⟩, ⟨0, 1/2⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, -1/2⟩, ⟨0, -1/2⟩, ⟨0, 0⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, 1/2⟩, ⟨0, 0⟩, ⟨0, 1/2⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, 1/2⟩, ⟨0, 0⟩, ⟨0, -1/2⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, -1/2⟩, ⟨0, 0⟩, ⟨0, 1/2⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, -1/2⟩, ⟨0, 0⟩, ⟨0, -1/2⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1/2⟩, ⟨0, 1/2⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 1/2⟩, ⟨0, -1/2⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1/2⟩, ⟨0, 1/2⟩⟩,
  ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -1/2⟩, ⟨0, -1/2⟩⟩] : Array ℍ[QuadraticAlgebra ℚ 2 0])[i.val]'
    (by simp)

private theorem coordinates_unitary : ∀ i, coordinates i ∈ unitary ℍ[QuadraticAlgebra ℚ 2 0] := by
  change ∀ i, star (coordinates i) * coordinates i = 1 ∧
    coordinates i * star (coordinates i) = 1
  decide +kernel

/-- A listed quadratic unit quaternion. -/
def unit (i : Fin 48) : unitary ℍ[QuadraticAlgebra ℚ 2 0] := ⟨coordinates i, coordinates_unitary i⟩

/-- The exact finite list of octahedral units. -/
def carrier : Finset (unitary ℍ[QuadraticAlgebra ℚ 2 0]) := Finset.univ.image unit

private theorem mul_closed : ∀ i j : Fin 48, ∃ k : Fin 48, unit i * unit j = unit k := by
  decide +kernel

private theorem inv_closed : ∀ i : Fin 48, ∃ j : Fin 48, (unit i)⁻¹ = unit j := by
  decide +kernel

/-- The actual binary octahedral subgroup of quadratic unit quaternions. -/
def subgroup : Subgroup (unitary ℍ[QuadraticAlgebra ℚ 2 0]) where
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

/-- The computable group of 48 octahedral units. -/
abbrev Group := subgroup

instance instDecidableEq : DecidableEq Group := inferInstanceAs (DecidableEq subgroup)

instance instFintype : Fintype Group := Fintype.ofFinset carrier (by
    intro q
    change q ∈ Finset.univ.image unit ↔ ∃ i, unit i = q
    simp only [Finset.mem_image, Finset.mem_univ, true_and])

/-- The enumeration has exactly 48 distinct quaternions. -/
theorem card : Fintype.card Group = 48 := by decide +kernel

/-- Membership is exactly membership in the stated coordinate list. -/
theorem mem_subgroup_iff (q : unitary ℍ[QuadraticAlgebra ℚ 2 0]) :
    q ∈ subgroup ↔ ∃ i : Fin 48, (q : ℍ[QuadraticAlgebra ℚ 2 0]) = coordinates i := by
  change (∃ i, unit i = q) ↔ _
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, Subtype.ext hi.symm⟩

end BinaryOctahedral
