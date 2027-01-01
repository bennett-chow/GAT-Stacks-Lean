/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.GroupTheory.Quaternion.BinaryOctahedral
import Mathlib.Algebra.Group.TypeTags.Hom
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.GroupTheory.Subgroup.Center

/-! # The parity character of the exact binary octahedral group

The Hurwitz units have parity zero; the remaining signed two-coordinate units
have parity one. Multiplicativity is checked in the actual finite quaternion model.
-/

namespace BinaryOctahedral

open scoped Quaternion

/-- The indicated unit in the actual finite group. -/
def element (i : Fin 48) : Group := ⟨unit i, ⟨i, rfl⟩⟩

theorem element_surjective : Function.Surjective element := by
  intro g
  obtain ⟨i, hi⟩ := g.property
  exact ⟨i, Subtype.ext hi⟩

private def parityValue (g : Group) : ZMod 2 :=
  let q := (g.val : ℍ[QuadraticAlgebra ℚ 2 0])
  if q.re.im = 0 ∧ q.imI.im = 0 ∧ q.imJ.im = 0 ∧ q.imK.im = 0 then 0 else 1

/-- The quotient character by the 24 Hurwitz units. -/
def parity : Group →* Multiplicative (ZMod 2) where
  toFun g := Multiplicative.ofAdd (parityValue g)
  map_one' := by decide +kernel
  map_mul' := by
    have hmul : ∀ g h : Group, parityValue (g * h) = parityValue g + parityValue h := by
      decide +kernel
    intro g h
    exact congrArg Multiplicative.ofAdd (hmul g h)

/-- The public coordinate enumeration fixes the character convention exactly. -/
theorem parity_element (i : Fin 48) :
    parity (element i) = Multiplicative.ofAdd (if i.val < 24 then 0 else (1 : ZMod 2)) := by
  have h : ∀ i : Fin 48, parity (element i) =
      Multiplicative.ofAdd (if i.val < 24 then 0 else (1 : ZMod 2)) := by decide +kernel
  exact h i

theorem parity_surjective : Function.Surjective parity := by
  change ∀ e : Multiplicative (ZMod 2), ∃ g : Group, parity g = e
  decide +kernel

/-- The negative identity in the exact octahedral model. -/
def centralSign : Group := element 1

/-- The coordinate quaternion i. -/
def pureI : Group := element 2

/-- The pure quaternion (i+j)/√2. -/
def pureDiagonal : Group := element 36

/-- The order-three quaternion (-1+i+j+k)/2. -/
def thirdTurn : Group := element 16

theorem centralSign_sq : centralSign ^ 2 = 1 := by decide +kernel

theorem centralSign_ne_one : centralSign ≠ 1 := by decide +kernel

theorem centralSign_commute (g : Group) : Commute centralSign g := by
  have h : ∀ g : Group, centralSign * g = g * centralSign := by decide +kernel
  exact h g

theorem centralSign_mem_center : centralSign ∈ Subgroup.center Group := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  exact (centralSign_commute g).eq.symm

theorem parity_centralSign : parity centralSign = 1 := by decide +kernel

theorem parity_pureI : parity pureI = 1 := by decide +kernel

theorem parity_pureDiagonal : parity pureDiagonal = Multiplicative.ofAdd (1 : ZMod 2) := by
  decide +kernel

theorem parity_thirdTurn : parity thirdTurn = 1 := by decide +kernel

theorem pureI_sq : pureI ^ 2 = centralSign := by decide +kernel

theorem pureDiagonal_sq : pureDiagonal ^ 2 = centralSign := by decide +kernel

theorem thirdTurn_cube : thirdTurn ^ 3 = 1 := by decide +kernel

theorem thirdTurn_ne_one : thirdTurn ≠ 1 := by decide +kernel

end BinaryOctahedral
