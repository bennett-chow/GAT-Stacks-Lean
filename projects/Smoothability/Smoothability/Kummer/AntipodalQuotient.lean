/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Kummer.QuadraticMap
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Algebra.Group.Action.Units
public import Mathlib.Topology.Homeomorph.Lemmas

/-! # The actual antipodal quotient is the quadratic cone -/

public section
noncomputable section

open Set Topology

namespace Smoothability.Kummer

/-- The orbit space for multiplication by the two units of the integers. This
uses the actual scalar action and the quotient topology. -/
abbrev AntipodalQuotient := Quotient (MulAction.orbitRel ℤˣ (ℂ × ℂ))

theorem antipodal_orbitRel_iff (z w : ℂ × ℂ) :
    MulAction.orbitRel ℤˣ (ℂ × ℂ) z w ↔ z = w ∨ z = -w := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨u, hu⟩
    rw [Units.smul_def] at hu
    rcases Int.isUnit_iff.mp u.isUnit with h | h
    · exact Or.inl (by simpa only [h, one_smul] using hu.symm)
    · exact Or.inr (by simpa only [h, neg_one_smul] using hu.symm)
  · rintro (rfl | rfl)
    · exact ⟨1, one_smul _ _⟩
    · refine ⟨-1, ?_⟩
      change (-1 : ℤ) • w = -w
      exact neg_one_smul ℤ w

/-- The invariant polynomial map descends to the actual antipodal quotient. -/
@[expose] def antipodalQuotientMap : C(AntipodalQuotient, QuadricCone) where
  toFun := Quotient.lift quadraticMap (fun z w h =>
    (quadraticMap_eq_iff z w).mpr ((antipodal_orbitRel_iff z w).mp h))
  continuous_toFun := quadraticMap.continuous.quotient_lift _

@[simp]
theorem antipodalQuotientMap_mk (z : ℂ × ℂ) :
    antipodalQuotientMap (Quotient.mk _ z) = quadraticMap z := rfl

theorem antipodalQuotientMap_bijective : Function.Bijective antipodalQuotientMap := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | h z =>
      induction y using Quotient.inductionOn with
      | h w =>
        intro h
        exact Quotient.sound ((antipodal_orbitRel_iff z w).mpr
          ((quadraticMap_eq_iff z w).mp h))
  · intro q
    obtain ⟨z, hz⟩ := quadraticMap_surjective q
    exact ⟨Quotient.mk _ z, hz⟩

/-- Properness of the polynomial map gives closedness of its quotient map. -/
theorem isClosedMap_antipodalQuotientMap : IsClosedMap antipodalQuotientMap := by
  intro S hS
  have he : antipodalQuotientMap '' S =
      quadraticMap '' ((Quotient.mk (MulAction.orbitRel ℤˣ (ℂ × ℂ))) ⁻¹' S) := by
    ext q
    constructor
    · rintro ⟨x, hx, rfl⟩
      induction x using Quotient.inductionOn with
      | h z => exact ⟨z, hx, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨Quotient.mk _ z, hz, rfl⟩
  rw [he]
  exact isProperMap_quadraticMap.isClosedMap _ (hS.preimage continuous_quotient_mk')

/-- The quotient by the actual antipodal action is homeomorphic to `XZ = Y²`,
with the invariant polynomial map as its forward map. -/
@[expose] def antipodalQuotientHomeomorph : AntipodalQuotient ≃ₜ QuadricCone :=
  (isHomeomorph_iff_continuous_isClosedMap_bijective.mpr
    ⟨antipodalQuotientMap.continuous, isClosedMap_antipodalQuotientMap,
      antipodalQuotientMap_bijective⟩).homeomorph antipodalQuotientMap

@[simp]
theorem antipodalQuotientHomeomorph_mk (z : ℂ × ℂ) :
    antipodalQuotientHomeomorph (Quotient.mk _ z) = quadraticMap z := rfl

end Smoothability.Kummer
