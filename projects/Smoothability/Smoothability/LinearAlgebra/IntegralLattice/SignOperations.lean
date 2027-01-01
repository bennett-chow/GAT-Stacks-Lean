/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.IntegralLattice.Inertia
public import Smoothability.LinearAlgebra.IntegralLattice.HyperbolicDiscriminant

/-! # Form negation and the integral hyperbolic sign isometry -/

public section

noncomputable section

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Form negation preserves unimodularity. -/
theorem isUnimodular_neg_iff (L : IntegralLattice V) : (-L).IsUnimodular ↔ L.IsUnimodular := by
  simp only [isUnimodular_def, neg_def, smul_carrier]
  have hdual : ((-1 : ℤ) • L).dualCarrier = L.dualCarrier := by
    ext x
    simp only [mem_dualCarrier_smul_iff, Int.cast_neg, Int.cast_one, neg_one_smul,
      Submodule.neg_mem_iff]
  rw [hdual]

/-- Form negation reverses the integer signature. -/
@[simp]
theorem signatureNumber_neg (L : IntegralLattice V) :
    (-L).signatureNumber = -L.signatureNumber := by
  simp only [signatureNumber, sigPos_neg, sigNeg_neg]
  ring

/-- Negating the second coordinate preserves the integral carrier. -/
@[expose] def hyperbolicSignCoordinates : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) where
  toFun x := ![x 0, -x 1]
  invFun x := ![x 0, -x 1]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' r x := by ext i; fin_cases i <;> simp

/-- The negative hyperbolic plane is integrally isometric to the hyperbolic plane. -/
@[expose] def hyperbolicPlaneNegIsometry : Isometry (-hyperbolicPlane) hyperbolicPlane where
  toLinearEquiv := hyperbolicSignCoordinates
  map_app' x y := by
    simp [hyperbolicSignCoordinates, neg_form, hyperbolicPlane_form_apply, add_comm]
  map_carrier := by
    ext x
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      rw [neg_carrier, mem_hyperbolicPlane_carrier_iff, Fin.forall_fin_two] at hy
      rw [mem_hyperbolicPlane_carrier_iff, Fin.forall_fin_two]
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hy
      exact ⟨⟨a, ha⟩, ⟨-b, by simpa [hyperbolicSignCoordinates] using congrArg Neg.neg hb⟩⟩
    · intro hx
      rw [mem_hyperbolicPlane_carrier_iff, Fin.forall_fin_two] at hx
      refine ⟨hyperbolicSignCoordinates x, ?_, hyperbolicSignCoordinates.left_inv x⟩
      rw [neg_carrier, mem_hyperbolicPlane_carrier_iff, Fin.forall_fin_two]
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hx
      exact ⟨⟨a, ha⟩, ⟨-b, by simpa [hyperbolicSignCoordinates] using congrArg Neg.neg hb⟩⟩

end TauCeti.IntegralLattice
