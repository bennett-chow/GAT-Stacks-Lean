/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.IntegralLattice.Inertia
public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.CoordinatePower
public import TauCeti.LinearAlgebra.IntegralLattice.Unimodular

/-! # Unimodularity and inertia of finite coordinate powers -/

public section

noncomputable section

namespace TauCeti.IntegralLattice

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Unimodularity is preserved by every finite coordinate power, including the empty power. -/
theorem IsUnimodular.coordinatePower {L : IntegralLattice V} (hL : L.IsUnimodular)
    (ι : Type*) [Fintype ι] : (L.coordinatePower ι).IsUnimodular := by
  rw [isUnimodular_def, coordinatePower_carrier, dualCarrier_coordinatePower,
    ← L.isUnimodular_def.mp hL]

/-- The rank of a finite coordinate power is the number of coordinates times the factor rank. -/
@[simp]
theorem finrank_coordinatePower (L : IntegralLattice V) (ι : Type*) [Fintype ι] :
    Module.finrank ℤ (L.coordinatePower ι) = Fintype.card ι * Module.finrank ℤ L := by
  have := L.finiteDimensional
  rw [finrank_carrier, Module.finrank_pi_fintype, finrank_carrier]
  simp

/-- Splitting off the first coordinate gives the actual integral orthogonal-sum isometry. -/
@[expose] def coordinatePowerConsIsometry (L : IntegralLattice V) (n : ℕ) :
    Isometry (L.orthogonalSum (L.coordinatePower (Fin n))) (L.coordinatePower (Fin (n + 1))) where
  toLinearEquiv := Fin.consLinearEquiv ℚ (fun _ : Fin (n + 1) => V)
  map_app' x y := by
    simp [coordinatePower_form, coordinatePowerForm_apply, Fin.sum_univ_succ,
      orthogonalSum_form, orthogonalSumForm_apply, Fin.consLinearEquiv]
  map_carrier := by
    ext x
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨⟨v, w⟩, hw, rfl⟩
      rw [orthogonalSum_carrier, Submodule.mem_prod] at hw
      rw [mem_coordinatePower_carrier_iff]
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · exact hw.1
      · exact (L.mem_coordinatePower_carrier_iff (Fin n) w).mp hw.2 j
    · intro hx
      refine ⟨(x 0, Fin.tail x), ?_, ?_⟩
      · rw [orthogonalSum_carrier, Submodule.mem_prod]
        exact ⟨(L.mem_coordinatePower_carrier_iff _ x).mp hx 0,
          (L.mem_coordinatePower_carrier_iff _ _).mpr fun j =>
            (L.mem_coordinatePower_carrier_iff _ x).mp hx j.succ⟩
      · exact Fin.cons_self_tail x

/-- Positive inertia is multiplied by the number of coordinates. -/
@[simp]
theorem sigPos_coordinatePower_fin (L : IntegralLattice V) (n : ℕ) :
    (L.coordinatePower (Fin n)).sigPos = n * L.sigPos := by
  have := L.finiteDimensional
  induction n with
  | zero =>
    have h := (L.coordinatePower (Fin 0)).signature_sum_eq_finrank
    have hz : Module.finrank ℚ (Fin 0 → V) = 0 :=
      Module.finrank_zero_of_subsingleton
    rw [hz] at h
    simp only [zero_mul]
    omega
  | succ n ih =>
    rw [← (coordinatePowerConsIsometry L n).sigPos_eq, sigPos_orthogonalSum, ih, Nat.succ_mul]
    omega

/-- Negative inertia is multiplied by the number of coordinates. -/
@[simp]
theorem sigNeg_coordinatePower_fin (L : IntegralLattice V) (n : ℕ) :
    (L.coordinatePower (Fin n)).sigNeg = n * L.sigNeg := by
  have := L.finiteDimensional
  induction n with
  | zero =>
    have h := (L.coordinatePower (Fin 0)).signature_sum_eq_finrank
    have hz : Module.finrank ℚ (Fin 0 → V) = 0 :=
      Module.finrank_zero_of_subsingleton
    rw [hz] at h
    simp only [zero_mul]
    omega
  | succ n ih =>
    rw [← (coordinatePowerConsIsometry L n).sigNeg_eq, sigNeg_orthogonalSum, ih, Nat.succ_mul]
    omega

/-- Signed signature is multiplied by the number of coordinates. -/
@[simp]
theorem signatureNumber_coordinatePower_fin (L : IntegralLattice V) (n : ℕ) :
    (L.coordinatePower (Fin n)).signatureNumber = n * L.signatureNumber := by
  simp only [signatureNumber, sigPos_coordinatePower_fin, sigNeg_coordinatePower_fin,
    Nat.cast_mul]
  ring

end TauCeti.IntegralLattice
