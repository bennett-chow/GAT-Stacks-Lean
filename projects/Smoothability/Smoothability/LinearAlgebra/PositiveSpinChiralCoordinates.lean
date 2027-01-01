/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.PositiveCliffordQuaternionic
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! # Coordinates on the original positive Spin chirality eigenspaces

The actual eigenspaces of the original chirality endomorphism have coordinates
`(0,3)` and `(1,2)`. Their complex dimensions are two, and restriction of the
original quaternionic map has formula `(-conj z₁, conj z₀)` in both coordinates.
These are linear and semilinear statements; no norm or smooth structure is added.
-/

public section
noncomputable section
open scoped Matrix ComplexConjugate

namespace Smoothability.PositiveCliffordQuaternionic

/-- The original chirality endomorphism has its literal diagonal action. -/
theorem chirality_mulVec (ψ : Fin 4 → ℂ) :
    chirality *ᵥ ψ = ![ψ 0, -ψ 1, -ψ 2, ψ 3] := by
  ext i
  fin_cases i <;> simp [chirality, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

/-- Membership in the actual positive eigenspace is exactly the two vanishing coordinates. -/
theorem mem_positive_chirality_iff (ψ : Fin 4 → ℂ) :
    ψ ∈ Module.End.eigenspace (Matrix.toLin' chirality) (1 : ℂ) ↔
      ψ 1 = 0 ∧ ψ 2 = 0 := by
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, one_smul, chirality_mulVec]
  constructor
  · intro h
    exact ⟨CharZero.neg_eq_self_iff.mp (by simpa using congrFun h 1),
      CharZero.neg_eq_self_iff.mp (by simpa using congrFun h 2)⟩
  · rintro ⟨h1, h2⟩
    ext i
    fin_cases i <;> simp [h1, h2]

/-- Membership in the actual negative eigenspace is exactly the other vanishing coordinates. -/
theorem mem_negative_chirality_iff (ψ : Fin 4 → ℂ) :
    ψ ∈ Module.End.eigenspace (Matrix.toLin' chirality) (-1 : ℂ) ↔
      ψ 0 = 0 ∧ ψ 3 = 0 := by
  rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply, neg_one_smul, chirality_mulVec]
  constructor
  · intro h
    exact ⟨CharZero.eq_neg_self_iff.mp (by simpa using congrFun h 0),
      CharZero.eq_neg_self_iff.mp (by simpa using congrFun h 3)⟩
  · rintro ⟨h0, h3⟩
    ext i
    fin_cases i <;> simp [h0, h3]

/-- The positive eigenspace is linearly identified with its actual coordinates `(0,3)`. -/
@[expose] def positiveChiralCoordinates :
    Module.End.eigenspace (Matrix.toLin' chirality) (1 : ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun ψ := ![ψ.1 0, ψ.1 3]
  invFun z := ⟨![z 0, 0, 0, z 1], (mem_positive_chirality_iff _).mpr ⟨rfl, rfl⟩⟩
  left_inv ψ := by
    apply Subtype.ext
    obtain ⟨h1, h2⟩ := (mem_positive_chirality_iff ψ.1).mp ψ.property
    ext i
    fin_cases i <;> simp [h1, h2]
  right_inv z := by ext i; fin_cases i <;> rfl
  map_add' ψ φ := by ext i; fin_cases i <;> rfl
  map_smul' r ψ := by ext i; fin_cases i <;> rfl

/-- The negative eigenspace is linearly identified with its actual coordinates `(1,2)`. -/
@[expose] def negativeChiralCoordinates :
    Module.End.eigenspace (Matrix.toLin' chirality) (-1 : ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) where
  toFun ψ := ![ψ.1 1, ψ.1 2]
  invFun z := ⟨![0, z 0, z 1, 0], (mem_negative_chirality_iff _).mpr ⟨rfl, rfl⟩⟩
  left_inv ψ := by
    apply Subtype.ext
    obtain ⟨h0, h3⟩ := (mem_negative_chirality_iff ψ.1).mp ψ.property
    ext i
    fin_cases i <;> simp [h0, h3]
  right_inv z := by ext i; fin_cases i <;> rfl
  map_add' ψ φ := by ext i; fin_cases i <;> rfl
  map_smul' r ψ := by ext i; fin_cases i <;> rfl

theorem positiveChiralCoordinates_apply
    (ψ : Module.End.eigenspace (Matrix.toLin' chirality) (1 : ℂ)) :
    positiveChiralCoordinates ψ = ![ψ.1 0, ψ.1 3] := rfl

theorem negativeChiralCoordinates_apply
    (ψ : Module.End.eigenspace (Matrix.toLin' chirality) (-1 : ℂ)) :
    negativeChiralCoordinates ψ = ![ψ.1 1, ψ.1 2] := rfl

/-- The inverse keeps the original four-coordinate spinor carrier. -/
theorem positiveChiralCoordinates_symm_apply (z : Fin 2 → ℂ) :
    ((positiveChiralCoordinates.symm z :
      Module.End.eigenspace (Matrix.toLin' chirality) (1 : ℂ)) : Fin 4 → ℂ) =
      ![z 0, 0, 0, z 1] := rfl

/-- The inverse in the negative sector retains the original coordinate order. -/
theorem negativeChiralCoordinates_symm_apply (z : Fin 2 → ℂ) :
    ((negativeChiralCoordinates.symm z :
      Module.End.eigenspace (Matrix.toLin' chirality) (-1 : ℂ)) : Fin 4 → ℂ) =
      ![0, z 0, z 1, 0] := rfl

theorem finrank_positive_chirality :
    Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' chirality) (1 : ℂ)) = 2 := by
  rw [positiveChiralCoordinates.finrank_eq]
  exact Module.finrank_fin_fun ℂ

theorem finrank_negative_chirality :
    Module.finrank ℂ (Module.End.eigenspace (Matrix.toLin' chirality) (-1 : ℂ)) = 2 := by
  rw [negativeChiralCoordinates.finrank_eq]
  exact Module.finrank_fin_fun ℂ

/-- The genuine original quaternionic map restricted to the positive eigenspace. -/
@[expose] def positiveChiralQuaternionic :
    Module.End.eigenspace (Matrix.toLin' chirality) (1 : ℂ) →ₛₗ[starRingEnd ℂ]
      Module.End.eigenspace (Matrix.toLin' chirality) (1 : ℂ) :=
  quaternionic.restrict fun ψ hψ => by
    obtain ⟨h1, h2⟩ := (mem_positive_chirality_iff ψ).mp hψ
    apply (mem_positive_chirality_iff _).mpr
    simp [quaternionic, h1, h2]

/-- The same original quaternionic map restricted to the negative eigenspace. -/
@[expose] def negativeChiralQuaternionic :
    Module.End.eigenspace (Matrix.toLin' chirality) (-1 : ℂ) →ₛₗ[starRingEnd ℂ]
      Module.End.eigenspace (Matrix.toLin' chirality) (-1 : ℂ) :=
  quaternionic.restrict fun ψ hψ => by
    obtain ⟨h0, h3⟩ := (mem_negative_chirality_iff ψ).mp hψ
    apply (mem_negative_chirality_iff _).mpr
    simp [quaternionic, h0, h3]

theorem positiveChiralQuaternionic_coe
    (ψ : Module.End.eigenspace (Matrix.toLin' chirality) (1 : ℂ)) :
    (positiveChiralQuaternionic ψ : Fin 4 → ℂ) = quaternionic ψ := rfl

theorem negativeChiralQuaternionic_coe
    (ψ : Module.End.eigenspace (Matrix.toLin' chirality) (-1 : ℂ)) :
    (negativeChiralQuaternionic ψ : Fin 4 → ℂ) = quaternionic ψ := rfl

theorem positiveChiralQuaternionic_sq
    (ψ : Module.End.eigenspace (Matrix.toLin' chirality) (1 : ℂ)) :
    positiveChiralQuaternionic (positiveChiralQuaternionic ψ) = -ψ := by
  apply Subtype.ext
  exact quaternionic_sq ψ.1

theorem negativeChiralQuaternionic_sq
    (ψ : Module.End.eigenspace (Matrix.toLin' chirality) (-1 : ℂ)) :
    negativeChiralQuaternionic (negativeChiralQuaternionic ψ) = -ψ := by
  apply Subtype.ext
  exact quaternionic_sq ψ.1

/-- The actual positive restriction has the standard quaternionic coordinate formula. -/
theorem positiveChiralCoordinates_quaternionic
    (ψ : Module.End.eigenspace (Matrix.toLin' chirality) (1 : ℂ)) :
    positiveChiralCoordinates (positiveChiralQuaternionic ψ) =
      ![-conj (positiveChiralCoordinates ψ 1), conj (positiveChiralCoordinates ψ 0)] := by
  ext i
  fin_cases i <;> rfl

/-- The actual negative restriction has the identical formula, with no sign convention change. -/
theorem negativeChiralCoordinates_quaternionic
    (ψ : Module.End.eigenspace (Matrix.toLin' chirality) (-1 : ℂ)) :
    negativeChiralCoordinates (negativeChiralQuaternionic ψ) =
      ![-conj (negativeChiralCoordinates ψ 1), conj (negativeChiralCoordinates ψ 0)] := by
  ext i
  fin_cases i <;> rfl

end Smoothability.PositiveCliffordQuaternionic
