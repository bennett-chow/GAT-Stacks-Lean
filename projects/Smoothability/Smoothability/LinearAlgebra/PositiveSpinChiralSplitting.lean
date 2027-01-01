/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.PositiveSpinChiralAction
public import Smoothability.LinearAlgebra.PositiveSpinChiralCoordinates
public import Mathlib.LinearAlgebra.Projection

/-! # The actual Spin-equivariant chiral splitting

The original chirality eigenspaces are complementary. The projections and the
product equivalence are Mathlib's canonical maps for complementary submodules.
Their original coordinate formulas imply compatibility with the actual
quaternionic restrictions; Spin equivariance uses the actual restricted action.
-/

public section
noncomputable section
open scoped Matrix

namespace Smoothability.PositiveCliffordQuaternionic

local notation "Q" => TauCeti.realCliffordForm 4 0
local notation "S" => Fin 4 → ℂ
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r

private theorem chiral_coordinate_sum (ψ : S) :
    (positiveChiralCoordinates.symm ![ψ 0, ψ 3] : S) +
      (negativeChiralCoordinates.symm ![ψ 1, ψ 2] : S) = ψ := by
  rw [positiveChiralCoordinates_symm_apply, negativeChiralCoordinates_symm_apply]
  ext i
  fin_cases i <;> simp

/-- The two original eigenspaces are complementary inside the original full spinor space. -/
theorem isCompl_chirality_eigenspaces : IsCompl E(1) E(-1) := by
  constructor
  · apply Submodule.disjoint_def.mpr
    intro ψ hp hn
    obtain ⟨h1, h2⟩ := (mem_positive_chirality_iff ψ).mp hp
    obtain ⟨h0, h3⟩ := (mem_negative_chirality_iff ψ).mp hn
    ext i
    fin_cases i <;> simp [h0, h1, h2, h3]
  · rw [codisjoint_iff_le_sup]
    intro ψ _
    rw [Submodule.mem_sup']
    exact ⟨positiveChiralCoordinates.symm ![ψ 0, ψ 3],
      negativeChiralCoordinates.symm ![ψ 1, ψ 2], chiral_coordinate_sum ψ⟩

/-- Canonical projection onto positive chirality along negative chirality. -/
@[expose] def positiveChiralProjection : S →ₗ[ℂ] E(1) :=
  (E(1)).projectionOnto E(-1) isCompl_chirality_eigenspaces

/-- Canonical projection onto negative chirality along positive chirality. -/
@[expose] def negativeChiralProjection : S →ₗ[ℂ] E(-1) :=
  (E(-1)).projectionOnto E(1) isCompl_chirality_eigenspaces.symm

theorem continuous_positiveChiralProjection : Continuous positiveChiralProjection :=
  positiveChiralProjection.continuous_of_finiteDimensional

theorem continuous_negativeChiralProjection : Continuous negativeChiralProjection :=
  negativeChiralProjection.continuous_of_finiteDimensional

theorem positiveChiralProjection_self (ψ : E(1)) : positiveChiralProjection (ψ : S) = ψ :=
  Submodule.projectionOnto_apply_left isCompl_chirality_eigenspaces ψ

theorem negativeChiralProjection_self (ψ : E(-1)) : negativeChiralProjection (ψ : S) = ψ :=
  Submodule.projectionOnto_apply_left isCompl_chirality_eigenspaces.symm ψ

theorem positiveChiralProjection_negative (ψ : E(-1)) :
    positiveChiralProjection (ψ : S) = 0 :=
  Submodule.projectionOnto_apply_right isCompl_chirality_eigenspaces ψ

theorem negativeChiralProjection_positive (ψ : E(1)) :
    negativeChiralProjection (ψ : S) = 0 :=
  Submodule.projectionOnto_apply_right isCompl_chirality_eigenspaces.symm ψ

/-- Original inclusions of the two canonical projections recover every spinor. -/
theorem chiralProjections_add (ψ : S) :
    (positiveChiralProjection ψ : S) + (negativeChiralProjection ψ : S) = ψ :=
  Submodule.projection_add_projection_eq_self isCompl_chirality_eigenspaces ψ

theorem positiveChiralProjection_coe (ψ : S) :
    (positiveChiralProjection ψ : S) = ![ψ 0, 0, 0, ψ 3] := by
  have h := congrArg positiveChiralProjection (chiral_coordinate_sum ψ)
  simp only [map_add, positiveChiralProjection_self,
    positiveChiralProjection_negative, add_zero] at h
  simpa [positiveChiralCoordinates_symm_apply] using
    congrArg (fun z : E(1) => (z : S)) h.symm

theorem negativeChiralProjection_coe (ψ : S) :
    (negativeChiralProjection ψ : S) = ![0, ψ 1, ψ 2, 0] := by
  have h := congrArg negativeChiralProjection (chiral_coordinate_sum ψ)
  simp only [map_add, negativeChiralProjection_positive,
    negativeChiralProjection_self, zero_add] at h
  simpa [negativeChiralCoordinates_symm_apply] using
    congrArg (fun z : E(-1) => (z : S)) h.symm

/-- The positive projection intertwines the original full and restricted Spin representations. -/
theorem positiveChiralProjection_spin (s : spinGroup Q) (ψ : S) :
    positiveChiralProjection (spinLinearRepresentation s ψ) =
      spinEigenspaceRepresentation 1 s (positiveChiralProjection ψ) := by
  have h := congrArg (fun v : S => positiveChiralProjection (spinLinearRepresentation s v))
    (chiralProjections_add ψ)
  simp only [map_add] at h
  change positiveChiralProjection (spinEigenspaceRepresentation 1 s
      (positiveChiralProjection ψ) : S) +
    positiveChiralProjection (spinEigenspaceRepresentation (-1) s
      (negativeChiralProjection ψ) : S) =
    positiveChiralProjection (spinLinearRepresentation s ψ) at h
  simpa only [positiveChiralProjection_self, positiveChiralProjection_negative, add_zero]
    using h.symm

/-- The negative projection has the same genuine Spin equivariance. -/
theorem negativeChiralProjection_spin (s : spinGroup Q) (ψ : S) :
    negativeChiralProjection (spinLinearRepresentation s ψ) =
      spinEigenspaceRepresentation (-1) s (negativeChiralProjection ψ) := by
  have h := congrArg (fun v : S => negativeChiralProjection (spinLinearRepresentation s v))
    (chiralProjections_add ψ)
  simp only [map_add] at h
  change negativeChiralProjection (spinEigenspaceRepresentation 1 s
      (positiveChiralProjection ψ) : S) +
    negativeChiralProjection (spinEigenspaceRepresentation (-1) s
      (negativeChiralProjection ψ) : S) =
    negativeChiralProjection (spinLinearRepresentation s ψ) at h
  simpa only [negativeChiralProjection_positive, negativeChiralProjection_self, zero_add]
    using h.symm

/-- Projection commutes with the original quaternionic map and its actual positive restriction. -/
theorem positiveChiralProjection_quaternionic (ψ : S) :
    positiveChiralProjection (quaternionic ψ) =
      positiveChiralQuaternionic (positiveChiralProjection ψ) := by
  apply Subtype.ext
  rw [positiveChiralProjection_coe, positiveChiralQuaternionic_coe,
    positiveChiralProjection_coe]
  ext i
  fin_cases i <;> simp [quaternionic]

/-- Projection likewise commutes with the actual negative quaternionic restriction. -/
theorem negativeChiralProjection_quaternionic (ψ : S) :
    negativeChiralProjection (quaternionic ψ) =
      negativeChiralQuaternionic (negativeChiralProjection ψ) := by
  apply Subtype.ext
  rw [negativeChiralProjection_coe, negativeChiralQuaternionic_coe,
    negativeChiralProjection_coe]
  ext i
  fin_cases i <;> simp [quaternionic]

/-- Canonical linear splitting into the two original chirality eigenspaces. -/
@[expose] def chiralSplitting : S ≃ₗ[ℂ] E(1) × E(-1) :=
  ((E(1)).prodEquivOfIsCompl E(-1) isCompl_chirality_eigenspaces).symm

theorem chiralSplitting_apply (ψ : S) :
    chiralSplitting ψ = (positiveChiralProjection ψ, negativeChiralProjection ψ) :=
  Submodule.prodEquivOfIsCompl_symm_apply isCompl_chirality_eigenspaces ψ

theorem chiralSplitting_symm_apply (ψ : E(1) × E(-1)) :
    chiralSplitting.symm ψ = (ψ.1 : S) + (ψ.2 : S) := rfl

theorem chiralSplitting_spin (s : spinGroup Q) (ψ : S) :
    chiralSplitting (spinLinearRepresentation s ψ) =
      (spinEigenspaceRepresentation 1 s (positiveChiralProjection ψ),
        spinEigenspaceRepresentation (-1) s (negativeChiralProjection ψ)) := by
  rw [chiralSplitting_apply, positiveChiralProjection_spin, negativeChiralProjection_spin]

theorem chiralSplitting_quaternionic (ψ : S) :
    chiralSplitting (quaternionic ψ) =
      (positiveChiralQuaternionic (positiveChiralProjection ψ),
        negativeChiralQuaternionic (negativeChiralProjection ψ)) := by
  rw [chiralSplitting_apply, positiveChiralProjection_quaternionic,
    negativeChiralProjection_quaternionic]

end Smoothability.PositiveCliffordQuaternionic
