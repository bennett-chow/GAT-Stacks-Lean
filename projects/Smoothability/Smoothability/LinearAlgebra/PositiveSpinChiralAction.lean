/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.PositiveSpinLinearAction
public import Smoothability.LinearAlgebra.PositiveSpinChiralCoordinates
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

/-! # Actual continuous Spin representations on chirality eigenspaces

Restriction uses the original eigenspaces and their inherited topology.
The operator-valued continuity follows from finite dimensionality and the
original jointly continuous action, not from a supplied transition regularity.
-/

public section
noncomputable section
open scoped Matrix
namespace Smoothability.PositiveCliffordQuaternionic
local notation "Q" => TauCeti.realCliffordForm 4 0
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r

/-- The original Spin action restricts continuously to every actual chirality eigenspace. -/
@[expose] def spinEigenspaceRepresentation (r : ℂ) :
    spinGroup Q →ₜ* (E(r) →L[ℂ] E(r)) where
  toFun s := (spinLinearRepresentation s).restrict fun ψ hψ => by
    apply Module.End.mem_eigenspace_iff.mpr
    exact spin_preserves_chirality s ψ r (Module.End.mem_eigenspace_iff.mp hψ)
  map_one' := by
    apply ContinuousLinearMap.ext
    intro ψ
    apply Subtype.ext
    change spinLinearRepresentation 1 (ψ : Fin 4 → ℂ) = ψ
    rw [map_one, one_apply_eq_self]
  map_mul' s t := by
    apply ContinuousLinearMap.ext
    intro ψ
    apply Subtype.ext
    change spinLinearRepresentation (s * t) (ψ : Fin 4 → ℂ) =
      spinLinearRepresentation s (spinLinearRepresentation t ψ)
    rw [map_mul, mul_apply_eq_comp]
  continuous_toFun := by
    apply continuous_clm_apply.mpr
    intro ψ
    exact (continuous_spinorAction.comp (continuous_id.prodMk continuous_const)).subtype_mk _

/-- Eigenspace action is the literal restriction of the original matrix action. -/
theorem spinEigenspaceRepresentation_coe (r : ℂ) (s : spinGroup Q) (ψ : E(r)) :
    (spinEigenspaceRepresentation r s ψ : Fin 4 → ℂ) = spinRepresentation s *ᵥ ψ := rfl

/-- The genuine positive quaternionic restriction is continuous in the subspace topology. -/
theorem continuous_positiveChiralQuaternionic : Continuous positiveChiralQuaternionic :=
  (continuous_quaternionic.comp continuous_subtype_val).subtype_mk _

/-- The genuine negative quaternionic restriction is continuous in the same original topology. -/
theorem continuous_negativeChiralQuaternionic : Continuous negativeChiralQuaternionic :=
  (continuous_quaternionic.comp continuous_subtype_val).subtype_mk _

/-- Actual positive Spin transition operators commute with the actual positive restriction. -/
theorem positiveChiralQuaternionic_spin (s : spinGroup Q) (ψ : E(1)) :
    positiveChiralQuaternionic (spinEigenspaceRepresentation 1 s ψ) =
      spinEigenspaceRepresentation 1 s (positiveChiralQuaternionic ψ) := by
  apply Subtype.ext
  exact quaternionic_spin s ψ

/-- The actual negative sector has the same Spin equivariance,
with its original coordinate order. -/
theorem negativeChiralQuaternionic_spin (s : spinGroup Q) (ψ : E(-1)) :
    negativeChiralQuaternionic (spinEigenspaceRepresentation (-1) s ψ) =
      spinEigenspaceRepresentation (-1) s (negativeChiralQuaternionic ψ) := by
  apply Subtype.ext
  exact quaternionic_spin s ψ

end Smoothability.PositiveCliffordQuaternionic
