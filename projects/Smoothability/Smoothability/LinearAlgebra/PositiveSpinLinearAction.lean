/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.PositiveSpinRepresentation
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Basic

/-! # The original positive Spin action as continuous complex-linear operators

The operator norm topology is the canonical one on continuous linear maps.
The source Spin group and its matrix representation remain unchanged.
-/

public section
noncomputable section
open scoped Matrix
namespace Smoothability.PositiveCliffordQuaternionic
local notation "Q" => TauCeti.realCliffordForm 4 0
local notation "S" => Fin 4 → ℂ
local notation "A" => Matrix (Fin 4) (Fin 4) ℂ

/-- The original positive Spin representation on actual continuous complex-linear operators. -/
@[expose] def spinLinearRepresentation : spinGroup Q →ₜ* (S →L[ℂ] S) where
  toFun s := (Matrix.toLin' (spinRepresentation s)).toContinuousLinearMap
  map_one' := by
    apply ContinuousLinearMap.ext
    intro ψ
    change spinRepresentation 1 *ᵥ ψ = ψ
    rw [map_one, Matrix.one_mulVec]
  map_mul' s t := by
    apply ContinuousLinearMap.ext
    intro ψ
    change spinRepresentation (s * t) *ᵥ ψ =
      spinRepresentation s *ᵥ (spinRepresentation t *ᵥ ψ)
    rw [map_mul, Matrix.mulVec_mulVec]
  continuous_toFun := by
    let L : A →ₗ[ℂ] (S →L[ℂ] S) :=
      LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toLin'.toLinearMap
    exact L.continuous_of_finiteDimensional.comp continuous_spinRepresentation

/-- Operator evaluation is the exact original matrix action. -/
theorem spinLinearRepresentation_apply (s : spinGroup Q) (ψ : S) :
    spinLinearRepresentation s ψ = spinRepresentation s *ᵥ ψ := rfl

/-- The original quaternionic map intertwines the operator-valued representation. -/
theorem quaternionic_spinLinearRepresentation (s : spinGroup Q) (ψ : S) :
    quaternionic (spinLinearRepresentation s ψ) = spinLinearRepresentation s (quaternionic ψ) :=
  quaternionic_spin s ψ

end Smoothability.PositiveCliffordQuaternionic
