/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.PositiveSpinSmoothAction
public import Smoothability.LinearAlgebra.QuaternionicRealLinear
public import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-! # The original quaternionic map and the canonical Spin differential

The source is the actual tangent space at the identity of the existing canonical
Spin range. The target identification is the canonical one for the normed vector
space of original complex-linear operators. No connection is constructed.
-/

public section
noncomputable section

open scoped Matrix Matrix.Norms.Operator Manifold ContDiff
open TauCeti TauCeti.CliffordAlgebra

namespace Smoothability.PositiveCliffordQuaternionic

attribute [local instance] Matrix.linftyOpTopologicalSpace

local notation "Q₄" => realCliffordForm 4 0
local notation "S" => Fin 4 → ℂ
local notation "SpinRange" => MonoidHom.range (spinGroup.toUnits (Q := Q₄))
local notation "SpinModel" =>
  LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, CliffordAlgebra Q₄)) SpinRange)
local notation "SpinI" => 𝓘(ℝ, SpinModel)
local notation "η" => realCliffordSpinContinuousMulEquivUnitsRange 4
local notation "ρ" => (fun a : SpinRange =>
  spinLinearRepresentation (ContinuousMulEquiv.symm
    (realCliffordSpinContinuousMulEquivUnitsRange 4) a))

/-- The actual real differential at the identity of the original smooth Spin
representation, with the canonical normed-space target identification. -/
@[expose] def spinLinearRepresentationDifferential :
    TangentSpace SpinI (1 : SpinRange) →L[ℝ] (S →L[ℂ] S) :=
  (NormedSpace.fromTangentSpace (𝕜 := ℝ) (ρ (1 : SpinRange))).toContinuousLinearMap.comp
    (mfderiv SpinI 𝓘(ℝ, S →L[ℂ] S) ρ (1 : SpinRange))

/-- Differentiating the original Spin action preserves its actual quaternionic
commutation law. The differential is real in its tangent argument. -/
theorem spinLinearRepresentationDifferential_quaternionic
    (A : TangentSpace SpinI (1 : SpinRange)) (ψ : S) :
    spinLinearRepresentationDifferential A (quaternionic ψ) =
      quaternionic (spinLinearRepresentationDifferential A ψ) := by
  let L : (S →L[ℂ] S) →L[ℝ] S :=
    (ContinuousLinearMap.apply ℂ S (quaternionic ψ)).restrictScalars ℝ
  let K : (S →L[ℂ] S) →L[ℝ] S :=
    quaternionicRealContinuousLinearMap.comp
      ((ContinuousLinearMap.apply ℂ S ψ).restrictScalars ℝ)
  have hLK : L ∘ ρ = K ∘ ρ := by
    funext a
    exact (quaternionic_spinLinearRepresentation ((η).symm a) ψ).symm
  have hρ : MDifferentiableAt SpinI 𝓘(ℝ, S →L[ℂ] S) ρ (1 : SpinRange) :=
    contMDiff_spinLinearRepresentation_range.mdifferentiableAt (by simp)
  have hd := mfderiv_congr (I := SpinI) (I' := 𝓘(ℝ, S))
    (x := (1 : SpinRange)) hLK
  rw [mfderiv_comp (1 : SpinRange) L.mdifferentiableAt hρ,
    mfderiv_comp (1 : SpinRange) K.mdifferentiableAt hρ] at hd
  simp only [ContinuousLinearMap.mfderiv_eq] at hd
  change L (mfderiv SpinI 𝓘(ℝ, S →L[ℂ] S) ρ (1 : SpinRange) A) =
    K (mfderiv SpinI 𝓘(ℝ, S →L[ℂ] S) ρ (1 : SpinRange) A)
  exact congrArg (fun T : TangentSpace SpinI (1 : SpinRange) →L[ℝ] S => T A) hd

end Smoothability.PositiveCliffordQuaternionic
