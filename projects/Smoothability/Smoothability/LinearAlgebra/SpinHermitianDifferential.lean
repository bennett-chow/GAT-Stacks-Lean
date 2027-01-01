/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.SpinorHermitianDerivative
public import Smoothability.LinearAlgebra.SpinQuaternionicDifferential

/-! # Skew-Hermitian differential of the original Spin action

Differentiate the proved invariance on the actual canonical Spin manifold.
No bivector formula, extra scale or desired skew-Hermitian input is used.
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
local notation "SpinModel" => LieSubalgebra.toSubmodule
  (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, CliffordAlgebra Q₄)) SpinRange)
local notation "SpinI" => 𝓘(ℝ, SpinModel)
local notation "η" => realCliffordSpinContinuousMulEquivUnitsRange 4
local notation "ρ" => (fun g : SpinRange => spinLinearRepresentation
  (ContinuousMulEquiv.symm (realCliffordSpinContinuousMulEquivUnitsRange 4) g))

private theorem action_derivative (X : TangentSpace SpinI (1 : SpinRange)) (ψ : S) :
    mvfderiv SpinI (fun g : SpinRange => ρ g ψ) (1 : SpinRange) X =
      spinLinearRepresentationDifferential X ψ := by
  let E : (S →L[ℂ] S) →L[ℝ] S :=
    (ContinuousLinearMap.apply ℂ S ψ).restrictScalars ℝ
  have hρ : MDifferentiableAt SpinI 𝓘(ℝ, S →L[ℂ] S) ρ (1 : SpinRange) :=
    contMDiff_spinLinearRepresentation_range.mdifferentiableAt (by simp)
  have h := (E.hasMFDerivAt.comp (1 : SpinRange) hρ.hasMFDerivAt).mfderiv
  exact congrArg (fun T : TangentSpace SpinI (1 : SpinRange) →L[ℝ] S => T X) h

private theorem action_differentiable (ψ : S) :
    MDifferentiableAt SpinI 𝓘(ℝ, S) (fun g : SpinRange => ρ g ψ) (1 : SpinRange) := by
  have hρ : MDifferentiableAt SpinI 𝓘(ℝ, S →L[ℂ] S) ρ (1 : SpinRange) :=
    contMDiff_spinLinearRepresentation_range.mdifferentiableAt (by simp)
  exact ((ContinuousLinearMap.apply ℂ S ψ).restrictScalars ℝ).mdifferentiableAt.comp 1 hρ

private theorem action_one (ψ : S) : ρ (1 : SpinRange) ψ = ψ := by
  change spinLinearRepresentation ((η).symm (1 : SpinRange)) ψ = ψ
  rw [map_one, map_one]
  rfl

private theorem pairing_action_derivative (X : TangentSpace SpinI (1 : SpinRange))
    (ψ φ : S) :
    mvfderiv SpinI (fun g : SpinRange => spinorHermitian (ρ g ψ) (ρ g φ)) 1 X =
      spinorHermitian (spinLinearRepresentationDifferential X ψ) φ +
        spinorHermitian ψ (spinLinearRepresentationDifferential X φ) := by
  have h := mvfderiv_spinorHermitian (action_differentiable ψ) (action_differentiable φ) X
  have hleft := congrArg₂ (fun a b : S => spinorHermitian a b)
    (action_derivative X ψ) (action_one φ)
  have hright := congrArg₂ (fun a b : S => spinorHermitian a b)
    (action_one ψ) (action_derivative X φ)
  exact h.trans (congrArg₂ (fun a b : ℂ => a + b) hleft hright)

private theorem pairing_action_derivative_zero (X : TangentSpace SpinI (1 : SpinRange))
    (ψ φ : S) :
    mvfderiv SpinI (fun g : SpinRange => spinorHermitian (ρ g ψ) (ρ g φ)) 1 X = 0 := by
  have hinv : (fun g : SpinRange => spinorHermitian (ρ g ψ) (ρ g φ)) =
      (fun _ : SpinRange => spinorHermitian ψ φ) :=
    funext fun g => spinorHermitian_spinLinearRepresentation ((η).symm g) ψ φ
  have hd := congrArg (fun f : SpinRange → ℂ => mvfderiv SpinI f (1 : SpinRange) X) hinv
  exact hd.trans (congrArg
    (fun L : TangentSpace SpinI (1 : SpinRange) →L[ℝ] ℂ => L X)
    (mvfderiv_const (I := SpinI) (c := spinorHermitian ψ φ)))

/-- Every genuine identity tangent of the ORIGINAL Spin group acts
skew-Hermitian for the literal original form, on arbitrary unrelated spinors. -/
theorem spinLinearRepresentationDifferential_hermitian
    (X : TangentSpace SpinI (1 : SpinRange)) (ψ φ : S) :
    spinorHermitian (spinLinearRepresentationDifferential X ψ) φ +
      spinorHermitian ψ (spinLinearRepresentationDifferential X φ) = 0 :=
  (pairing_action_derivative X ψ φ).symm.trans (pairing_action_derivative_zero X ψ φ)

end Smoothability.PositiveCliffordQuaternionic
