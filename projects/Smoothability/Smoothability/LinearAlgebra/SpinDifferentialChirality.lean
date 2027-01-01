/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.SpinQuaternionicDifferential

/-! # The original Spin differential preserves the original chirality eigenspaces

Differentiate the existing even-Clifford equivariance on the canonical Spin
range. The source tangent space and the previously constructed differential
are unchanged. No restricted representation or connection is introduced.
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

private theorem spinLinearRepresentationDifferential_chirality
    (A : TangentSpace SpinI (1 : SpinRange)) (ψ : S) :
    chirality *ᵥ (spinLinearRepresentationDifferential A ψ) =
      spinLinearRepresentationDifferential A (chirality *ᵥ ψ) := by
  let C : S →L[ℂ] S := (Matrix.toLin' chirality).toContinuousLinearMap
  let L : (S →L[ℂ] S) →L[ℝ] S :=
    (C.restrictScalars ℝ).comp
      ((ContinuousLinearMap.apply ℂ S ψ).restrictScalars ℝ)
  let K : (S →L[ℂ] S) →L[ℝ] S :=
    (ContinuousLinearMap.apply ℂ S (chirality *ᵥ ψ)).restrictScalars ℝ
  have hLK : L ∘ ρ = K ∘ ρ := by
    funext a
    change chirality *ᵥ (spinRepresentation ((η).symm a) *ᵥ ψ) =
      spinRepresentation ((η).symm a) *ᵥ (chirality *ᵥ ψ)
    exact chirality_representation_even ((η).symm a)
      (spinGroup.mem_even ((η).symm a).property) ψ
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

/-- The actual Spin differential retains every original chirality eigenspace.
Its value is complex-linear, although differentiation in A is over the reals. -/
theorem spinLinearRepresentationDifferential_mem_chirality_eigenspace
    (A : TangentSpace SpinI (1 : SpinRange)) (r : ℂ) (ψ : S)
    (hψ : ψ ∈ Module.End.eigenspace (Matrix.toLin' chirality) r) :
    spinLinearRepresentationDifferential A ψ ∈
      Module.End.eigenspace (Matrix.toLin' chirality) r := by
  have hψ' := Module.End.mem_eigenspace_iff.mp hψ
  change chirality *ᵥ ψ = r • ψ at hψ'
  apply Module.End.mem_eigenspace_iff.mpr
  change chirality *ᵥ (spinLinearRepresentationDifferential A ψ) =
    r • spinLinearRepresentationDifferential A ψ
  exact (spinLinearRepresentationDifferential_chirality A ψ).trans
    ((congrArg (fun z : S => spinLinearRepresentationDifferential A z) hψ').trans
      ((spinLinearRepresentationDifferential A).map_smul r ψ))

end Smoothability.PositiveCliffordQuaternionic
