/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.SpinProjectionDifferential
public import Smoothability.Topology.SpinorOperatorDerivative
public import Smoothability.LinearAlgebra.PositiveSymbolDerivative

/-! # The original Spin differential and the original positive Clifford symbol -/

public section
noncomputable section
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff
open TauCeti TauCeti.CliffordAlgebra

namespace Smoothability.PositiveCliffordQuaternionic

attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] LieGroup.minSmoothnessThree
attribute [local instance 100] LieRing.ofAssociativeRing

local notation "Q₄" => realCliffordForm 4 0
local notation "V" => Fin 4 → ℝ
local notation "S" => Fin 4 → ℂ
local notation "Mat" => Matrix (Fin 4) (Fin 4) ℝ
local notation "SpinRange" => MonoidHom.range (spinGroup.toUnits (Q := Q₄))
local notation "SORange" => MonoidHom.range
  (QuadraticMap.specialOrthogonalToGeneralLinear (Q₄ : QuadraticForm ℝ V))
local notation "SpinModel" => LieSubalgebra.toSubmodule
  (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, CliffordAlgebra Q₄)) SpinRange)
local notation "SpinI" => 𝓘(ℝ, SpinModel)
local notation "η" => realCliffordSpinContinuousMulEquivUnitsRange 4
local notation "ρ" => (fun g : SpinRange => spinLinearRepresentation
  (ContinuousMulEquiv.symm (realCliffordSpinContinuousMulEquivUnitsRange 4) g))

private theorem representation_apply_derivative
    (X : TangentSpace SpinI (1 : SpinRange)) (ψ : S) :
    mvfderiv SpinI (fun g : SpinRange => ρ g ψ) (1 : SpinRange) X =
      spinLinearRepresentationDifferential X ψ := by
  let E : (S →L[ℂ] S) →L[ℝ] S :=
    (ContinuousLinearMap.apply ℂ S ψ).restrictScalars ℝ
  have hρ : MDifferentiableAt SpinI 𝓘(ℝ, S →L[ℂ] S) ρ (1 : SpinRange) :=
    contMDiff_spinLinearRepresentation_range.mdifferentiableAt (by simp)
  have h := (E.hasMFDerivAt.comp (1 : SpinRange) hρ.hasMFDerivAt).mfderiv
  exact congrArg (fun T : TangentSpace SpinI (1 : SpinRange) →L[ℝ] S => T X) h

private theorem representation_symbol_covariance (g : SpinRange) (v : V) (ψ : S) :
    ρ g (symbol v *ᵥ ψ) = symbol (spinProjectionMatrix g *ᵥ v) *ᵥ (ρ g ψ) := by
  have hproj := congrArg (fun z : SORange => (z.val : Mat))
    (spinProjection_originalDoubleCover 4 ((η).symm g))
  rw [(η).apply_symm_apply] at hproj
  have hv : spinProjectionMatrix g *ᵥ v =
      (((CliffordAlgebra.realCliffordSpinDoubleCoverZero 4).rightHom ((η).symm g) :
        V ≃ₗ[ℝ] V) v) := by
    exact (congrArg (fun R : Mat => R *ᵥ v) hproj).trans
      (QuadraticMap.specialOrthogonalToGeneralLinear_mulVec Q₄
        ((CliffordAlgebra.realCliffordSpinDoubleCoverZero 4).rightHom ((η).symm g)) v)
  change spinRepresentation ((η).symm g) *ᵥ (symbol v *ᵥ ψ) =
    symbol (spinProjectionMatrix g *ᵥ v) *ᵥ (spinRepresentation ((η).symm g) *ᵥ ψ)
  rw [hv]
  simpa only [← Matrix.mulVec_mulVec] using
    congrArg (fun R : Matrix (Fin 4) (Fin 4) ℂ => R *ᵥ ψ)
      (spinRepresentation_projection_covariance ((η).symm g) v)

private theorem projection_vector_derivative
    (X : TangentSpace SpinI (1 : SpinRange)) (v : V) :
    mvfderiv SpinI (fun g : SpinRange => spinProjectionMatrix g *ᵥ v) 1 X =
      (mvfderiv SpinI spinProjectionMatrix 1 X) *ᵥ v := by
  let q : Mat →L[ℝ] V :=
    ContinuousLinearMap.mk ((Matrix.mulVecBilin ℝ ℝ).flip v)
      ((Matrix.mulVecBilin ℝ ℝ).flip v).continuous_of_finiteDimensional
  have hP : MDifferentiableAt SpinI 𝓘(ℝ, Mat) spinProjectionMatrix (1 : SpinRange) :=
    contMDiff_spinProjectionMatrix.mdifferentiableAt (by simp)
  have hq : (fun g : SpinRange => spinProjectionMatrix g *ᵥ v) = q ∘ spinProjectionMatrix := by
    funext g
    rfl
  calc
    _ = mvfderiv SpinI (q ∘ spinProjectionMatrix) 1 X :=
      congrArg (fun f : SpinRange → V => mvfderiv SpinI f 1 X) hq
    _ = q (mvfderiv SpinI spinProjectionMatrix 1 X) := by
      simpa only [ContinuousLinearMap.fderiv] using
        (mvfderiv_comp_apply_of_differentiableAt q.differentiableAt hP X)
    _ = _ := rfl

private theorem symbol_covariance_rhs_derivative
    (X : TangentSpace SpinI (1 : SpinRange)) (v : V) (ψ : S) :
    mvfderiv SpinI (fun g : SpinRange =>
      symbol (spinProjectionMatrix g *ᵥ v) *ᵥ (ρ g ψ)) 1 X =
      symbol ((mvfderiv SpinI spinProjectionMatrix 1 X) *ᵥ v) *ᵥ ψ +
        symbol v *ᵥ (spinLinearRepresentationDifferential X ψ) := by
  let q : Mat →L[ℝ] V :=
    ContinuousLinearMap.mk ((Matrix.mulVecBilin ℝ ℝ).flip v)
      ((Matrix.mulVecBilin ℝ ℝ).flip v).continuous_of_finiteDimensional
  let E : (S →L[ℂ] S) →L[ℝ] S :=
    (ContinuousLinearMap.apply ℂ S ψ).restrictScalars ℝ
  have hρ : MDifferentiableAt SpinI 𝓘(ℝ, S →L[ℂ] S) ρ (1 : SpinRange) :=
    contMDiff_spinLinearRepresentation_range.mdifferentiableAt (by simp)
  have hP : MDifferentiableAt SpinI 𝓘(ℝ, Mat) spinProjectionMatrix (1 : SpinRange) :=
    contMDiff_spinProjectionMatrix.mdifferentiableAt (by simp)
  have hf : MDifferentiableAt SpinI 𝓘(ℝ, V)
      (fun g : SpinRange => spinProjectionMatrix g *ᵥ v) 1 :=
    q.mdifferentiableAt.comp 1 hP
  have hp : MDifferentiableAt SpinI 𝓘(ℝ, S) (fun g : SpinRange => ρ g ψ) 1 :=
    E.mdifferentiableAt.comp 1 hρ
  have hp₁ : ρ (1 : SpinRange) ψ = ψ := by
    change spinLinearRepresentation ((η).symm (1 : SpinRange)) ψ = ψ
    rw [map_one, map_one]
    rfl
  have h := mvfderiv_symbol_apply hf hp X
  have hf₁ : spinProjectionMatrix (1 : SpinRange) *ᵥ v = v :=
    (congrArg (fun R : Mat => R *ᵥ v) spinProjectionMatrix_one).trans (Matrix.one_mulVec v)
  have hl := congrArg₂ (fun u : V => fun t : S => symbol u *ᵥ t)
    (projection_vector_derivative X v) hp₁
  have hr := congrArg₂ (fun u : V => fun t : S => symbol u *ᵥ t)
    hf₁ (representation_apply_derivative X ψ)
  exact h.trans (congrArg₂ (fun a b : S => a + b) hl hr)

private theorem representation_symbol_derivative
    (X : TangentSpace SpinI (1 : SpinRange)) (v : V) (ψ : S) :
    spinLinearRepresentationDifferential X (symbol v *ᵥ ψ) =
      symbol ((mvfderiv SpinI spinProjectionMatrix 1 X) *ᵥ v) *ᵥ ψ +
        symbol v *ᵥ (spinLinearRepresentationDifferential X ψ) := by
  have hcov : (fun g : SpinRange => ρ g (symbol v *ᵥ ψ)) =
      (fun g : SpinRange => symbol (spinProjectionMatrix g *ᵥ v) *ᵥ (ρ g ψ)) :=
    funext fun g => representation_symbol_covariance g v ψ
  have hd := congrArg (fun k : SpinRange → S => mvfderiv SpinI k (1 : SpinRange) X) hcov
  exact (representation_apply_derivative X (symbol v *ᵥ ψ)).symm.trans
    (hd.trans (symbol_covariance_rhs_derivative X v ψ))

/-- The commutator with the original lifted differential is exactly the
original projected vector action, with no additional scale or sign. -/
theorem spinLinearRepresentationDifferential_symbol
    (A : LieAlgebra.Orthogonal.so (Fin 4) ℝ) (v : V) (ψ : S) :
    let D := spinLinearRepresentationDifferential (spinConnectionTangentLift A)
    D (symbol v *ᵥ ψ) - symbol v *ᵥ (D ψ) =
      symbol ((A : Mat) *ᵥ v) *ᵥ ψ := by
  have h := representation_symbol_derivative (spinConnectionTangentLift A) v ψ
  have he := congrArg (fun R : Mat => symbol (R *ᵥ v) *ᵥ ψ +
    symbol v *ᵥ (spinLinearRepresentationDifferential (spinConnectionTangentLift A) ψ))
    (mvfderiv_spinProjectionMatrix_lift A)
  exact sub_eq_iff_eq_add.mpr (h.trans he)

end Smoothability.PositiveCliffordQuaternionic
