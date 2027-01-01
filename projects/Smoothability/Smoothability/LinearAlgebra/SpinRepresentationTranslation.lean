/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.SpinQuaternionicDifferential

/-! # Translation laws for the actual Spin representation differential

Both identities use the original canonical Spin range and its tangent spaces.
The displayed tangent transports are solely along multiplication by the identity.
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

/-- Left translation differentiates to left composition by the original Spin
operator, after the actual identity-point tangent transport. -/
theorem spinLinearRepresentationDifferential_left_translation
    (g : SpinRange) (v : TangentSpace SpinI (1 : SpinRange)) :
    mvfderiv SpinI ρ g
      (Eq.ndrec (motive := fun z => TangentSpace SpinI z)
        (mfderiv SpinI SpinI (fun h : SpinRange => g * h) (1 : SpinRange) v)
        (mul_one g)) =
      (ρ g).comp (spinLinearRepresentationDifferential v) := by
  let L : (S →L[ℂ] S) →L[ℝ] (S →L[ℂ] S) :=
    (ContinuousLinearMap.compL ℂ S S S (ρ g)).restrictScalars ℝ
  have hmul : ρ ∘ (fun h : SpinRange => g * h) = L ∘ ρ := by
    funext h
    change spinLinearRepresentation ((η).symm (g * h)) =
      (spinLinearRepresentation ((η).symm g)).comp
        (spinLinearRepresentation ((η).symm h))
    calc
      _ = spinLinearRepresentation (((η).symm g) * ((η).symm h)) :=
        congrArg spinLinearRepresentation ((η).symm.map_mul g h)
      _ = _ := map_mul spinLinearRepresentation _ _
  have hρ : MDifferentiableAt SpinI 𝓘(ℝ, S →L[ℂ] S) ρ (g * 1) :=
    contMDiff_spinLinearRepresentation_range.mdifferentiableAt (by simp)
  have hρ₁ : MDifferentiableAt SpinI 𝓘(ℝ, S →L[ℂ] S) ρ (1 : SpinRange) :=
    contMDiff_spinLinearRepresentation_range.mdifferentiableAt (by simp)
  have ht : MDifferentiableAt SpinI SpinI
      (fun h : SpinRange => g * h) (1 : SpinRange) :=
    (contMDiff_mul_left : ContMDiff SpinI SpinI ∞
      (fun h : SpinRange => g * h)).mdifferentiableAt (by simp)
  have hf := mfderiv_congr (I := SpinI) (I' := 𝓘(ℝ, S →L[ℂ] S))
    (x := (1 : SpinRange)) hmul
  have hl := (hρ.hasMFDerivAt.comp (1 : SpinRange) ht.hasMFDerivAt).mfderiv
  have hr := (L.hasMFDerivAt.comp (1 : SpinRange) hρ₁.hasMFDerivAt).mfderiv
  have hd := hl.symm.trans (hf.trans hr)
  have he : mvfderiv SpinI ρ (g * 1)
      (mfderiv SpinI SpinI (fun h : SpinRange => g * h) (1 : SpinRange) v) =
        (ρ g).comp (spinLinearRepresentationDifferential v) := by
    exact congrArg (fun T : TangentSpace SpinI (1 : SpinRange) →L[ℝ] (S →L[ℂ] S) =>
      T v) hd
  have htransport (z : SpinRange) (hz : g * 1 = z) :
      mvfderiv SpinI ρ z
        (Eq.ndrec (motive := fun y => TangentSpace SpinI y)
          (mfderiv SpinI SpinI (fun h : SpinRange => g * h) (1 : SpinRange) v) hz) =
        (ρ g).comp (spinLinearRepresentationDifferential v) := by
    subst z
    exact he
  exact htransport g (mul_one g)

/-- Right translation differentiates to right composition by the original Spin
operator, after the actual identity-point tangent transport. -/
theorem spinLinearRepresentationDifferential_right_translation
    (g : SpinRange) (v : TangentSpace SpinI (1 : SpinRange)) :
    mvfderiv SpinI ρ g
      (Eq.ndrec (motive := fun z => TangentSpace SpinI z)
        (mfderiv SpinI SpinI (fun h : SpinRange => h * g) (1 : SpinRange) v)
        (one_mul g)) =
      (spinLinearRepresentationDifferential v).comp (ρ g) := by
  let L : (S →L[ℂ] S) →L[ℝ] (S →L[ℂ] S) :=
    ((ContinuousLinearMap.compL ℂ S S S).flip (ρ g)).restrictScalars ℝ
  have hmul : ρ ∘ (fun h : SpinRange => h * g) = L ∘ ρ := by
    funext h
    change spinLinearRepresentation ((η).symm (h * g)) =
      (spinLinearRepresentation ((η).symm h)).comp
        (spinLinearRepresentation ((η).symm g))
    calc
      _ = spinLinearRepresentation (((η).symm h) * ((η).symm g)) :=
        congrArg spinLinearRepresentation ((η).symm.map_mul h g)
      _ = _ := map_mul spinLinearRepresentation _ _
  have hρ : MDifferentiableAt SpinI 𝓘(ℝ, S →L[ℂ] S) ρ (1 * g) :=
    contMDiff_spinLinearRepresentation_range.mdifferentiableAt (by simp)
  have hρ₁ : MDifferentiableAt SpinI 𝓘(ℝ, S →L[ℂ] S) ρ (1 : SpinRange) :=
    contMDiff_spinLinearRepresentation_range.mdifferentiableAt (by simp)
  have ht : MDifferentiableAt SpinI SpinI
      (fun h : SpinRange => h * g) (1 : SpinRange) :=
    (contMDiff_mul_right : ContMDiff SpinI SpinI ∞
      (fun h : SpinRange => h * g)).mdifferentiableAt (by simp)
  have hf := mfderiv_congr (I := SpinI) (I' := 𝓘(ℝ, S →L[ℂ] S))
    (x := (1 : SpinRange)) hmul
  have hl := (hρ.hasMFDerivAt.comp (1 : SpinRange) ht.hasMFDerivAt).mfderiv
  have hr := (L.hasMFDerivAt.comp (1 : SpinRange) hρ₁.hasMFDerivAt).mfderiv
  have hd := hl.symm.trans (hf.trans hr)
  have he : mvfderiv SpinI ρ (1 * g)
      (mfderiv SpinI SpinI (fun h : SpinRange => h * g) (1 : SpinRange) v) =
        (spinLinearRepresentationDifferential v).comp (ρ g) := by
    exact congrArg (fun T : TangentSpace SpinI (1 : SpinRange) →L[ℝ] (S →L[ℂ] S) =>
      T v) hd
  have htransport (z : SpinRange) (hz : 1 * g = z) :
      mvfderiv SpinI ρ z
        (Eq.ndrec (motive := fun y => TangentSpace SpinI y)
          (mfderiv SpinI SpinI (fun h : SpinRange => h * g) (1 : SpinRange) v) hz) =
        (spinLinearRepresentationDifferential v).comp (ρ g) := by
    subst z
    exact he
  exact htransport g (one_mul g)

end Smoothability.PositiveCliffordQuaternionic
