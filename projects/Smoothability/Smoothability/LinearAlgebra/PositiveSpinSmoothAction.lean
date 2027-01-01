/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.PositiveSpinChiralSplitting
public import TauCeti.Geometry.Lie.CliffordAlgebra.Spin.Representation
public import Mathlib.Analysis.Normed.Operator.Bilinear

/-! # Smoothness of the existing positive Spin representations

The source is the canonical closed Spin range with its existing real Lie structure. Every
target map is the original full or chiral representation evaluated through the existing
continuous multiplicative equivalence from that range to the original Spin group.
The complex operators are smooth over the real scalar field; no action is redefined.
-/

public section
noncomputable section

open scoped Matrix Matrix.Norms.Operator Manifold ContDiff
open TauCeti TauCeti.CliffordAlgebra

namespace Smoothability.PositiveCliffordQuaternionic

attribute [local instance] Matrix.linftyOpTopologicalSpace

local notation "Q₄" => realCliffordForm 4 0
local notation "S" => Fin 4 → ℂ
local notation "A" => Matrix (Fin 4) (Fin 4) ℂ
local notation "SpinRange" => MonoidHom.range (spinGroup.toUnits (Q := Q₄))
local notation "SpinModel" =>
  LieSubalgebra.toSubmodule (TauCeti.Lie.lieSubalgebraOfSubgroup
    (I := 𝓘(ℝ, CliffordAlgebra Q₄)) SpinRange)
local notation "η" => realCliffordSpinContinuousMulEquivUnitsRange 4
local notation "E(" r ")" => Module.End.eigenspace (Matrix.toLin' chirality) r

/-- The existing smooth restriction of the original Clifford representation is exactly the
original Spin matrix, with the actual inverse range equivalence. -/
theorem spinSmoothHom_apply_range (a : SpinRange) :
    ((representation.realCliffordSpinSmoothHom a : Aˣ) : A) =
      spinRepresentation ((η).symm a) := by
  rcases a with ⟨_, s, rfl⟩
  rw [AlgHom.realCliffordSpinSmoothHom_apply,
    realCliffordSpinContinuousMulEquivUnitsRange_symm_apply]
  rfl

/-- On an original Spin element the smooth restriction retains its exact original matrix. -/
theorem spinSmoothHom_apply_original (s : spinGroup Q₄) :
    ((representation.realCliffordSpinSmoothHom (η s) : Aˣ) : A) =
      spinRepresentation s := by
  rw [spinSmoothHom_apply_range]
  exact congrArg spinRepresentation ((η).symm_apply_apply s)

/-- The existing full matrix representation is smooth on the canonical real Spin range. -/
theorem contMDiff_spinRepresentation_range :
    ContMDiff 𝓘(ℝ, SpinModel) 𝓘(ℝ, A) ∞
      (fun a : SpinRange => spinRepresentation ((η).symm a)) := by
  have h : ContMDiff 𝓘(ℝ, SpinModel) 𝓘(ℝ, A) ∞
      (fun a : SpinRange => ((representation.realCliffordSpinSmoothHom a : Aˣ) : A)) :=
    Units.contMDiff_val.comp representation.realCliffordSpinSmoothHom.contMDiff_toFun
  exact h.congr fun a => (spinSmoothHom_apply_range a).symm

/-- The exact original complex-linear operators depend smoothly on the real Spin range. -/
theorem contMDiff_spinLinearRepresentation_range :
    ContMDiff 𝓘(ℝ, SpinModel) 𝓘(ℝ, S →L[ℂ] S) ∞
      (fun a : SpinRange => spinLinearRepresentation ((η).symm a)) := by
  let L : A →ₗ[ℂ] (S →L[ℂ] S) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toLin'.toLinearMap
  let Lr : A →L[ℝ] (S →L[ℂ] S) := (L.restrictScalars ℝ).toContinuousLinearMap
  exact Lr.contMDiff.comp contMDiff_spinRepresentation_range

/-- Positive chirality uses the actual fixed inclusion and projection of the original
eigenspace. No smoothness of a variable subtype restriction is assumed. -/
theorem contMDiff_positiveSpinRepresentation_range :
    ContMDiff 𝓘(ℝ, SpinModel) 𝓘(ℝ, E(1) →L[ℂ] E(1)) ∞
      (fun a : SpinRange => spinEigenspaceRepresentation 1 ((η).symm a)) := by
  let P : S →L[ℂ] E(1) := positiveChiralProjection.toContinuousLinearMap
  let L : (S →L[ℂ] S) →ₗ[ℂ] (E(1) →L[ℂ] E(1)) := {
    toFun T := P.comp (T.comp (E(1)).subtypeL)
    map_add' := by
      intro T R
      apply ContinuousLinearMap.ext
      intro ψ
      simp
    map_smul' := by
      intro z T
      apply ContinuousLinearMap.ext
      intro ψ
      simp }
  let Lr : (S →L[ℂ] S) →L[ℝ] (E(1) →L[ℂ] E(1)) :=
    { toLinearMap := L.restrictScalars ℝ
      cont := by
        change Continuous (fun T : S →L[ℂ] S => P.comp (T.comp (E(1)).subtypeL))
        exact continuous_const.clm_comp (continuous_id.clm_comp continuous_const) }
  have hL : ContMDiff 𝓘(ℝ, S →L[ℂ] S) 𝓘(ℝ, E(1) →L[ℂ] E(1)) ∞ Lr :=
    ContinuousLinearMap.contMDiff (𝕜 := ℝ) (E := S →L[ℂ] S)
      (F := E(1) →L[ℂ] E(1)) Lr
  have h := hL.comp contMDiff_spinLinearRepresentation_range
  apply h.congr
  intro a
  apply ContinuousLinearMap.ext
  intro ψ
  change spinEigenspaceRepresentation 1 ((η).symm a) ψ =
    positiveChiralProjection (spinLinearRepresentation ((η).symm a) (ψ : S))
  exact (positiveChiralProjection_self
    (spinEigenspaceRepresentation 1 ((η).symm a) ψ)).symm

/-- The original negative chirality action is smooth by the same fixed linear compression. -/
theorem contMDiff_negativeSpinRepresentation_range :
    ContMDiff 𝓘(ℝ, SpinModel) 𝓘(ℝ, E(-1) →L[ℂ] E(-1)) ∞
      (fun a : SpinRange => spinEigenspaceRepresentation (-1) ((η).symm a)) := by
  let P : S →L[ℂ] E(-1) := negativeChiralProjection.toContinuousLinearMap
  let L : (S →L[ℂ] S) →ₗ[ℂ] (E(-1) →L[ℂ] E(-1)) := {
    toFun T := P.comp (T.comp (E(-1)).subtypeL)
    map_add' := by
      intro T R
      apply ContinuousLinearMap.ext
      intro ψ
      simp
    map_smul' := by
      intro z T
      apply ContinuousLinearMap.ext
      intro ψ
      simp }
  let Lr : (S →L[ℂ] S) →L[ℝ] (E(-1) →L[ℂ] E(-1)) :=
    { toLinearMap := L.restrictScalars ℝ
      cont := by
        change Continuous (fun T : S →L[ℂ] S => P.comp (T.comp (E(-1)).subtypeL))
        exact continuous_const.clm_comp (continuous_id.clm_comp continuous_const) }
  have hL : ContMDiff 𝓘(ℝ, S →L[ℂ] S) 𝓘(ℝ, E(-1) →L[ℂ] E(-1)) ∞ Lr :=
    ContinuousLinearMap.contMDiff (𝕜 := ℝ) (E := S →L[ℂ] S)
      (F := E(-1) →L[ℂ] E(-1)) Lr
  have h := hL.comp contMDiff_spinLinearRepresentation_range
  apply h.congr
  intro a
  apply ContinuousLinearMap.ext
  intro ψ
  change spinEigenspaceRepresentation (-1) ((η).symm a) ψ =
    negativeChiralProjection (spinLinearRepresentation ((η).symm a) (ψ : S))
  exact (negativeChiralProjection_self
    (spinEigenspaceRepresentation (-1) ((η).symm a) ψ)).symm

end Smoothability.PositiveCliffordQuaternionic
