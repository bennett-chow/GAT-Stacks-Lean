/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.LinearAlgebra.PositiveSpinLinearAction
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap

/-! # Joint real smoothness of the original positive Clifford symbol action

The fixed operator is the existing symbol followed by matrix-to-linear-map
conversion and real scalar restriction. No matrix action or carrier is changed.
-/

public section
noncomputable section
open scoped Matrix Manifold ContDiff

namespace Smoothability.PositiveCliffordQuaternionic

local notation "V" => Fin 4 → ℝ
local notation "S" => Fin 4 → ℂ
local notation "A" => Matrix (Fin 4) (Fin 4) ℂ

/-- The existing positive symbol as a fixed continuous real-linear map to
real continuous linear operators on the original complex spinor space. -/
@[expose] def symbolRealContinuousLinearMap : V →L[ℝ] (S →L[ℝ] S) := by
  let L : A →ₗ[ℂ] (S →L[ℂ] S) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp Matrix.toLin'.toLinearMap
  let C : V →L[ℝ] (S →L[ℂ] S) :=
    ((L.restrictScalars ℝ).comp symbol).toContinuousLinearMap
  exact (ContinuousLinearMap.restrictScalarsL ℂ S S ℝ ℝ).comp C

/-- Operator evaluation retains the literal original positive matrix action. -/
theorem symbolRealContinuousLinearMap_apply (v : V) (ψ : S) :
    symbolRealContinuousLinearMap v ψ = symbol v *ᵥ ψ := rfl

variable {EB HB M : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  [TopologicalSpace M] [ChartedSpace HB M] {n : ℕ∞ω}

/-- Smooth original model vectors and spinors have a smooth original symbol
product over any real charted parameter space, at the same regularity. -/
theorem contMDiff_symbol_mulVec {v : M → V} {ψ : M → S}
    (hv : ContMDiff IB 𝓘(ℝ, V) n v)
    (hψ : ContMDiff IB 𝓘(ℝ, S) n ψ) :
    ContMDiff IB 𝓘(ℝ, S) n (fun x => symbol (v x) *ᵥ ψ x) := by
  have hL : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, S →L[ℝ] S) n symbolRealContinuousLinearMap :=
    ContinuousLinearMap.contMDiff (𝕜 := ℝ) (E := V) (F := S →L[ℝ] S)
      symbolRealContinuousLinearMap
  simpa only [Function.comp_apply, symbolRealContinuousLinearMap_apply] using
    (hL.comp hv).clm_apply hψ

end Smoothability.PositiveCliffordQuaternionic
