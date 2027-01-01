/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscSubmean

/-! # The real metric on an affine holomorphic disc -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

open Metric

/-- Real quadratic form associated to the complex Hessian,
in the normalization of the real Kähler metric. -/
def nativeDiscLevi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : E → ℝ) (x v : E) : ℝ :=
  let H := fderiv ℝ (fderiv ℝ u) x
  (H v v + H (Complex.I • v) (Complex.I • v)) / 2

/-- Real planar trace along an arbitrary affine complex line. -/
def nativeDiscMetricContract : Prop :=
  ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (u : E → ℝ) (x v : E) (z : ℂ), ContDiffAt ℝ 2 u (x + z • v) →
    let W := fun w : ℂ => u (x + w • v)
    let H := fderiv ℝ (fderiv ℝ W) z
    ContDiffAt ℝ 2 W z ∧ H 1 1 + H Complex.I Complex.I = 2 * nativeDiscLevi u (x + z • v) v

/-- Restrict scalars on the complex line and differentiate twice
in the two real coordinate directions. -/
theorem native_disc_metric : nativeDiscMetricContract := by
  intro E _ _ u x v z h W H
  let L := (ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ
  obtain ⟨hc, he⟩ := native_affine_hessian u x L z h
  refine ⟨hc, ?_⟩
  have h₁ : H 1 1 = fderiv ℝ (fderiv ℝ u) (x + z • v) v v := by
    have hv : L 1 = v := one_smul ℂ v
    exact (he 1 1).trans (by rw [hv]; rfl)
  have hi : H Complex.I Complex.I =
      fderiv ℝ (fderiv ℝ u) (x + z • v) (Complex.I • v) (Complex.I • v) := he _ _
  rw [h₁, hi]
  unfold nativeDiscLevi
  ring

end DifferentialGeometry.PDE.RicciFlow
end
