/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Operator.LocalAffineJets
import RicciFlow.Geometry.Operator.CorrectedJetEnergy
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricContinuity
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Continuity and local integrability of the full corrected Hessian energy.
The smoothness assumption is local; the Ricci summand is the actual curvature. -/

noncomputable section
open Bundle Manifold Filter Set MeasureTheory
open scoped Manifold ContDiff Topology

namespace RicciFlow.Geometry.Operator
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Smooth scalar functions have continuous corrected Hessian-defect energy,
for every fixed metric offset and Ricci correction. -/
theorem continuous_correctedHessianEnergy (g : SmoothRiemannianMetric I M) (a κ : ℝ)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    Continuous (fun y => correctedJetEnergy g κ y
      (hessTensorAt g f y - a • metricTensor0S g y) (gradFun g f y)) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let Hf := hessianSec (metricCov g) (metricCov_smooth g) f hf
  let T : Tensor0SField (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) (∞ : WithTop ℕ∞) 2 :=
    Hf - a • metricTensorField g
  have hH : Continuous (fun y => normSq0S g y 2
      (hessTensorAt g f y - a • metricTensor0S g y)) := by
    refine (normSq0S_cont g T).congr (fun y => ?_)
    have hm : metricTensorField g y = metricTensor0S g y := by
      apply tensor0SSpace_ext
      intro v
      rw [metricTensorField_apply, metricTensor0S_apply]
    change normSq0S g y 2 (Hf y - a • metricTensorField g y) = _
    rw [hm, hessTensorAt_eq_hessianSec g hf]
  have hg : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% fun y => gradFun g f y) := by
    simpa only [gradient_eq_gradFun] using gradientFun_smooth g hf
  have hR := (ricciTensor_pairing_contMDiff g hg hg).continuous
  have hG := (normGradSqFun_contMDiff g hf).continuous.const_mul (2 * κ)
  exact hH.add (hR.add hG)

/-- Local smoothness suffices for continuity at an interior point. -/
theorem continuousAt_correctedHessianEnergy (g : SmoothRiemannianMetric I M) (a κ : ℝ)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) {x : M} (hx : x ∈ U) :
    ContinuousAt (fun y => correctedJetEnergy g κ y
      (hessTensorAt g f y - a • metricTensor0S g y) (gradFun g f y)) x := by
  obtain ⟨F, hF, hFf⟩ := exists_smooth_germ hU hx hf
  apply (continuous_correctedHessianEnergy g a κ hF).continuousAt.congr_of_eventuallyEq
  filter_upwards [hFf.eventuallyEq_nhds] with y hy
  have hg : gradFun g F y = gradFun g f y := by
    unfold gradFun
    rw [hy.mfderiv_eq]
    simp [tangentSpaceCast]
    rfl
  rw [hessTensorAt_congr_of_eventuallyEq g hy, hg]

/-- Continuity on the actual open working domain. -/
theorem continuousOn_correctedHessianEnergy (g : SmoothRiemannianMetric I M) (a κ : ℝ)
    {f : M → ℝ} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) :
    ContinuousOn (fun y => correctedJetEnergy g κ y
      (hessTensorAt g f y - a • metricTensor0S g y) (gradFun g f y)) U :=
  fun _ hx => (continuousAt_correctedHessianEnergy g a κ hU hf hx).continuousWithinAt

variable [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M}

/-- A compact buffer supplies integrability; no global extension or global
integrability of the scalar function is required. -/
theorem integrableOn_correctedHessianEnergy [IsFiniteMeasureOnCompacts μ]
    (g : SmoothRiemannianMetric I M) (a κ : ℝ) {f : M → ℝ} {U K S : Set M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hK : IsCompact K) (hKU : K ⊆ U) (hSK : S ⊆ K) :
    IntegrableOn (fun y => correctedJetEnergy g κ y
      (hessTensorAt g f y - a • metricTensor0S g y) (gradFun g f y)) S μ :=
  ((continuousOn_correctedHessianEnergy g a κ hU hf).mono hKU).integrableOn_compact hK
    |>.mono_set hSK

end RicciFlow.Geometry.Operator
