/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.GradientGramDerivative
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Ricci.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Continuity and integrability of actual local Ricci-gradient pairings. -/
noncomputable section
namespace DifferentialGeometry
open Bundle Manifold _root_.MeasureTheory Filter Set
open Geometry.Operator Geometry.Connection Geometry.Curvature
open scoped Manifold ContDiff _root_.Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- Actual locally smooth gradients have a continuous Ricci pairing on their
common open domain. The extension used to prove this is removed by germ identities. -/
theorem continuousAt_ricci_grad_pair_of_contMDiffOn
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {U : Set M} {x : M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U) (hx : x ∈ U) :
    ContinuousAt (fun y => ricciTensor g y (gradFun g f y) (gradFun g h y)) x := by
  obtain ⟨F, hF, hFf⟩ := exists_smooth_germ hU hx hf
  obtain ⟨H, hH, hHh⟩ := exists_smooth_germ hU hx hh
  have hc := ricciTensor_pairing_contMDiff g
    (gradFun_contMDiff_total_section g hF) (gradFun_contMDiff_total_section g hH)
  apply hc.continuous.continuousAt.congr_of_eventuallyEq
  filter_upwards [hFf.eventuallyEq_nhds, hHh.eventuallyEq_nhds] with y hyF hyH
  have hgerm {a b : M → ℝ} (he : a =ᶠ[𝓝 y] b) : gradFun g a y = gradFun g b y := by
    rw [gradFun_def, gradFun_def, he.mfderiv_eq]
    rfl
  rw [hgerm hyF, hgerm hyH]

variable [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M}

/-- Compact buffers give genuine integrability of the original Ricci-gradient
pairing for any measure finite on compact sets. -/
theorem integrableOn_ricci_grad_pair_of_contMDiffOn [IsFiniteMeasureOnCompacts μ]
    (g : SmoothRiemannianMetric I M) {f h : M → ℝ} {U K S : Set M}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hSK : S ⊆ K)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hh : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ h U) :
    IntegrableOn (fun x => ricciTensor g x (gradFun g f x) (gradFun g h x)) S μ := by
  have hc : ContinuousOn (fun x => ricciTensor g x (gradFun g f x) (gradFun g h x)) K := by
    intro x hx
    exact (continuousAt_ricci_grad_pair_of_contMDiffOn g hU hf hh (hKU hx)).continuousWithinAt
  exact (hc.integrableOn_compact hK).mono_set hSK
end DifferentialGeometry
