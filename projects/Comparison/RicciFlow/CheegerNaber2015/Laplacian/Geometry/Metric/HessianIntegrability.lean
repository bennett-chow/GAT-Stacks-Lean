/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.HessianRows
import DifferentialGeometry.Geometry.Operator.Hessian.Trace.Realization
import DifferentialGeometry.Geometry.Connection.ChartBridge.Scalar.Hessian
import DifferentialGeometry.Geometry.Connection.LeviCivita.Smooth.CovariantDerivative
import DifferentialGeometry.Geometry.Metric.TensorInner.FiberMetric.Tensor0SMetricContinuity
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Local integrability of the invariant Hessian energy of smooth functions. -/
noncomputable section
namespace DifferentialGeometry
open Bundle Manifold MeasureTheory Filter Set
open Geometry.Operator Geometry.Connection Tensor0SBundle
open scoped Manifold ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private theorem hessTensorAt_eq_hessianSec (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    hessTensorAt g f x = hessianSec (leviCivitaConnectionOfMetric g)
      (leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally g) f hf x := by
  ext v
  have hv : v = Geometry.Curvature.vec2 (I := I) (v 0) (v 1) := by
    funext a
    fin_cases a <;> rfl
  rw [hv, hessTensorAt_apply, hessSec_inner_cov _ _ g
    (leviCivitaConnectionOfMetric_isLeviCivita g).1,
    hessFun_eq_cov_grad g hf]
  rfl

omit [I.Boundaryless] [T2Space M] in
private theorem hessTensorAt_congr (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} {x : M} (heq : f =ᶠ[𝓝 x] h) :
    hessTensorAt g f x = hessTensorAt g h x := by
  ext v
  have hv : v = Geometry.Curvature.vec2 (I := I) (v 0) (v 1) := by
    funext a
    fin_cases a <;> rfl
  rw [hv, hessTensorAt_apply, hessTensorAt_apply, hessFun_congr g heq]

/-- Smoothness on a neighborhood gives continuity of the invariant squared
Hessian norm. The smooth germ used in the proof is constructed from a bump function. -/
theorem continuousAt_normSq_hessTensorAt_of_contMDiffOn
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U : Set M} {x : M}
    (hU : IsOpen U) (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) (hx : x ∈ U) :
    ContinuousAt (fun y => normSq0S g y 2 (hessTensorAt g f y)) x := by
  obtain ⟨F, hF, hFf⟩ := exists_smooth_germ hU hx hf
  have hc : Continuous (fun y => normSq0S g y 2 (hessTensorAt g F y)) := by
    simp_rw [hessTensorAt_eq_hessianSec g hF]
    exact normSq0S_cont g _
  apply hc.continuousAt.congr_of_eventuallyEq
  filter_upwards [hFf.eventuallyEq_nhds] with y hy
  rw [hessTensorAt_congr g hy]

variable [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M}

/-- Local smoothness supplies integrability of actual Hessian energy on any
subset of a compact buffer, for a measure finite on compact sets. -/
theorem integrableOn_normSq_hessTensorAt_of_contMDiffOn [IsFiniteMeasureOnCompacts μ]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ} {U K S : Set M}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (hSK : S ⊆ K)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) :
    IntegrableOn (fun x => normSq0S g x 2 (hessTensorAt g f x)) S μ := by
  have hc : ContinuousOn (fun x => normSq0S g x 2 (hessTensorAt g f x)) K := by
    intro x hx
    exact (continuousAt_normSq_hessTensorAt_of_contMDiffOn g hU hf (hKU hx)).continuousWithinAt
  exact (hc.integrableOn_compact hK).mono_set hSK
end DifferentialGeometry
