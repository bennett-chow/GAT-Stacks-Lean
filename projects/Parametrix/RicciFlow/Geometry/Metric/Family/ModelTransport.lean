/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.ModelChange
import DifferentialGeometry.Geometry.Metric.Family.Pullback

/-! # Model transport for the actual time-dependent metric -/

noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Metric.Family
variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

/-- Change the tangent model and the metric together, preserving the full family
regularity on the same time interval. -/
theorem metricFamilySmoothOn_transContinuousLinearEquiv
    {D : RealTimeInterval} (g : ℝ → SmoothRiemannianMetric I M)
    (hg : MetricFamilySmoothOn D g) (e : E ≃L[ℝ] F) :
    MetricFamilySmoothOn D (fun t => (g t).transContinuousLinearEquiv e) :=
  MetricFamilySmoothOn.pullback g hg
    (ContinuousLinearEquiv.toTransContinuousLinearEquiv I M e).symm

omit [FiniteDimensional ℝ E] in
/-- The same quadratic time-derivative constant survives simultaneous model and
metric transport. No comparison of unrelated coordinate norms is used. -/
theorem quadratic_derivative_bound_transContinuousLinearEquiv
    {D : RealTimeInterval} (g : ℝ → SmoothRiemannianMetric I M)
    (e : E ≃L[ℝ] F) {C : ℝ}
    (hderiv : ∀ r ∈ D.carrier, ∀ x : M, ∀ v : TangentSpace I x,
      ∃ d : ℝ, HasDerivWithinAt (fun t => (g t).inner x v v) d D.carrier r ∧
        |d| ≤ C * (g r).inner x v v) :
    ∀ r ∈ D.carrier, ∀ x : M,
      ∀ v : TangentSpace (I.transContinuousLinearEquiv e) x,
      ∃ d : ℝ, HasDerivWithinAt
        (fun t => ((g t).transContinuousLinearEquiv e).inner x v v) d D.carrier r ∧
        |d| ≤ C * ((g r).transContinuousLinearEquiv e).inner x v v := by
  intro r hr x v
  simpa only [SmoothRiemannianMetric.transContinuousLinearEquiv_inner] using
    hderiv r hr x (e.symm v)
end RicciFlow.Geometry.Metric.Family
