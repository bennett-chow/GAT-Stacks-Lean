/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.ModelChange
import DifferentialGeometry.Geometry.Operator.Laplacian.Pullback

/-! # Exact core metrics and Laplacians after tangent-model transport -/

noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff

namespace RicciFlow.Geometry.Metric
variable {E F F' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F']
  {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  [T2Space N]

/-- The very same core diffeomorphism, composed with the identity model change,
retains exact metric agreement. -/
theorem pullback_core_metric_transContinuousLinearEquiv
    (g : SmoothRiemannianMetric I M) (G : SmoothRiemannianMetric J N)
    (e : F ≃L[ℝ] F') (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞)
    (hmetric : Diffeomorph.pullbackMetricCross (G.restrictOpen V) Φ = g.restrictOpen U) :
    Diffeomorph.pullbackMetricCross ((G.transContinuousLinearEquiv e).restrictOpen V)
      (Φ.trans (ContinuousLinearEquiv.toTransContinuousLinearEquiv J V e)) =
        g.restrictOpen U := by
  rw [SmoothRiemannianMetric.restrictOpen_transContinuousLinearEquiv,
    ← Diffeomorph.pullbackMetricCross_trans,
    SmoothRiemannianMetric.pullback_transContinuousLinearEquiv]
  exact hmetric

/-- The actual Laplace operator is invariant under simultaneous model and metric
transport; the scalar function and underlying points remain the same. -/
theorem laplacian_transContinuousLinearEquiv [J.Boundaryless]
    (g : SmoothRiemannianMetric J N) (e : F ≃L[ℝ] F')
    (f : N → ℝ) (x : N) (hf : ContMDiffAt J 𝓘(ℝ, ℝ) 2 f x) :
    laplacian (LeviCivita (g.transContinuousLinearEquiv e))
      (g.transContinuousLinearEquiv e) f x = laplacian (LeviCivita g) g f x := by
  exact laplacian_pullbackCross g
    (ContinuousLinearEquiv.toTransContinuousLinearEquiv J N e).symm hf
end RicciFlow.Geometry.Metric
