/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Metric.ModelChange
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.RicciNaturalityCross
import DifferentialGeometry.Geometry.Comparison.Volume.LocalRicci

/-!
# Ricci lower bounds under a continuous linear change of model

The same bound holds for the actual transported metric on the same subset,
using metric and Ricci tensor pullback identities.
-/
noncomputable section
open Manifold Bundle Set
open scoped _root_.Manifold ContDiff
namespace DifferentialGeometry.SmoothRiemannianMetric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem ricciBoundedBelowOn_transContinuousLinearEquiv
    (g : SmoothRiemannianMetric I M) (e : E ≃L[ℝ] F) {κ : ℝ} {s : Set M}
    (hRic : ricciBoundedBelowOn g s κ) :
    ricciBoundedBelowOn (g.transContinuousLinearEquiv e) s κ := by
  intro x hx v
  let Φ := (ContinuousLinearEquiv.toTransContinuousLinearEquiv (n := ∞) I M e).symm
  change κ * (Diffeomorph.pullbackMetricCross g Φ).inner x v v ≤
    ricciTensor (Diffeomorph.pullbackMetricCross g Φ) x v v
  rw [Diffeomorph.pullbackMetricCross_inner, ricciTensor_pullbackCross]
  exact hRic x hx _
end DifferentialGeometry.SmoothRiemannianMetric
