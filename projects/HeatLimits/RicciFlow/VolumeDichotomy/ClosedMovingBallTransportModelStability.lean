/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMovingBallTransportCompact
import RicciFlow.VolumeDichotomy.ClosedMovingBallTransportStability
import DifferentialGeometry.Geometry.Metric.Family.TensorNorm
import DifferentialGeometry.Geometry.Flow.RicciFlow.Soliton.Solution

/-! # Uniform curvature stability of the one normalized model strip -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- One constant controls all metrics whose relative two-jets are small on the
same compact normalized model strip, before a scale or approximator is chosen. -/
theorem closedMovingBall_exists_normalized_metric_jet_bound
    (hn : normalizedGradientRicciSoliton g f) [NeZero (Module.finrank ℝ E)]
    (p : M) (R : ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ s ∈ Icc (-1 : ℝ) 0,
      ∀ x ∈ riemannianClosedBallOf g p R, ∀ h : SmoothRiemannianMetric I M,
        (∀ k ≤ 2, metricDerivNorm k h (scalarCanonicalMetric hn s)
          (scalarCanonicalMetric hn s) x ≤ 1/2) → curvDerivNorm 0 h x ≤ B := by
  let D := RealTimeInterval.ancient 1
  have hD : D.carrier ⊆ canonicalTimeDomain 1 := by
    intro t ht
    have ht' : t < 1 := by
      simpa only [D, RealTimeInterval.ancient_carrier, mem_Iio] using ht
    change 0 < 1 - 1 * t
    linarith
  have hS := canonicalSolutionOn_isSolutionOn g f 1 hn.1 hn.2.1 D hD
  have hg := hS.smoothMetric.metricCLMSection_contMDiffOn
    (show Icc (-1 : ℝ) 0 ⊆ D.regular from fun t ht => by
      simp only [D, RealTimeInterval.ancient_regular, mem_Iio]
      linarith [ht.2])
  exact closedMovingBall_exists_uniform_metric_jet_curvature_bound
    (scalarCanonicalMetric hn) hg (closedMovingBall_model_closed_ball_compact hn p R) 0

end RicciFlow.VolumeDichotomy
