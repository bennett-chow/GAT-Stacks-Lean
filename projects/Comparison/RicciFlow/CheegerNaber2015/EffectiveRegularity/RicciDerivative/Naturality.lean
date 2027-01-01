import RicciFlow.CheegerNaber2015.RegularityScale.Einstein.MetricEquation
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalIterCov
import DifferentialGeometry.Geometry.Metric.Convergence.CovariantDerivative.Components
import DifferentialGeometry.Geometry.Connection.ChartBridge.TensorDerivative

/-! # Invariant first Ricci derivative in the harmonic parameter metric -/
noncomputable section
open Set Metric Manifold
open scoped Topology Manifold ContDiff
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Curvature
  Tensor0SBundle Tensor.Coordinates CheegerGromovCompactness

variable {n : ℕ} {r : ℝ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] {g : SmoothRiemannianMetric (𝓡 n) M} {o : M}
    {φ : OpenPartialHomeomorph (Coordinates n) M}

theorem metricNablaRic_eq_iterCov (g : SmoothRiemannianMetric (𝓡 n) M) :
    metricNablaRic g = iterCov g 2 (metricRicci g) 1 := by
  apply Tensor0SBundle.totalNabla0SRealizes_unique
    (totalNabla0S_realizes (𝕜 := ℝ) 2 (metricCov g) (metricRicci g)
      (totalNabla0S_regularity 2 _ (metricCov_smooth g) (metricRicci g)))
    (PDE.RicciFlow.iterCov_realizes g (metricRicci g) 0)

theorem IsChart.normSq_nablaRic_param (h : IsChart g o r φ) (z : coordinateBall n r) :
    normSq0S h.coordinateMetric z 3 (metricNablaRic h.coordinateMetric z) =
      normSq0S g (φ z) 3 (metricNablaRic g (φ z)) := by
  rw [h.coordinateMetric_eq_localPull, metricNablaRic_eq_iterCov, metricNablaRic_eq_iterCov g]
  apply Tensor.normSq0S_iterCov_localPullMetric
  exact Tensor.metricRicciAt_localPullMetric g _ h.localDiffeomorph

end DifferentialGeometry.HarmonicRadius
