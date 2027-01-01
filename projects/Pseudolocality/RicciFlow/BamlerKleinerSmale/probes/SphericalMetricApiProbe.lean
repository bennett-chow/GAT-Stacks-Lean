import DifferentialGeometry.Geometry.Metric.Pullback.Basic
import DifferentialGeometry.Topology.ThreeManifold.Closed

open scoped Manifold ContDiff

#check DifferentialGeometry.SmoothRiemannianMetric
#check DifferentialGeometry.Diffeomorph.pullbackMetric
#check DifferentialGeometry.Topology.ThreeManifold.isClosedThreeManifold
#check DifferentialGeometry.Diffeomorph.pullbackMetric_inner
#check Diffeomorph

namespace GenSmaleProbe
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I ∞ M] [T2Space M]

def IsometryDiffeomorphs (g : DifferentialGeometry.SmoothRiemannianMetric I M) :=
  {φ : M ≃ₘ⟮I, I⟯ M // DifferentialGeometry.Diffeomorph.pullbackMetric g φ = g}

#check IsometryDiffeomorphs
end GenSmaleProbe
