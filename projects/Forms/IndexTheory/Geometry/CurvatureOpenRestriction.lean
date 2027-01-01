import IndexTheory.Geometry.EulerDensity4
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.LocalNorm

/-! # The actual curvature norm on an open metric restriction -/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace IndexTheory
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ M] [T2Space M]

/-- Restriction of the metric preserves the actual full Riemann squared norm
at the identical ambient point. -/
theorem riemannNormSq_restrictOpen
    (g : SmoothRiemannianMetric 𝓘(ℝ,Euclidean4) M)
    (U : TopologicalSpace.Opens M) (x : U) :
    riemannNormSq (g.restrictOpen U) x = riemannNormSq g x.val := by
  have h := normSq0S_metricRm04At_localPullMetric g (Subtype.val : U → M)
    (isLocalDiffeomorph_subtype_val U) x
  rw [localPullMetric_subtype_val] at h
  exact h

end IndexTheory
