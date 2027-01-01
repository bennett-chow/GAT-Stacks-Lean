import IndexTheory.Analysis.RadialHeatColumnExpansion
import IndexTheory.Analysis.RadialHeatStarTraceExpansion

/-! # The diagonal star trace of the two-form heat kernel at a fixed point

On a compact oriented Riemannian four-manifold the diagonal star trace of the
actual two-form heat kernel at a point differs from the signature density at
that point by at most a constant times the time, for times in `(0, 1]`. In
particular it converges to the signature density as the time tends to zero.

The constant depends on the point. No uniformity in the point is asserted, so
these statements alone do not give the integrated signature formula.
-/
noncomputable section
open Bundle Manifold Filter DifferentialGeometry
open scoped Manifold ContDiff Topology

namespace IndexTheory.Analysis
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M] [CompactSpace M]

/-- **Pointwise star-trace expansion.** At every point of a compact oriented
Riemannian four-manifold, the diagonal star trace of the two-form heat kernel is
within a constant times the time of the signature density, for times in
`(0, 1]`. The constant depends on the point. -/
theorem exists_abs_twoFormHeatKernel_diagonal_starTrace_sub_metricSignatureDensity4_le
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
      |LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p [⋀^Fin 2]→L[ℝ] ℝ)
          ((metricHodgeStarTwoFormEndomorphism g o p).comp
            (twoFormHeatKernel g o t ht p p)).toLinearMap -
        metricSignatureDensity4 g o p| ≤ C * t :=
  exists_abs_twoFormHeatKernel_starTrace_sub_metricSignatureDensity4_le g o p 6 (by norm_num)
    (fun a => exists_twoFormHeatKernel_diagonal_column_expansion g o p a)

/-- **Pointwise small-time limit.** At every point of a compact oriented
Riemannian four-manifold, the diagonal star trace of the two-form heat kernel
tends to the signature density as the time tends to zero. -/
theorem tendsto_twoFormHeatKernel_diagonal_starTrace
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M) :
    Tendsto (fun t : ℝ => if ht : 0 < t then
        LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p [⋀^Fin 2]→L[ℝ] ℝ)
          ((metricHodgeStarTwoFormEndomorphism g o p).comp
            (twoFormHeatKernel g o t ht p p)).toLinearMap else 0)
      (𝓝[>] 0) (𝓝 (metricSignatureDensity4 g o p)) :=
  tendsto_twoFormHeatKernel_starTrace_metricSignatureDensity4 g o p 6 (by norm_num)
    (fun a => exists_twoFormHeatKernel_diagonal_column_expansion g o p a)

end IndexTheory.Analysis
