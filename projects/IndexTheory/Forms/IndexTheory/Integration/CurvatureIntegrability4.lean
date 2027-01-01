import IndexTheory.Geometry.MetricCurvatureBounds4

/-!
# Integrability consequences of finite full curvature energy

The measure is arbitrary, so the same estimates apply to the Riemannian volume
on the whole manifold, compact domains, and end tails. ALE curvature energy
itself must still be proved from the geometric end decay assumptions.
-/

namespace IndexTheory

open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle MeasureTheory

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace Euclidean4 M] [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
  [MeasurableSpace M] [BorelSpace M]

/-- Finite full curvature energy implies integrability of the Ricci squared norm. -/
theorem integrable_ricciNormSq_of_riemannNormSq
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) {μ : Measure M}
    (hRm : Integrable (riemannNormSq g) μ) : Integrable (ricciNormSq g) μ := by
  apply (hRm.const_mul 4).mono' (ricciNormSq_contMDiff g).continuous.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ ricciNormSq g x from normSq0S_nonneg g x 2 _)]
    exact ricciNormSq_le_four_riemannNormSq g x

/-- Finite full curvature energy implies integrability of scalar curvature squared. -/
theorem integrable_metricScalar_sq_of_riemannNormSq
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) {μ : Measure M}
    (hRm : Integrable (riemannNormSq g) μ) :
    Integrable (fun x => metricScalarAt g x ^ 2) μ := by
  have hRic := integrable_ricciNormSq_of_riemannNormSq g hRm
  apply (hRic.const_mul 4).mono'
    ((metricScalar_smooth g).continuous.pow 2).aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact metricScalar_sq_le_four_ricciNormSq g x

/-- Finite full curvature energy implies absolute Euler density integrability. -/
theorem integrable_metricEulerDensity4_of_riemannNormSq
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) {μ : Measure M}
    (hRm : Integrable (riemannNormSq g) μ) :
    Integrable (metricEulerDensity4 g) μ := by
  apply (hRm.const_mul (33 / (32 * Real.pi ^ 2))).mono'
    (metricEulerDensity4_contMDiff g).continuous.aestronglyMeasurable
  exact Filter.Eventually.of_forall fun x => by
    simpa only [Real.norm_eq_abs] using abs_metricEulerDensity4_le_riemannNormSq g x

/-- The same explicit bound controls the absolute Euler integral on any measured region. -/
theorem integral_abs_metricEulerDensity4_le_riemannNormSq
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) {μ : Measure M}
    (hRm : Integrable (riemannNormSq g) μ) :
    (∫ x, |metricEulerDensity4 g x| ∂μ) ≤
      (33 / (32 * Real.pi ^ 2)) * ∫ x, riemannNormSq g x ∂μ := by
  rw [← integral_const_mul]
  exact integral_mono (integrable_metricEulerDensity4_of_riemannNormSq g hRm).abs
    (hRm.const_mul _) (abs_metricEulerDensity4_le_riemannNormSq g)

end IndexTheory
