import IndexTheory.Algebra.CurvatureBounds4
import IndexTheory.Geometry.MetricCurvatureCoordinates4

/-!
# Canonical four-dimensional curvature norm bounds
-/

namespace IndexTheory

open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace Euclidean4 M] [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

/-- The canonical Ricci contraction is controlled by the full Riemann tensor. -/
theorem ricciNormSq_le_four_riemannNormSq
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M) :
    ricciNormSq g x ≤ 4 * riemannNormSq g x := by
  have hd : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) = 4 := by
    change Module.finrank ℝ Euclidean4 = 4
    simp [Euclidean4]
  have hex := exists_orthonormal_basis g x
  rw [hd] at hex
  obtain ⟨b, hb⟩ := hex
  rw [MetricCurvature4.ricciNormSq_eq_coordinates g x b hb,
    MetricCurvature4.riemannNormSq_eq_coordinates g x b hb]
  exact CurvatureCoordinates4.ricciNormSq_le_four_fullTensorNormSq _

/-- The canonical scalar curvature is controlled by its Ricci tensor. -/
theorem metricScalar_sq_le_four_ricciNormSq
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M) :
    metricScalarAt g x ^ 2 ≤ 4 * ricciNormSq g x := by
  have hd : Module.finrank ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) = 4 := by
    change Module.finrank ℝ Euclidean4 = 4
    simp [Euclidean4]
  have hex := exists_orthonormal_basis g x
  rw [hd] at hex
  obtain ⟨b, hb⟩ := hex
  rw [MetricCurvature4.scalar_eq_coordinates g x b hb,
    MetricCurvature4.ricciNormSq_eq_coordinates g x b hb]
  exact CurvatureCoordinates4.scalar_sq_le_four_ricciNormSq _

/-- Absolute Euler density is bounded pointwise by full curvature energy. -/
theorem abs_metricEulerDensity4_le_riemannNormSq
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M) :
    |metricEulerDensity4 g x| ≤ (33 / (32 * Real.pi ^ 2)) * riemannNormSq g x := by
  have hrm : 0 ≤ riemannNormSq g x := normSq0S_nonneg g x 4 _
  have hric : 0 ≤ ricciNormSq g x := normSq0S_nonneg g x 2 _
  have h₁ := ricciNormSq_le_four_riemannNormSq g x
  have h₂ := metricScalar_sq_le_four_ricciNormSq g x
  have hp : 0 < 32 * Real.pi ^ 2 := by positivity
  unfold metricEulerDensity4 eulerDensity4 eulerPolynomial4
  rw [abs_div, abs_of_pos hp]
  apply (div_le_iff₀ hp).2
  have heq : (33 / (32 * Real.pi ^ 2)) * riemannNormSq g x *
      (32 * Real.pi ^ 2) = 33 * riemannNormSq g x := by
    field_simp
  rw [heq]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (metricScalarAt g x)], by nlinarith⟩

end IndexTheory
