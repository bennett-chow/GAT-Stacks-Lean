import Continuation.SignatureScalarCurvature.ScalarCurvature
import Continuation.SignatureScalarCurvature.RicciContraction
import Continuation.SignatureOriginalCurvature.MetricCoordinates

/-! Original four-dimensional scalar coordinates are computed from the same metric curvature. -/

noncomputable section
namespace IndexTheory.MetricCurvature4
open scoped Manifold ContDiff BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle CurvatureCoordinates4
variable {M : Type} [TopologicalSpace M]
  [ChartedSpace Euclidean4 M] [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]

theorem metricRicciAt_eq_frame_contraction
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (basis : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0)
    (j l : Fin 4) :
    metricRicciAt g x (vec2 (basis j) (basis l)) =
      ∑ i : Fin 4, frameTensor g x basis i j i l := by
  rw [metricRicciAt_symm]
  exact metricRicciAt_eq_sum_orthonormalBasis g x basis hON (basis l) (basis j)

theorem scalar_eq_coordinates
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (basis : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (basis i) (basis j) = if i = j then 1 else 0) :
    metricScalarAt g x = scalar (coefficients g x basis) := by
  rw [scalar_eq_tensor_contraction]
  simp_rw [tensor_coefficients, ← metricRicciAt_eq_frame_contraction g x basis hON]
  exact metricScalarAt_eq_sum_orthonormalBasis g x basis hON

end IndexTheory.MetricCurvature4
