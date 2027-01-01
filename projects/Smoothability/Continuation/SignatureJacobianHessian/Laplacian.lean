import Continuation.SignatureJacobianHessian.Hessian
import Continuation.SignatureJacobianHessian.ScalarTrace

/-! The original inverse-square-root Jacobian has scalar Laplacian
equal to scalar curvature divided by six. -/
noncomputable section
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open NormalCoordinates Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem laplacian_normalJacobian_inv_sqrt_centre
    (g : SmoothRiemannianMetric I M) (p : M) :
    Operator.laplacian (LeviCivita g) g
      (fun q => (Real.sqrt (normalJacobian g p (normalChartAt g p q)))⁻¹) p =
      (1 / 6 : ℝ) * Curvature.metricScalarAt g p := by
  rw [Operator.laplacian_eq_sum_abstractHessian g
    ((contMDiffAt_normalJacobian_inv_sqrt_centre g p).of_le (by simp)),
    abstractHessian_normalJacobian_inv_sqrt_centre]
  simp only [smul_apply, smul_eq_mul]
  rw [← Finset.mul_sum, Curvature.sum_ricciTensor_smoothOrthoFrame_eq_metricScalarAt]

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
