import Continuation.SignatureJacobiEquation.All

/-! Constant scalar linearity of the unchanged original chart derivative. -/
noncomputable section
open Bundle Filter Set Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open AlongCurve Geodesic
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem contraction_smul_right (g : SmoothRiemannianMetric I M) (p : M)
    (u v y : E) (c : ℝ) :
    chartChristoffelContraction g p u (c • v) y = c • chartChristoffelContraction g p u v y := by
  simp only [chartChristoffelContraction, chartCoord_smul, Finset.smul_sum,
    smul_smul, Finset.mul_sum, mul_assoc, mul_left_comm]

/-- Multiplication by a constant commutes with the original covariant derivative,
including at points where the raw field derivative is totalized. -/
theorem covDerivAlong_smul (g : SmoothRiemannianMetric I M) (γ : ℝ → M)
    (c : ℝ) (V : ∀ t, TangentSpace I (γ t)) (t : ℝ) :
    covDerivAlong g γ (fun s => c • V s) t = c • covDerivAlong g γ V t := by
  have hrep : chartRepAt γ (fun s => c • V s) t = fun s => c • chartRepAt γ V t s := by
    funext s
    exact map_smul _ _ _
  rw [covDerivAlong_def, covDerivAlong_def, ← map_smul]
  congr 1
  rw [chartCovDerivAlong_def, chartCovDerivAlong_def, hrep, deriv_fun_const_smul_field,
    contraction_smul_right, smul_add]

end DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
