import Continuation.SignatureNormalDensityJets.RicciTensor
import Continuation.SignatureScalarCurvature.MetricRicciComparison

/-! The original bilinear Ricci operator agrees with the actual original tensor contraction. -/
noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

theorem ricciTensor_eq_metricRicciAt
    (g : SmoothRiemannianMetric I M) (x : M) (v w : TangentSpace I x) :
    ricciTensor g x v w = metricRicciAt g x (vec2 v w) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [metricRicciAt_eq_ricciTensor, ricciTensor_apply,
    _root_.CovariantDerivative.ricciTensor_apply]
  apply congrArg (LinearMap.trace ℝ (TangentSpace I x))
  ext z
  exact riemannOp_LeviCivita_eq_curvatureTensor g x z v w

theorem ricciTensor_symm
    (g : SmoothRiemannianMetric I M) (x : M) (v w : TangentSpace I x) :
    ricciTensor g x v w = ricciTensor g x w v := by
  rw [ricciTensor_eq_metricRicciAt, ricciTensor_eq_metricRicciAt]
  exact metricRicciAt_symm g x v w

end DifferentialGeometry.Geometry.Curvature
