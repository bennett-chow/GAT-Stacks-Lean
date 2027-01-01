import Continuation.SignatureScalarCurvature.RicciTensor
import Continuation.SignatureRicciTrace.MetricRicci
import Continuation.DiracPontryagin.LeviCivitaCurvature

/-! Ricci comparison and symmetry for the original metric connection and tensor. -/

noncomputable section
open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Multilinear
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

theorem metricRicciAt_eq_ricciTensor (g : SmoothRiemannianMetric I M) (x : M)
    (U V : TangentSpace I x) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    metricRicciAt g x (vec2 U V) =
      (_root_.CovariantDerivative.leviCivitaConnection I M).ricciTensor x U V := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [metricRicciAt, CovariantDerivative.ricciCurvatureAt_apply_ricciTensor]
  change (Connection.LeviCivita g).ricciTensor x U V = _
  simp only [_root_.CovariantDerivative.ricciTensor_apply,
    Connection.LeviCivita_curvatureTensor_eq]

theorem metricRicciAt_symm (g : SmoothRiemannianMetric I M) (x : M)
    (U V : TangentSpace I x) :
    metricRicciAt g x (vec2 U V) = metricRicciAt g x (vec2 V U) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [metricRicciAt_eq_ricciTensor, metricRicciAt_eq_ricciTensor]
  exact _root_.CovariantDerivative.IsMetricCompatible.ricciTensor_comm
    (_root_.CovariantDerivative.leviCivitaConnection I M)
    (_root_.CovariantDerivative.isMetricCompatible_leviCivitaConnection I)
    (_root_.CovariantDerivative.torsion_leviCivitaConnection_eq_zero I) x U V

end DifferentialGeometry.Geometry.Curvature
