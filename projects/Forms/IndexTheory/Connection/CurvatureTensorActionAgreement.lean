import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.TensorAction.Field
import DifferentialGeometry.Geometry.Curvature.Metric.LeviCivita
import IndexTheory.Connection.MetricCovariantCommutator

/-! # Agreement of the two actual tensor-curvature realizations -/
noncomputable section
set_option autoImplicit false
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.CovariantDerivative
open scoped Manifold ContDiff BigOperators

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]

/-- The smooth fiber curvature operator is the same curvature action appearing
in the Ricci commutator of the metric connection, in every tensor rank. -/
theorem curvatureOperatorOnTensorFib_apply_eq_curvatureAction {s : ℕ}
    (g : SmoothRiemannianMetric I M) (x : M)
    (A : Tensor0SSpace s I x) (X Y : TangentSpace I x) (v : Fin s → TangentSpace I x) :
    curvatureOperatorOnTensorFib g s x A (Fin.cons X (Fin.cons Y v)) =
      curvatureAction0SAt (metricRm13 g) A X Y v := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  change Tensor0SSpace.eval (curvatureOperatorOnTensorFib g s x A)
    (Fin.cons X (Fin.cons Y v)) = _
  rw [slotFreeCurvOpFib_apply_eval]
  unfold curvatureAction0SAt
  apply congrArg Neg.neg
  apply Finset.sum_congr rfl
  intro q _
  rw [metricRm13_apply]
  unfold metricRm13At metricCov
  rw [riemannCurvatureAt_lcOfMetric_eq_leviCivita g x,
    riemannCurvatureAt_apply_const,
    connectionRiemannCurvatureField_tangentConst_eq_riemannOp (LeviCivita g)
      (leviCivita_contMDiffCovariantDerivativeLocally g),
    cotangentToDual_apply, oneFormAtSlot0S_apply]
  rfl

end IndexTheory
