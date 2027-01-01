import Continuation.SignatureOriginalCurvature.MetricCurvature
import Continuation.SignatureOriginalCurvature.RawToIntrinsic

/-! Original metric curvature tensors and the curvature of the same metric's connection. -/

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [BoundarylessManifold I M]

/-- The original mixed curvature tensor evaluates the original intrinsic curvature operator. -/
theorem metricRm13At_apply_riemannOp (g : SmoothRiemannianMetric I M) (x : M)
    (α : Tensor0SSpace 1 I x) (X Y Z : TangentSpace I x) :
    metricRm13At g x α (vec3 X Y Z) =
      cotangentToDual α (riemannOp (LeviCivita g) x X Y Z) := by
  change CovariantDerivative.riemannCurvatureAt (metricCov g) (metricCov_smooth g) x α
    (vec3 X Y Z) = _
  rw [CovariantDerivative.riemannCurvatureAt_apply_const]
  exact congrArg (cotangentToDual α)
    (connectionRiemannCurvatureField_tangentConst_eq_riemannOp
      (LeviCivita g) (metricCov_smooth g) x X Y Z)

/-- The original four-tensor lowers the original curvature operator with the given metric. -/
theorem metricRm04At_inner (g : SmoothRiemannianMetric I M) (x : M)
    (X Y Z W : TangentSpace I x) :
    metricRm04At g x (vec4 X Y Z W) =
      g.inner x (riemannOp (LeviCivita g) x X Y Z) W := by
  change CovariantDerivative.riemannCurvature04At g (metricCov g) (metricCov_smooth g) x
    (vec4 X Y Z W) = _
  rw [CovariantDerivative.riemannCurvature04At_apply_const]
  change g.inner x W (connectionRiemannCurvatureField (LeviCivita g)
    (CovariantDerivative.tangentConstAt x X) (CovariantDerivative.tangentConstAt x Y)
    (CovariantDerivative.tangentConstAt x Z) x) = _
  rw [connectionRiemannCurvatureField_tangentConst_eq_riemannOp
    (LeviCivita g) (metricCov_smooth g) x X Y Z]
  exact g.symm x _ _

/-- The original four-tensor computes the accepted curvature tensor of the same metric. -/
theorem metricRm04At_eq_curvatureTensor (g : SmoothRiemannianMetric I M) (x : M)
    (X Y Z W : TangentSpace I x) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    metricRm04At g x (vec4 X Y Z W) =
      g.inner x ((_root_.CovariantDerivative.leviCivitaConnection I M).curvatureTensor
        x X Y Z) W := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [metricRm04At_inner, riemannOp_LeviCivita_eq_curvatureTensor]

end DifferentialGeometry.Geometry.Curvature
