import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Riemann
import Continuation.SignatureScalarCurvature.MetricRicciComparison
import Continuation.SignatureCurvatureOperator.AlgebraicTensor
import Continuation.SignatureCurvatureSections.MetricCurvature

/-! Original metric curvature field and its full algebraic symmetries in tangent fibers. -/

noncomputable section
open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The original smooth lowered curvature field computes the curvature tensor of
precisely the given metric's Levi-Civita connection, including on manifolds with corners. -/
theorem metricRm04_apply_riemannCurvatureTensor
    (g : SmoothRiemannianMetric I M) (x : M) (X Y Z W : TangentSpace I x) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    metricRm04 g x (vec4 X Y Z W) =
      (_root_.CovariantDerivative.leviCivitaConnection I M).riemannCurvatureTensor
        x X Y Z W := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  rw [metricRm04_apply, metricRm04At,
    CovariantDerivative.riemannCurvature04At_apply_curvatureTensor]
  change g.inner x W ((DifferentialGeometry.Geometry.Connection.LeviCivita g).curvatureTensor
    x X Y Z) = _
  rw [DifferentialGeometry.Geometry.Connection.LeviCivita_curvatureTensor_eq]
  exact g.symm x _ _

/-- Full algebraic curvature symmetries of the original metric field. -/
theorem metricRm04_mem_algebraicCurvatureTensorSubmodule
    (g : SmoothRiemannianMetric I M) (x : M) :
    metricRm04 g x ∈ algebraicCurvatureTensorSubmodule (I := I) x := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  apply mem_algebraicCurvatureTensorSubmodule_iff_symmetries.mpr
  refine ⟨?_, ?_, ?_⟩
  · intro X Y Z W
    simp only [tensor04StandardAt, metricRm04_apply_riemannCurvatureTensor]
    exact _root_.CovariantDerivative.riemannCurvatureTensor_antisymm_first
      (_root_.CovariantDerivative.leviCivitaConnection I M) x X Y Z W
  · intro X Y Z W
    simp only [tensor04StandardAt, metricRm04_apply_riemannCurvatureTensor]
    exact _root_.CovariantDerivative.IsMetricCompatible.riemannCurvatureTensor_antisymm_last
      (_root_.CovariantDerivative.leviCivitaConnection I M)
      (_root_.CovariantDerivative.isMetricCompatible_leviCivitaConnection I) x X Y Z W
  · intro X Y Z W
    simp only [tensor04StandardAt, metricRm04_apply_riemannCurvatureTensor]
    exact _root_.CovariantDerivative.riemannCurvatureTensor_cyclic_eq_zero
      (_root_.CovariantDerivative.leviCivitaConnection I M)
      (_root_.CovariantDerivative.torsion_leviCivitaConnection_eq_zero I) x X Y Z W

end DifferentialGeometry.Geometry.Curvature
