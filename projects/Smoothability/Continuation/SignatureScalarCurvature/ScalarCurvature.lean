import Continuation.SignatureScalarCurvature.MetricRicciComparison
import Continuation.SignatureScalarCurvature.TracePair
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Scalar

/-! The original scalar curvature is the smooth metric trace of the same Ricci curvature. -/

noncomputable section
open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Multilinear
open scoped BigOperators Manifold ContDiff
namespace DifferentialGeometry.Geometry.Curvature
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

noncomputable def metricScalarAt (g : SmoothRiemannianMetric I M) (x : M) :
    Real :=
  DifferentialGeometry.Geometry.Operator.metricTracePair0SAt (I := I) g
    (metricRicciAt (I := I) (M := M) g x)

theorem metricScalarAt_def (g : SmoothRiemannianMetric I M) (x : M) :
    metricScalarAt (I := I) g x
      = DifferentialGeometry.Geometry.Operator.metricTracePair0SAt (I := I) g
          (metricRicciAt (I := I) (M := M) g x) := rfl

theorem metricScalarAt_eq_sum_orthonormalBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (x : M) (b : Module.Basis ι ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) :
    metricScalarAt g x = ∑ i, metricRicciAt g x (vec2 (b i) (b i)) :=
  Operator.metricTracePair0SAt_eq_sum_orthonormalBasis g x b hb _

variable [T2Space M]

theorem metricScalarAt_eq_scalarCurvature (g : SmoothRiemannianMetric I M) (x : M) :
    metricScalarAt g x = g.scalarCurvature x := by
  classical
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let b := stdOrthonormalBasis ℝ (TangentSpace I x)
  have hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0 :=
    orthonormal_iff_ite.mp b.orthonormal
  rw [metricScalarAt_eq_sum_orthonormalBasis g x b.toBasis hb,
    Bundle.ContMDiffRiemannianMetric.scalarCurvature_def,
    _root_.CovariantDerivative.scalarCurvature_eq_sum _ x b]
  exact Finset.sum_congr rfl fun i _ => metricRicciAt_eq_ricciTensor g x (b i) (b i)

theorem metricScalar_smooth (g : SmoothRiemannianMetric I M) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : M => metricScalarAt g x) := by
  simpa only [metricScalarAt_eq_scalarCurvature] using g.contMDiff_scalarCurvature

end DifferentialGeometry.Geometry.Curvature
