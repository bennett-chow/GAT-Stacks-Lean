import Continuation.SignatureMetricHodge.TangentMetric
import Continuation.SignatureCurvatureSections.MetricConversion

/-! The original smooth metric tensor and its exact evaluation. -/

namespace DifferentialGeometry
namespace Tensor0SBundle

noncomputable section


open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
  [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def metricTensorField
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 2 := by
  let gInf : Bundle.ContMDiffRiemannianMetric I (∞ : WithTop ℕ∞) E
      (TangentSpace I : M -> Type _) :=
    { inner := Bundle.ContMDiffRiemannianMetric.inner g
      symm := g.symm
      pos := g.pos
      isVonNBounded := g.isVonNBounded
      contMDiff := g.contMDiff.of_le (by simp) }
  exact gInf.toTensor0S (I := I) (M := M) (n := (∞ : WithTop ℕ∞))

@[simp]
theorem metricTensorField_apply
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (x : M)
    (v : Fin 2 -> TangentSpace I x) :
    metricTensorField (I := I) g x v = g.inner x (v 0) (v 1) := by
  simp [metricTensorField]

@[simp]
theorem metricTensorField_eval
    (g : DifferentialGeometry.SmoothRiemannianMetric I M) (x : M)
    (v : Fin 2 → TangentSpace I x) :
    Tensor0SSpace.eval (metricTensorField (I := I) g x) v = g.inner x (v 0) (v 1) := by
  exact metricTensorField_apply g x v


end
end Tensor0SBundle
end DifferentialGeometry
