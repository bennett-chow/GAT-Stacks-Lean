import Continuation.SignatureMetricHodge.MetricTopology
import Continuation.SignatureMetricHodge.TangentMetric

/-! Equality of the original tangent metric norm and the current bundle metric norm. -/

noncomputable section

open Bundle DifferentialGeometry
open scoped Manifold ContDiff

namespace DifferentialGeometry.Tensor0SBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

/-- The original metric-fiber construction gives exactly the bundle's metric norm. -/
theorem tangentMetricData_normedAddCommGroup_eq
    (g : SmoothRiemannianMetric I M) (x : M) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology =
      instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal
        x := by
  rfl

end DifferentialGeometry.Tensor0SBundle
