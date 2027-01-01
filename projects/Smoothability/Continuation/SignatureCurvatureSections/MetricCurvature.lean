import Continuation.SignatureCurvatureSections.CurvatureSection
import Continuation.SignatureOriginalCurvature.MetricCurvature

/-! The original smooth Riemann curvature tensor of the given metric. -/

noncomputable section
open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Multilinear
open scoped BigOperators Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Curvature
variable {E : Type _} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type _} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type _} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [T2Space M]

noncomputable def metricRm04 (g : SmoothRiemannianMetric I M) :
    DifferentialGeometry.Geometry.Curvature.Tensor04Section (I := I) (M := M) :=
  DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm04Section
    (I := I) g (metricCov (I := I) (M := M) g)
    (metricCov_smooth (I := I) (M := M) g)

@[simp] theorem metricRm04_apply
    (g : SmoothRiemannianMetric I M) (x : M) :
    metricRm04 (I := I) (M := M) g x =
      metricRm04At (I := I) (M := M) g x := by
  simp [metricRm04, metricRm04At]


end DifferentialGeometry.Geometry.Curvature
