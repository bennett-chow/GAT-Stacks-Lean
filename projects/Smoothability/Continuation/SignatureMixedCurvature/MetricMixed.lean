import Continuation.SignatureMixedCurvature.MixedSection

/-! Original smooth mixed curvature tensor of the given metric. -/

noncomputable section
open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Multilinear
open scoped BigOperators Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Curvature
variable {E : Type _} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type _} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type _} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [T2Space M]

noncomputable def metricRm13 (g : SmoothRiemannianMetric I M) :
    DifferentialGeometry.Geometry.Curvature.Tensor13Section (I := I) (M := M) :=
  DifferentialGeometry.Geometry.Curvature.CovariantDerivative.rm13Section
    (I := I) (M := M) (metricCov (I := I) (M := M) g)
    (metricCov_smooth (I := I) (M := M) g)

@[simp] theorem metricRm13_apply
    (g : SmoothRiemannianMetric I M) (x : M) :
    metricRm13 (I := I) (M := M) g x =
      metricRm13At (I := I) (M := M) g x := by
  simp [metricRm13, metricRm13At]


end DifferentialGeometry.Geometry.Curvature
