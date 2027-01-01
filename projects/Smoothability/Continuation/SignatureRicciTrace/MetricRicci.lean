import Continuation.SignatureRicciTrace.RicciSection

/-! Original pointwise and smooth Ricci curvature of the given metric. -/

noncomputable section
open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Multilinear
open scoped BigOperators Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Curvature
variable {E : Type _} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type _} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H}
variable {M : Type _} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

noncomputable def metricRicciAt (g : SmoothRiemannianMetric I M) (x : M) :
    Tensor02At (I := I) (M := M) x :=
  DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciCurvatureAt
    (I := I)
    (metricCov (I := I) (M := M) g)
    (metricCov_smooth (I := I) (M := M) g) x

theorem metricRicciAt_eq_trace (g : SmoothRiemannianMetric I M) (x : M) :
    metricRicciAt (I := I) g x
      = DifferentialGeometry.Geometry.Curvature.ricciFromRm13At
          (metricRm13At (I := I) (M := M) g x) := rfl


variable [T2Space M]

noncomputable def metricRicci (g : SmoothRiemannianMetric I M) :
    DifferentialGeometry.Geometry.Curvature.Tensor02Section (I := I) (M := M) :=
  DifferentialGeometry.Geometry.Curvature.CovariantDerivative.ricciSection
    (I := I) (M := M) (metricCov (I := I) (M := M) g)
    (metricCov_smooth (I := I) (M := M) g)

@[simp] theorem metricRicci_apply
    (g : SmoothRiemannianMetric I M) (x : M) :
    metricRicci (I := I) (M := M) g x =
      metricRicciAt (I := I) (M := M) g x := by
  simp [metricRicci, metricRicciAt]

end DifferentialGeometry.Geometry.Curvature
