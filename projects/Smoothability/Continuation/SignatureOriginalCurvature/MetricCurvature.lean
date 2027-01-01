import Continuation.SignatureOriginalCurvature.PointwiseCurvature
import Continuation.SignatureOriginalCurvature.MetricRegularity

/-! Literal original metric connection and its original pointwise curvature tensors. -/

noncomputable section
open DifferentialGeometry.Geometry.Connection

namespace DifferentialGeometry.Geometry.Curvature

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

noncomputable def metricCov (g : SmoothRiemannianMetric I M) :
    CovariantDerivative I E (TangentSpace I : M -> Type _) :=
  DifferentialGeometry.Geometry.Connection.leviCivitaConnectionOfMetric (I := I) g

theorem metricCov_smooth (g : SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (I := I) (E := E) (M := M) (metricCov (I := I) (M := M) g) ∞ := by
  simpa [metricCov] using
    leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
      (I := I) (M := M) g

noncomputable def metricRm13At (g : SmoothRiemannianMetric I M) (x : M) :
    Tensor13At (I := I) (M := M) x :=
  DifferentialGeometry.Geometry.Curvature.CovariantDerivative.riemannCurvatureAt
    (metricCov (I := I) (M := M) g)
    (metricCov_smooth (I := I) (M := M) g) x

noncomputable def metricRm04At (g : SmoothRiemannianMetric I M) (x : M) :
    Tensor04At (I := I) (M := M) x :=
  DifferentialGeometry.Geometry.Curvature.CovariantDerivative.riemannCurvature04At
    (I := I) g
    (metricCov (I := I) (M := M) g)
    (metricCov_smooth (I := I) (M := M) g) x


end DifferentialGeometry.Geometry.Curvature
