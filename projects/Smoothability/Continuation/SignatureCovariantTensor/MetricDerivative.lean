import Continuation.SignatureCovariantTensor.Regularity
import Continuation.SignatureCovariantTensor.Linearity
import Continuation.SignatureOriginalCurvature.MetricCurvature

/-! The original metric covariant tensor derivative, with derived smoothness. -/

noncomputable section
open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {s : ℕ}

def metricNabla0S (g : SmoothRiemannianMetric I M)
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1) :=
  totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s
    (metricCov (I := I) g) T
    (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M) s
      (metricCov (I := I) g) (metricCov_smooth (I := I) g) T)

@[simp] theorem metricNabla0S_apply (g : SmoothRiemannianMetric I M)
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) (x : M) :
    metricNabla0S (I := I) g T x =
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s
        (metricCov (I := I) g) T x := rfl


theorem metricNabla0S_add (g : SmoothRiemannianMetric I M)
    (T U : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) :
    metricNabla0S (I := I) g (T + U) =
      metricNabla0S (I := I) g T + metricNabla0S (I := I) g U := by
  refine DFunLike.ext _ _ fun x => ?_
  have hsplit :
      (metricNabla0S (I := I) g T + metricNabla0S (I := I) g U) x
        = metricNabla0S (I := I) g T x + metricNabla0S (I := I) g U x := rfl
  rw [hsplit]
  exact totalNabla0SFun_add (I := I) (M := M) (metricCov (I := I) g) T U x

theorem metricNabla0S_smul (g : SmoothRiemannianMetric I M) (c : Real)
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) :
    metricNabla0S (I := I) g (c • T) = c • metricNabla0S (I := I) g T := by
  refine DFunLike.ext _ _ fun x => ?_
  have hsplit :
      (c • metricNabla0S (I := I) g T) x = c • (metricNabla0S (I := I) g T x) := rfl
  rw [hsplit]
  exact totalNabla0SFun_smul (I := I) (M := M) (metricCov (I := I) g) c T x


end DifferentialGeometry.PDE.RicciFlow
