import Continuation.SignatureRoughLaplacian.TraceField
import Continuation.SignatureCovariantTensor.MetricDerivative
/-! Original coordinate and metric-trace producers, retained on native bundles. -/
noncomputable section
open Bundle Set DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.PDE.RicciFlow
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.RSTensor

private theorem sub_of_add_smul {A B : Type*}
    [AddCommGroup A] [Module Real A] [AddCommGroup B] [Module Real B]
    (f : A -> B) (hadd : ∀ a b : A, f (a + b) = f a + f b)
    (hsmul : ∀ (c : Real) (a : A), f (c • a) = c • f a) (a b : A) :
    f (a - b) = f a - f b := by
  have hab : a - b = a + (-1 : Real) • b := by
    rw [neg_one_smul, ← sub_eq_add_neg]
  rw [hab, hadd, hsmul, neg_one_smul, ← sub_eq_add_neg]

variable {s : ℕ}

theorem metricNabla0S_sub (g : SmoothRiemannianMetric I M)
    (T U : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) :
    metricNabla0S (I := I) g (T - U) =
      metricNabla0S (I := I) g T - metricNabla0S (I := I) g U :=
  sub_of_add_smul (metricNabla0S (I := I) g) (metricNabla0S_add (I := I) g)
    (fun c a => metricNabla0S_smul (I := I) g c a) T U

theorem traceFirstTwo_sub (g : SmoothRiemannianMetric I M)
    (A B : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 2)) :
    metricTraceFirstTwoField (I := I) (M := M) g (A - B) =
      metricTraceFirstTwoField (I := I) (M := M) g A -
        metricTraceFirstTwoField (I := I) (M := M) g B :=
  sub_of_add_smul (metricTraceFirstTwoField (I := I) (M := M) (s := s) g)
    (metricTraceFirstTwoField_add (I := I) (M := M) g)
    (fun c a => metricTraceFirstTwoField_smul (I := I) (M := M) g c a) A B

theorem traceFirstTwo_zero (g : SmoothRiemannianMetric I M) :
    metricTraceFirstTwoField (I := I) (M := M) g
        (0 : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          (n := (∞ : WithTop ℕ∞)) (s + 2)) = 0 := by
  simpa using traceFirstTwo_sub (I := I) (M := M) (s := s) g 0 0

def covDiv0SField (g : SmoothRiemannianMetric I M)
    (V : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1)) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s :=
  metricTraceFirstTwoField (I := I) (M := M) g (metricNabla0S (I := I) g V)

def roughLap0SField (g : SmoothRiemannianMetric I M)
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) :
    Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s :=
  covDiv0SField (I := I) g (metricNabla0S (I := I) g T)

theorem roughLap0SField_apply (g : SmoothRiemannianMetric I M)
    (T : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) (x : M) :
    roughLap0SField (I := I) g T x =
      roughLap0STensor (I := I) g
        (metricNabla0S (I := I) g (metricNabla0S (I := I) g T) x) := rfl

theorem covDiv0SField_sub (g : SmoothRiemannianMetric I M)
    (V W : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) (s + 1)) :
    covDiv0SField (I := I) g (V - W) =
      covDiv0SField (I := I) g V - covDiv0SField (I := I) g W := by
  rw [covDiv0SField, covDiv0SField, covDiv0SField, metricNabla0S_sub,
    traceFirstTwo_sub]

end DifferentialGeometry.PDE.RicciFlow
