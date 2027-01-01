import Continuation.SignatureRoughLaplacian.All

/-! Original metric-compatibility predicates and the actual metric connection. -/
noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]

def IsMetricCompatibleOn
    (cov : (Π x : M, TangentSpace I x) →
      (Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x))
    (g : SmoothRiemannianMetric I M) (s : Set M := Set.univ) : Prop :=
  ∀ ⦃Y Z : Π x : M, TangentSpace I x⦄ ⦃x : M⦄,
    MDiffAt (T% Y) x → MDiffAt (T% Z) x → x ∈ s →
    ∀ v : TangentSpace I x,
      (mfderiv I 𝓘(ℝ) (fun b => g.inner b (Y b) (Z b)) x) v =
        g.inner x (cov Y x v) (Z x) + g.inner x (Y x) (cov Z x v)

def IsMetricCompatible (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : SmoothRiemannianMetric I M) : Prop :=
  IsMetricCompatibleOn cov.toFun g Set.univ

theorem leviCivitaConnectionOfMetric_isMetricCompatible
    (g : SmoothRiemannianMetric I M) : IsMetricCompatible (LeviCivita g) g := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro Y Z x hY hZ _ v
  rw [LeviCivita_eq_current_on_differentiable g Y x hY,
    LeviCivita_eq_current_on_differentiable g Z x hZ]
  have h := (_root_.CovariantDerivative.isMetricCompatible_leviCivitaConnection
    (I := I) (M := M)).mvfderiv_inner_eq (fun _ => v) hY hZ
  exact h

end DifferentialGeometry.Geometry.Connection
