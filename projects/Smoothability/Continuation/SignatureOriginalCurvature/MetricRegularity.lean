import Continuation.SignatureOriginalCurvature.LocalRegularity

/-! Local regularity of the original finite-basis Levi-Civita producer. -/

open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem leviCivitaConnectionOfMetric_contMDiffCovariantDerivativeLocally
    (g : SmoothRiemannianMetric I M) :
    CovariantDerivative.ContMDiffCovariantDerivativeLocally
      (leviCivitaConnectionOfMetric g) ∞ := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  intro u hu
  apply ContMDiffCovariantDerivativeOn.congr
    (cov := CovariantDerivative.leviCivitaConnection I M) hu
    (CovariantDerivative.contMDiffCovariantDerivativeOn_leviCivitaConnection
      (I := I) (M := M) (n := ∞) (m := ∞) (k := ∞) hu (by simp) (by simp))
  intro σ x _ hσ
  exact (LeviCivita_eq_current_on_differentiable g σ x hσ).symm

end DifferentialGeometry.Geometry.Connection
