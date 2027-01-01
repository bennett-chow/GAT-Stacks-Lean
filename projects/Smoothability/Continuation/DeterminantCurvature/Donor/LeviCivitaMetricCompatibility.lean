import Continuation.SpinCCompatibility.Donor.LeviCivitaProducer
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Continuation.DeterminantCurvature.Donor.MetricTangentSmoothness

/-! # Metric compatibility of the original Levi-Civita producer at the receiving pins -/

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace IndexTheory.Index
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Compatibility is transferred on differentiable fields, retaining the original Koszul value. -/
theorem metricTangent_LeviCivita_isMetricCompatible
    (g : SmoothRiemannianMetric I M) :
    let : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
    let : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
    let := metricTangentIsContMDiffRiemannianBundle g
    @_root_.CovariantDerivative.IsMetricCompatible E _ _ H _ I M _ _ E _ _
      (TangentSpace I) _ (metricTangentNormedAddCommGroup g)
      (metricTangentInnerProductSpace g) _ (LeviCivita g) _ _ _ _ := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
  let : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
  let := metricTangentIsContMDiffRiemannianBundle g
  apply (CovariantDerivative.isMetricCompatible_iff _).mpr
  intro x X σ τ _ hσ hτ
  have h := (CovariantDerivative.isMetricCompatible_leviCivitaConnection
    (I := I) (M := M)).mvfderiv_inner_eq X hσ hτ
  change mvfderiv I (fun y => inner ℝ (σ y) (τ y)) x (X x) =
    inner ℝ (LeviCivita g σ x (X x)) (τ x) + inner ℝ (σ x) (LeviCivita g τ x (X x))
  rw [LeviCivita_eq_current_on_differentiable g σ x hσ,
    LeviCivita_eq_current_on_differentiable g τ x hτ]
  exact h

end IndexTheory.Index
