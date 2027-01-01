import Continuation.SpinCCompatibility.Donor.MetricCoframe4

/-! # Smoothness of the original metric-induced tangent inner products -/

open Bundle DifferentialGeometry
open scoped Manifold ContDiff
namespace IndexTheory.Index
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- The metric-induced tangent inner products form a smooth Riemannian bundle. -/
theorem metricTangentIsContMDiffRiemannianBundle (g : SmoothRiemannianMetric I M) :
    letI : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
    letI : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
    IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _) := by
  let : ∀ x : M, NormedAddCommGroup (TangentSpace I x) := metricTangentNormedAddCommGroup g
  let : ∀ x : M, InnerProductSpace ℝ (TangentSpace I x) := metricTangentInnerProductSpace g
  exact ⟨g.inner, g.contMDiff, fun _ _ _ => rfl⟩

end
end IndexTheory.Index
