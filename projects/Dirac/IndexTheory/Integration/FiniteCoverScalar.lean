import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Covering

/-! # Integrability under finite Riemannian coverings -/
noncomputable section
open Manifold MeasureTheory Set
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace H N] [IsManifold I ∞ M] [IsManifold I ∞ N]
  [T2Space M] [T2Space N] [SigmaCompactSpace M] [SigmaCompactSpace N]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- Integrability descends and ascends along the actual finite local isometry.
The sheet count is positive and belongs to the same map and pullback metric. -/
theorem integrable_comp_iff_of_finite_localIsometry
    (g : SmoothRiemannianMetric I N) {p : M → N}
    (hp : IsLocalDiffeomorph I I ∞ p) (k : ℕ) (hk : 0 < k)
    (hcard : ∀ y : N, {x : M | p x = y}.encard = (k : ℕ∞))
    {f : N → ℝ} (hf : Measurable f) :
    Integrable (f ∘ p) (riemannianVolumeMeasure (I := I) (M := M) (localPullMetric g p hp)) ↔
      Integrable f (riemannianVolumeMeasure (I := I) (M := N) g) := by
  rw [← integrable_map_measure hf.stronglyMeasurable.aestronglyMeasurable
    hp.contMDiff.continuous.measurable.aemeasurable]
  rw [riemannianVolumeMeasure_map_eq_natCast_smul_of_localPullMetric
    (localPullMetric g p hp) g hp rfl k hcard]
  exact integrable_smul_measure (by exact_mod_cast hk.ne') (by simp)

/-- The same integrability equivalence on a measurable portion of the base,
using its literal preimage under the covering. -/
theorem integrableOn_comp_iff_of_finite_localIsometry
    (g : SmoothRiemannianMetric I N) {p : M → N}
    (hp : IsLocalDiffeomorph I I ∞ p) (k : ℕ) (hk : 0 < k)
    (hcard : ∀ y : N, {x : M | p x = y}.encard = (k : ℕ∞))
    {f : N → ℝ} (hf : Measurable f) {s : Set N} (hs : MeasurableSet s) :
    IntegrableOn (f ∘ p) (p ⁻¹' s)
      (riemannianVolumeMeasure (I := I) (M := M) (localPullMetric g p hp)) ↔
      IntegrableOn f s (riemannianVolumeMeasure (I := I) (M := N) g) := by
  have h := integrable_comp_iff_of_finite_localIsometry g hp k hk hcard (hf.indicator hs)
  have heq : s.indicator f ∘ p = (p ⁻¹' s).indicator (f ∘ p) := by
    funext x
    by_cases hx : p x ∈ s <;> simp [Function.comp_apply,hx]
  rw [heq,integrable_indicator_iff (hs.preimage hp.contMDiff.continuous.measurable),
    integrable_indicator_iff hs] at h
  exact h

end IndexTheory
