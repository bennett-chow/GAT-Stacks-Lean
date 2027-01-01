import IndexTheory.SpinCIndex.Applications.RelativeSmoothIntegration

/-! Naturality of literal integration for the existing smooth relative cochain and cohomology maps. No replacement cohomology model is used. -/

noncomputable section
open Set DifferentialGeometry CategoryTheory
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.RelativeIntegrationPullback
open IndexTheory.DeRham RelativeSmoothIntegration
universe u v w
variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type v} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type v} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type w} [TopologicalSpace N] [ChartedSpace G N]

variable [IsManifold I ∞ M] [IsManifold J ∞ N]

theorem integrationCochain_pullback (A : Set M) (B : Set N) (f : M → N)
    (hf : ContMDiff I J ∞ f) (hAB : MapsTo f A B) (k : ℕ)
    (α : DifferentialForm J N k) (hα : ∀ x ∈ B, α x = 0)
    (hpb : ∀ x ∈ A, DifferentialForm.pullback f hf α x = 0) :
    integrationCochain A k (DifferentialForm.pullback f hf α) hpb =
      relCochainPullback f hf hAB k (integrationCochain B k α hα) := by
  apply Subtype.ext
  exact deRhamCochainMap_pullback hf k α

variable [BoundarylessManifold I M] [BoundarylessManifold J N]

/-- Integration of a supported closed form commutes with the actual pair pullback. -/
theorem integrationClass_pullback (A : Set M) (B : Set N) (f : M → N)
    (hf : ContMDiff I J ∞ f) (hAB : MapsTo f A B) (k : ℕ)
    (α : DifferentialForm J N k) (hα : ∀ x ∈ B, α x = 0)
    (hclosed : DifferentialForm.exteriorDerivative α = 0)
    (hpb : ∀ x ∈ A, DifferentialForm.pullback f hf α x = 0)
    (hpbclosed : DifferentialForm.exteriorDerivative (DifferentialForm.pullback f hf α) = 0) :
    integrationClass A k (DifferentialForm.pullback f hf α) hpb hpbclosed =
      relCohomologyMap f hf hAB k (integrationClass B k α hα hclosed) := by
  rw [integrationClass, integrationClass, relCohomologyMap_relCocycleClass]
  congr 1
  apply Subtype.ext
  exact integrationCochain_pullback A B f hf hAB k α hα hpb

end IndexTheory.SpinCIndex.RelativeIntegrationPullback
