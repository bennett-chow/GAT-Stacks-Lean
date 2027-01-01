import IndexTheory.Topology.OpenDiffeomorphAmbient

/-! # Actual image subsets for open diffeomorphisms and their ambient maps -/
noncomputable section
open Set Manifold TopologicalSpace
open scoped Manifold ContDiff Topology
namespace Diffeomorph
variable {E F H H' M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  {U : Opens M} {V : Opens N}

/-- The ambient image is the actual image of the open-subset map on every
subset contained in its domain. -/
theorem toAmbientPartialDiffeomorph_image (Φ : U ≃ₘ⟮I,J⟯ V) (hU : Nonempty U)
    {s : Set M} (hs : s ⊆ U) :
    (Φ.toAmbientPartialDiffeomorph hU) '' s =
      ((Subtype.val : V → N) ∘ Φ) '' ((Subtype.val : U → M) ⁻¹' s) := by
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨⟨x,hs hx⟩,hx,(Φ.toAmbientPartialDiffeomorph_apply hU ⟨x,hs hx⟩).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x.val,hx,Φ.toAmbientPartialDiffeomorph_apply hU x⟩

end Diffeomorph
