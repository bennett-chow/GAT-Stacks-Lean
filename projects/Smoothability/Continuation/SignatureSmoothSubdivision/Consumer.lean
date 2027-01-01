import Continuation.SignatureSmoothSubdivision.All

/-! Each smooth homology class has a unique preimage in homology of chains small for the cover. -/
noncomputable section
open Manifold CategoryTheory IndexTheory.DeRham
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

example {ι : Type*} (U : ι → Set M) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ x, ∃ i, x ∈ U i) (k : ℕ) (h : smoothSingularHomology I M k) :
    ∃! z : (smoothSmallChainComplex I M U).homology k,
      HomologicalComplex.homologyMap (smoothSmallChainInclusion I M U) k z = h := by
  have b := smoothSmallChainInclusion_homologyMap_bijective (I := I) U ho hc k
  obtain ⟨z, hz⟩ := b.2 h
  exact ⟨z, hz, fun y hy => b.1 (hy.trans hz.symm)⟩
