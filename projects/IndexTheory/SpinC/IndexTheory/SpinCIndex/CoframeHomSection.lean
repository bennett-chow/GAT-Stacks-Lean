import DifferentialGeometry.Bundle.Hom.Regularity

/-! # Hom-bundle regularity of a supplied coframe

The heat-coefficient recursion consumes sections of the actual hom bundles,
whereas radial frame construction produces smooth evaluation maps. These two
conversions retain the supplied coframe and its inverse on the same open set;
they do not select a replacement frame or assert smoothness outside that set.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff

namespace IndexTheory.SpinCIndex

variable {E H M F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [∀ y, NormedAddCommGroup (V y)] [∀ y, NormedSpace ℝ (V y)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  {n : ℕ∞ω} {U : Set M}

/-- A smooth coframe evaluation map gives the same continuous-linear coframe
as a smooth section of `Hom(V, trivial F)`. -/
theorem contMDiffOn_coframe_hom_of_map (q : ∀ y, V y ≃L[ℝ] F)
    (hq : ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) n
      (fun z : TotalSpace F V => (z.proj, q z.proj z.snd)) (TotalSpace.proj ⁻¹' U)) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun y => (⟨y, (q y).toContinuousLinearMap⟩ :
        TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] F))) U := by
  have hm : ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) n
      (fun z : TotalSpace F V => (⟨z.proj, q z.proj z.snd⟩ : TotalSpace F (Trivial M F)))
      (TotalSpace.proj ⁻¹' U) := by
    intro z hz
    refine contMDiffWithinAt_totalSpace.mpr ⟨(hq z hz).fst, ?_⟩
    simpa using (hq z hz).snd
  exact hm.clm_bundle_of_map

/-- A smooth inverse-coframe evaluation map gives the same inverse as a
smooth section of `Hom(trivial F, V)`. -/
theorem contMDiffOn_inverseCoframe_hom_of_map (q : ∀ y, V y ≃L[ℝ] F)
    (hq : ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) n
      (fun z : M × F => (⟨z.1, (q z.1).symm z.2⟩ : TotalSpace F V)) (U ×ˢ univ)) :
    ContMDiffOn I (I.prod 𝓘(ℝ, F →L[ℝ] F)) n
      (fun y => (⟨y, (q y).symm.toContinuousLinearMap⟩ :
        TotalSpace (F →L[ℝ] F) (fun y => F →L[ℝ] V y))) U := by
  have hc : ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) n
      (fun z : TotalSpace F (Trivial M F) => (z.proj, z.snd))
      (TotalSpace.proj ⁻¹' U) := by
    intro z hz
    have hi : ContMDiffWithinAt (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) n
        (id : TotalSpace F (Trivial M F) → TotalSpace F (Trivial M F))
        (TotalSpace.proj ⁻¹' U) z := contMDiffWithinAt_id
    have h := contMDiffWithinAt_totalSpace.mp hi
    exact h.1.prodMk (by simpa using h.2)
  have hm : ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) n
      (fun z : TotalSpace F (Trivial M F) => (⟨z.proj, (q z.proj).symm z.snd⟩ : TotalSpace F V))
      (TotalSpace.proj ⁻¹' U) :=
    hq.comp hc (fun z hz => ⟨hz, mem_univ _⟩)
  exact hm.clm_bundle_of_map

end IndexTheory.SpinCIndex
