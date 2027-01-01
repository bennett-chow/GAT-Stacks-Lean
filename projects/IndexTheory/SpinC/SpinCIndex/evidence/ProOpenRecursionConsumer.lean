import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-! Restrict the retained ambient family to its OPEN center manifold and
recover the exact recursion inputs from its actual smooth open inverse. No
pointwise choice of inverse or replacement of the coordinate functions occurs. -/

noncomputable section
open Set
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.ProOpenRecursionConsumer

variable {E H M D : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup D] [NormedSpace ℝ D]

/-- All coordinate/density regularity and domain maps needed by the joint
recursion, on the SAME actual open center domain and inverse coordinates. -/
theorem openCenter_recursion_geometry
    (S : TopologicalSpace.Opens M) (U : TopologicalSpace.Opens D)
    (O : TopologicalSpace.Opens (M × M))
    (Φ : M → D → M) (ψ : M → M → D) (J : M → D → ℝ)
    (hΦ : ContMDiffOn (I.prod 𝓘(ℝ, D)) I ∞ (Function.uncurry Φ)
      ((S : Set M) ×ˢ (U : Set D)))
    (hJ : ContMDiffOn (I.prod 𝓘(ℝ, D)) 𝓘(ℝ, ℝ) ∞ (Function.uncurry J)
      ((S : Set M) ×ˢ (U : Set D)))
    (hJpos : ∀ z ∈ (S : Set M) ×ˢ (U : Set D), 0 < J z.1 z.2)
    (Ψ : O → S × U)
    (hΨ : ContMDiff (I.prod I) (I.prod 𝓘(ℝ, D)) ∞ Ψ)
    (hΨeq : ∀ z : O, ψ (z : M × M).1 (z : M × M).2 = ((Ψ z).2 : D))
    (hforward : ∀ (p : S) (v : U), ((p : M), Φ p v) ∈ O) :
    let W : Set (S × M) := {z | ((z.1 : M), z.2) ∈ O}
    IsOpen W ∧
      ContMDiffOn (I.prod 𝓘(ℝ, D)) I ∞
        (fun z : S × D => Φ z.1 z.2) (univ ×ˢ (U : Set D)) ∧
      ContMDiffOn (I.prod I) 𝓘(ℝ, D) ∞
        (fun z : S × M => ψ z.1 z.2) W ∧
      ContMDiffOn (I.prod 𝓘(ℝ, D)) 𝓘(ℝ, ℝ) ∞
        (fun z : S × D => J z.1 z.2) (univ ×ˢ (U : Set D)) ∧
      (∀ z ∈ univ ×ˢ (U : Set D), 0 < J (z.1 : S) z.2) ∧
      MapsTo (fun z : S × D => (z.1, Φ z.1 z.2)) (univ ×ˢ (U : Set D)) W ∧
      MapsTo (fun z : S × M => (z.1, ψ z.1 z.2)) W (univ ×ˢ (U : Set D)) := by
  have hval : ContMDiff (I.prod I) 𝓘(ℝ, D) ∞
      (fun z : O => ψ (z : M × M).1 (z : M × M).2) :=
    (contMDiff_subtype_val.comp (contMDiff_snd.comp hΨ)).congr
      (fun z => hΨeq z)
  have hψ : ContMDiffOn (I.prod I) 𝓘(ℝ, D) ∞ (Function.uncurry ψ) O := by
    intro z hz
    exact (contMDiffAt_subtype_iff (f := Function.uncurry ψ) |>.mp (hval ⟨z, hz⟩)).contMDiffWithinAt
  refine ⟨O.isOpen.preimage ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd),
    hΦ.comp (((contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn)
      (fun z hz => ⟨z.1.property, hz.2⟩),
    hψ.comp (((contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn)
      (fun _ hz => hz),
    hJ.comp (((contMDiff_subtype_val.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn)
      (fun z hz => ⟨z.1.property, hz.2⟩),
    (fun z hz => hJpos ((z.1 : M), z.2) ⟨z.1.property, hz.2⟩), ?_, ?_⟩
  · intro z hz
    exact hforward z.1 ⟨z.2, hz.2⟩
  · intro z hz
    refine ⟨mem_univ _, ?_⟩
    change ψ (z.1 : M) z.2 ∈ (U : Set D)
    rw [hΨeq ⟨((z.1 : M), z.2), hz⟩]
    exact (Ψ ⟨((z.1 : M), z.2), hz⟩).2.property

#check @openCenter_recursion_geometry
#print axioms openCenter_recursion_geometry

end IndexTheory.SpinCIndex.ProOpenRecursionConsumer
