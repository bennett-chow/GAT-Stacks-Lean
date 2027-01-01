import Continuation.SignatureSmoothNaturality.CohomologyMap

/-! Identity and composition for the actual chain, homology and cohomology maps. -/
noncomputable section
open Manifold CategoryTheory
open scoped Manifold ContDiff Simplicial
namespace IndexTheory.DeRham
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

theorem smoothChainMap_id (k : ℕ) (c : SmoothChain I M k) :
    smoothChainMap (id : M → M) contMDiff_id k c = c := by
  have h : smoothChainMap (I := I) (J := I) (id : M → M) contMDiff_id k = LinearMap.id := by
    apply Finsupp.lhom_ext
    intro σ a
    rw [smoothChainMap_single, SmoothSimplex.pushforward_id, LinearMap.id_apply]
  exact LinearMap.congr_fun h c

theorem smoothHomologyMap_id (k : ℕ) (h : smoothSingularHomology I M k) :
    smoothHomologyMap (id : M → M) contMDiff_id k h = h := by
  obtain ⟨z, rfl⟩ := smoothCycleClass_surjective k h
  rw [smoothHomologyMap_smoothCycleClass]
  congr 1
  exact Subtype.ext (smoothChainMap_id (I := I) (M := M) k (z : SmoothChain I M k))

theorem homCohomologyMap_id (k : ℕ) (x : smoothSingularCohomology I M k) :
    homCohomologyMap (id : M → M) contMDiff_id k x = x := by
  obtain ⟨g, rfl⟩ := smoothCocycleClass_surjective k x
  rw [homCohomologyMap_smoothCocycleClass]
  congr 1

variable {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  {H'' : Type*} [TopologicalSpace H''] {K : ModelWithCorners ℝ E'' H''}
  {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]

theorem pushforward_pushforward (f : M → N) (hf : ContMDiff I J ∞ f) (g : N → P)
    (hg : ContMDiff J K ∞ g) {k : ℕ} (σ : SmoothSimplex I M k) :
    (σ.pushforward f hf).pushforward g hg = σ.pushforward (g ∘ f) (hg.comp hf) :=
  SmoothSimplex.ext fun x => by
    rw [SmoothSimplex.pushforward_apply, SmoothSimplex.pushforward_apply,
      SmoothSimplex.pushforward_apply]
    rfl

theorem smoothChainMap_comp (f : M → N) (hf : ContMDiff I J ∞ f) (g : N → P)
    (hg : ContMDiff J K ∞ g) (k : ℕ) (c : SmoothChain I M k) :
    smoothChainMap g hg k (smoothChainMap f hf k c) =
      smoothChainMap (g ∘ f) (hg.comp hf) k c := by
  have h : (smoothChainMap g hg k).comp (smoothChainMap f hf k) =
      smoothChainMap (g ∘ f) (hg.comp hf) k := by
    apply Finsupp.lhom_ext
    intro σ a
    rw [LinearMap.comp_apply, smoothChainMap_single, smoothChainMap_single,
      smoothChainMap_single, pushforward_pushforward]
  exact LinearMap.congr_fun h c

/-- Functoriality of smooth singular homology. -/
theorem smoothHomologyMap_comp (f : M → N) (hf : ContMDiff I J ∞ f) (g : N → P)
    (hg : ContMDiff J K ∞ g) (k : ℕ) (h : smoothSingularHomology I M k) :
    smoothHomologyMap g hg k (smoothHomologyMap f hf k h) =
      smoothHomologyMap (g ∘ f) (hg.comp hf) k h := by
  obtain ⟨z, rfl⟩ := smoothCycleClass_surjective k h
  rw [smoothHomologyMap_smoothCycleClass, smoothHomologyMap_smoothCycleClass,
    smoothHomologyMap_smoothCycleClass]
  congr 1
  exact Subtype.ext (smoothChainMap_comp f hf g hg k z)

/-- Functoriality of smooth singular cohomology. -/
theorem homCohomologyMap_comp (f : M → N) (hf : ContMDiff I J ∞ f) (g : N → P)
    (hg : ContMDiff J K ∞ g) (k : ℕ) (x : smoothSingularCohomology K P k) :
    homCohomologyMap f hf k (homCohomologyMap g hg k x) =
      homCohomologyMap (g ∘ f) (hg.comp hf) k x := by
  obtain ⟨γ, rfl⟩ := smoothCocycleClass_surjective k x
  rw [homCohomologyMap_smoothCocycleClass, homCohomologyMap_smoothCocycleClass,
    homCohomologyMap_smoothCocycleClass]
  congr 1

end IndexTheory.DeRham
