import Continuation.SignatureSmoothMayerVietoris.ChainHom
import Continuation.SignatureSmoothNaturality.OpenSimplex
import Continuation.SignatureSmoothSubdivision.SmallChains

/-! Open inclusion on smooth chains is injective and its image consists of the chains
carried by the open set. -/

noncomputable section
open Manifold TopologicalSpace CategoryTheory
open scoped Manifold ContDiff
namespace IndexTheory.DeRham

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type u} [TopologicalSpace N] [ChartedSpace H' N]

theorem smoothChainMap_mem_chainsIn (f : M → N) (hf : ContMDiff I J ∞ f) {A : Set M}
    {B : Set N} (hAB : Set.MapsTo f A B) {k : ℕ} {c : SmoothChain I M k}
    (hc : c ∈ chainsIn I A k) : smoothChainMap f hf k c ∈ chainsIn J B k := by
  have h : chainsIn I A k ≤ (chainsIn J B k).comap (smoothChainMap f hf k) := by
    rw [chainsIn, Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨σ, hσ, rfl⟩
    change smoothChainMap f hf k (Finsupp.single σ 1) ∈ chainsIn J B k
    rw [smoothChainMap_single]
    exact single_mem_chainsIn (fun x => by rw [SmoothSimplex.pushforward_apply]; exact hAB (hσ x)) 1
  exact h hc

/-- Chains of `M` carried by an open set `W` are pushforwards of chains of `W`. -/
theorem exists_smoothChainMap_val_eq {W : Opens M} {k : ℕ} {z : SmoothChain I M k}
    (hz : z ∈ chainsIn I (W : Set M) k) :
    ∃ c : SmoothChain I W k,
      smoothChainMap (Subtype.val : W → M) contMDiff_subtype_val k c = z := by
  have h : chainsIn I (W : Set M) k ≤
      LinearMap.range (smoothChainMap (Subtype.val : W → M) contMDiff_subtype_val k) := by
    rw [chainsIn, Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro _ ⟨σ, hσ, rfl⟩
    refine ⟨Finsupp.single (σ.restrict W hσ) 1, ?_⟩
    rw [smoothChainMap_single]
    exact congrArg (fun τ => Finsupp.single τ (1 : ℝ)) (σ.toAmbient_restrict hσ)
  exact h hz

theorem smoothChainMap_val_mem_chainsIn {W : Opens M} {k : ℕ} (c : SmoothChain I W k) :
    smoothChainMap (Subtype.val : W → M) contMDiff_subtype_val k c ∈ chainsIn I (W : Set M) k := by
  refine smoothChainMap_mem_chainsIn _ _ (A := Set.univ) (fun x _ => x.2) ?_
  rw [chainsIn, Finsupp.mem_supported']
  intro σ hσ
  exact absurd (fun _ => Set.mem_univ _) hσ

theorem smoothChainMap_val_injective (A : Opens M) (k : ℕ) :
    Function.Injective (smoothChainMap (I := I) (J := I) (Subtype.val : A → M)
      contMDiff_subtype_val k) :=
  Finsupp.mapDomain_injective
    (f := fun σ : SmoothSimplex I A k => σ.pushforward Subtype.val contMDiff_subtype_val)
    SmoothSimplex.toAmbient_injective

end IndexTheory.DeRham
