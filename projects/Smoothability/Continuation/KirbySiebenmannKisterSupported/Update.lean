import Continuation.KirbySiebenmannKisterDeformation.Endpoint
import Mathlib.Topology.UrysohnsLemma

/-! Supported deformation of the original diagonal overlap embeddings over a compact patch. -/

noncomputable section
open Set Topology TopologicalSpace
open scoped unitInterval

namespace Smoothability

open IndexTheory.Donaldson

private theorem exists_patch_time {P : Type*} [TopologicalSpace P] [RegularSpace P]
    [LocallyCompactSpace P] (U : Opens P) (K : Set P) (hK : IsCompact K) (hKU : K ⊆ U) :
    ∃ V : Opens P, K ⊆ V ∧ (V : Set P) ⊆ U ∧ ∃ τ : C(P, I),
      (∀ p ∈ V, τ p = 1) ∧ ∀ p ∉ U, τ p = 0 := by
  obtain ⟨D, hDc, _, hKi, hDU⟩ := exists_compact_closed_between hK U.isOpen hKU
  have hd : Disjoint D (U : Set P)ᶜ := Set.disjoint_left.mpr (fun _ hp hq => hq (hDU hp))
  obtain ⟨f, hzero, hone, hr⟩ :=
    exists_continuous_zero_one_of_isCompact hDc U.isOpen.isClosed_compl hd
  let v : C(P, I) := ⟨fun p => ⟨f p, hr p⟩, f.continuous.subtype_mk _⟩
  let τ : C(P, I) := ⟨fun p => unitInterval.symm (v p),
    unitInterval.continuous_symm.comp v.continuous⟩
  refine ⟨⟨interior D, isOpen_interior⟩, hKi, interior_subset.trans hDU, τ, ?_, ?_⟩
  · intro p hp
    have hv : v p = 0 := Subtype.ext (hzero (interior_subset hp))
    exact (congrArg unitInterval.symm hv).trans unitInterval.symm_zero
  · intro p hp
    have hv : v p = 1 := Subtype.ext (hone hp)
    exact (congrArg unitInterval.symm hv).trans unitInterval.symm_one

/-- Given any compact core in a prescribed open patch of the same genuine triple overlap,
all selected transition deformations can be run with a common base cutoff. On the patch
exterior their old maps are fixed for the entire homotopy. On an open neighborhood of the
core, each endpoint has a joint inverse on the full product. Originally onto fibers remain
onto at all times. Each stage has open incidence in the original base-by-model space. -/
theorem exists_local_diagonal_supported_transition_update {M : Type*} [TopologicalSpace M]
    [T2Space M] [ChartedSpace Model4 M]
    (c : Fin 3 → TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (b : ↥(⨅ i, (c i).baseSet)) :
    ∃ W : Opens ↥(⨅ i, (c i).baseSet), b ∈ W ∧ ∃ r > 0,
      ∃ A : Fin 3 → Fin 3 → C(W, C(Model4, Model4)),
        TopologicalMicrobundleChart.RealizesTransitionsOn c (⨅ i, (c i).baseSet)
          (fun i => iInf_le _ i) W r A ∧ ∀ (U : Opens W) (K : Set W),
        IsCompact K → K ⊆ U → ∃ V : Opens W, K ⊆ V ∧ (V : Set W) ⊆ U ∧
          ∀ i j, ∃ F : C(W × I, C(Model4, Model4)), ∃ G : TopologicalHomeomorphismFamily V Model4,
            (∀ p, F (p, 0) = A i j p) ∧ (∀ p ∉ U, ∀ t, F (p, t) = A i j p) ∧
            (∀ p t, IsOpenEmbedding (F (p, t)) ∧ F (p, t) 0 = 0) ∧
            (∀ t : I, IsOpenEmbedding (fun z : W × Model4 => (z.1, F (z.1, t) z.2))) ∧
            (∀ (p : V) x, G.homeomorph (p, x) = (p, F (p.val, 1) x)) ∧
            (∀ p, Function.Surjective (A i j p) → ∀ t, Function.Surjective (F (p, t))) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Model4 M
  obtain ⟨W, hb, r, hr, A, hA, hall⟩ := exists_local_diagonal_transition_homeomorphism_endpoints c b
  refine ⟨W, hb, r, hr, A, hA, fun U K hK hKU => ?_⟩
  let O : Opens M := ⨅ i, (c i).baseSet
  let : LocallyCompactSpace O := O.isOpenEmbedding'.locallyCompactSpace
  let : LocallyCompactSpace W := W.isOpenEmbedding'.locallyCompactSpace
  obtain ⟨V, hKV, hVU, τ, hτone, hτzero⟩ := exists_patch_time U K hK hKU
  refine ⟨V, hKV, hVU, fun i j => ?_⟩
  obtain ⟨H, G, hs, hH, hG, hsurj⟩ := hall i j
  let ρ : C(W × I, W × I) := ⟨fun z => (z.1, z.2 * τ z.1),
    continuous_fst.prodMk (continuous_snd.mul (τ.continuous.comp continuous_fst))⟩
  let F := H.comp ρ
  have he (p : W) (t : I) : F (p, t) = H (p, t * τ p) := rfl
  let inc : C(V, W) := ⟨Subtype.val, continuous_subtype_val⟩
  refine ⟨F, TopologicalHomeomorphismFamily.pullback inc G, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [he, zero_mul, hs]
  · intro p hp t
    rw [he, hτzero p hp, mul_zero, hs]
  · intro p t
    exact hH p (t * τ p)
  · intro t
    exact OpenEmbeddingFamily.isOpenEmbedding_jointMap (fun p : W => F (p, t))
      (fun p => (hH p (t * τ p)).1) (F.continuous.comp (continuous_id.prodMk continuous_const))
      (fun p => (hH p (t * τ p)).2)
  · intro p x
    calc
      _ = (p, (G.homeomorph (p.val, x)).2) := rfl
      _ = (p, H (p.val, 1) x) := congrArg (fun z : W × Model4 => (p, z.2)) (hG p.val x)
      _ = _ := by rw [he, hτone p.val p.property, one_mul]
  · intro p hp t
    exact hsurj p hp (t * τ p)

end Smoothability
