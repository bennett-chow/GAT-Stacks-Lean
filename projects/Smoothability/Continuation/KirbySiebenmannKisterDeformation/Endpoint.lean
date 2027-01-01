import Continuation.KirbySiebenmannKisterDeformation.Deformation
import Continuation.KirbySiebenmannTripleOverlap.TripleOverlap
import Smoothability.Topology.TopologicalHomeomorphismFamily
import Mathlib.Topology.Homeomorph.Lemmas

/-! Homeomorphism endpoints for the actual representatives of a diagonal chart overlap. -/

noncomputable section
open Set Topology TopologicalSpace
open scoped unitInterval

namespace Smoothability

open IndexTheory.Donaldson

/-- The joint inverse of an onto origin-preserving family acts on the full original product. -/
theorem exists_homeomorphismFamily_of_surjective_embeddings
    {P E : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (g : C(P, C(E, E))) (hg : ∀ p, IsOpenEmbedding (g p))
    (hzero : ∀ p, g p 0 = 0) (hsurj : ∀ p, Function.Surjective (g p)) :
    ∃ G : TopologicalHomeomorphismFamily P E, ∀ p x, G.homeomorph (p, x) = (p, g p x) := by
  let joint := fun z : P × E => (z.1, g z.1 z.2)
  have hj : IsOpenEmbedding joint :=
    OpenEmbeddingFamily.isOpenEmbedding_jointMap g hg g.continuous hzero
  have hon : Function.Surjective joint := by
    rintro ⟨p, y⟩
    obtain ⟨x, hx⟩ := hsurj p y
    exact ⟨(p, x), Prod.ext rfl hx⟩
  let e := hj.isEmbedding.toHomeomorphOfSurjective hon
  have he (z : P × E) : e z = (z.1, g z.1 z.2) := rfl
  refine ⟨⟨e, ?_⟩, fun p x => he (p, x)⟩
  exact ⟨fun _ => rfl, fun p => (he (p, 0)).trans (Prod.ext rfl (hzero p))⟩

/-- On one actual triple neighborhood, each selected diagonal transition deforms from
its original representative to a jointly invertible homeomorphism of the whole product.
The selected representatives satisfy their simultaneous uniform germ identities at time zero. -/
theorem exists_local_diagonal_transition_homeomorphism_endpoints {M : Type*} [TopologicalSpace M]
    (c : Fin 3 → TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (b : ↥(⨅ i, (c i).baseSet)) :
    ∃ W : Opens ↥(⨅ i, (c i).baseSet), b ∈ W ∧ ∃ r > 0,
      ∃ A : Fin 3 → Fin 3 → C(W, C(Model4, Model4)),
        TopologicalMicrobundleChart.RealizesTransitionsOn c (⨅ i, (c i).baseSet)
          (fun i => iInf_le _ i) W r A ∧ ∀ i j, ∃ F : C(W × I, C(Model4, Model4)),
          ∃ G : TopologicalHomeomorphismFamily W Model4,
            (∀ p, F (p, 0) = A i j p) ∧
            (∀ p t, IsOpenEmbedding (F (p, t)) ∧ F (p, t) 0 = 0) ∧
            (∀ p x, G.homeomorph (p, x) = (p, F (p, 1) x)) ∧
            (∀ p, Function.Surjective (A i j p) → ∀ t, Function.Surjective (F (p, t))) := by
  obtain ⟨W, hb, r, hr, A, hA⟩ := exists_local_diagonal_triple_overlap_embedding_cocycle c b
  refine ⟨W, hb, r, hr, A, hA, fun i j => ?_⟩
  obtain ⟨F, hstart, hF, honto, hpreserve⟩ := KisterDeformation.exists_surjectiveDeformation
    (A i j) (fun p => (hA.1 i j p).1) (fun p => (hA.1 i j p).2)
  let f : C(W, C(Model4, Model4)) := F.comp
    (⟨fun p => (p, (1 : I)), continuous_id.prodMk continuous_const⟩ : C(W, W × I))
  obtain ⟨G, hG⟩ := exists_homeomorphismFamily_of_surjective_embeddings f
    (fun p => (hF p 1).1) (fun p => (hF p 1).2) honto
  exact ⟨F, G, hstart, hF, hG, hpreserve⟩

end Smoothability
