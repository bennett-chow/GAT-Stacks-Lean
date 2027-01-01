import Continuation.KirbySiebenmannKisterExhaustion.Exhaustion
import Continuation.KirbySiebenmannTripleOverlap.TripleOverlap
import Smoothability.Topology.KisterEmbeddingSeedAll

/-! Parametrized exhaustion of the images of the original diagonal transition representatives. -/

noncomputable section

open Set Topology TopologicalSpace
open scoped unitInterval

namespace Smoothability

open IndexTheory.Donaldson

/-- On one neighborhood of a point of triple overlap, every representative of the selected
diagonal cocycle admits an exhaustion from its actual Kister seed to its whole image.
Throughout this exhaustion each fiber retains the original representative's surjectivity
status. The uniform transition identities refer to the selected representatives. -/
theorem exists_local_diagonal_transition_exhaustions {M : Type*} [TopologicalSpace M]
    (c : Fin 3 → TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (b : ↥(⨅ i, (c i).baseSet)) :
    ∃ W : Opens ↥(⨅ i, (c i).baseSet), b ∈ W ∧ ∃ r > 0,
      ∃ A : Fin 3 → Fin 3 → C(W, C(Model4, Model4)),
        TopologicalMicrobundleChart.RealizesTransitionsOn c (⨅ i, (c i).baseSet)
          (fun i => iInf_le _ i) W r A ∧ ∀ i j, ∃ H : C(W × I, C(Model4, Model4)),
          (∀ y x, H (y, 0) x = (KisterEmbeddingSeedAll.scalarFamily (A i j) y ‖x‖ / ‖x‖) • x) ∧
          (∀ y t, IsOpenEmbedding (H (y, t)) ∧ H (y, t) 0 = 0 ∧
            range (H (y, t)) ⊆ range (A i j y)) ∧
          (∀ y, range (H (y, 1)) = range (A i j y)) ∧
          (∀ y t, Function.Surjective (H (y, t)) ↔ Function.Surjective (A i j y)) := by
  obtain ⟨W, hb, r, hr, A, hA⟩ := exists_local_diagonal_triple_overlap_embedding_cocycle c b
  refine ⟨W, hb, r, hr, A, hA, fun i j => ?_⟩
  let g := A i j
  have hg (y : W) : IsOpenEmbedding (g y) := (hA.1 i j y).1
  have hzero (y : W) : g y 0 = 0 := (hA.1 i j y).2
  let s := KisterEmbeddingSeedAll.seed g hg hzero
  have hs (y : W) : IsOpenEmbedding (s y) :=
    KisterEmbeddingSeedAll.isOpenEmbedding_seed g hg hzero y
  have hs0 (y : W) : s y 0 = 0 := KisterEmbeddingSeedAll.seed_zero g hg hzero y
  obtain ⟨_, H, _, _, _, hH, hstart, hend, hbefore, _⟩ :=
    KisterEngulfing.exists_firstExhaustion g s hg hs hzero hs0
      (KisterEmbeddingSeedAll.range_seed_subset g hg hzero)
      (fun n y => KisterEmbeddingSeedAll.seed_image_closedBall_subset g hg hzero y n)
  refine ⟨H, fun y x => (DFunLike.congr_fun (hstart y) x).trans
    (KisterEmbeddingSeedAll.seed_apply g hg hzero y x), hH, hend, fun y t => ?_⟩
  by_cases ht : (t : ℝ) < 1
  · exact (hbefore y t ht).trans (KisterEmbeddingSeedAll.surjective_seed_iff g hg hzero y)
  · have h1 : t = 1 := Subtype.ext (le_antisymm t.property.2 (le_of_not_gt ht))
    change Function.Surjective (H (y, t)) ↔ Function.Surjective (g y)
    simp only [h1, ← Set.range_eq_univ, hend y]

end Smoothability
