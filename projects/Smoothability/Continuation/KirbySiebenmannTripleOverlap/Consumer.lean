import Continuation.KirbySiebenmannTripleOverlap.All

/-! On an actual charted four-manifold each point admits a nonempty example.
For arbitrary triples, both orders of each inverse law hold throughout the uniform ball. -/
noncomputable section
open Smoothability IndexTheory.Donaldson TopologicalSpace
variable {M : Type*} [TopologicalSpace M]

example [ChartedSpace Model4 M] (x : M) :
    ∃ c : TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
          (topologicalDiagonalProjection (M := M)), ∃ hx : x ∈ c.baseSet,
      ∃ W : Opens c.baseSet, (⟨x, hx⟩ : c.baseSet) ∈ W ∧ ∃ r > 0,
        ∃ A : Fin 3 → Fin 3 → C(W, C(Model4, Model4)),
          TopologicalMicrobundleChart.RealizesTransitionsOn (fun _ => c) c.baseSet
            (fun _ => le_rfl) W r A := by
  obtain ⟨c, hx⟩ := exists_topologicalDiagonalMicrobundleChart (chartAt Model4 x) x
    (mem_chart_source Model4 x)
  exact ⟨c, hx, TopologicalMicrobundleChart.exists_local_embedding_cocycle
    (fun _ : Fin 3 => c) c.baseSet (fun _ => le_rfl) ⟨x, hx⟩⟩

example (c : Fin 3 → TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
    (topologicalDiagonalProjection (M := M))) (b : ↥(⨅ i, (c i).baseSet)) :
    ∃ W : Opens ↥(⨅ i, (c i).baseSet), b ∈ W ∧ ∃ r > 0,
      ∃ A : Fin 3 → Fin 3 → C(W, C(Model4, Model4)),
        TopologicalMicrobundleChart.RealizesTransitionsOn c (⨅ i, (c i).baseSet)
          (fun i => iInf_le _ i) W r A ∧ ∀ (y : W) (v : Model4),
        ‖v‖ ≤ r → ∀ i j, A j i y (A i j y v) = v := by
  obtain ⟨W, hb, r, hr, A, hA⟩ := exists_local_diagonal_triple_overlap_embedding_cocycle c b
  refine ⟨W, hb, r, hr, A, hA, fun y v hv i j => ?_⟩
  exact ((hA.2 y v hv).2.2 i j i).trans ((hA.2 y v hv).2.1 i)
