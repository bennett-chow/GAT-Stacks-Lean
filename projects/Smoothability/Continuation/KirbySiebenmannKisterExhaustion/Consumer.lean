import Continuation.KirbySiebenmannKisterExhaustion.All

/-! Each omitted fiber value stays omitted on the entire homotopy of the actual chart map. -/
noncomputable section
open Set Topology TopologicalSpace Smoothability IndexTheory.Donaldson
open scoped unitInterval
example {M : Type*} [TopologicalSpace M]
    (c : Fin 3 → TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (b : ↥(⨅ i, (c i).baseSet)) :
    ∃ W : Opens ↥(⨅ i, (c i).baseSet), b ∈ W ∧ ∃ r > 0,
      ∃ A : Fin 3 → Fin 3 → C(W, C(Model4, Model4)),
        TopologicalMicrobundleChart.RealizesTransitionsOn c (⨅ i, (c i).baseSet)
          (fun i => iInf_le _ i) W r A ∧ ∀ i j, ∃ H : C(W × I, C(Model4, Model4)),
          (∀ y, range (H (y, 1)) = range (A i j y)) ∧
            ∀ y z, z ∉ range (A i j y) → ∀ t, z ∉ range (H (y, t)) := by
  obtain ⟨W, hb, r, hr, A, hA, hpath⟩ := exists_local_diagonal_transition_exhaustions c b
  refine ⟨W, hb, r, hr, A, hA, fun i j => ?_⟩
  obtain ⟨H, _, hsub, hend, _⟩ := hpath i j
  exact ⟨H, hend, fun y z hz t h => hz ((hsub y t).2.2 h)⟩
