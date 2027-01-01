import Continuation.KirbySiebenmannKisterSupported.Image

/-! The compact core can be a prescribed point of the actual chart overlap. -/
noncomputable section
open Set Topology TopologicalSpace Smoothability IndexTheory.Donaldson

example {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Model4 M]
    (c : Fin 3 → TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (b : ↥(⨅ i, (c i).baseSet)) :
    ∃ W : Opens ↥(⨅ i, (c i).baseSet), ∃ hb : b ∈ W, ∃ r > 0,
      ∃ A : Fin 3 → Fin 3 → C(W, C(Model4, Model4)),
        TopologicalMicrobundleChart.RealizesTransitionsOn c (⨅ i, (c i).baseSet)
          (fun i => iInf_le _ i) W r A ∧ ∀ U : Opens W, (⟨b, hb⟩ : W) ∈ U →
          ∃ V : Opens W, (⟨b, hb⟩ : W) ∈ V ∧ (V : Set W) ⊆ U ∧
            ∀ i j, ∃ q : C(W × Model4, M × M), IsOpenEmbedding q ∧
              (∀ y v, (q (y, v)).1 = y.val.val) ∧ (∀ y, q (y, 0) = (y.val.val, y.val.val)) ∧
              (∀ y ∉ U, ∀ v, ‖v‖ ≤ r → q (y, v) = (c i).chart.symm (y.val.val, v)) ∧
              ∀ y ∈ V, range (fun v => q (y, v)) =
                range (fun v => (c j).chart.symm (y.val.val, v)) := by
  obtain ⟨W, hb, r, hr, A, hA, hall⟩ := exists_local_diagonal_supported_total_images c b
  refine ⟨W, hb, r, hr, A, hA, fun U hU => ?_⟩
  let y : W := ⟨b, hb⟩
  obtain ⟨V, hV, hVU, hq⟩ := hall U {y} isCompact_singleton (singleton_subset_iff.mpr hU)
  refine ⟨V, hV (mem_singleton y), hVU, fun i j => ?_⟩
  obtain ⟨q, h, hp, hz, _, hext, hcore⟩ := hq i j
  exact ⟨q, h, hp, hz, hext, fun p hmem => hcore p (Or.inl hmem)⟩
