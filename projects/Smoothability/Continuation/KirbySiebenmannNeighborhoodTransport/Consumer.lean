import Continuation.KirbySiebenmannNeighborhoodTransport.All

/-! One supported update of the actual source chart transports a whole family of older charts. -/
noncomputable section
open Set Topology TopologicalSpace Smoothability IndexTheory.Donaldson

example {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace Model4 M]
    (c d : TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (U : Opens M)
    (hc : U ≤ c.baseSet) (hd : U ≤ d.baseSet) (y : U) (P : Opens U) (hy : y ∈ P)
    (a : Fin 2 → TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M))) (ha : ∀ i, (a i).FillsOverBase c.totalSet) :
    ∃ T : Opens (M × M), ∃ H : c.totalSet ≃ₜ T, (∀ z, (H z).val.1 = z.val.1) ∧
      (∀ v : M, (y.val, v) ∈ T ↔ (y.val, v) ∈ d.chart.source) ∧
      ∃ a' : Fin 2 → TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
        (topologicalDiagonalProjection (M := M)), ∀ i, (a' i).baseSet = (a i).baseSet ∧
          (a' i).FillsOverBase T ∧ ∀ (w : (a i).baseSet) v,
            ∃ z : c.totalSet, z.val = (a i).chart.symm (w.val, v) ∧
              (a' i).chart.symm (w.val, v) = (H z).val := by
  classical
  have hfill : c.FillsOverBase c.totalSet :=
    (inter_eq_left.mpr fun z hz => c.projection_mem_base_of_source hz).symm
  obtain ⟨_, _, _, V, hV, T, H, hp, _, _, hnew, hcharts⟩ :=
    exists_retarget_diagonal_neighborhood c.totalSet c d hfill U hc hd ⊥ ∅ isCompact_empty
      (empty_subset _) (fun _ h => h.elim) P {y} isCompact_singleton (singleton_subset_iff.mpr hy)
  choose a' hb hf he using fun i => hcharts (a i) (ha i)
  exact ⟨T, H, hp, hnew y (hV (Or.inl (mem_singleton y))), a', fun i => ⟨hb i, hf i, he i⟩⟩
