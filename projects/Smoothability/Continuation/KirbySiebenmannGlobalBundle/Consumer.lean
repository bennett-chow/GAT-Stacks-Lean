import Continuation.KirbySiebenmannGlobalBundle.All

/-! The global original neighborhood has an actual atlas with full-fiber group-valued cocycles. -/
noncomputable section
open Set Topology TopologicalSpace Smoothability IndexTheory.Donaldson

example {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace Model4 M] :
    ∃ N : Opens (M × M), (∀ y : M, (y, y) ∈ N) ∧
      ∃ a : M → TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
        (topologicalDiagonalProjection (M := M)), (∀ y, y ∈ (a y).baseSet) ∧
        (∀ y, (a y).chart.source = (N : Set (M × M)) ∩ Prod.fst ⁻¹' ((a y).baseSet : Set M)) ∧
        ∀ (i j k : M) (U : Opens M), U ≤ (a i).baseSet → U ≤ (a j).baseSet → U ≤ (a k).baseSet →
          ∃ P Q R : TopologicalHomeomorphismFamily U Model4,
            (∀ (y : U) v, P.homeomorph (y, v) =
              (y, ((a j).chart ((a i).chart.symm (y.val, v))).2)) ∧
            (∀ (y : U) v, Q.homeomorph (y, v) =
              (y, ((a k).chart ((a j).chart.symm (y.val, v))).2)) ∧
            (∀ (y : U) v, R.homeomorph (y, v) =
              (y, ((a k).chart ((a i).chart.symm (y.val, v))).2)) ∧
            Q * P = R := by
  classical
  obtain ⟨N, hdiag, h⟩ := exists_diagonal_full_fiber_bundle_neighborhood (M := M)
  choose a hbase hsrc using h
  refine ⟨N, hdiag, a, hbase, hsrc, fun i j k U hi hj hk => ?_⟩
  have hf (p : M) : (a p).FillsOverBase N := hsrc p
  exact ⟨TopologicalMicrobundleChart.fullTransitionFamily N (a i) (a j) (hf i) (hf j) U hi hj,
    TopologicalMicrobundleChart.fullTransitionFamily N (a j) (a k) (hf j) (hf k) U hj hk,
    TopologicalMicrobundleChart.fullTransitionFamily N (a i) (a k) (hf i) (hf k) U hi hk,
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    TopologicalMicrobundleChart.fullTransitionFamily_cocycle N (a i) (a j) (a k)
      (hf i) (hf j) (hf k) U hi hj hk⟩
