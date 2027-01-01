import Continuation.KirbySiebenmannSmoothReduction.All

/-! Stabilizing the transported linear atlas leaves the added coordinates fixed. -/
noncomputable section
open Bundle Manifold Set Topology TopologicalSpace Smoothability IndexTheory.Donaldson
open scoped Manifold ContDiff
local notation "I₄" => 𝓘(ℝ, Model4)

example {M V : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace Model4 M]
    [IsManifold I₄ ∞ M] [NormedAddCommGroup V] [NormedSpace ℝ V] (N : Opens (M × M))
    (hN : IsDiagonalBundleNeighborhoodOn N ⊤) :
    ∃ a : M → TopologicalMicrobundleChart Model4 (topologicalDiagonalSection (M := M))
      (topologicalDiagonalProjection (M := M)), (∀ p, (a p).FillsOverBase N) ∧
        (∀ p, (a p).baseSet = (diagonalTangentChart I₄ p).baseSet) ∧
        ∀ p q x : M, x ∈ (a p).baseSet → x ∈ (a q).baseSet → ∀ v : Model4 × V,
          ((a q).stabilize V).chart (((a p).stabilize V).chart.symm (x, v)) =
            (x, stableDiagonalLinearChange I₄ V p q x v) := by
  obtain ⟨a, hb, hf, ht⟩ := exists_smooth_diagonal_linear_atlas N hN
  refine ⟨a, hf, hb, fun p q x hp hq v => ?_⟩
  rw [TopologicalMicrobundleChart.stabilize_symm_apply, TopologicalMicrobundleChart.stabilize_apply]
  dsimp only
  rw [ht p q x hp hq v.1]
  rfl
