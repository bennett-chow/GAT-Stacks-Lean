/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Controlled extension from a compact subset, using its actual distance. -/
noncomputable section
open Set Metric
open scoped NNReal

/-- A Lipschitz function on a compact set extends with its local constant.
If the original ambient function has constant A, the two functions differ by
at most (A+K) times the actual distance to that compact set. -/
theorem LipschitzOnWith.exists_extension_abs_sub_le_infDist
    {Z : Type*} [PseudoMetricSpace Z] {F : Z → ℝ} {A K : ℝ≥0} {S : Set Z}
    (hF : LipschitzWith A F) (hS : IsCompact S) (hne : S.Nonempty)
    (hFS : LipschitzOnWith K F S) :
    ∃ G : Z → ℝ, LipschitzWith K G ∧ EqOn G F S ∧
      ∀ z, |G z - F z| ≤ ((A : ℝ) + K) * infDist z S := by
  obtain ⟨G, hG, heq⟩ := hFS.extend_real
  refine ⟨G, hG, heq.symm, ?_⟩
  intro z
  obtain ⟨w, hw, hdist⟩ := hS.exists_infDist_eq_dist hne z
  have hgw : |G z - G w| ≤ (K : ℝ) * dist z w := by
    simpa only [Real.dist_eq] using hG.dist_le_mul z w
  have hfw : |F w - F z| ≤ (A : ℝ) * dist z w := by
    simpa only [Real.dist_eq, dist_comm w z] using hF.dist_le_mul w z
  calc
    |G z - F z| ≤ |G z - G w| + |G w - F z| := abs_sub_le _ _ _
    _ = |G z - G w| + |F w - F z| := by rw [← heq hw]
    _ ≤ (K : ℝ) * dist z w + (A : ℝ) * dist z w := add_le_add hgw hfw
    _ = ((A : ℝ) + K) * infDist z S := by rw [hdist]; ring
