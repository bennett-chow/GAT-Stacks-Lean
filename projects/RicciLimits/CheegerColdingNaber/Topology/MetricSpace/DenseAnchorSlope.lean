/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Tactic

/-! Coarse pair slopes from pointwise bounds on a dense set of anchors. -/
noncomputable section
open Set Metric
open scoped NNReal ENNReal

/-- Pointwise slope control at a metric net transfers to all pairs separated
by a prescribed positive scale. The loss is explicit in the net mesh and the
sampling scale. No short-distance pair bound is assumed on the whole set. -/
theorem LipschitzWith.coarse_slope_of_dense_anchors
    {X : Type*} [PseudoMetricSpace X] {F : X → ℝ} {A K η σ : ℝ≥0}
    (hF : LipschitzWith A F) (hσ : 0 < σ) {T G : Set X}
    (hcover : IsCover η T G)
    (hanchor : ∀ w ∈ G, ∀ y ∈ T, |F w - F y| ≤ (K : ℝ) * dist w y) :
    ∀ x ∈ T, ∀ y ∈ T, (σ : ℝ) < dist x y →
      |F x - F y| ≤ ((K : ℝ) + ((A : ℝ) + K) * η / σ) * dist x y := by
  intro x hx y hy hxy
  obtain ⟨w, hw, hdist⟩ := hcover hx
  have hd : dist x w ≤ η := by
    change edist x w ≤ (η : ℝ≥0∞) at hdist
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal] at hdist
    exact (ENNReal.ofReal_le_ofReal_iff η.coe_nonneg).mp hdist
  have hf : |F x - F w| ≤ (A : ℝ) * dist x w := by
    simpa only [Real.dist_eq] using hF.dist_le_mul x w
  have ha := hanchor w hw y hy
  have ht : dist w y ≤ dist x w + dist x y := by
    simpa only [dist_comm w x] using dist_triangle w x y
  have herr : |F x - F y| ≤ (K : ℝ) * dist x y + ((A : ℝ) + K) * η := by
    have habs := abs_sub_le (F x) (F w) (F y)
    have hK := mul_le_mul_of_nonneg_left ht K.coe_nonneg
    have hA := mul_le_mul_of_nonneg_left hd A.coe_nonneg
    have hKη := mul_le_mul_of_nonneg_left hd K.coe_nonneg
    linarith
  have hσreal : (0 : ℝ) < σ := hσ
  have hquot : 0 ≤ ((A : ℝ) + K) * η / σ := by positivity
  have hm := mul_le_mul_of_nonneg_left hxy.le hquot
  rw [div_mul_cancel₀ _ hσreal.ne'] at hm
  nlinarith
