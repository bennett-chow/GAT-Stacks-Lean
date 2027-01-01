/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Transport of actual boundary agreement through a compact Hausdorff realization. -/
noncomputable section
open Set Metric
open scoped NNReal ENNReal

/-- Agreement on a compact target outside an inner radius gives quantitative
agreement near it, allowing both Hausdorff and basepoint errors. The radius
margin is explicit and the target points are selected by actual distance. -/
theorem LipschitzWith.abs_sub_le_hausdorffDist_of_agree_outside
    {Z : Type*} [PseudoMetricSpace Z] {F H : Z → ℝ} {A B : ℝ≥0}
    (hF : LipschitzWith A F) (hH : LipschitzWith B H)
    {S T : Set Z} (hS : IsCompact S) (hne : S.Nonempty)
    (hfin : hausdorffEDist T S ≠ ⊤) {O b x : Z} {r : ℝ} (hx : x ∈ T)
    (hag : ∀ z ∈ S, r ≤ dist O z → F z = H z)
    (hr : r + dist O b + hausdorffDist T S ≤ dist b x) :
    |F x - H x| ≤ ((A : ℝ) + B) * hausdorffDist T S := by
  obtain ⟨z, hz, hnear⟩ := hS.exists_infDist_eq_dist hne x
  have hd : dist x z ≤ hausdorffDist T S := by
    rw [← hnear]
    exact infDist_le_hausdorffDist_of_mem hx hfin
  have htri := dist_triangle4 b O z x
  rw [dist_comm b O, dist_comm z x] at htri
  have hzr : r ≤ dist O z := by linarith
  have heq := hag z hz hzr
  have hf : |F x - F z| ≤ (A : ℝ) * dist x z := by
    simpa only [Real.dist_eq] using hF.dist_le_mul x z
  have hh : |H z - H x| ≤ (B : ℝ) * dist x z := by
    simpa only [Real.dist_eq, dist_comm z x] using hH.dist_le_mul z x
  calc
    |F x - H x| ≤ |F x - F z| + |F z - H x| := abs_sub_le _ _ _
    _ = |F x - F z| + |H z - H x| := by rw [heq]
    _ ≤ (A : ℝ) * dist x z + (B : ℝ) * dist x z := add_le_add hf hh
    _ = ((A : ℝ) + B) * dist x z := by ring
    _ ≤ ((A : ℝ) + B) * hausdorffDist T S :=
      mul_le_mul_of_nonneg_left hd (by positivity)
