/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.Lipschitz

/-! Quantitative extensions from buffered target neighborhoods. -/
noncomputable section
open Set Metric
open scoped NNReal ENNReal

/-- Extend a target function using its smaller Lipschitz constant on a buffered
region. Every nearby source point in the inner region has approximation error
controlled by the actual Hausdorff distance. No nonemptiness of the buffered
intersection is assumed: nearest target points supply it when needed. -/
theorem LipschitzOnWith.exists_local_hausdorff_extension
    {Z : Type*} [PseudoMetricSpace Z] {H : Z → ℝ} {A K : ℝ≥0}
    (hH : LipschitzWith A H) {S T : Set Z}
    (hS : IsCompact S) (hne : S.Nonempty) (hfin : hausdorffEDist T S ≠ ⊤)
    (z : Z) {r R : ℝ} (hmargin : r + hausdorffDist T S ≤ R)
    (hlocal : LipschitzOnWith K H (S ∩ closedBall z R)) :
    ∃ F : Z → ℝ, LipschitzWith K F ∧ EqOn F H (S ∩ closedBall z R) ∧
      ∀ x ∈ T ∩ closedBall z r,
        |F x - H x| ≤ ((A : ℝ) + K) * hausdorffDist T S := by
  obtain ⟨F, hF, heq⟩ := hlocal.extend_real
  refine ⟨F, hF, heq.symm, ?_⟩
  intro x hx
  obtain ⟨w, hw, hnear⟩ := hS.exists_infDist_eq_dist hne x
  have hd : dist x w ≤ hausdorffDist T S := by
    rw [← hnear]
    exact infDist_le_hausdorffDist_of_mem hx.1 hfin
  have hwR : w ∈ closedBall z R := by
    have hxz : dist x z ≤ r := hx.2
    have htri := dist_triangle w x z
    rw [dist_comm w x] at htri
    change dist w z ≤ R
    linarith
  have hfw : |F x - F w| ≤ (K : ℝ) * dist x w := by
    simpa only [Real.dist_eq] using hF.dist_le_mul x w
  have hhw : |H w - H x| ≤ (A : ℝ) * dist x w := by
    simpa only [Real.dist_eq, dist_comm w x] using hH.dist_le_mul w x
  calc
    |F x - H x| ≤ |F x - F w| + |F w - H x| := abs_sub_le _ _ _
    _ = |F x - F w| + |H w - H x| := by rw [← heq ⟨hw, hwR⟩]
    _ ≤ (K : ℝ) * dist x w + (A : ℝ) * dist x w := add_le_add hfw hhw
    _ = ((A : ℝ) + K) * dist x w := by ring
    _ ≤ ((A : ℝ) + K) * hausdorffDist T S :=
      mul_le_mul_of_nonneg_left hd (by positivity)
