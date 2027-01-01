/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Topology.MetricSpace.CoarseLipschitzExtension
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! Finite-scale local extensions transported through an actual Hausdorff realization. -/
noncomputable section
open Set Metric
open scoped NNReal ENNReal

/-- Finite-scale target slope control on a buffered region constructs a local
extension whose source error is bounded by the sum of the sampling scale and
the actual Hausdorff distance. Slopes below the sampling scale are unrestricted. -/
theorem LipschitzWith.exists_local_coarse_hausdorff_extension
    {Z : Type*} [MetricSpace Z] {H : Z → ℝ} {A K ε : ℝ≥0}
    (hH : LipschitzWith A H) (hε : 0 < ε) {S T : Set Z}
    (hS : IsCompact S) (hne : S.Nonempty) (hfin : hausdorffEDist T S ≠ ⊤)
    (z : Z) {r R : ℝ} (hmargin : r + hausdorffDist T S ≤ R)
    (hcoarse : ∀ x ∈ S ∩ closedBall z R, ∀ y ∈ S ∩ closedBall z R,
      (ε : ℝ) < dist x y → |H x - H y| ≤ (K : ℝ) * dist x y) :
    ∃ F : Z → ℝ, LipschitzWith K F ∧
      (∀ x ∈ S ∩ closedBall z R, |F x - H x| ≤ ((A : ℝ) + K) * ε) ∧
      ∀ x ∈ T ∩ closedBall z r,
        |F x - H x| ≤ ((A : ℝ) + K) * (ε + hausdorffDist T S) := by
  obtain ⟨N, F, _, _, _, _, hF, _, hclose⟩ := hH.exists_coarse_lipschitz_extension
    (hS.inter_right isClosed_closedBall).totallyBounded hε hcoarse
  refine ⟨F, hF, hclose, ?_⟩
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
  have hmiddle := hclose w ⟨hw, hwR⟩
  have htri1 := abs_sub_le (F x) (F w) (H x)
  have htri2 := abs_sub_le (F w) (H w) (H x)
  have hlast := mul_le_mul_of_nonneg_left hd (show 0 ≤ (A : ℝ) + K by positivity)
  nlinarith
