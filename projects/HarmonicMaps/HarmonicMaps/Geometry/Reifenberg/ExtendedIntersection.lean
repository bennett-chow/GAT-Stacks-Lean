/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.ExtendedFamily

/-!
# Extended planes near a finer admissible stopping scale

The extended query may have radius up to 1000 times the base scale. Original
coherence compares it to a plane just above the original stopping cutoff,
giving an intersection at radius (1.01 + δ) times the finer scale. This is
an offset bound, not an assertion that an admissible center lies on the plane.
-/
open Set Metric
open scoped NNReal
noncomputable section
namespace IsReifenbergSubspaceFamily
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ} {δ : ℝ≥0} {c σ : E → ℝ} {L : E → ℝ → AffineSubspace ℝ E}
  (hF : IsReifenbergSubspaceFamily k δ c L)
include hF

private theorem source_intersects_near_cutoff {x y : E} {r s : ℝ}
    (hx : x ∈ ball (0 : E) 1) (hr : 0 < r) (hcr : c x ≤ r) (hr2 : r ≤ 2)
    (hy : y ∈ ball x ((10 : ℝ) ^ 13 * r) ∩ ball 0 1)
    (hslo : max (c y) (r / (10 : ℝ) ^ 13) < s)
    (hshi : s < min ((10 : ℝ) ^ 13 * r) 2) :
    ((L y s : Set E) ∩ ball x (((101 / 100 : ℝ) + (δ : ℝ)) * r)).Nonempty := by
  let s₀ := min ((101 / 100 : ℝ) * r) ((c x + 2) / 2)
  have hc := hF.cutoff_bounds x hx
  have hcs : c x < s₀ := by
    dsimp only [s₀]
    apply lt_min <;> linarith [hc.2]
  have hs0 : 0 < s₀ := hc.1.trans_lt hcs
  have hs2 : s₀ < 2 := (min_le_right _ _).trans_lt (by linarith [hc.2])
  have hsbase : r / (10 : ℝ) ^ 13 < s₀ := by
    dsimp only [s₀]
    apply lt_min <;> norm_num <;> linarith [hc.1]
  have hsr : s₀ ≤ (101 / 100 : ℝ) * r := min_le_left _ _
  have hswin : s₀ < (10 : ℝ) ^ 13 * r := by norm_num; linarith
  have hxwin : x ∈ ball x ((10 : ℝ) ^ 13 * r) ∩ ball 0 1 :=
    ⟨mem_ball_self (by positivity), hx⟩
  have hH := hF.coherent x hx r hr hcr x hxwin y hy s₀ s
    (max_lt hcs hsbase) (lt_min hswin hs2) hslo hshi
  obtain ⟨z, hz, hzs⟩ := hF.intersects x hx s₀ hs0 hcs.le hs2.le
  have hS : (((L x s₀ : Set E) ∩ ball x ((10 : ℝ) ^ 13 * r)) ∩
      ball x ((101 / 100 : ℝ) * r)).Nonempty :=
    ⟨z, ⟨hz, ball_subset_ball hswin.le hzs⟩, ball_subset_ball hsr hzs⟩
  obtain ⟨w, hw, hwr⟩ := nonempty_inter_ball_of_hausdorffEDist_le
    (mul_nonneg δ.coe_nonneg hr.le) hS hH
  refine ⟨w, hw.1, ?_⟩
  have he : (101 / 100 : ℝ) * r + (δ : ℝ) * r =
      ((101 / 100 : ℝ) + (δ : ℝ)) * r := by ring
  rwa [he] at hwr

/-- A coarse extended query stays within (1.01 + δ) times any finer admissible
original cutoff scale, provided their ratio is at most 1000. Both the chosen
source and seed branches are compared using the original coherence hypothesis. -/
theorem extendedPlane_intersects_near_cutoff
    (hcenter : ∀ x, σ x < 2000 → ∃ y ∈ ball (0 : E) 1,
      c y ≤ σ x ∧ dist x y ≤ σ x / 250)
    {x : E} {r R : ℝ} (hx : x ∈ ball (0 : E) 1)
    (hr : 0 < r) (hcr : c x ≤ r) (hr2 : r ≤ 2)
    (hrR : r ≤ R) (hRr : R ≤ 1000 * r) (hσR : σ x ≤ R) :
    ((Reifenberg.extendedPlane c L σ x R : Set E) ∩
      ball x (((101 / 100 : ℝ) + (δ : ℝ)) * r)).Nonempty := by
  by_cases hsmall : R < 1 / 1000
  · obtain ⟨y, hy, hcy, hxy, he⟩ :=
      Reifenberg.extendedPlane_eq_source L hcenter hσR hsmall
    rw [he]
    apply hF.source_intersects_near_cutoff hx hr hcr hr2
    · refine ⟨?_, hy⟩
      change dist y x < (10 : ℝ) ^ 13 * r
      rw [dist_comm]
      norm_num
      linarith
    · apply max_lt <;> norm_num <;> linarith
    · apply lt_min <;> norm_num <;> linarith
  · rw [Reifenberg.extendedPlane_eq_seed c L σ x (le_of_not_gt hsmall)]
    obtain ⟨hs1, hcs, hs2, _⟩ := hF.seed_scale_properties
    have hR : 1 / 1000 ≤ R := le_of_not_gt hsmall
    have hwindow : 2 < (10 : ℝ) ^ 13 * r := by norm_num; linarith
    apply hF.source_intersects_near_cutoff hx hr hcr hr2
    · refine ⟨?_, mem_ball_self (by norm_num)⟩
      change dist (0 : E) x < (10 : ℝ) ^ 13 * r
      rw [dist_comm]
      exact (show dist x 0 < 1 from hx).trans (by linarith)
    · apply max_lt hcs
      norm_num
      linarith
    · exact lt_min (hs2.trans hwindow) hs2

end IsReifenbergSubspaceFamily
