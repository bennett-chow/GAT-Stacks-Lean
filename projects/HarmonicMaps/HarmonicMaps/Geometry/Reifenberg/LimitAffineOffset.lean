/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.LimitApproximation
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Distance from the actual limit center to its assigned plane

The same-ball bilateral estimate implies the affine offset bound. The physical
coordinate adapter dilates the actual limit, cutoff and assigned planes together.

Source: Chow--Jiang--Naber, working v48, Chapter9.tex, positive-symmetry
proof following `e:annular_decomp:affine_center_score`.
-/

open MeasureTheory Set Filter Metric
open scoped ENNReal NNReal Pointwise
noncomputable section

namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Actual strict-scale limit approximation controls the distance of its center
to the original assigned plane. This is only a consequence of the checked
bilateral approximation; no new plane or limit range is introduced. -/
theorem infDist_range_limitMap_plane_le
    {c : E → ℝ} {M₁ M₂ : ℝ≥0} (D : CutoffData c M₁ M₂)
    {k : ℕ} {Δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
    (hF : IsReifenbergSubspaceFamily k Δ c L)
    (hsmall : graphBound M₁ M₂ * Δ ≤ 1 / 100000) {x : E} {r : ℝ}
    (hx : x ∈ range (D.limitMap hF) ∩ ball (0 : E) 1)
    (hcr : c x < r) (hr2 : r < 2) :
    infDist x (L x r : Set E) ≤
      (33000 * (graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) * r := by
  have hr : 0 < r := (hF.cutoff_bounds x hx.2).1.trans_lt hcr
  have hh := D.hausdorffEDist_range_limitMap_inter_ball_le hF hsmall hx hcr hr2
  have hi : infEDist x (L x r : Set E) ≤
      ENNReal.ofReal ((33000 * (graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) * r) :=
    (infEDist_anti (inter_subset_left :
      (L x r : Set E) ∩ ball x r ⊆ (L x r : Set E))).trans
        ((infEDist_le_hausdorffEDist_of_mem
          (show x ∈ range (D.limitMap hF) ∩ ball x r from ⟨hx.1, mem_ball_self hr⟩)).trans hh)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hi).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- The same actual limit and assigned physical planes retain the relative
plane-offset estimate after the factor-two geometric normalization. -/
theorem infDist_physical_plane_le_of_mem_normalized_limit
    {c : E → ℝ} {M₁ M₂ : ℝ≥0}
    (D : CutoffData (fun x => c ((2 : ℝ) • x) / 2) M₁ M₂)
    {k : ℕ} {Δ : ℝ≥0} {L : E → ℝ → AffineSubspace ℝ E}
    (hF : IsReifenbergSubspaceFamily k Δ (fun x => c ((2 : ℝ) • x) / 2)
      (fun x r => (L ((2 : ℝ) • x) (2 * r)).map
        (AffineMap.homothety (0 : E) (1 / 2))))
    (hsmall : graphBound M₁ M₂ * Δ ≤ 1 / 100000) {x : E} {r : ℝ}
    (hx : (1 / 2 : ℝ) • x ∈ range (D.limitMap hF))
    (hx2 : x ∈ ball (0 : E) 2) (hcr : c x < r) (hr4 : r < 4) :
    infDist x (L x r : Set E) ≤
      (33000 * (graphBound M₁ M₂ : ℝ) + 4) * (Δ : ℝ) * r := by
  have hx1 : (1 / 2 : ℝ) • x ∈ ball (0 : E) 1 := by
    rw [mem_ball, dist_zero_right, norm_smul]
    norm_num only [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hh : ‖x‖ < 2 := by simpa only [mem_ball, dist_zero_right] using hx2
    linarith only [hh]
  have hcenter : (2 : ℝ) • ((1 / 2 : ℝ) • x) = x := by
    simp [smul_smul]
  have hscale : 2 * (r / 2) = r := by ring
  have hbound := D.infDist_range_limitMap_plane_le hF hsmall ⟨hx, hx1⟩
    (r := r / 2) (by simpa only [hcenter] using
      (div_lt_div_of_pos_right hcr (by norm_num : (0 : ℝ) < 2))) (by linarith only [hr4])
  rw [hcenter, hscale] at hbound
  have hset : ((L x r).map (AffineMap.homothety (0 : E) (1 / 2)) : Set E) =
      (1 / 2 : ℝ) • (L x r : Set E) := by
    ext y
    change (∃ z ∈ (L x r : Set E),
      AffineMap.homothety (0 : E) (1 / 2) z = y) ↔ _
    simp only [AffineMap.homothety_apply, vsub_eq_sub, sub_zero,
      vadd_eq_add, add_zero, Set.mem_smul_set]
  rw [hset, infDist_smul₀ (by norm_num : (1 / 2 : ℝ) ≠ 0)] at hbound
  norm_num only [Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hbound
  linarith only [hbound]

end Reifenberg.CutoffData
