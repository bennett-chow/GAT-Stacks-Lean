/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import HarmonicMaps.Geometry.Reifenberg.Squash

/-!
# Quantitative identity regions for stopped transitions

The actual cutoff support lies within four thousandths of the stage scale of
admissible centers in the unit ball. A positive stopping scale therefore gives
an explicit ball disjoint from all sufficiently fine cutoff supports. The
corresponding stopped transitions are exactly the identity there.

This is an ambient identity statement. Exact preservation of image sets still
requires an independent no-inflow argument.
-/
open Set Metric
open scoped NNReal

namespace Reifenberg.CutoffData
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {c : E → ℝ} {M₁ M₂ : ℝ≥0} (d : CutoffData c M₁ M₂)

/-- Once the stage scale is at most one quarter of the stopping scale at `x`,
the ball of radius `c x / 20` misses the actual closed cutoff support. Only the
stopping function's Lipschitz bound on the original unit ball is needed. -/
theorem disjoint_ball_tsupport_cutoff_of_scale_le
    (hL : LipschitzOnWith 10 c (ball (0 : E) 1)) (n : ℕ)
    {x : E} (hx : x ∈ ball (0 : E) 1)
    (hscale : 2 * (1 / 1000 : ℝ) ^ n ≤ c x / 4) :
    Disjoint (ball x (c x / 20)) (tsupport (d.cutoff n)) := by
  apply Set.disjoint_left.mpr
  intro z hz hzs
  have hs := d.cutoff_support n hzs
  simp only [mem_iUnion, mem_inter_iff, mem_ofPred_eq] at hs
  obtain ⟨b, ⟨hb, hcb⟩, hzb⟩ := hs
  let t : ℝ := 2 * (1 / 1000 : ℝ) ^ n
  have ht : 0 < t := by dsimp [t]; positivity
  change t ≤ c x / 4 at hscale
  change c b ≤ t at hcb
  have hzbd : dist z b ≤ 4 * (t / 1000) := hzb
  have hxzd : dist x z < c x / 20 := by
    simpa only [mem_ball, dist_comm] using hz
  have habs : |c x - c b| ≤ 10 * dist x b := by
    simpa only [Real.dist_eq, NNReal.coe_ofNat] using hL.dist_le_mul x hx b hb
  have hdiff : c x - c b ≤ 10 * dist x b := (le_abs_self _).trans habs
  have htriangle := dist_triangle x z b
  linarith

variable [FiniteDimensional ℝ E] {k : ℕ} {δ : ℝ≥0}
  {L : E → ℝ → AffineSubspace ℝ E}

/-- The actual stopped transition is the identity throughout a quantitative
neighborhood of a point whose stopping scale exceeds the stage scale. -/
theorem squash_eqOn_id_of_scale_le
    (hF : IsReifenbergSubspaceFamily k δ c L) (n : ℕ)
    {x : E} (hx : x ∈ ball (0 : E) 1)
    (hscale : 2 * (1 / 1000 : ℝ) ^ n ≤ c x / 4) :
    EqOn (d.squash hF n) id (ball x (c x / 20)) := by
  have hd := d.disjoint_ball_tsupport_cutoff_of_scale_le hF.cutoff_lipschitz n hx hscale
  intro z hz
  apply d.squash_eq_self_of_cutoff_eq_zero hF n
  apply image_eq_zero_of_notMem_tsupport
  exact fun hzs => Set.disjoint_left.mp hd hz hzs

/-- The same ambient ball is fixed by every later stopped transition. No
displacement bound or assumption about any image set occurs here. -/
theorem squash_eqOn_id_of_le_stage
    (hF : IsReifenbergSubspaceFamily k δ c L) {n m : ℕ} (hnm : n ≤ m)
    {x : E} (hx : x ∈ ball (0 : E) 1)
    (hscale : 2 * (1 / 1000 : ℝ) ^ n ≤ c x / 4) :
    EqOn (d.squash hF m) id (ball x (c x / 20)) := by
  apply d.squash_eqOn_id_of_scale_le hF m hx
  apply le_trans _ hscale
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 1000)
      (by norm_num : (1 / 1000 : ℝ) ≤ 1) hnm) (by norm_num)

end Reifenberg.CutoffData
