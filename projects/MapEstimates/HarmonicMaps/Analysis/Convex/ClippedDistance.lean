/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

/-!
# Distances to convex sets clipped by a ball

An inner point prevents the clipping boundary from destroying distance bounds.
The construction moves a candidate point toward the inner point, retaining
membership in the convex set and controlling the added distance.
-/
open Set Metric
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If a convex set meets the closed half ball, a point in the full open ball
can be approximated inside the clipped set with at most four times the error
of any candidate in the uncut set. -/
theorem Convex.exists_mem_inter_ball_dist_le {C : Set E} (hC : Convex ℝ C)
    {x b z q : E} {R : ℝ} (hR : 0 < R)
    (hb : b ∈ C ∩ closedBall x (R / 2)) (hz : z ∈ ball x R) (hq : q ∈ C) :
    ∃ w ∈ C ∩ ball x R, dist z w ≤ 4 * dist z q := by
  let e := dist z q
  let t := e / (R / 2 + e)
  have he : 0 ≤ e := dist_nonneg
  have hd : 0 < R / 2 + e := by positivity
  have ht0 : 0 ≤ t := div_nonneg he hd.le
  have ht1 : t < 1 := (div_lt_one hd).mpr (by linarith)
  have htd : t * (R / 2 + e) = e := div_mul_cancel₀ e hd.ne'
  let w := (1 - t) • q + t • b
  have hwb : w ∈ ball x R := by
    have hid : w - x = (1 - t) • (q - x) + t • (b - x) := by dsimp [w]; module
    have hqx : dist q x < R + e := by
      have htri := dist_triangle q z x
      have hzx : dist z x < R := hz
      dsimp [e]
      rw [dist_comm q z] at htri
      linarith
    have hb' : dist b x ≤ R / 2 := hb.2
    rw [mem_ball, dist_eq_norm, hid]
    calc
      _ ≤ ‖(1 - t) • (q - x)‖ + ‖t • (b - x)‖ := norm_add_le _ _
      _ = (1 - t) * dist q x + t * dist b x := by
        simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0,
          abs_of_pos (sub_pos.mpr ht1), dist_eq_norm]
      _ < (1 - t) * (R + e) + t * (R / 2) :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hqx (sub_pos.mpr ht1))
          (mul_le_mul_of_nonneg_left hb' ht0)
      _ = R := by nlinarith [htd]
  have hqw : dist q w = t * dist q b := by
    have hid : q - w = t • (q - b) := by dsimp [w]; module
    rw [dist_eq_norm, hid, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0, dist_eq_norm]
  have hqb : dist q b ≤ e + 3 * R / 2 := by
    have h₁ := dist_triangle q z b
    have h₂ := dist_triangle z x b
    have hz' : dist z x < R := hz
    have hb' : dist b x ≤ R / 2 := hb.2
    rw [dist_comm x b] at h₂
    rw [dist_comm q z] at h₁
    dsimp [e]
    linarith
  refine ⟨w, ⟨hC hq hb.1 (sub_nonneg.mpr ht1.le) ht0 (by ring), hwb⟩, ?_⟩
  calc
    dist z w ≤ dist z q + dist q w := dist_triangle _ _ _
    _ = e + t * dist q b := by rw [hqw]
    _ ≤ e + t * (e + 3 * R / 2) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hqb ht0)
    _ ≤ 4 * e := by nlinarith [htd, mul_nonneg ht0 he]
