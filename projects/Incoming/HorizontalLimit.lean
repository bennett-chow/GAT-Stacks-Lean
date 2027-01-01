/-
Copyright (c) 2027 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing horizontal estimate.
-/
import HorizontalRecurrence

/-! # The horizontal lower bound survives convergence of values -/

noncomputable section

open Filter Metric Complex
open scoped ContDiff

namespace MMPCheck

/-- Uniform convergence on one closed disk preserves nonnegative Levi form
at its center. No derivatives of the sequence need converge. -/
theorem disk_limit_at_center {r : ℝ} {u : ℕ → ℂ → ℝ} {f : ℂ → ℝ}
    (hr : 0 < r) (hf : ContDiff ℝ ∞ f)
    (lim : TendstoUniformlyOn u f atTop (closedBall 0 r))
    (ev : ∀ᶠ N in atTop, ContDiff ℝ ∞ (u N) ∧
      ∀ z : ℂ, ‖z‖ < r → 0 ≤ diskLevi (u N) z) : 0 ≤ diskLevi f 0 := by
  by_contra! bad
  let δ := -diskLevi f 0 / 2
  have hd : 0 < δ := by unfold δ; linarith
  have less : diskLevi f 0 < -δ := by unfold δ; linarith
  obtain ⟨ε, he, small⟩ := Metric.mem_nhds_iff.mp
    ((continuous_diskLevi hf).continuousAt (gt_mem_nhds less))
  let b := min ε r
  have hb : 0 < b := lt_min he hr
  have br : b ≤ r := min_le_right _ _
  have cost : 0 < δ * b ^ 2 / 3 := by positivity
  obtain ⟨N, ⟨hu, bound⟩, close⟩ :=
    (ev.and (Metric.tendstoUniformlyOn_iff.mp lim _ cost)).exists
  let Q := fun z : ℂ => -δ * ‖z‖ ^ 2
  have smoothQ : ContDiff ℝ ∞ Q :=
    contDiff_const.mul (ContDiff.norm_sq (𝕜 := ℝ) contDiff_id)
  let v := fun z => u N z + -f z + Q z
  have cv : Continuous v := (hu.add hf.neg |>.add smoothQ).continuous
  have center : (0 : ℂ) ∈ closedBall 0 b := mem_closedBall_self hb.le
  obtain ⟨z, hz, high⟩ := (isCompact_closedBall (0 : ℂ) b).exists_isMaxOn
    ⟨0, center⟩ cv.continuousOn
  obtain lt | eq := (mem_closedBall_zero_iff.mp hz).lt_or_eq
  · have strict : diskLevi f z < -δ :=
      small (mem_ball_zero_iff.mpr (lt.trans_le (min_le_left _ _)))
    have hm := high.isLocalMax (closedBall_mem_nhds_of_mem (mem_ball_zero_iff.mpr lt))
    have lap := diskLevi_nonpos hm cv
    unfold v at lap
    rw [diskLevi_add (hu.add hf.neg) smoothQ, diskLevi_add hu hf.neg,
      diskLevi_neg hf] at lap
    unfold Q at lap
    rw [diskLevi_norm_sq] at lap
    linarith [bound z (lt.trans_le br)]
  · have near := close 0 (mem_closedBall_self hr.le)
    have far := close z (mem_closedBall_zero_iff.mpr (eq.le.trans br))
    rw [Real.dist_eq, abs_lt] at near far
    have peak : v 0 ≤ v z := high center
    simp only [v, Q, eq, norm_zero, zero_pow (by norm_num : 2 ≠ 0)] at peak
    linarith

/-- At a fixed positive time, pass from the mesh to the physical metric
using a local potential for its difference with the marked form. -/
theorem horizontal_limit (X : Type*) [TopologicalSpace X] : HorizontalLimit X := by
  intro n a C t hn ha hc ht small r x σ g u f hr hf center lim ev
  suffices 0 ≤ diskLevi f 0 by rw [center] at this; exact sub_nonneg.mp this
  apply disk_limit_at_center hr hf lim
  filter_upwards [ev, eventually_gt_atTop 0] with N data hN
  obtain ⟨hu, S, B, G, nodes, form⟩ := data
  have hreal : 0 < (N : ℝ) := by exact_mod_cast hN
  have eq : (N : ℝ) * (t / N) = t := by field_simp
  have mesh := horizontal_recurrence X n N a C (t / N) S B hn hN ha hc
    (div_pos ht hreal) (by rwa [eq]) nodes
  refine ⟨hu, fun z hz => ?_⟩
  obtain ⟨hg, hσ, hlevi⟩ := form z hz
  rw [hlevi, sub_nonneg]
  simpa only [eq] using mesh.2 (x z) (σ z) (G z) hg hσ

end MMPCheck
