/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ComparisonClock
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Uniform control of the rescaled clocks -/

open Filter Set
open scoped Topology

namespace Real

/-- Choose a small stretch independently of the grid. The bound on
the time shift is uniform in both endpoints and does not use a lower
bound for their separation. -/
theorem exists_small_time_stretch (σ M : ℝ) (n : ℕ) {B η δ : ℝ}
    (sign : σ = 1 ∨ σ = -1) (he : 0 < η) (hd : 0 < δ) :
    ∃ d c : ℝ, 0 < d ∧ 0 < c ∧ c ≤ 2 ∧ d = σ * (c - 1) ∧
      d * M ≤ η ∧ σ * (2 * n * log c) ≤ η ∧
      ∀ a t : ℝ, 0 ≤ a → a ≤ t → t ≤ B → |comparisonTime a c t - t| < δ := by
  let f : ℝ → ℝ := fun d => 1 + σ * d
  have lim : Tendsto f (𝓝[>] 0) (𝓝 1) := by
    simpa [f] using ((show Continuous f by unfold f; fun_prop).continuousAt
      (x := 0)).continuousWithinAt (s := Ioi 0) |>.tendsto
  have hl : Tendsto (fun d => σ * (2 * n * log (f d))) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((lim.log one_ne_zero).const_mul (2 * n : ℝ)).const_mul σ
  have hm : Tendsto (fun d : ℝ => d * M) (𝓝[>] 0) (𝓝 0) := by
    simpa using (show Tendsto (fun d : ℝ => d) (𝓝[>] 0) (𝓝 0) from
      (tendsto_id (α := ℝ)).mono_left nhdsWithin_le_nhds).mul_const M
  have hs : Tendsto (fun d => B * |1 / f d - 1|) (𝓝[>] 0) (𝓝 0) := by
    simpa using
      ((((tendsto_const_nhds (x := (1 : ℝ))).div lim one_ne_zero).sub_const 1).abs.const_mul B)
  have good : ∀ᶠ d in 𝓝[>] (0 : ℝ), 0 < d ∧ 0 < f d ∧ f d ≤ 2 ∧
      d * M ≤ η ∧ σ * (2 * n * log (f d)) ≤ η ∧ B * |1 / f d - 1| < δ := by
    filter_upwards [self_mem_nhdsWithin, lim.eventually (Ioo_mem_nhds zero_lt_one one_lt_two),
      hm.eventually (gt_mem_nhds he), hl.eventually (gt_mem_nhds he),
      hs.eventually (gt_mem_nhds hd)] with d hp hc m l t
    exact ⟨hp, hc.1, hc.2.le, le_of_lt m, le_of_lt l, t⟩
  obtain ⟨d, hp, hc, cap, cost, rate, time⟩ := good.exists
  refine ⟨d, f d, hp, hc, cap, ?_, cost, rate, ?_⟩
  · rcases sign with rfl | rfl <;> simp [f]
  intro a t ha hat ht
  rw [show comparisonTime a (f d) t - t = (t - a) * (1 / f d - 1) by
    unfold comparisonTime; ring, abs_mul, abs_of_nonneg (sub_nonneg.mpr hat)]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith : t - a ≤ B) (abs_nonneg _)) time

end Real
