/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Strict one-sided inequalities from genuine derivatives -/
open Set Filter
open scoped Topology

/-- A negative actual derivative gives strict decrease from the base value
throughout a sufficiently small right-hand neighborhood. -/
theorem HasDerivAt.eventually_lt_nhdsGT {f : ℝ → ℝ} {a v : ℝ}
    (hf : HasDerivAt f v a) (hv : v < 0) :
    ∀ᶠ s in 𝓝[>] a, f s < f a := by
  have h := (hasDerivAt_iff_tendsto_slope_left_right.mp hf).2.eventually
    (gt_mem_nhds hv)
  filter_upwards [h, self_mem_nhdsWithin] with s hs ha
  have hp : 0 < s - a := sub_pos.mpr ha
  have hq : (f s - f a) / (s - a) < 0 := by
    simpa only [slope, vsub_eq_sub, smul_eq_mul, div_eq_mul_inv, mul_comm] using hs
  exact sub_neg.mp (by simpa using (div_lt_iff₀ hp).mp hq)

/-- A positive actual derivative gives strict increase from the base value
throughout a sufficiently small right-hand neighborhood. -/
theorem HasDerivAt.eventually_gt_nhdsGT {f : ℝ → ℝ} {a v : ℝ}
    (hf : HasDerivAt f v a) (hv : 0 < v) :
    ∀ᶠ s in 𝓝[>] a, f a < f s := by
  simpa only [Pi.neg_apply, neg_lt_neg_iff] using hf.neg.eventually_lt_nhdsGT (neg_neg_of_pos hv)
