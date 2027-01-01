/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
/-! # Limits as a nonnegative radius tends to zero from above
Positive powers of a radius `r ∈ ℝ≥0`, as extended reals, and constants divided by `log (1 / r)`
tend to zero as `r → 0⁺`.
-/
open Set Filter
open scoped ENNReal NNReal Topology

/-- Positive powers of radii tend to zero as the radius tends to `0⁺`. -/
theorem tendsto_coe_rpow_nhdsGT_zero {x : ℝ} (hx : 0 < x) :
    Tendsto (fun r : ℝ≥0 => (r : ℝ≥0∞) ^ x) (𝓝[>] 0) (𝓝 0) := by
  have hc : Continuous fun r : ℝ≥0 => (r : ℝ≥0∞) ^ x :=
    ENNReal.continuous_rpow_const.comp ENNReal.continuous_coe
  have := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  simpa [ENNReal.zero_rpow_of_pos hx] using this

/-- Constants divided by `log (1 / r)` tend to zero as `r → 0⁺`. -/
theorem tendsto_div_log_one_div_nhdsGT_zero (c : ℝ) :
    Tendsto (fun r : ℝ≥0 => c / Real.log (1 / (r : ℝ))) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun r : ℝ≥0 => (r : ℝ)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (NNReal.continuous_coe.tendsto (0 : ℝ≥0)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact NNReal.coe_pos.2 hr
  have h2 : Tendsto (fun r : ℝ≥0 => Real.log (1 / (r : ℝ))) (𝓝[>] 0) atTop := by
    simp only [one_div, Real.log_inv]
    exact tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp h1)
  exact tendsto_const_nhds.div_atTop h2
