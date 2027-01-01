/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.Calculus.SmoothPositiveProfile
import Mathlib.Analysis.SpecificLimits.Basic

/-! Nonnegative smooth normal contractions approaching the positive part. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff NNReal
namespace Real

/-- A strict interior margin in the smooth positive profile still converges
to the actual positive part. -/
theorem smoothPositiveProfile_shifted_tendsto (t : ℝ) :
    Tendsto (fun n : ℕ => smoothPositiveProfile (1 / ((n : ℝ) + 1))
      (t - 2 / ((n : ℝ) + 1))) atTop (𝓝 (max t 0)) := by
  have hnorm : Tendsto (fun n : ℕ =>
      ‖smoothPositiveProfile (1 / ((n : ℝ) + 1)) (t - 2 / ((n : ℝ) + 1)) -
        smoothPositiveProfile (1 / ((n : ℝ) + 1)) t‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun _ => norm_nonneg _)
    · intro n
      have h := (smoothPositiveProfile_lipschitz (1 / ((n : ℝ) + 1))).dist_le_mul
        (t - 2 / ((n : ℝ) + 1)) t
      simpa only [dist_eq_norm, NNReal.coe_one, one_mul, sub_sub_cancel_left,
        norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 2 / ((n : ℝ) + 1))]
        using h
    · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      simpa only [mul_zero, mul_one_div] using h
  have hsub := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  simpa only [sub_add_cancel, zero_add] using hsub.add (smoothPositiveProfile_tendsto t)
end Real
