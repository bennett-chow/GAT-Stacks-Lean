/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Analysis.Calculus.SmoothMax
import Mathlib.Analysis.SpecificLimits.Basic

/-! Nonnegative smooth normal contractions approaching the positive part. -/
noncomputable section
open Set Filter
open scoped Topology ContDiff NNReal
namespace Real

/-- The canonical smooth maximum shifted to vanish on the whole negative half-line. -/
def smoothPositiveProfile (ε t : ℝ) : ℝ := smoothMax ε (t - ε) 0

/-- This regularization is genuinely smooth. -/
theorem smoothPositiveProfile_contDiff (ε : ℝ) :
    ContDiff ℝ ∞ (smoothPositiveProfile ε) :=
  (smoothMax.contDiff ε).comp ((contDiff_id.sub contDiff_const).prodMk contDiff_const)

/-- The regularization has Lipschitz constant one. -/
theorem smoothPositiveProfile_lipschitz (ε : ℝ) :
    LipschitzWith 1 (smoothPositiveProfile ε) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h := smoothMax.abs_sub_le_max ε (x - ε) 0 (y - ε) 0
  simpa only [smoothPositiveProfile, Real.dist_eq, NNReal.coe_one, one_mul,
    sub_self, abs_zero, sub_sub_sub_cancel_right, max_eq_left (abs_nonneg (x - y))] using h

/-- It vanishes on all nonpositive inputs, not merely at zero. -/
theorem smoothPositiveProfile_eq_zero {ε t : ℝ} (hε : 0 < ε) (ht : t ≤ 0) :
    smoothPositiveProfile ε t = 0 := by
  rw [smoothPositiveProfile, smoothMax.eq_max_of_le hε]
  · exact max_eq_right (by linarith)
  · rw [sub_zero, abs_of_nonpos (by linarith : t - ε ≤ 0)]
    linarith

/-- The regularization is nonnegative and bounded above by the positive part. -/
theorem smoothPositiveProfile_bounds {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    0 ≤ smoothPositiveProfile ε t ∧ smoothPositiveProfile ε t ≤ max t 0 := by
  have hn : 0 ≤ smoothPositiveProfile ε t :=
    (le_max_right (t - ε) 0).trans (smoothMax.max_le hε _ _)
  refine ⟨hn, ?_⟩
  by_cases ht : t ≤ 0
  · rw [smoothPositiveProfile_eq_zero hε ht, max_eq_right ht]
  · have hp : 0 ≤ t := (lt_of_not_ge ht).le
    have h := (smoothPositiveProfile_lipschitz ε).dist_le_mul t 0
    rw [smoothPositiveProfile_eq_zero hε le_rfl, Real.dist_eq, sub_zero,
      abs_of_nonneg hn, Real.dist_eq, sub_zero, abs_of_nonneg hp,
      NNReal.coe_one, one_mul] at h
    simpa only [max_eq_left hp] using h

/-- Its uniform error from the positive part is at most epsilon. -/
theorem smoothPositiveProfile_error {ε : ℝ} (hε : 0 < ε) (t : ℝ) :
    |smoothPositiveProfile ε t - max t 0| ≤ ε := by
  have hb := smoothPositiveProfile_bounds hε t
  have hl : max (t - ε) 0 ≤ smoothPositiveProfile ε t := smoothMax.max_le hε _ _
  rw [abs_of_nonpos (sub_nonpos.mpr hb.2), neg_sub]
  by_cases ht : 0 ≤ t
  · rw [max_eq_left ht]
    linarith [le_max_left (t - ε) 0]
  · rw [max_eq_right (le_of_not_ge ht)]
    linarith [hb.1]

/-- The explicit smooth profiles converge pointwise to the positive part. -/
theorem smoothPositiveProfile_tendsto (t : ℝ) :
    Tendsto (fun n : ℕ => smoothPositiveProfile (1 / ((n : ℝ) + 1)) t)
      atTop (𝓝 (max t 0)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by
    simpa only [Real.norm_eq_abs] using
      smoothPositiveProfile_error (by positivity : 0 < 1 / ((n : ℝ) + 1)) t)
    tendsto_one_div_add_atTop_nhds_zero_nat
end Real
