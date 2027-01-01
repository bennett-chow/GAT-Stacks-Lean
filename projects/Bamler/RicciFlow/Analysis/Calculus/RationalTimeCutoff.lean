/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-!
# An explicit backward-time cutoff

On `B ≤ T-t ≤ A`, this rational cutoff vanishes at both endpoints, has
values in `[0,1]`, and satisfies `|η'| ≤ 1/(T-t)`. A uniform positive
lower bound on the interior replaces a plateau and avoids a separate
smooth-transition construction in weighted time integration.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory

namespace RicciFlow.Analysis.Calculus

/-- A rational cutoff between two positive backward-time scales. -/
def backwardTimeCutoff (T A B t : ℝ) : ℝ :=
  (1 - (T - t) / A) * (1 - B / (T - t))

/-- Both time endpoints are zeros of the explicit cutoff. -/
theorem backwardTimeCutoff_endpoints {T A B : ℝ} (hA : A ≠ 0) (hB : B ≠ 0) :
    backwardTimeCutoff T A B (T - A) = 0 ∧ backwardTimeCutoff T A B (T - B) = 0 := by
  simp only [backwardTimeCutoff, sub_sub_cancel, div_self hA, div_self hB,
    sub_self, zero_mul, mul_zero, and_self]

/-- Exact physical-time derivative away from the pole. -/
theorem backwardTimeCutoff_hasDerivAt {T A B t : ℝ} (hA : A ≠ 0) (ht : T - t ≠ 0) :
    HasDerivAt (backwardTimeCutoff T A B) (1 / A - B / (T - t) ^ 2) t := by
  have hτ := (hasDerivAt_id t).const_sub T
  have hd := ((hτ.div_const A).const_sub 1).mul (((hasDerivAt_const t B).div hτ ht).const_sub 1)
  apply hd.congr_deriv
  dsimp only [id_eq, Pi.div_apply]
  field_simp [hA, ht]
  ring

/-- The explicit cutoff is nonnegative and bounded by one on its closed slab. -/
theorem backwardTimeCutoff_mem_Icc {T A B t : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ht : T - t ∈ Icc B A) : backwardTimeCutoff T A B t ∈ Icc (0 : ℝ) 1 := by
  have hτ : 0 < T - t := hB.trans_le ht.1
  have h0 : 0 ≤ (T - t) / A := div_nonneg hτ.le hA.le
  have h1 : (T - t) / A ≤ 1 := (div_le_one hA).mpr ht.2
  have h2 : 0 ≤ B / (T - t) := div_nonneg hB.le hτ.le
  have h3 : B / (T - t) ≤ 1 := (div_le_one hτ).mpr ht.1
  change (1 - (T - t) / A) * (1 - B / (T - t)) ∈ Icc (0 : ℝ) 1
  constructor
  · exact mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h3)
  · have h := mul_le_mul_of_nonneg_left (show 1 - B / (T - t) ≤ 1 by linarith only [h2])
      (sub_nonneg.mpr h1)
    nlinarith only [h, h0]

/-- The derivative has the scale-invariant bound needed in time-energy estimates. -/
theorem abs_deriv_backwardTimeCutoff_le {T A B t : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ht : T - t ∈ Icc B A) :
    |deriv (backwardTimeCutoff T A B) t| ≤ 1 / (T - t) := by
  have hτ : 0 < T - t := hB.trans_le ht.1
  rw [(backwardTimeCutoff_hasDerivAt hA.ne' hτ.ne').deriv]
  have h0 : 0 ≤ (T - t) / A := div_nonneg hτ.le hA.le
  have h1 : (T - t) / A ≤ 1 := (div_le_one hA).mpr ht.2
  have h2 : 0 ≤ B / (T - t) := div_nonneg hB.le hτ.le
  have h3 : B / (T - t) ≤ 1 := (div_le_one hτ).mpr ht.1
  have hb : |(T - t) / A - B / (T - t)| ≤ 1 :=
    abs_le.mpr ⟨by linarith only [h0, h3], by linarith only [h1, h2]⟩
  have he : (T - t) * (1 / A - B / (T - t) ^ 2) =
      (T - t) / A - B / (T - t) := by field_simp [hA.ne', hτ.ne']
  rw [← he, abs_mul, abs_of_pos hτ] at hb
  exact (le_div_iff₀ hτ).mpr (by nlinarith only [hb])

/-- A fixed positive lower bound on an interior band replaces a flat plateau. -/
theorem backwardTimeCutoff_ge_inner {T A B t : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hlo : 2 * B ≤ T - t) (hhi : T - t ≤ (11 / 19) * A) :
    (4 / 19 : ℝ) ≤ backwardTimeCutoff T A B t := by
  have hτ : 0 < T - t := lt_of_lt_of_le (mul_pos two_pos hB) hlo
  have h1 : (T - t) / A ≤ 11 / 19 := (div_le_iff₀ hA).mpr hhi
  have h2 : B / (T - t) ≤ 1 / 2 := (div_le_iff₀ hτ).mpr (by linarith only [hlo])
  have hl : (8 / 19 : ℝ) ≤ 1 - (T - t) / A := by linarith only [h1]
  have hr : (1 / 2 : ℝ) ≤ 1 - B / (T - t) := by linarith only [h2]
  have hh := mul_le_mul hl hr (by norm_num : (0 : ℝ) ≤ 1 / 2)
    ((by norm_num : (0 : ℝ) ≤ 8 / 19).trans hl)
  norm_num only [mul_div_mul_comm, mul_one, div_self, OfNat.ofNat_ne_zero] at hh
  change (4 / 19 : ℝ) ≤ (1 - (T - t) / A) * (1 - B / (T - t))
  nlinarith only [hh]

/-- The reciprocal backward-time integral is exactly the logarithmic scale ratio. -/
theorem integral_reciprocal_backward_time {T A B : ℝ} (hB : 0 < B) (hBA : B ≤ A) :
    (∫ t in (T - A)..(T - B), 1 / (T - t)) = Real.log A - Real.log B := by
  have hab : T - A ≤ T - B := sub_le_sub_left hBA T
  have hτ (t : ℝ) (ht : t ∈ Icc (T - A) (T - B)) : 0 < T - t := by
    linarith only [ht.2, hB]
  have hc : ContinuousOn (fun t : ℝ => 1 / (T - t)) (Icc (T - A) (T - B)) :=
    continuousOn_const.div (continuousOn_const.sub continuousOn_id) (fun t ht => (hτ t ht).ne')
  have hd (t : ℝ) (ht : t ∈ Icc (T - A) (T - B)) :
      HasDerivAt (fun s => -Real.log (T - s)) (1 / (T - t)) t := by
    have h := (((hasDerivAt_id t).const_sub T).log (hτ t ht).ne').neg
    simpa only [id_eq, neg_div, neg_neg] using! h
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => hd t ((uIcc_of_le hab) ▸ ht)) (hc.intervalIntegrable_of_Icc hab)
  simpa only [sub_sub_cancel, neg_sub_neg] using hi

end RicciFlow.Analysis.Calculus
