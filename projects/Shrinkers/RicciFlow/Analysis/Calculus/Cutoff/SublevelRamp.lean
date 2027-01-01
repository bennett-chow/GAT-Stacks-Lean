/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Calculus.Cutoff.Profile

/-! # Smooth one-sided approximations of a sublevel ramp

The ramp vanishes at and above the chosen height. Both it and its first
derivative eventually agree pointwise with their strict-sublevel limits,
including at the height itself. The derivative bound is uniform in scale.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace DifferentialGeometry.Analysis.CutoffProfile

/-- Smooth approximation to `(s-r)+` at inverse width `k`. -/
def sublevelRamp (s k r : ℝ) : ℝ := (s - r) * value (2 + k * (r - s))

/-- The smoothness needed for compactly supported geometric test functions. -/
theorem contDiff_sublevelRamp (s k : ℝ) : ContDiff ℝ ∞ (sublevelRamp s k) := by
  exact (contDiff_const.sub contDiff_id).mul
    (contDiff.comp (contDiff_const.add (contDiff_const.mul (contDiff_id.sub contDiff_const))))

/-- Exact derivative, before any limiting argument. -/
theorem hasDerivAt_sublevelRamp (s k r : ℝ) :
    HasDerivAt (sublevelRamp s k)
      (-value (2 + k * (r - s)) + (s - r) * k * deriv value (2 + k * (r - s))) r := by
  have ha := ((hasDerivAt_id r).sub_const s).const_mul k
  have hc := (contDiff.differentiable (by simp) (2 + k * (r - s))).hasDerivAt
  have h := ((hasDerivAt_const r s).sub (hasDerivAt_id r)).mul
    (hc.comp r (ha.const_add 2))
  convert h using 1
  · rfl
  · dsimp
    ring

/-- The approximant vanishes on the closed upper side, not merely outside
a slightly larger sublevel. -/
theorem sublevelRamp_eq_zero {s k r : ℝ} (hk : 0 ≤ k) (hr : s ≤ r) :
    sublevelRamp s k r = 0 := by
  rw [sublevelRamp, zero_of_two_le (by nlinarith : 2 ≤ 2 + k * (r - s)), mul_zero]

/-- The derivative also vanishes at and above the chosen height. -/
theorem deriv_sublevelRamp_eq_zero {s k r : ℝ} (hk : 0 ≤ k) (hr : s ≤ r) :
    deriv (sublevelRamp s k) r = 0 := by
  have hz : 2 ≤ 2 + k * (r - s) := by nlinarith
  rw [(hasDerivAt_sublevelRamp s k r).deriv, zero_of_two_le hz,
    deriv_zero_of_ge hz, neg_zero, mul_zero, zero_add]

/-- Uniform domination by the actual positive part. -/
theorem abs_sublevelRamp_le {s k : ℝ} (hk : 0 ≤ k) (r : ℝ) :
    |sublevelRamp s k r| ≤ max (s - r) 0 := by
  by_cases hr : s ≤ r
  · rw [sublevelRamp_eq_zero hk hr, abs_zero]
    exact le_max_right _ _
  · have hsr : 0 ≤ s - r := sub_nonneg.mpr (le_of_not_ge hr)
    rw [sublevelRamp, abs_mul, abs_of_nonneg hsr,
      abs_of_nonneg (mem_Icc _).1, max_eq_left hsr]
    exact mul_le_of_le_one_right hsr (mem_Icc _).2

/-- The first derivative is uniformly bounded at every inverse width. -/
theorem abs_deriv_sublevelRamp_le (s k r : ℝ) :
    |deriv (sublevelRamp s k) r| ≤ 1 + derivBound := by
  rw [(hasDerivAt_sublevelRamp s k r).deriv]
  let z := 2 + k * (r - s)
  have hterm : |(s - r) * k * deriv value z| ≤ derivBound := by
    by_cases hz : z ≤ 1
    · rw [deriv_zero_of_le hz, mul_zero, abs_zero]
      exact derivBound_nonneg
    by_cases hz' : 2 ≤ z
    · rw [deriv_zero_of_ge hz', mul_zero, abs_zero]
      exact derivBound_nonneg
    have hc : |(s - r) * k| ≤ 1 := by
      rw [abs_le]
      dsimp [z] at hz hz'
      constructor <;> nlinarith
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right hc (abs_nonneg _)).trans
      (by simpa only [one_mul] using abs_deriv_le_derivBound z)
  exact (abs_add_le _ _).trans (add_le_add
    (by simpa only [abs_neg, abs_of_nonneg (mem_Icc _).1] using (mem_Icc z).2) hterm)

/-- At each point, the smooth ramp and its derivative eventually equal the
strict-sublevel limiting values. At `r=s` both limits are zero. -/
theorem eventually_sublevelRamp_eq (s r : ℝ) :
    ∀ᶠ k : ℝ in atTop, sublevelRamp s k r = max (s - r) 0 ∧
      deriv (sublevelRamp s k) r = if r < s then -1 else 0 := by
  by_cases hr : r < s
  · have hz : Tendsto (fun k : ℝ => 2 + k * (r - s)) atTop atBot :=
      tendsto_atBot_add_const_left _ 2
        (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr hr))
    filter_upwards [hz.eventually_le_atBot 1] with k hk
    rw [sublevelRamp, (hasDerivAt_sublevelRamp s k r).deriv,
      one_of_le_one hk, deriv_zero_of_le hk, mul_zero, add_zero,
      mul_one, max_eq_left (sub_pos.mpr hr).le, ite_eq_left hr]
    exact ⟨rfl, rfl⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with k hk
    have hz : 2 ≤ 2 + k * (r - s) := by nlinarith [le_of_not_gt hr]
    rw [sublevelRamp_eq_zero hk (le_of_not_gt hr),
      (hasDerivAt_sublevelRamp s k r).deriv, zero_of_two_le hz,
      deriv_zero_of_ge hz, mul_zero, neg_zero, zero_add,
      max_eq_right (sub_nonpos.mpr (le_of_not_gt hr)), ite_eq_right hr]
    exact ⟨rfl, rfl⟩

end DifferentialGeometry.Analysis.CutoffProfile
