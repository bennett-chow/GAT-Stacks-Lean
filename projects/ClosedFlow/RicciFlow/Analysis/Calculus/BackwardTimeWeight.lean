/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! # Removing inverse powers of backward time on a compact time band -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory

namespace intervalIntegral

/-- On a band with positive backward time bounded by `L`, an inverse-power
weighted nonnegative integral controls the unweighted integral. Weighted
integrability follows from the continuous weight, including power zero. -/
theorem integral_le_pow_mul_inv_pow_weight
    {μ : Measure ℝ} {s d T L : ℝ} {F : ℝ → ℝ}
    (hsd : s ≤ d) (hdT : d < T) (hL : T - s ≤ L)
    (hF : IntervalIntegrable F μ s d) (hF0 : ∀ t ∈ Icc s d, 0 ≤ F t) (k : ℕ) :
    (∫ t in s..d, F t ∂μ) ≤ L ^ k * ∫ t in s..d, (T - t)⁻¹ ^ k * F t ∂μ := by
  have hw : ContinuousOn (fun t => (T - t)⁻¹ ^ k) (uIcc s d) := by
    rw [uIcc_of_le hsd]
    exact ((continuousOn_const.sub continuousOn_id).inv₀
      (fun t ht => ne_of_gt (sub_pos.mpr (ht.2.trans_lt hdT)))).pow k
  have hwi := hF.continuousOn_mul hw
  have hp (t : ℝ) (ht : t ∈ Icc s d) :
      F t ≤ L ^ k * ((T - t)⁻¹ ^ k * F t) := by
    have hτ : 0 < T - t := sub_pos.mpr (ht.2.trans_lt hdT)
    have hratio : 1 ≤ L * (T - t)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hτ]
      linarith only [hL, ht.1]
    have hh := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hratio k) (hF0 t ht)
    simpa only [one_pow, one_mul, mul_pow, mul_assoc] using hh
  have hh := integral_mono_on hsd hF (hwi.const_mul _) hp
  simpa only [integral_const_mul] using hh

end intervalIntegral
