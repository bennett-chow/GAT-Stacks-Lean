/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.BackwardTimeWeight
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! # Removing the inverse square-root backward-time weight -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory

namespace intervalIntegral

/-- Positive backward time bounded by `L` lets the inverse-square-root
weighted integral control the unweighted integral. No regularity of the
integrand beyond interval integrability is needed. -/
theorem integral_le_sqrt_mul_inv_sqrt_weight
    {μ : Measure ℝ} {s d T L : ℝ} {F : ℝ → ℝ}
    (hsd : s ≤ d) (hdT : d < T) (hL : T - s ≤ L)
    (hF : IntervalIntegrable F μ s d) (hF0 : ∀ t ∈ Icc s d, 0 ≤ F t) :
    (∫ t in s..d, F t ∂μ) ≤ Real.sqrt L *
      ∫ t in s..d, (Real.sqrt (T - t))⁻¹ * F t ∂μ := by
  have hw : ContinuousOn (fun t => (Real.sqrt (T - t))⁻¹) (uIcc s d) := by
    rw [uIcc_of_le hsd]
    exact ((continuousOn_const.sub continuousOn_id).sqrt).inv₀
      (fun t ht => ne_of_gt (Real.sqrt_pos.2 (sub_pos.mpr (ht.2.trans_lt hdT))))
  have hwi := hF.continuousOn_mul hw
  have hp (t : ℝ) (ht : t ∈ Icc s d) :
      F t ≤ Real.sqrt L * ((Real.sqrt (T - t))⁻¹ * F t) := by
    have hτ : 0 < Real.sqrt (T - t) :=
      Real.sqrt_pos.2 (sub_pos.mpr (ht.2.trans_lt hdT))
    have hratio : 1 ≤ Real.sqrt L * (Real.sqrt (T - t))⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hτ, one_mul]
      exact Real.sqrt_le_sqrt (by linarith only [hL, ht.1])
    simpa only [one_mul, mul_assoc] using mul_le_mul_of_nonneg_right hratio (hF0 t ht)
  have hh := integral_mono_on hsd hF (hwi.const_mul _) hp
  simpa only [integral_const_mul] using hh

end intervalIntegral
