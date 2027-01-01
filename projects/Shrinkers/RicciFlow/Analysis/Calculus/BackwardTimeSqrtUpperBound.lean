/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.BackwardTimeSqrtWeight

/-! # Bounding the inverse square-root backward-time weight -/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory

namespace intervalIntegral

/-- The inverse-square-root weight is bounded by its terminal value on a
closed band strictly before the pole. The measure may be arbitrary. -/
theorem inv_sqrt_weight_integrable_and_integral_le
    {μ : Measure ℝ} {s d T : ℝ} {F : ℝ → ℝ}
    (hsd : s ≤ d) (hdT : d < T) (hF : IntervalIntegrable F μ s d)
    (hF0 : ∀ t ∈ Icc s d, 0 ≤ F t) :
    IntervalIntegrable (fun t => (Real.sqrt (T - t))⁻¹ * F t) μ s d ∧
      (∫ t in s..d, (Real.sqrt (T - t))⁻¹ * F t ∂μ) ≤
        (Real.sqrt (T - d))⁻¹ * ∫ t in s..d, F t ∂μ := by
  have hw : ContinuousOn (fun t => (Real.sqrt (T - t))⁻¹) (uIcc s d) := by
    rw [uIcc_of_le hsd]
    exact (continuousOn_const.sub continuousOn_id).sqrt.inv₀
      (fun t ht => ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr (ht.2.trans_lt hdT))))
  have hi := hF.continuousOn_mul hw
  refine ⟨hi, ?_⟩
  have hp (t : ℝ) (ht : t ∈ Icc s d) :
      (Real.sqrt (T - t))⁻¹ * F t ≤ (Real.sqrt (T - d))⁻¹ * F t :=
    mul_le_mul_of_nonneg_right
      (inv_anti₀ (Real.sqrt_pos.mpr (sub_pos.mpr hdT))
        (Real.sqrt_le_sqrt (sub_le_sub_left ht.2 T))) (hF0 t ht)
  have hb := integral_mono_on hsd hi (hF.const_mul _) hp
  simpa only [integral_const_mul] using hb

end intervalIntegral
