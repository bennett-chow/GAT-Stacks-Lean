/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.Energy.TimeCutoff

/-! # Quantitative time and space cutoff costs on nested time intervals -/
open Set MeasureTheory
namespace RicciFlow.Analysis.Parabolic

/-- The exact two cutoff terms are controlled by one outer mass integral on
every shorter original interval. No lower bound on the time-cutoff derivative
is needed. The constants do not involve the energy derivative. -/
theorem energy_time_cutoff_cost_le
    {F R H χ χ' : ℝ → ℝ} {a b c B D : ℝ}
    (hc : c ∈ Icc a b) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hF : ContinuousOn F (Icc a b)) (hR : ContinuousOn R (Icc a b))
    (hH : ContinuousOn H (Icc a b)) (hχ : ContinuousOn χ (Icc a b))
    (hχ' : ContinuousOn χ' (Icc a b))
    (hF0 : ∀ t ∈ Icc a b, 0 ≤ F t) (hR0 : ∀ t ∈ Icc a b, 0 ≤ R t)
    (hH0 : ∀ t ∈ Icc a b, 0 ≤ H t)
    (hFH : ∀ t ∈ Icc a b, F t ≤ H t)
    (hRH : ∀ t ∈ Icc a b, R t ≤ B * H t)
    (hχ01 : ∀ t ∈ Icc a b, χ t ∈ Icc 0 1)
    (hderiv : ∀ t ∈ Icc a b, χ' t ≤ D) :
    (∫ t in a..c, χ t ^ 2 * (2 * R t) + 2 * χ t * χ' t * F t) ≤
      2 * (B + D) * ∫ t in a..b, H t := by
  have hsub : Icc a c ⊆ Icc a b := Icc_subset_Icc_right hc.2
  have hab : a ≤ b := hc.1.trans hc.2
  have hiH : IntervalIntegrable H volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 hH.integrableOn_Icc
  have hiHc : IntervalIntegrable H volume a c :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hc.1).2 (hH.mono hsub).integrableOn_Icc
  have hleft : ContinuousOn (fun t => χ t ^ 2 * (2 * R t) +
      2 * χ t * χ' t * F t) (Icc a b) :=
    ((hχ.pow 2).mul (hR.const_mul 2)).add (((hχ.const_mul 2).mul hχ').mul hF)
  have hib : IntervalIntegrable (fun t => χ t ^ 2 * (2 * R t) +
      2 * χ t * χ' t * F t) volume a c :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hc.1).2
      (hleft.mono hsub).integrableOn_Icc
  calc
    _ ≤ ∫ t in a..c, (2 * (B + D)) * H t := by
      apply intervalIntegral.integral_mono_on hc.1 hib (hiHc.const_mul _)
      intro t ht
      have ht' := hsub ht
      have hχt := hχ01 t ht'
      have hχ2 : χ t ^ 2 ≤ 1 := by nlinarith only [hχt.1, hχt.2]
      have he := mul_le_mul_of_nonneg_right hχ2 (hR0 t ht')
      have hd := mul_le_mul_of_nonneg_left (hderiv t ht') hχt.1
      have hd' := mul_le_mul_of_nonneg_right hχt.2 hD
      have hd'' : χ t * χ' t ≤ D := by nlinarith only [hd, hd']
      have hf := mul_le_mul_of_nonneg_right hd'' (hF0 t ht')
      have hf' := mul_le_mul_of_nonneg_left (hFH t ht') hD
      nlinarith only [he, hf, hf', hRH t ht']
    _ = (2 * (B + D)) * ∫ t in a..c, H t := intervalIntegral.integral_const_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (intervalIntegral.integral_mono_interval le_rfl hc.1 hc.2
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            exact hH0 t ⟨ht.1.le, ht.2⟩) hiH)
      (mul_nonneg (by norm_num) (add_nonneg hB hD))

end RicciFlow.Analysis.Parabolic
