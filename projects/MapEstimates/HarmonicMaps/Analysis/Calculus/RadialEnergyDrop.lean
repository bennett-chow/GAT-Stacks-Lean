/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Quantitative drops from an almost-everywhere radial derivative bound

Absolute continuity suffices. The radial mass need only be nonnegative and
monotone; it need not be continuous or separately integrable in the radius.
-/
noncomputable section
open MeasureTheory Set Filter

private theorem integral_radialPower {m s r : ℝ} (hm : 0 < m)
    (hs : 0 < s) (hsr : s ≤ r) :
    (∫ t in s..r, 4 * t ^ (-m - 1)) = 4 / m * (s ^ (-m) - r ^ (-m)) := by
  rw [intervalIntegral.integral_const_mul, integral_rpow]
  · rw [show -m - 1 + 1 = -m by ring]
    ring
  · right
    exact ⟨by linarith, by rw [uIcc_of_le hsr]; exact fun ht => (not_le_of_gt hs) ht.1⟩

/-- Integrating the radial derivative sandwich freezes the exponential and the
radial mass at the appropriate endpoints. -/
theorem radial_energy_drop_bounds_of_ae_deriv_bounds
    {F J : ℝ → ℝ} {a m s r M : ℝ} (ha : 0 ≤ a) (hm : 0 < m)
    (hs : 0 < s) (hsr : s ≤ r) (hF : AbsolutelyContinuousOnInterval F s r)
    (hJ0 : ∀ t ∈ Icc s r, 0 ≤ J t) (hJ : MonotoneOn J (Icc s r))
    (hFM : ∀ t ∈ Icc s r, F t ≤ M)
    (hD : ∀ᵐ t ∂volume.restrict (Icc s r),
      4 * Real.exp (a * t ^ 2 / 2) * t ^ (-m - 1) * J t ≤ deriv F t ∧
      deriv F t ≤ 4 * Real.exp (a * t ^ 2 / 2) * t ^ (-m - 1) * J t + 2 * a * t * F t) :
    Real.exp (a * s ^ 2 / 2) * (4 / m * (s ^ (-m) - r ^ (-m))) * J s ≤ F r - F s ∧
    F r - F s ≤ Real.exp (a * r ^ 2 / 2) *
      (4 / m * (s ^ (-m) - r ^ (-m))) * J r + a * M * (r ^ 2 - s ^ 2) := by
  have hc : ContinuousOn (fun t : ℝ => 4 * t ^ (-m - 1)) (Icc s r) :=
    continuousOn_const.mul (continuousOn_id.rpow_const
      (fun t ht => Or.inl (hs.trans_le ht.1).ne'))
  have hci : IntervalIntegrable (fun t : ℝ => 4 * t ^ (-m - 1)) volume s r :=
    hc.intervalIntegrable_of_Icc hsr
  have hlowi := hci.const_mul (Real.exp (a * s ^ 2 / 2)) |>.mul_const (J s)
  have hupi := (hci.const_mul (Real.exp (a * r ^ 2 / 2)) |>.mul_const (J r)).add
    ((continuous_id.intervalIntegrable (μ := volume) s r).const_mul (2 * a * M))
  have hlow : ∀ᵐ t ∂volume.restrict (Icc s r),
      Real.exp (a * s ^ 2 / 2) * (4 * t ^ (-m - 1)) * J s ≤ deriv F t := by
    filter_upwards [hD, ae_restrict_mem measurableSet_Icc] with t ht htI
    have htpos := hs.trans_le htI.1
    have he : Real.exp (a * s ^ 2 / 2) ≤ Real.exp (a * t ^ 2 / 2) := by
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ((sq_le_sq₀ hs.le htpos.le).mpr htI.1) ha) (by norm_num)
    apply le_trans _ ht.1
    have hprod := mul_le_mul he (hJ ⟨le_rfl, hsr⟩ htI htI.1)
      (hJ0 s ⟨le_rfl, hsr⟩) (Real.exp_pos _).le
    have h := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 4 * t ^ (-m - 1) by positivity)
    nlinarith only [h]
  have hup : ∀ᵐ t ∂volume.restrict (Icc s r),
      deriv F t ≤ Real.exp (a * r ^ 2 / 2) * (4 * t ^ (-m - 1)) * J r +
        (2 * a * M) * t := by
    filter_upwards [hD, ae_restrict_mem measurableSet_Icc] with t ht htI
    have htpos := hs.trans_le htI.1
    have he : Real.exp (a * t ^ 2 / 2) ≤ Real.exp (a * r ^ 2 / 2) := by
      apply Real.exp_le_exp.mpr
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          ((sq_le_sq₀ htpos.le (hs.trans_le hsr).le).mpr htI.2) ha) (by norm_num)
    have hprod := mul_le_mul he (hJ htI ⟨hsr, le_rfl⟩ htI.2)
      (hJ0 t htI) (Real.exp_pos _).le
    have hp := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 4 * t ^ (-m - 1) by positivity)
    have hM := mul_le_mul_of_nonneg_left (hFM t htI) (show 0 ≤ 2 * a * t by positivity)
    apply ht.2.trans
    nlinarith only [hp, hM]
  have hlo := intervalIntegral.integral_mono_ae_restrict hsr hlowi hF.intervalIntegrable_deriv hlow
  have hhi := intervalIntegral.integral_mono_ae_restrict hsr
    hF.intervalIntegrable_deriv hupi hup
  rw [hF.integral_deriv_eq_sub, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_const_mul, integral_radialPower hm hs hsr] at hlo
  rw [hF.integral_deriv_eq_sub, intervalIntegral.integral_add
    ((hci.const_mul _).mul_const _)
    ((continuous_id.intervalIntegrable (μ := volume) s r).const_mul _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    integral_radialPower hm hs hsr, intervalIntegral.integral_const_mul] at hhi
  simp only [id_eq, integral_id] at hhi
  exact ⟨hlo, by nlinarith only [hhi]⟩


/-- Adjacent radial drops have the exact power ratio; the same exponential at
the middle radius cancels, leaving only the integrated curvature error. -/
theorem adjacent_radial_energy_drops_of_ae_deriv_bounds
    {F J : ℝ → ℝ} {a m s r R M : ℝ} (ha : 0 ≤ a) (hm : 0 < m)
    (hs : 0 < s) (hsr : s ≤ r) (hrR : r < R)
    (hF : AbsolutelyContinuousOnInterval F s R)
    (hJ0 : ∀ t ∈ Icc s R, 0 ≤ J t) (hJ : MonotoneOn J (Icc s R))
    (hFM : ∀ t ∈ Icc s R, F t ≤ M)
    (hD : ∀ᵐ t ∂volume.restrict (Icc s R),
      4 * Real.exp (a * t ^ 2 / 2) * t ^ (-m - 1) * J t ≤ deriv F t ∧
      deriv F t ≤ 4 * Real.exp (a * t ^ 2 / 2) * t ^ (-m - 1) * J t + 2 * a * t * F t) :
    F r - F s ≤ (s ^ (-m) - r ^ (-m)) / (r ^ (-m) - R ^ (-m)) *
      (F R - F r) + a * M * (r ^ 2 - s ^ 2) := by
  have hsR := hsr.trans hrR.le
  have hsrSub : Icc s r ⊆ Icc s R := Icc_subset_Icc le_rfl hrR.le
  have hrRSub : Icc r R ⊆ Icc s R := Icc_subset_Icc hsr le_rfl
  have hsrAC := hF.mono (show uIcc s r ⊆ uIcc s R by
    simpa only [uIcc_of_le hsr, uIcc_of_le hsR] using hsrSub)
  have hrRAC := hF.mono (show uIcc r R ⊆ uIcc s R by
    simpa only [uIcc_of_le hrR.le, uIcc_of_le hsR] using hrRSub)
  have hinner := (radial_energy_drop_bounds_of_ae_deriv_bounds ha hm hs hsr hsrAC
    (fun t ht => hJ0 t (hsrSub ht)) (hJ.mono hsrSub) (fun t ht => hFM t (hsrSub ht))
    (ae_restrict_of_ae_restrict_of_subset hsrSub hD)).2
  have houter := (radial_energy_drop_bounds_of_ae_deriv_bounds ha hm (hs.trans_le hsr)
    hrR.le hrRAC (fun t ht => hJ0 t (hrRSub ht)) (hJ.mono hrRSub)
    (fun t ht => hFM t (hrRSub ht))
    (ae_restrict_of_ae_restrict_of_subset hrRSub hD)).1
  have hA : 0 ≤ s ^ (-m) - r ^ (-m) :=
    sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hs hsr (neg_nonpos.mpr hm.le))
  have hB : 0 < r ^ (-m) - R ^ (-m) :=
    sub_pos.mpr (Real.rpow_lt_rpow_of_neg (hs.trans_le hsr) hrR (neg_neg_of_pos hm))
  have hscaled := mul_le_mul_of_nonneg_left houter (div_nonneg hA hB.le)
  have heq : (s ^ (-m) - r ^ (-m)) / (r ^ (-m) - R ^ (-m)) *
      (Real.exp (a * r ^ 2 / 2) * (4 / m * (r ^ (-m) - R ^ (-m))) * J r) =
      Real.exp (a * r ^ 2 / 2) * (4 / m * (s ^ (-m) - r ^ (-m))) * J r := by
    field_simp [hB.ne']
  rw [heq] at hscaled
  linarith

end
