/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Recovering the Lipschitz estimate from almost-everywhere height crossings -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace BryantBlueprint.SphericalEnd

/-- The height image forced by parity is controlled by the genuine
one-dimensional area formula on the regular part of the longitudinal fiber. -/
theorem line_crossing_le_integrated_derivative {f f' : ℝ → ℝ} {U : Set ℝ}
    (hU : MeasurableSet U) (hf : ∀ x ∈ U, HasDerivWithinAt f (f' x) U x)
    {a b c d : ℝ} (hcross : ∀ᵐ v : ℝ, v ∈ Ioo c d → v ∈ f '' (U ∩ Icc a b)) :
    ENNReal.ofReal (d-c) ≤ ∫⁻ x in U ∩ Icc a b, ENNReal.ofReal |f' x| := by
  have hle := measure_mono_ae (μ := (volume : Measure ℝ))
    (show Ioo c d ≤ᵐ[volume] f '' (U ∩ Icc a b) from hcross)
  rw [Real.volume_Ioo] at hle
  have h := addHaar_image_le_lintegral_abs_det_fderiv (f := f) (s := U ∩ Icc a b)
    (f' := fun x => ContinuousLinearMap.toSpanSingleton ℝ (f' x))
    volume (hU.inter measurableSet_Icc)
    (fun x hx => ((hf x hx.1).mono inter_subset_left).hasFDerivWithinAt)
  exact hle.trans (by simpa only [ContinuousLinearMap.det_toSpanSingleton] using h)

/-- A bound on the longitudinal derivative below the truncation height gives
the same one-sided bound for endpoint values. The endpoints themselves may
be outside the smooth domain. Only countably many expanded slabs are tested. -/
theorem line_increment_le_of_rational_crossings {f f' : ℝ → ℝ} {U : Set ℝ}
    (hU : MeasurableSet U) (hf : ∀ x ∈ U, HasDerivWithinAt f (f' x) U x)
    {L : ℝ} (hL : 0 ≤ L) (hder : ∀ x ∈ U, |f' x| ≤ L)
    {l r c d : ℝ} (hlr : l ≤ r)
    (hcross : ∀ a b : ℚ, (a : ℝ) < l → r < b →
      ∀ᵐ v : ℝ, v ∈ Ioo c d → v ∈ f '' (U ∩ Icc (a:ℝ) b)) :
    d-c ≤ L*(r-l) := by
  by_contra! hbad
  let δ := (d-c-L*(r-l))/(2*(L+1))
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  obtain ⟨a,ha,hal⟩ := exists_rat_btwn (sub_lt_self l hδ)
  obtain ⟨b,hrb,hb⟩ := exists_rat_btwn (lt_add_of_pos_right r hδ)
  have h := line_crossing_le_integrated_derivative hU hf (hcross a b hal hrb)
  have hbound : ENNReal.ofReal (d-c) ≤ ENNReal.ofReal L * ENNReal.ofReal ((b:ℝ)-a) := calc
    _ ≤ _ := h
    _ ≤ ∫⁻ _ in U ∩ Icc (a:ℝ) b, ENNReal.ofReal L :=
      setLIntegral_mono' (hU.inter measurableSet_Icc)
        (fun x hx => ENNReal.ofReal_le_ofReal (hder x hx.1))
    _ ≤ ∫⁻ _ in Icc (a:ℝ) b, ENNReal.ofReal L := lintegral_mono_set inter_subset_right
    _ = _ := by rw [setLIntegral_const,Real.volume_Icc]
  rw [← ENNReal.ofReal_mul hL] at hbound
  have hh := (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hL (by linarith : 0 ≤ (b:ℝ)-a))).mp hbound
  have hD : δ * (2*(L+1)) = d-c-L*(r-l) := div_mul_cancel₀ _ (by positivity)
  nlinarith only [hδ,hh,hD,mul_nonneg hL (by linarith : 0 ≤ ((r-l)+2*δ)-((b:ℝ)-a))]

end BryantBlueprint.SphericalEnd
