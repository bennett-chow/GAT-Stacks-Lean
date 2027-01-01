/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Averaging a pointwise power comparison over a positive-mass set

Take the positive reciprocal power before integrating. This avoids assuming
measurability or integrability of the power, or a probability normalization
on the selected subset. The integral is the original integral over the full
measure; nonnegativity controls the discarded complement.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace RicciFlow.MeasureTheory

/-- A constant dominated by the same power of a nonnegative function at every
point of a positive-mass set is controlled by its full average. The measure,
function, positive scale and mass are unchanged. -/
theorem constant_le_power_average_of_pointwise
    {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {B : Set α} (hB : MeasurableSet B) (hmass : 0 < μ.real B)
    {F : α → ℝ} (hF : Integrable F μ) (hFnonneg : ∀ x, 0 ≤ F x)
    {U C d l : ℝ} (hU : 0 ≤ U) (hC : 0 < C) (hd : 0 ≤ d) (hl : 0 < l)
    (hpoint : ∀ x ∈ B, U ≤ C * (d * F x) ^ l) :
    U ≤ C * (d * (∫ x, F x ∂μ) / μ.real B) ^ l := by
  let a := (U / C) ^ l⁻¹
  have ha : 0 ≤ a := Real.rpow_nonneg (div_nonneg hU hC.le) _
  have hroot (x : α) (hx : x ∈ B) : a ≤ d * F x := by
    have hh : U / C ≤ (d * F x) ^ l :=
      (div_le_iff₀ hC).mpr (by simpa only [mul_comm C] using hpoint x hx)
    have hp := Real.rpow_le_rpow (div_nonneg hU hC.le) hh (inv_nonneg.mpr hl.le)
    rw [← Real.rpow_mul (mul_nonneg hd (hFnonneg x)),
      mul_inv_cancel₀ hl.ne', Real.rpow_one] at hp
    exact hp
  have hI := setIntegral_mono_on (integrable_const a) (hF.const_mul d).integrableOn hB hroot
  rw [setIntegral_const, smul_eq_mul, integral_const_mul] at hI
  have hsubset : (∫ x in B, F x ∂μ) ≤ ∫ x, F x ∂μ :=
    setIntegral_le_integral hF (ae_of_all _ hFnonneg)
  have havg : a ≤ d * (∫ x, F x ∂μ) / μ.real B :=
    (le_div_iff₀ hmass).mpr (by
      simpa only [mul_comm a] using
        hI.trans (mul_le_mul_of_nonneg_left hsubset hd))
  have hp := Real.rpow_le_rpow ha havg hl.le
  dsimp only [a] at hp
  rw [← Real.rpow_mul (div_nonneg hU hC.le), inv_mul_cancel₀ hl.ne', Real.rpow_one] at hp
  calc
    U = C * (U / C) := by field_simp [hC.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left hp hC.le

end RicciFlow.MeasureTheory
