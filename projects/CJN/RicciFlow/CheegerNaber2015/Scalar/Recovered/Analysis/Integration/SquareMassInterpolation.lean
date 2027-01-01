/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Actual Lq interpolation from square mass and an essential pointwise bound. -/
noncomputable section
open MeasureTheory Filter
open scoped ENNReal
namespace MeasureTheory

/-- Square mass and an essential bound control the canonical Lq seminorm for
every real q at least two. No finite-total-measure assumption is required. -/
theorem eLpNorm_le_of_square_mass_and_ae_bound
    {X : Type*} [MeasurableSpace X] (μ : Measure X) {f : X → ℝ}
    (hf : AEStronglyMeasurable f μ) {q : ℝ} (hq : 2 ≤ q) {B E : ℝ≥0∞}
    (hB : ∀ᵐ x ∂μ, ‖f x‖ₑ ≤ B) (hE : (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) ≤ E) :
    eLpNorm f (ENNReal.ofReal q) μ ≤ (B ^ (q - 2) * E) ^ (1 / q) := by
  have hq0 : 0 < q := lt_of_lt_of_le (by norm_num) hq
  have hi : (∫⁻ x, ‖f x‖ₑ ^ q ∂μ) ≤ B ^ (q - 2) * E := by
    calc
      _ ≤ ∫⁻ x, B ^ (q - 2) * ‖f x‖ₑ ^ 2 ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hB] with x hx
        nth_rw 1 [show q = 2 + (q - 2) by ring]
        rw [ENNReal.rpow_add_of_nonneg 2 (q - 2) (by norm_num) (sub_nonneg.mpr hq)]
        norm_num only [ENNReal.rpow_ofNat]
        exact (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hx (sub_nonneg.mpr hq))).trans_eq
          (mul_comm _ _)
      _ = B ^ (q - 2) * ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ :=
        lintegral_const_mul'' _ (hf.enorm.pow_const 2)
      _ ≤ B ^ (q - 2) * E := mul_le_mul' le_rfl hE
  rw [eLpNorm_eq_eLpNorm' (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hq0.le, eLpNorm']
  exact ENNReal.rpow_le_rpow hi (by positivity)
end MeasureTheory
