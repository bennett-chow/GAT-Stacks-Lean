/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Conversion of real normalized estimates into extended positive mass estimates. -/

noncomputable section

open MeasureTheory Filter
open scoped ENNReal

namespace MeasureTheory

/-- A nonnegative integrable quotient has the same extended integral when its
numerator vanishes almost everywhere on the zero-denominator set. A positive
numerator above zero denominator is assigned infinite weight. -/
theorem lintegral_ofReal_div_ofReal_eq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f w : X → ℝ} (hf : ∀ᵐ x ∂μ, 0 ≤ f x) (hw : ∀ᵐ x ∂μ, 0 ≤ w x)
    (hzero : ∀ᵐ x ∂μ, w x = 0 → f x = 0) (hint : Integrable (fun x => f x / w x) μ) :
    (∫⁻ x, ENNReal.ofReal (f x) / ENNReal.ofReal (w x) ∂μ) =
      ENNReal.ofReal (∫ x, f x / w x ∂μ) := by
  rw [ofReal_integral_eq_lintegral_ofReal hint (hf.and hw |>.mono fun _ h => div_nonneg h.1 h.2)]
  refine lintegral_congr_ae ?_
  filter_upwards [hw, hzero] with x hx hz
  by_cases h : w x = 0
  · simp [h, hz h]
  · exact (ENNReal.ofReal_div_of_pos (lt_of_le_of_ne hx (Ne.symm h))).symm

/-- For a finite mass and finite positive normalizer, a strict bound on the
ordinary real normalized mass gives the strict extended mass bound. -/
theorem mass_lt_of_toReal_div_lt {v m : ℝ≥0∞} {ε : ℝ}
    (hv : v ≠ ⊤) (hm : m ≠ ⊤) (hm0 : m ≠ 0) (hε : 0 < ε)
    (h : v.toReal / m.toReal < ε) : v < ENNReal.ofReal ε * m := by
  have hmpos := ENNReal.toReal_pos hm0 hm
  have hl := (ENNReal.ofReal_lt_ofReal_iff (mul_pos hε hmpos)).mpr ((div_lt_iff₀ hmpos).mp h)
  simpa only [ENNReal.ofReal_mul hε.le, ENNReal.ofReal_toReal hv, ENNReal.ofReal_toReal hm] using hl

end MeasureTheory
