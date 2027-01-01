/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.L2Norm

/-! Squared L2 distances as actual nonnegative integrals. -/
noncomputable section
open MeasureTheory
open scoped ENNReal

/-- The canonical squared L2 distance equals the nonnegative squared-error
integral of its actual almost-everywhere representatives. -/
theorem MeasureTheory.Lp.ofReal_norm_sub_sq_eq_lintegral
    {X : Type*} [MeasurableSpace X] {μ : Measure X} (a b : Lp ℝ 2 μ) :
    ENNReal.ofReal (‖a - b‖ ^ 2) = ∫⁻ x, ‖a x - b x‖ₑ ^ 2 ∂μ := by
  rw [Lp.norm_sq_eq_integral_sq,
    ofReal_integral_eq_lintegral_ofReal (Lp.memLp (a - b)).integrable_sq
      (Filter.Eventually.of_forall fun x => sq_nonneg _)]
  apply lintegral_congr_ae
  filter_upwards [Lp.coeFn_sub a b] with x hx
  rw [hx]
  change ENNReal.ofReal ((a x - b x) ^ 2) = ‖a x - b x‖ₑ ^ 2
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
