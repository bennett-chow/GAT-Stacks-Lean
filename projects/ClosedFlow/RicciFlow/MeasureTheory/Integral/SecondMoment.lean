/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# First moments and second moments
-/

open scoped ENNReal

namespace MeasureTheory

/-- On a probability space, the first moment is bounded by the square root of
the second moment. Both moments may be infinite. -/
theorem lintegral_le_lintegral_sq_rpow_half {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) :
    (∫⁻ x, f x ∂μ) ≤ (∫⁻ x, f x ^ 2 ∂μ) ^ (1 / (2 : ℝ)) := by
  simpa only [Pi.mul_apply, ENNReal.rpow_two, one_pow, lintegral_one,
    measure_univ, ENNReal.one_rpow, mul_one] using
    ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
      hf (measurable_const.aemeasurable (f := fun _ : α => (1 : ℝ≥0∞)))

end MeasureTheory
