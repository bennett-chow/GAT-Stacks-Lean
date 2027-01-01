/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp

/-!
# Power-mean inequalities for extended integrals

On a probability space the `p`-th power mean of an extended nonnegative function
is monotone in the real exponent `0 < p`; this is Mathlib's
`eLpNorm'_le_eLpNorm'_of_exponent_le`, since `eLpNorm' f p μ = (∫⁻ f ^ p ∂μ) ^ (1 / p)`
for extended nonnegative `f`. In particular the mean is at most the `p`-th power mean for
every real `1 ≤ p`. Infinite integrals are allowed on both sides. This is the Hölder/Jensen
step used to compare transport costs with different exponents.
-/

open scoped ENNReal

namespace MeasureTheory

/-- On a probability space, the mean of an extended nonnegative function is at
most its `p`-th power mean, for every real `1 ≤ p`. -/
theorem lintegral_le_rpow_lintegral_rpow {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    {p : ℝ} (hp : 1 ≤ p) :
    ∫⁻ a, f a ∂μ ≤ (∫⁻ a, f a ^ p ∂μ) ^ (1 / p) := by
  simpa [eLpNorm'_eq_lintegral_enorm] using
    eLpNorm'_le_eLpNorm'_of_exponent_le one_pos hp μ hf.aestronglyMeasurable

/-- The `p`-th power of the mean is at most the mean of the `p`-th power on a
probability space, for every real `1 ≤ p`. -/
theorem rpow_lintegral_le_lintegral_rpow {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {f : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ a, f a ∂μ) ^ p ≤ ∫⁻ a, f a ^ p ∂μ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  calc
    _ ≤ ((∫⁻ a, f a ^ p ∂μ) ^ (1 / p)) ^ p :=
      ENNReal.rpow_le_rpow (lintegral_le_rpow_lintegral_rpow μ hf hp) hp0.le
    _ = _ := by rw [one_div, ENNReal.rpow_inv_rpow hp0.ne']

end MeasureTheory
