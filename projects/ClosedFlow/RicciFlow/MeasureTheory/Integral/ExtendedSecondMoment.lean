/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# Extended probability second-moment inequalities

Cauchy-Schwarz and Jensen retain infinite nonnegative moments.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology

namespace ENNReal

/-- Extended Cauchy-Schwarz against a probability measure, including infinite moments. -/
theorem lintegral_le_rpow_half_lintegral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) :
    (∫⁻ x, f x ∂μ) ≤ (∫⁻ x, f x ^ 2 ∂μ) ^ (1 / 2 : ℝ) := by
  have h := lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf
    (aemeasurable_const : AEMeasurable (fun _ : Ω => (1 : ℝ≥0∞)) μ)
  simpa only [Pi.mul_apply, mul_one, one_rpow, lintegral_const, measure_univ,
    mul_one, one_rpow, one_pow, rpow_ofNat] using h

/-- Jensen's square inequality for extended nonnegative integrals under a probability. -/
theorem sq_lintegral_le_lintegral_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ≥0∞} (hf : AEMeasurable f μ) :
    (∫⁻ x, f x ∂μ) ^ 2 ≤ ∫⁻ x, f x ^ 2 ∂μ := by
  have h := pow_le_pow_left' (lintegral_le_rpow_half_lintegral_sq hf) 2
  have hs (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ 2 = a := by
    rw [← rpow_natCast, ← rpow_mul]
    norm_num
  simpa only [hs] using h

end ENNReal
