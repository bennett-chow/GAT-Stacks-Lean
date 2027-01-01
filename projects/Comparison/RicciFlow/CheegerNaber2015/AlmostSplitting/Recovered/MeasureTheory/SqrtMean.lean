/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.MeasureTheory.MeanSquare

/-! Nonnegative square-root means from genuine normalized second moments.
Factored from the existing Hessian-contraction proof for shared reuse. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace MeasureTheory

/-- On a probability space, a nonnegative integrable field whose mean is at
most ε² has square-root mean at most ε, for every nonnegative ε. -/
theorem lintegral_sqrt_le_of_integral_le_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {f : X → ℝ} (hf : Integrable f μ)
    (hf0 : ∀ᵐ x ∂μ, 0 ≤ f x) {ε : ℝ} (hε : 0 ≤ ε)
    (hE : (∫ x, f x ∂μ) ≤ ε ^ 2) :
    (∫⁻ x, ENNReal.ofReal (Real.sqrt (f x)) ∂μ) ≤ ENNReal.ofReal ε := by
  have hm := (Real.continuous_sqrt.measurable.comp_aemeasurable hf.aemeasurable).ennreal_ofReal
  have hs := MeasureTheory.sq_lintegral_le_lintegral_sq hm
  have heq : (∫⁻ x, ENNReal.ofReal (Real.sqrt (f x)) ^ 2 ∂μ) =
      ENNReal.ofReal (∫ x, f x ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hf hf0]
    apply lintegral_congr_ae
    filter_upwards [hf0] with x hx
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hx]
  change (∫⁻ x, ENNReal.ofReal (Real.sqrt (f x)) ∂μ) ^ 2 ≤
    ∫⁻ x, ENNReal.ofReal (Real.sqrt (f x)) ^ 2 ∂μ at hs
  rw [heq] at hs
  have hh := hs.trans (ENNReal.ofReal_le_ofReal hE)
  rw [ENNReal.ofReal_pow hε] at hh
  exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp
    (by simpa only [ENNReal.rpow_two] using hh)

end MeasureTheory
