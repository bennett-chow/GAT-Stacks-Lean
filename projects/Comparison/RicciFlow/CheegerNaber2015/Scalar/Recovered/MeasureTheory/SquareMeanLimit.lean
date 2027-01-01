/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.MeasureTheory.MeanSquare
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Vanishing square means imply vanishing first means on varying probability spaces. -/
noncomputable section
namespace MeasureTheory
open Filter
open scoped Topology ENNReal

/-- A canonical nonnegative square-mean limit controls the first mean, requiring
only eventual almost-everywhere measurability and no integrability premise. -/
theorem tendsto_lintegral_zero_of_square_mean_zero
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (f : ∀ i, X i → ℝ≥0∞) (hf : ∀ᶠ i in atTop, AEMeasurable (f i) (μ i))
    (hzero : Tendsto (fun i => ∫⁻ x, f i x ^ 2 ∂μ i) atTop (𝓝 0)) :
    Tendsto (fun i => ∫⁻ x, f i x ∂μ i) atTop (𝓝 0) := by
  have heq (a : ℝ≥0∞) : (a ^ 2) ^ (1 / 2 : ℝ) = a := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hb : ∀ᶠ i in atTop, (∫⁻ x, f i x ∂μ i) ≤
      (∫⁻ x, f i x ^ 2 ∂μ i) ^ (1 / 2 : ℝ) := by
    filter_upwards [hf] with i hi
    have hp := ENNReal.rpow_le_rpow (sq_lintegral_le_lintegral_sq hi)
      (by norm_num : (0 : ℝ) ≤ 1 / 2)
    simpa only [heq] using hp
  have ht := hzero.ennrpow_const (1 / 2 : ℝ)
  rw [ENNReal.zero_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => bot_le) hb
end MeasureTheory
