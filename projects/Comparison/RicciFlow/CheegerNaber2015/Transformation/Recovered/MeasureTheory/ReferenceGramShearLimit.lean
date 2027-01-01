/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.Recovered.MeasureTheory.GramShearLimit
import RicciFlow.CheegerNaber2015.Scalar.Recovered.MeasureTheory.SquareMeanLimit
import RicciFlow.CheegerNaber2015.Laplacian.Analysis.LinearAlgebra.MeanGram

/-! Actual reference means give bounded coefficients and cancel the original mixed errors. -/
noncomputable section
open Finset
namespace MeasureTheory
open Filter
open scoped Topology ENNReal

/-- Reference-measure square bounds control the actual mean coefficients.
Square oscillation about those means and first Gram convergence then give
vanishing corrected mixed entries on a possibly different observation measure. -/
theorem tendsto_mixed_gram_sub_reference_means_zero
    {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)]
    {E : ∀ i, X i → Type*} [∀ i x, NormedAddCommGroup (E i x)]
    [∀ i x, InnerProductSpace ℝ (E i x)]
    (μ ν : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] {n : ℕ}
    (u : ∀ i x, Fin n → E i x) (w : ∀ i x, E i x)
    {ε : ℝ} (hε : 0 ≤ ε)
    (href : ∀ᶠ i in atTop, ∀ a,
      MemLp (fun x => inner ℝ (u i x a) (w i x)) 2 (ν i) ∧
        (∫ x, (inner ℝ (u i x a) (w i x)) ^ 2 ∂ν i) ≤ ε ^ 2)
    (hm : ∀ᶠ i in atTop, ∀ a,
      AEMeasurable (fun x => inner ℝ (u i x a) (w i x)) (μ i))
    (hG : ∀ᶠ i in atTop, ∀ a b,
      AEMeasurable (fun x => inner ℝ (u i x a) (u i x b)) (μ i))
    (hGzero : ∀ a b, Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
      |inner ℝ (u i x a) (u i x b) - if a = b then 1 else 0| ∂μ i) atTop (𝓝 0)) :
    let c := fun i a => ∫ y, inner ℝ (u i y a) (w i y) ∂ν i
    (∀ a, Tendsto (fun i => ∫⁻ x,
      ‖inner ℝ (u i x a) (w i x) - c i a‖ₑ ^ 2 ∂μ i) atTop (𝓝 0)) →
    (∀ᶠ i in atTop, ∀ a, |c i a| ≤ ε) ∧
      ∀ a, Tendsto (fun i => ∫⁻ x, ENNReal.ofReal
        |inner ℝ (u i x a) (w i x - ∑ b, c i b • u i x b)| ∂μ i) atTop (𝓝 0) := by
  classical
  dsimp only
  intro hosc
  let c (i : ℕ) (a : Fin n) := ∫ y, inner ℝ (u i y a) (w i y) ∂ν i
  have hc : ∀ᶠ i in atTop, ∀ a, |c i a| ≤ ε := by
    filter_upwards [href] with i hi
    intro a
    have hp := abs_integral_sub_le_of_sq_error (μ := ν i) (c := 0) hε
      (by simpa only [sub_zero] using (hi a).1)
      (by simpa only [sub_zero] using (hi a).2)
    simpa only [sub_zero] using hp
  refine ⟨hc, ?_⟩
  apply tendsto_mixed_gram_sub_sum_smul_zero μ u w c hε hc hG ?_ hGzero
  intro a
  have hma : ∀ᶠ i in atTop,
      AEMeasurable (fun x => ‖inner ℝ (u i x a) (w i x) - c i a‖ₑ) (μ i) := by
    filter_upwards [hm] with i hi
    exact ((hi a).sub_const (c i a)).enorm
  have ht := tendsto_lintegral_zero_of_square_mean_zero μ
    (fun i x => ‖inner ℝ (u i x a) (w i x) - c i a‖ₑ) hma (hosc a)
  simpa only [← ofReal_norm, Real.norm_eq_abs] using ht
end MeasureTheory
