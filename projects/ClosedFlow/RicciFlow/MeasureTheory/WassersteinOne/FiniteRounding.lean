/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.FiniteRounding
import RicciFlow.MeasureTheory.WassersteinOne.FiniteWeightCost

/-!
# Quantitative rational approximation in finite transport spaces

Rounding a probability on `k` points to denominator `N` costs at most
`D * k / (2 * N)` when all distances are at most `D`.
-/

open MeasureTheory
open scoped ENNReal

namespace MeasureTheory.ProbabilityMeasure
/-- A finite probability has a normalized rational approximation with the
correct diameter-times-atom-count transport error. -/
theorem exists_rational_wassersteinOnePrimal_approx
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MeasurableSingletonClass X] [Fintype X]
    (μ : ProbabilityMeasure X) {D : ℝ≥0∞} (hD : ∀ x y : X, edist x y ≤ D)
    {N : ℕ} (hN : 0 < N) :
    ∃ (ν : ProbabilityMeasure X) (m : X → ℕ), (∑ x, m x) = N ∧
      (∀ x, (ν : Measure X).real {x} = (m x : ℝ) / N) ∧
      wassersteinOnePrimal μ ν ≤ D * ENNReal.ofReal ((Fintype.card X : ℝ) / (2 * N)) := by
  obtain ⟨ν, m, hm, hatom, herr⟩ := exists_nat_weights_approx μ hN
  refine ⟨ν, m, hm, hatom, ?_⟩
  apply (wassersteinOnePrimal_le_half_sum_abs μ ν hD).trans
  apply mul_le_mul' le_rfl
  apply ENNReal.ofReal_le_ofReal
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun x _ => herr x)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  calc
    (∑ x, |(μ : Measure X).real {x} - (ν : Measure X).real {x}|) / 2 ≤
        (Fintype.card X * (1 / (N : ℝ))) / 2 := by gcongr
    _ = (Fintype.card X : ℝ) / (2 * N) := by ring
end MeasureTheory.ProbabilityMeasure
