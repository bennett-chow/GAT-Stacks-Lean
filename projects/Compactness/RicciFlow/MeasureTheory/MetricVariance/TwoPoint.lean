/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.MetricVariance.Triangle
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
/-! # Equal-weight two-point probabilities
The points may coincide. The real integral formula and finite variance provide
actual test probabilities for kernel-distance continuity.
-/
open MeasureTheory
open scoped ENNReal
namespace MeasureTheory.ProbabilityMeasure
/-- The equal-weight probability on two supplied points, which may coincide. -/
noncomputable def uniformPair {X : Type*} [MeasurableSpace X] (x y : X) :
    ProbabilityMeasure X :=
  ⟨(1 / 2 : ℝ≥0∞) • Measure.dirac x + (1 / 2 : ℝ≥0∞) • Measure.dirac y, by
    constructor
    norm_num [Measure.add_apply, Measure.smul_apply]
    rw [← mul_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)⟩

/-- The underlying measure of the equal-weight two-point probability. -/
theorem coe_uniformPair {X : Type*} [MeasurableSpace X] (x y : X) :
    (uniformPair x y : Measure X) =
      (1 / 2 : ℝ≥0∞) • Measure.dirac x + (1 / 2 : ℝ≥0∞) • Measure.dirac y := rfl

/-- Integrating a real function against a two-point probability is averaging. -/
theorem integral_uniformPair {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (x y : X) (f : X → ℝ) :
    (∫ z, f z ∂(uniformPair x y : Measure X)) = (f x + f y) / 2 := by
  rw [coe_uniformPair]
  have hx : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac x) :=
    (integrable_dirac (by finiteness)).smul_measure (by finiteness)
  have hy : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac y) :=
    (integrable_dirac (by finiteness)).smul_measure (by finiteness)
  rw [integral_add_measure hx hy, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num
  ring

/-- The variance of an equal-weight pair is half its squared separation. -/
theorem metricVariance_uniformPair {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (x y : X) :
    metricVariance (uniformPair x y : Measure X) (uniformPair x y) =
      (edist x y) ^ 2 / 2 := by
  have hhalf : (1 / 2 : ℝ≥0∞) + 1 / 2 = 1 := by
    rw [one_div, ← mul_two]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)
  simp only [coe_uniformPair, metricVariance, lintegral_add_measure,
    lintegral_smul_measure, lintegral_dirac, edist_self, zero_pow (by norm_num : (2 : ℕ) ≠ 0),
    edist_comm y x]
  calc
    _ = (1 / 2 : ℝ≥0∞) * (1 / 2 + 1 / 2) * edist x y ^ 2 := by ring
    _ = _ := by rw [hhalf]; simp [ENNReal.div_eq_inv_mul, mul_comm]

/-- Every two-point probability has finite variance. -/
theorem metricVariance_uniformPair_ne_top {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (x y : X) :
    metricVariance (uniformPair x y : Measure X) (uniformPair x y) ≠ ∞ := by
  rw [metricVariance_uniformPair]
  finiteness
end MeasureTheory.ProbabilityMeasure
