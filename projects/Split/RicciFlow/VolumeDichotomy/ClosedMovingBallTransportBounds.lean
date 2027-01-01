import RicciFlow.MeasureTheory.WassersteinOne.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Finite transport chaining and dyadic physical-radius sums

These pieces use the already-selected compact Wasserstein API and do not
require registration of the newer closed-flow transport modules.
-/
noncomputable section
open MeasureTheory
open scoped BigOperators
namespace RicciFlow.VolumeDichotomy

/-- Finite chaining for the real cost of actual probability measures on a
single compact metric space. The one metric is fixed for the entire chain. -/
theorem closedMovingBall_probability_chain_le
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [CompactSpace X] (μ : ℕ → ProbabilityMeasure X) (n : ℕ) :
    (ProbabilityMeasure.wassersteinOne (μ 0) (μ n)).toReal ≤
      ∑ i ∈ Finset.range n, (ProbabilityMeasure.wassersteinOne (μ i) (μ (i + 1))).toReal := by
  induction n with
  | zero => simp only [ProbabilityMeasure.wassersteinOne_self, ENNReal.toReal_zero,
      Finset.range_zero, Finset.sum_empty, le_refl]
  | succ n ih =>
    have ht := ProbabilityMeasure.wassersteinOne_toReal_triangle (μ 0) (μ n) (μ (n + 1))
    rw [Finset.sum_range_succ]
    linarith only [ht, ih]

/-- A numerical geometric-series bound uniform in the number of dyadic strips. -/
theorem closedMovingBall_dyadic_radius_sum_le (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (Real.sqrt 2) ^ k) ≤ 4 * (Real.sqrt 2) ^ n := by
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hp := Real.sqrt_nonneg (2 : ℝ)
  have hc : 4 ≤ 3 * Real.sqrt 2 := by nlinarith
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hmul := mul_le_mul_of_nonneg_right hc (pow_nonneg hp n)
    nlinarith only [ih, hmul]

/-- In particular the sum of the dyadic physical radii is O(sqrt q), with
an absolute coefficient and no dependence on the number of strips. -/
theorem closedMovingBall_dyadic_radius_sum_le_sqrt {q : ℝ} (n : ℕ)
    (hn : (2 : ℝ) ^ n ≤ q) :
    (∑ k ∈ Finset.range (n + 1), (Real.sqrt 2) ^ k) ≤ 4 * Real.sqrt q := by
  have hp : 0 ≤ (Real.sqrt 2) ^ n := pow_nonneg (Real.sqrt_nonneg _) _
  have hq : 0 ≤ q := (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) n).trans hn
  have he : ((Real.sqrt 2) ^ n) ^ 2 = (2 : ℝ) ^ n := by
    rw [← pow_mul, Nat.mul_comm n 2, pow_mul, Real.sq_sqrt (by norm_num)]
  have hroot : (Real.sqrt 2) ^ n ≤ Real.sqrt q := by
    nlinarith [Real.sq_sqrt hq, Real.sqrt_nonneg q]
  exact (closedMovingBall_dyadic_radius_sum_le n).trans (by linarith)

end RicciFlow.VolumeDichotomy
