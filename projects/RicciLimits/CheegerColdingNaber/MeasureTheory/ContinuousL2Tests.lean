/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.ContinuousTestL2Transport
import Mathlib.MeasureTheory.Function.ContinuousMapDense

/-! Continuous scalar tests determine canonical L2 elements and their norm bounds. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal Topology RealInnerProductSpace
namespace MeasureTheory

/-- Pairing a canonical real L2 element with a continuous function is the actual integral. -/
theorem inner_continuous_toLp_eq_integral
    {Z : Type*} [TopologicalSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (f : Lp ℝ 2 μ) (T : C(Z, ℝ)) :
    inner ℝ f (ContinuousMap.toLp 2 μ ℝ T) = ∫ z, f z * T z ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) μ (𝕜 := ℝ) T] with z hz
  simp only [hz, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Actual integrals against all continuous functions determine a canonical L2 element. -/
theorem Lp.eq_of_integral_mul_continuous_eq
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (f g : Lp ℝ 2 μ)
    (h : ∀ T : C(Z, ℝ), (∫ z, f z * T z ∂μ) = ∫ z, g z * T z ∂μ) : f = g := by
  apply ext_inner_right ℝ
  intro v
  refine (ContinuousMap.toLp_denseRange ℝ μ ℝ
    (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).induction_on v ?_ ?_
  · exact isClosed_eq (continuous_const.inner continuous_id)
      (continuous_const.inner continuous_id)
  · intro T
    simpa only [inner_continuous_toLp_eq_integral] using h T

/-- A bound on all continuous scalar tests gives the same bound on the L2 norm. -/
theorem Lp.norm_le_of_continuous_inner_bound
    {Z : Type*} [MetricSpace Z] [CompactSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (μ : Measure Z) [IsFiniteMeasure μ] (f : Lp ℝ 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ T : C(Z, ℝ), |∫ z, f z * T z ∂μ| ≤
      C * ‖ContinuousMap.toLp 2 μ ℝ T‖) : ‖f‖ ≤ C := by
  have hall : ∀ v : Lp ℝ 2 μ, |inner ℝ f v| ≤ C * ‖v‖ := by
    intro v
    refine (ContinuousMap.toLp_denseRange ℝ μ ℝ
      (by norm_num : (2 : ℝ≥0∞) ≠ ∞)).induction_on v ?_ ?_
    · exact isClosed_le (continuous_const.inner continuous_id).abs
        (continuous_const.mul continuous_norm)
    · intro T
      simpa only [inner_continuous_toLp_eq_integral] using h T
  have hh := hall f
  rw [real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at hh
  nlinarith [norm_nonneg f]
end MeasureTheory
