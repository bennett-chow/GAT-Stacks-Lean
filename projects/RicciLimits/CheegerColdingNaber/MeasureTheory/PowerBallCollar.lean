/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.WeakBallComparison
import Mathlib.Tactic

/-! Uniform annular decay from sharp power-volume comparison. -/
noncomputable section
open Set Metric MeasureTheory
open scoped NNReal ENNReal
namespace MeasureTheory

/-- Sharp closed-ball power comparison gives the same real-valued open-ball
comparison. Null spheres are derived from the continuous power profile. -/
theorem ball_power_ratio_real
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (z : X) (d : ℕ) {S : ℝ}
    (hcomp : ∀ a b : ℝ, 0 < a → a ≤ b → b < S →
      μ (closedBall z b) ≤ ENNReal.ofReal ((b / a) ^ d) * μ (closedBall z a))
    {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hsS : s < S) :
    μ.real (ball z s) ≤ (s / r) ^ d * μ.real (ball z r) := by
  let ν : FiniteMeasure X := ⟨μ, inferInstance⟩
  have hclosed (t : ℝ) (ht : 0 < t) (htS : t < S) :
      μ (closedBall z t) = μ (ball z t) := by
    have heq := ν.closedBall_eq_ball_of_ratio_bound z (fun a : ℝ => a ^ d) ht
      (continuous_id.pow d).continuousAt (pow_pos ht d).ne' (fun a ha hat => by
        apply ENNReal.coe_le_coe.mp
        simpa only [ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal,
          FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, div_pow] using!
          hcomp a t ha hat.le htS)
    simpa only [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure] using!
      congrArg (fun x : ℝ≥0 => (x : ℝ≥0∞)) heq
  have hh := hcomp r s hr hrs hsS
  rw [hclosed r hr (hrs.trans_lt hsS), hclosed s (hr.trans_le hrs) hsS] at hh
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hh
  simpa only [Measure.real, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg (div_nonneg (hr.le.trans hrs) hr.le) d)] using hreal

/-- Power comparison produces a scale-independent relative collar estimate.
The coefficient tends to zero with the enlargement parameter. -/
theorem ball_collar_real_le_of_power_ratio
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (z : X) (d : ℕ) {S r δ : ℝ}
    (hcomp : ∀ a b : ℝ, 0 < a → a ≤ b → b < S →
      μ (closedBall z b) ≤ ENNReal.ofReal ((b / a) ^ d) * μ (closedBall z a))
    (hr : 0 < r) (hδ : 0 ≤ δ) (hmargin : (1 + δ) * r < S) :
    μ.real (ball z ((1 + δ) * r) \ ball z r) ≤
      ((1 + δ) ^ d - 1) * μ.real (ball z r) := by
  have hrr : r ≤ (1 + δ) * r := by nlinarith
  have hh := ball_power_ratio_real μ z d hcomp hr hrr hmargin
  have heq : ((1 + δ) * r) / r = 1 + δ := by field_simp
  rw [heq] at hh
  rw [measureReal_sdiff (ball_subset_ball hrr) isOpen_ball.measurableSet]
  nlinarith
end MeasureTheory
