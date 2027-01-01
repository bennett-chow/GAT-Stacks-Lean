/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.MeasureTheory.PowerBallCollar

/-! Uniform outer-to-inner mass factors for the controlled continuity cover. -/
noncomputable section
open Set Metric MeasureTheory
open scoped NNReal ENNReal
namespace MeasureTheory

/-- A specified outer-to-inner radius ratio gives an explicit power-volume
factor. The inner sphere is derived to be null from sharp comparison. -/
theorem closedBall_triple_le_radius_ratio_ball
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (z : X) (d : ℕ) {S R r Λ : ℝ}
    (hcomp : ∀ a b : ℝ, 0 < a → a ≤ b → b < S →
      μ (closedBall z b) ≤ ENNReal.ofReal ((b / a) ^ d) * μ (closedBall z a))
    (hr : 0 < r) (hrR : r ≤ R) (hscale : R ≤ Λ * r) (hS : 3 * R < S) :
    μ.real (closedBall z (3 * R)) ≤ (3 * Λ) ^ d * μ.real (ball z r) := by
  have hR : 0 < R := hr.trans_le hrR
  have hrS : r < S := by linarith
  let ν : FiniteMeasure X := ⟨μ, inferInstance⟩
  have hn := ν.sphere_null_of_ratio_bound z (fun a : ℝ => a ^ d) hr
    (continuous_id.pow d).continuousAt (pow_pos hr d).ne' (fun a ha har => by
      apply ENNReal.coe_le_coe.mp
      simpa only [ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal,
        FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure, div_pow] using!
        hcomp a r ha har.le hrS)
  have hn' : μ (sphere z r) = 0 := hn
  have hclosed : μ (closedBall z r) = μ (ball z r) := by
    rw [← closedBall_sdiff_sphere, measure_sdiff_null hn']
  have hh := hcomp r (3 * R) hr (by linarith) hS
  rw [hclosed] at hh
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hh
  have hquot : 0 ≤ (3 * R) / r := by positivity
  have hreal' : μ.real (closedBall z (3 * R)) ≤
      ((3 * R) / r) ^ d * μ.real (ball z r) := by
    simpa only [Measure.real, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (pow_nonneg hquot d)] using hreal
  have hratio : (3 * R) / r ≤ 3 * Λ := (div_le_iff₀ hr).mpr (by linarith)
  exact hreal'.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hquot hratio d) measureReal_nonneg)

/-- Sharp power comparison bounds the triple outer ball by six to the
 dimension times the inner ball whenever the inner radius is at least half.
The inner sphere is proved null from the comparison. -/
theorem closedBall_triple_le_six_pow_ball
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] (z : X) (d : ℕ) {S R r : ℝ}
    (hcomp : ∀ a b : ℝ, 0 < a → a ≤ b → b < S →
      μ (closedBall z b) ≤ ENNReal.ofReal ((b / a) ^ d) * μ (closedBall z a))
    (hR : 0 < R) (hhalf : R / 2 ≤ r) (hrR : r ≤ R) (hS : 3 * R < S) :
    μ.real (closedBall z (3 * R)) ≤ (6 : ℝ) ^ d * μ.real (ball z r) := by
  have hr : 0 < r := (half_pos hR).trans_le hhalf
  simpa only [show (3 : ℝ) * 2 = 6 by norm_num] using
    closedBall_triple_le_radius_ratio_ball μ z d hcomp hr hrR
      (show R ≤ 2 * r by linarith) hS

end MeasureTheory
