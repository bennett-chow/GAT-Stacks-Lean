/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Finite total mass obstructs positive-dimensional lower growth at every large radius. -/

noncomputable section
open Set Metric MeasureTheory
open scoped ENNReal
namespace MeasureTheory
variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- A finite measure has less ball mass than any fixed positive polynomial at some
arbitrarily large radius. No boundedness or regularity of the metric space is needed. -/
theorem exists_ball_mass_lt_power_of_finite (μ : Measure X) (hμ : μ univ ≠ ⊤)
    (x : X) {k : ℕ} (hk : 0 < k) {C : ℝ} (hC : 0 < C) (R : ℝ) :
    ∃ r : ℝ, 0 < r ∧ R ≤ r ∧ μ (ball x r) < ENNReal.ofReal (C * r ^ k) := by
  let r := max (R + 1) (max 1 ((μ univ).toReal / C + 1))
  have hr₁ : 1 ≤ r := (le_max_left _ _).trans (le_max_right _ _)
  have hrR : R ≤ r := (by linarith : R ≤ R + 1).trans (le_max_left _ _)
  have hrμ : (μ univ).toReal / C + 1 ≤ r :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hr : 0 < r := zero_lt_one.trans_le hr₁
  have hpow : r ≤ r ^ k := le_self_pow₀ hr₁ hk.ne'
  have hμr : (μ univ).toReal < r * C := (div_lt_iff₀ hC).mp (by linarith)
  have hreal : (μ univ).toReal < C * r ^ k := by
    nlinarith only [hμr, mul_le_mul_of_nonneg_left hpow hC.le]
  have hmass : μ univ < ENNReal.ofReal (C * r ^ k) := by
    apply (ENNReal.toReal_lt_toReal hμ ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal (show 0 ≤ C * r ^ k by positivity)] using hreal
  exact ⟨r, hr, hrR, (measure_mono (subset_univ _)).trans_lt hmass⟩

/-- A positive-dimensional lower Ahlfors bound cannot hold at all large radii
for a finite measure. Local geometric contracts must retain an upper scale. -/
theorem not_ball_power_lowerBound_of_finite (μ : Measure X) (hμ : μ univ ≠ ⊤)
    (x : X) {k : ℕ} (hk : 0 < k) {C : ℝ} (hC : 0 < C) (R : ℝ) :
    ¬ ∀ r : ℝ, 0 < r → R ≤ r → ENNReal.ofReal (C * r ^ k) ≤ μ (ball x r) := by
  intro h
  obtain ⟨r, hr, hR, hm⟩ := exists_ball_mass_lt_power_of_finite μ hμ x hk hC R
  exact (not_lt_of_ge (h r hr hR)) hm
end MeasureTheory
