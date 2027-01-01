/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Tactic.Linarith

/-!
# Locating a ball from its mass

A ball with more mass than the complement of another ball must meet that ball.
The triangle inequality therefore controls the distance between their centers.
-/

open Set Metric
open scoped ENNReal

namespace MeasureTheory
/-- A closed ball with mass exceeding the mass outside a centered open ball
has its center within the sum of the radii. -/
theorem dist_le_add_of_mass_ball
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (μ : Measure X) {x₀ c : X} {R r : ℝ} {b : ℝ≥0∞}
    (htail : μ (ball x₀ R)ᶜ < b) (hmass : b ≤ μ (closedBall c r)) :
    dist x₀ c ≤ R + r := by
  by_contra h
  have hdist : R + r < dist x₀ c := lt_of_not_ge h
  have hsub : closedBall c r ⊆ (ball x₀ R)ᶜ := by
    intro y hy hy'
    have htri := dist_triangle x₀ y c
    have hyc : dist y c ≤ r := hy
    have hyx : dist x₀ y < R := by simpa only [mem_ball, dist_comm] using hy'
    linarith
  exact (not_le_of_gt htail) (hmass.trans (measure_mono hsub))
end MeasureTheory
