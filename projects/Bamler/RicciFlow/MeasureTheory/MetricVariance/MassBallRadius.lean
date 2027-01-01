/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.MetricVariance
import RicciFlow.MeasureTheory.Measure.MassBallRadius

/-!
# Bounding the locations of balls with a prescribed positive mass

A centered second-moment bound makes the far tail smaller than the mass of
each selected ball, so all selected centers lie within a controlled radius.
-/

open Metric
open scoped ENNReal

namespace MeasureTheory
/-- A centered variance bound controls the location of every sufficiently
heavy closed ball. -/
theorem dist_le_add_of_metricVariance_and_mass
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) {x₀ c : X} {R r : ℝ} {V b : ℝ≥0∞}
    (hR : 0 < R) (hV : metricVariance (Measure.dirac x₀) μ ≤ V)
    (hsmall : V < b * ENNReal.ofReal R ^ 2)
    (hmass : b ≤ μ (closedBall c r)) :
    dist x₀ c ≤ R + r := by
  apply dist_le_add_of_mass_ball μ (hmass := hmass)
  apply lt_of_le_of_lt (measure_compl_ball_le_metricVariance_div μ x₀ hR)
  apply lt_of_le_of_lt (ENNReal.div_le_div_right hV _)
  exact (ENNReal.div_lt_iff (Or.inl (by positivity : ENNReal.ofReal R ^ 2 ≠ 0))
    (Or.inl (by finiteness : ENNReal.ofReal R ^ 2 ≠ ∞))).mpr hsmall
end MeasureTheory
