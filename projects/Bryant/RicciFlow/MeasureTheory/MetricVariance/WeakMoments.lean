/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.MetricVariance.BallMoment
import RicciFlow.MeasureTheory.Measure.WeakBallMass

/-!
# Weak convergence and uniformly bounded centered moments

Weak convergence anchors a family with bounded self-variance in one common ball.
The ball-mass estimate then gives a finite uniform bound for the second moments
about any chosen point. This is a prerequisite for first-moment tail control.
-/

open Filter
open scoped ENNReal Topology

namespace MeasureTheory.ProbabilityMeasure

/-- Weak convergence and an eventual finite self-variance bound give an eventual
finite second-moment bound about every fixed point. -/
theorem exists_eventually_metricVariance_dirac_le_of_tendsto
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X]
    {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs l (𝓝 μ)) (x : X) {C : NNReal}
    (hvar : ∀ᶠ i in l, metricVariance (μs i : Measure X) (μs i : Measure X) ≤ C) :
    ∃ K : NNReal, ∀ᶠ i in l, metricVariance (Measure.dirac x) (μs i : Measure X) ≤ K := by
  have hhalf : (1 / 2 : ℝ≥0∞) < 1 := by
    rw [ENNReal.div_lt_iff (by norm_num) (by norm_num)]
    norm_num
  obtain ⟨R, _hR, hmass⟩ := exists_pos_eventually_lt_measure_ball hμ x hhalf
  refine ⟨2 * Real.toNNReal R ^ 2 + 4 * C, ?_⟩
  filter_upwards [hmass, hvar] with i hi hvi
  have hb := metricVariance_dirac_le_of_half_le_measure_ball (μs i : Measure X) x R hi.le
  have hh := hb.trans (add_le_add le_rfl (mul_le_mul le_rfl hvi bot_le bot_le))
  simpa only [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_pow,
    ENNReal.coe_ofNat, ENNReal.ofReal] using hh

end MeasureTheory.ProbabilityMeasure
