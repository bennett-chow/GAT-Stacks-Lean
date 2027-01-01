/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# A common ball with positive mass under weak convergence

A weakly convergent family of probability measures eventually gives any chosen
mass strictly less than one to a fixed positive-radius ball about a given point.
This is the anchoring step for turning self-variance into fixed-center moments.
-/

open Filter
open scoped ENNReal Topology

namespace MeasureTheory.ProbabilityMeasure

/-- Weak convergence eventually puts more than any prescribed mass below one
inside one fixed positive-radius ball about the chosen center. -/
theorem exists_pos_eventually_lt_measure_ball
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {ι : Type*} {l : Filter ι} {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X}
    (hμ : Tendsto μs l (𝓝 μ)) (x : X) {a : ℝ≥0∞} (ha : a < 1) :
    ∃ R > 0, ∀ᶠ i in l, a < (μs i : Measure X) (Metric.ball x R) := by
  have hm : Monotone (fun n : ℕ => Metric.ball x (n : ℝ)) := fun m n h =>
    Metric.ball_subset_ball (by exact_mod_cast h)
  have ht : Tendsto (fun n : ℕ => (μ : Measure X) (Metric.ball x (n : ℝ))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Metric.iUnion_ball_nat, measure_univ] using
      (tendsto_measure_iUnion_atTop (μ := (μ : Measure X)) hm)
  obtain ⟨n, hn⟩ := (ht.eventually (isOpen_Ioi.mem_nhds ha)).exists
  refine ⟨(n : ℝ) + 1, by positivity, ?_⟩
  exact eventually_lt_of_lt_liminf
    ((hn.trans_le (measure_mono (Metric.ball_subset_ball (by linarith)))).trans_le
    (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hμ Metric.isOpen_ball))

end MeasureTheory.ProbabilityMeasure
