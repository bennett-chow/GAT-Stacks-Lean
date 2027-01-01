/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.ClosedBallSemicontinuity
import RicciFlow.MeasureTheory.Measure.ParametricOpenSection
import Mathlib.Tactic.Linarith

/-!
# Joint semicontinuity with a varying closed-ball radius
-/

open MeasureTheory Set Function TopologicalSpace Filter Metric
open scoped ENNReal Topology

universe u v

namespace MeasureTheory.ProbabilityMeasure
/-- Closed-ball mass is jointly upper semicontinuous in probability, center, and radius. -/
theorem upperSemicontinuous_measure_closedBall_variable
    {X : Type u} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] :
    UpperSemicontinuous (fun p : ProbabilityMeasure X × (X × ℝ) =>
      (p.1 : Measure X) (closedBall p.2.1 p.2.2)) := by
  rintro ⟨μ,x,r⟩ b hb
  have hev := (tendsto_measure_closedBall_radius_right μ x r).eventually
    (isOpen_Iio.mem_nhds hb)
  obtain ⟨R,hRb,hR⟩ := (hev.and self_mem_nhdsWithin).exists
  have hR' : r < R := hR
  have hweak : ∀ᶠ ν : ProbabilityMeasure X in 𝓝 μ,
      (ν : Measure X) (closedBall x R) < b :=
    upperSemicontinuous_measure_closed isClosed_closedBall μ b hRb
  have hnear : ∀ᶠ p : ProbabilityMeasure X × (X × ℝ) in 𝓝 (μ,x,r),
      dist p.2.1 x + p.2.2 < R := by
    have hc : Continuous (fun p : ProbabilityMeasure X × (X × ℝ) =>
      dist p.2.1 x + p.2.2) := by fun_prop
    exact hc.continuousAt.eventually (isOpen_Iio.mem_nhds (by simpa using hR'))
  have hw := (continuous_fst.tendsto (μ,x,r)).eventually hweak
  filter_upwards [hw,hnear] with p hp hn
  exact (measure_mono (closedBall_subset_closedBall' (by linarith))).trans_lt hp
/-- Low-ball-mass probability is jointly lower semicontinuous in measure and radius. -/
theorem lowerSemicontinuous_measure_low_closedBall_mass_variable
    {X : Type u} [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (b : ℝ≥0∞) :
    LowerSemicontinuous (fun p : ProbabilityMeasure X × ℝ =>
      (p.1 : Measure X) {x | (p.1 : Measure X) (closedBall x p.2) < b}) := by
  apply lowerSemicontinuous_measure_parametric_open_section
    (μ := fun p : ProbabilityMeasure X × ℝ => p.1)
    (U := {p | (p.1.1 : Measure X) (closedBall p.2 p.1.2) < b}) continuous_fst
  exact (upperSemicontinuous_measure_closedBall_variable.isOpen_preimage b).preimage
    (show Continuous (fun p : (ProbabilityMeasure X × ℝ) × X =>
      (p.1.1,p.2,p.1.2)) by fun_prop)
end MeasureTheory.ProbabilityMeasure
