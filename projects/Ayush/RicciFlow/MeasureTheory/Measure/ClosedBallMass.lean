/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.ClosedBallSemicontinuity
import RicciFlow.MeasureTheory.Measure.OpenSection

/-!
# Stability of closed-ball mass-distribution bounds
-/

open MeasureTheory Set Function TopologicalSpace Filter Metric
open scoped ENNReal Topology

universe u v

namespace MeasureTheory.ProbabilityMeasure

/-- The mass of points with closed-ball mass below a fixed threshold is weakly
lower semicontinuous. -/
theorem lowerSemicontinuous_measure_low_closedBall_mass
    {X : Type u} [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (r : ℝ) (b : ℝ≥0∞) :
    LowerSemicontinuous (fun μ : ProbabilityMeasure X =>
      (μ : Measure X) {x | (μ : Measure X) (closedBall x r) < b}) := by
  exact lowerSemicontinuous_measure_open_section
    ((upperSemicontinuous_measure_closedBall r).isOpen_preimage b)

/-- A uniform bound on low-ball-mass points defines a weakly closed set. -/
theorem isClosed_measure_low_closedBall_mass_le {X : Type u} [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X] (r : ℝ) (b c : ℝ≥0∞) :
    IsClosed {μ : ProbabilityMeasure X |
      (μ : Measure X) {x | (μ : Measure X) (closedBall x r) < b} ≤ c} :=
  (lowerSemicontinuous_measure_low_closedBall_mass r b).isClosed_preimage c

/-- An eventual bound on the mass of low-ball-mass points passes to a weak limit. -/
theorem measure_low_closedBall_mass_le_of_tendsto {X : Type u} [MetricSpace X] [CompleteSpace X]
    [SeparableSpace X] [MeasurableSpace X] [BorelSpace X]
    {ι : Type v} {l : Filter ι} [l.NeBot]
    {μs : ι → ProbabilityMeasure X} {μ : ProbabilityMeasure X} {r : ℝ} {b c : ℝ≥0∞}
    (hμ : Tendsto μs l (𝓝 μ))
    (h : ∀ᶠ i in l, (μs i : Measure X)
      {x | (μs i : Measure X) (closedBall x r) < b} ≤ c) :
    (μ : Measure X) {x | (μ : Measure X) (closedBall x r) < b} ≤ c :=
  (isClosed_measure_low_closedBall_mass_le r b c).mem_of_tendsto hμ h

/-- An isometric pushforward preserves the mass of low-ball-mass points. -/
theorem measure_low_closedBall_mass_map_isometry {X : Type u} {Y : Type v}
    [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : ProbabilityMeasure X) {f : X → Y} (hf : Isometry f) (r : ℝ) (b : ℝ≥0∞) :
    (μ.map f : Measure Y) {y | (μ.map f : Measure Y) (closedBall y r) < b} =
      (μ : Measure X) {x | (μ : Measure X) (closedBall x r) < b} := by
  have hball (x : X) : (μ.map f : Measure Y) (closedBall (f x) r) =
      (μ : Measure X) (closedBall x r) := by
    rw [ProbabilityMeasure.map_apply' _ hf.continuous.measurable.aemeasurable
      isClosed_closedBall.measurableSet]
    congr 1
    ext y
    simp only [mem_preimage, mem_closedBall, hf.dist_eq]
  have hopen : IsOpen {y : Y | (μ.map f : Measure Y) (closedBall y r) < b} := by
    exact ((upperSemicontinuous_measure_closedBall r).isOpen_preimage b).preimage
      (continuous_const.prodMk continuous_id)
  rw [ProbabilityMeasure.map_apply' _ hf.continuous.measurable.aemeasurable hopen.measurableSet]
  congr 1
  ext x
  change (μ.map f : Measure Y) (closedBall (f x) r) < b ↔ _
  rw [hball]
  rfl
end MeasureTheory.ProbabilityMeasure
