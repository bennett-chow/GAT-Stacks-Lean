/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
/-! # Continuous maps determined by limits at point masses -/
open MeasureTheory Filter
open scoped Topology
namespace MeasureTheory.ProbabilityMeasure
/-- Continuous maps agreeing on measures that approach every point mass agree everywhere. -/
theorem eq_of_map_eq_of_dirac_limits
    {A X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : A → ProbabilityMeasure X)
    (hμ : ∀ x : X, ∃ p : ℕ → A,
      Tendsto (fun n => μ (p n)) atTop (𝓝 (Measure.dirac x).toProbabilityMeasure))
    {f g : X → Y} (hf : Continuous f) (hg : Continuous g)
    (hmap : ∀ a, (μ a).map f = (μ a).map g) : f = g := by
  funext x
  obtain ⟨p, hp⟩ := hμ x
  have h := tendsto_nhds_unique
    (tendsto_map_of_tendsto_of_continuous _ _ hp hf)
    ((tendsto_map_of_tendsto_of_continuous _ _ hp hg).congr
      (fun n => (hmap (p n)).symm))
  apply MeasureTheory.injective_dirac
  have hh := congrArg (fun ν : ProbabilityMeasure Y => (ν : Measure Y)) h
  simpa only [toMeasure_map, Measure.coe_toProbabilityMeasure,
    Measure.map_dirac' hf.measurable, Measure.map_dirac' hg.measurable] using hh
end MeasureTheory.ProbabilityMeasure
