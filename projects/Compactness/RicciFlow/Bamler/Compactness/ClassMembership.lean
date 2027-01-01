/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Compactness.Stability
/-! # Membership in the controlled metric-measure class -/
open MeasureTheory MeasureTheory.ProbabilityMeasure Set TopologicalSpace
open scoped ENNReal NNReal
universe u
namespace Bamler.Compactness
/-- Actual variance and mass bounds give a class member by restricting to the measure support. -/
theorem mem_metricMeasureClass_of_hasVarianceMassBounds
    {X : Type u} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : ProbabilityMeasure X)
    {r : ℝ} {V : ℝ≥0} {b : ℝ → ℝ} (h : HasVarianceMassBounds μ r V b) :
    MetricMeasureSpace.ofProbabilityMeasure μ ∈ metricMeasureClass r V b := by
  let S := MetricProbabilitySpace.ofProbabilityMeasure μ.onSupport
  refine ⟨S, (show (μ.onSupport : Measure (μ : Measure X).support).IsOpenPosMeasure
    from inferInstance), (hasVarianceMassBounds_onSupport μ r V b).mpr h, ?_⟩
  apply edist_eq_zero.mp
  rw [MetricMeasureSpace.edist_ofProbabilityMeasure]
  exact gromovWassersteinOne_eq_zero_of_isometry_map_eq _ _
    isometry_subtype_coe (onSupport_map_subtype μ)
end Bamler.Compactness
