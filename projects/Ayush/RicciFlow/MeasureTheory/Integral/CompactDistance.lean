/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
/-! # Compact sets with small integrated distance -/
universe u v w q a
open MeasureTheory Set
open scoped ENNReal
namespace MeasureTheory
/-- Finite first moment gives compact sets containing a fixed center with
arbitrarily small integrated distance to the set. The measure need not be a probability. -/
theorem exists_isCompact_lintegral_infEDist_lt
    {Y : Type*} [MetricSpace Y] [CompleteSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) (y₀ : Y)
    (hfin : (∫⁻ y, edist y y₀ ∂μ) ≠ ∞) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K : Set Y, IsCompact K ∧ y₀ ∈ K ∧ (∫⁻ y, Metric.infEDist y K ∂μ) < ε := by
  let τ := μ.withDensity (fun y => edist y y₀)
  let : IsFiniteMeasure τ := isFiniteMeasure_withDensity hfin
  obtain ⟨E, hE, hmass⟩ := exists_isCompact_closure_measure_compl_lt τ ε hε
  let K := insert y₀ (closure E)
  have hK : IsCompact K := hE.insert y₀
  have hy₀ : y₀ ∈ K := mem_insert _ _
  refine ⟨K, hK, hy₀, ?_⟩
  calc
    (∫⁻ y, Metric.infEDist y K ∂μ) ≤ ∫⁻ y, Kᶜ.indicator (fun z => edist z y₀) y ∂μ := by
      apply lintegral_mono
      intro y
      by_cases hy : y ∈ K
      · simp only [Metric.infEDist_zero_of_mem hy, zero_le]
      · rw [Set.indicator_of_mem (show y ∈ Kᶜ from hy)]
        exact Metric.infEDist_le_edist_of_mem (x := y) hy₀
    _ = τ Kᶜ := by
      rw [lintegral_indicator hK.measurableSet.compl]
      exact (withDensity_apply _ hK.measurableSet.compl).symm
    _ ≤ τ Eᶜ := measure_mono (compl_subset_compl.mpr
      (subset_closure.trans (subset_insert y₀ (closure E))))
    _ < ε := hmass
end MeasureTheory
