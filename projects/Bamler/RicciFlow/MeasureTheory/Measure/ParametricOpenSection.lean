/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Mass of open sections with a varying parameter and probability
-/

open MeasureTheory Set Function TopologicalSpace Filter Metric
open scoped ENNReal Topology

universe u v

namespace MeasureTheory.ProbabilityMeasure
/-- For a continuous family of probabilities, the measure of a section of an open
subset of parameter-space times the base space is lower semicontinuous. -/
theorem lowerSemicontinuous_measure_parametric_open_section {T : Type v} [TopologicalSpace T]
    {X : Type u} [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {μ : T → ProbabilityMeasure X} (hμ : Continuous μ)
    {U : Set (T × X)} (hU : IsOpen U) :
    LowerSemicontinuous (fun t => (μ t : Measure X) {x | (t, x) ∈ U}) := by
  intro t c hc
  have hS : IsOpen {x : X | (t, x) ∈ U} :=
    hU.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨K, hKS, hK, hcK⟩ :=
    Measure.Regular.innerRegular (μ := (μ t : Measure X)) hS c hc
  obtain ⟨V, W, hV, hW, htV, hKW, hVW⟩ :=
    generalized_tube_lemma (isCompact_singleton (x := t)) hK hU
      (by
        rintro ⟨s, x⟩ ⟨hs, hx⟩
        have h : s = t := mem_singleton_iff.mp hs
        subst s
        exact hKS hx)
  have hw : ∀ᶠ s in 𝓝 t, c < (μ s : Measure X) W :=
    eventually_lt_of_lt_liminf
      ((hcK.trans_le (measure_mono hKW)).trans_le
        (ProbabilityMeasure.le_liminf_measure_open_of_tendsto
          hμ.continuousAt hW))
  filter_upwards [hw, hV.mem_nhds (htV (mem_singleton t))] with s hs hsV
  exact hs.trans_le (measure_mono (fun x hx => hVW ⟨hsV, hx⟩))
end MeasureTheory.ProbabilityMeasure
