/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Probability.ConditionalProbability

/-! Conditional measure and pushforward through the original measurable map. -/

open Set MeasureTheory
open scoped ProbabilityTheory ENNReal
namespace ProbabilityTheory

/-- Conditioning on a preimage commutes with pushforward by the original map. -/
theorem map_cond_preimage
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) {f : X → Y} (hf : Measurable f)
    {A : Set Y} (hA : MeasurableSet A) :
    (μ[|f ⁻¹' A]).map f = (μ.map f)[|A] := by
  rw [cond, cond, Measure.map_smul, Measure.map_apply hf hA,
    Measure.restrict_map hf hA]
  exact hf.aemeasurable

end ProbabilityTheory
