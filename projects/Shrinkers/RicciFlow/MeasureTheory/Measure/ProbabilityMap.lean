/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Composition and identity for probability pushforwards
-/

namespace MeasureTheory.ProbabilityMeasure
/-- Successive measurable pushforwards compose. -/
theorem map_map {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : ProbabilityMeasure X) {f : X → Y} {g : Y → Z}
    (hg : Measurable g) (hf : Measurable f) : (μ.map f).map g = μ.map (g ∘ f) := by
  apply Subtype.ext
  exact Measure.map_map hg hf
/-- The identity map preserves a probability measure. -/
@[simp] theorem map_id {X : Type*} [MeasurableSpace X] (μ : ProbabilityMeasure X) :
    μ.map id = μ := by
  apply Subtype.ext
  exact Measure.map_id
end MeasureTheory.ProbabilityMeasure
