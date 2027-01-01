/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Support
/-! # Full support and positive mass on nonempty open sets -/
open MeasureTheory Set
namespace MeasureTheory.Measure
/-- Full measure support is equivalent to positive mass on every nonempty open set. -/
theorem isOpenPosMeasure_iff_support_eq_univ
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] (μ : Measure X) :
    μ.IsOpenPosMeasure ↔ μ.support = univ := by
  constructor
  · intro h
    exact support_eq_univ
  · intro h
    constructor
    intro U hU hne
    obtain ⟨x, hx⟩ := hne
    have hx' : x ∈ μ.support := h ▸ mem_univ x
    exact ne_of_gt ((mem_support_iff_forall x).mp hx' U (hU.mem_nhds hx))
end MeasureTheory.Measure
