/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.CompleteLattice

/-!
# The mass of an atom under the infimum of measures

The common part of two measures assigns to a measurable singleton the minimum
of its two masses. This is used for finite transport approximation.
-/

namespace MeasureTheory.Measure

/-- The infimum of measures takes the minimum on a measurable singleton. -/
theorem inf_apply_singleton
    {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ ν : Measure X) (x : X) : (μ ⊓ ν) {x} = min (μ {x}) (ν {x}) := by
  apply le_antisymm
  · exact le_min ((inf_le_left : μ ⊓ ν ≤ μ) {x}) ((inf_le_right : μ ⊓ ν ≤ ν) {x})
  · rw [Measure.inf_apply (measurableSet_singleton x)]
    refine le_sInf fun m ⟨t, hm⟩ => ?_
    rw [hm]
    by_cases hx : x ∈ t <;> simp [hx]

end MeasureTheory.Measure
