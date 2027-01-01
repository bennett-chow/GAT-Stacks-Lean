/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Measure.Restrict

/-! Measure domination on countable directed exhaustions. -/

open Set MeasureTheory

namespace MeasureTheory.Measure
variable {X ι : Type*} [MeasurableSpace X] [Countable ι]

/-- Domination on a directed countable exhaustion passes to its union. -/
theorem restrict_iUnion_le_of_directed {μ ν : Measure X} {S : ι → Set X}
    (hS : Directed (· ⊆ ·) S)
    (h : ∀ i, μ.restrict (S i) ≤ ν.restrict (S i)) :
    μ.restrict (⋃ i, S i) ≤ ν.restrict (⋃ i, S i) := by
  apply le_iff.mpr
  intro T hT
  rw [restrict_iUnion_apply_eq_iSup hS hT]
  apply iSup_le
  intro i
  exact (h i T).trans (restrict_mono_set (μ := ν) (subset_iUnion S i) T)

end MeasureTheory.Measure
