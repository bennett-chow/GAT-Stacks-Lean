/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.MeasureTheory.Measure.Support

/-! # Measure support and charged points

A point of positive mass lies in the support, so a measure charging every point has full
support. No finiteness or probability hypothesis is needed.
-/

open Set Filter

namespace MeasureTheory.Measure

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}

/-- A point of positive mass lies in the support. -/
theorem mem_support_of_singleton_pos {x : X} (h : 0 < μ {x}) : x ∈ μ.support :=
  (mem_support_iff_forall x).mpr fun _ hU =>
    h.trans_le (measure_mono (singleton_subset_iff.mpr (mem_of_mem_nhds hU)))

/-- A measure that charges every point has full support. -/
theorem support_eq_univ_of_singleton_pos (h : ∀ x, 0 < μ {x}) : μ.support = univ :=
  eq_univ_of_forall fun x => mem_support_of_singleton_pos (h x)

end MeasureTheory.Measure
