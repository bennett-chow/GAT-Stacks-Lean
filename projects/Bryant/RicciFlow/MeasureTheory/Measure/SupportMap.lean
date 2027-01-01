/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Support under continuous pushforward
-/

open MeasureTheory Set Function TopologicalSpace Filter
open scoped ENNReal Topology

namespace MeasureTheory.Measure
/-- A continuous map carries support points into the support of its pushforward. -/
theorem mem_support_map_of_continuous
    {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    (μ : Measure X) {f : X → Y} (hf : Continuous f) {x : X} (hx : x ∈ μ.support) :
    f x ∈ (μ.map f).support := by
  rw [support_eq_forall_isOpen]
  intro U hxU hU
  rw [Measure.map_apply hf.measurable hU.measurableSet]
  exact (mem_support_iff_forall x).mp hx _ ((hU.preimage hf).mem_nhds hxU)
end MeasureTheory.Measure
