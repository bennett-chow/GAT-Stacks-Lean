/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.MeasureTheory.Rectifiable.Basic
import Mathlib.MeasureTheory.Measure.Restrict

/-! Rectifiability of countable decompositions with Hausdorff-null remainders. -/

noncomputable section
open Set MeasureTheory
open scoped MeasureTheory

namespace Metric
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  {k : ℕ} {s t : Set X}

theorem CountablyRectifiable.sUnion {c : Set (Set X)} (hc : c.Countable)
    (h : ∀ s ∈ c, CountablyRectifiable k s) : CountablyRectifiable k (⋃₀ c) := by
  let : Countable c := hc.to_subtype
  have hh := CountablyRectifiable.iUnion (fun s : c => h s s.property)
  simpa only [sUnion_eq_iUnion] using hh

theorem CountablyRectifiable.union (hs : CountablyRectifiable k s)
    (ht : CountablyRectifiable k t) : CountablyRectifiable k (s ∪ t) := by
  have h : ∀ u ∈ ({s, t} : Set (Set X)), CountablyRectifiable k u := by
    intro u hu
    rcases mem_insert_iff.mp hu with rfl | hu
    · exact hs
    · simpa only [mem_singleton_iff] using hu ▸ ht
  simpa only [sUnion_pair] using CountablyRectifiable.sUnion (by simp) h

/-- A measurable set covered up to a null remainder by countably many rectifiable
sets is rectifiable. This applies to the center pieces of a neck decomposition. -/
theorem CountablyRectifiable.of_countable_cover {c : Set (Set X)} (hc : c.Countable)
    (h : ∀ t ∈ c, CountablyRectifiable k t)
    (hs : NullMeasurableSet s μH[(k : ℝ)])
    (hnull : μH[(k : ℝ)] (s \ ⋃₀ c) = 0) : CountablyRectifiable k s := by
  have hu := CountablyRectifiable.sUnion hc h
  have hi : CountablyRectifiable k (s ∩ ⋃₀ c) :=
    hu.mono inter_subset_right (hs.inter hu.nullMeasurableSet)
  have hn : CountablyRectifiable k (s \ ⋃₀ c) := .of_measure_zero hnull
  simpa only [inter_union_sdiff] using hi.union hn

/-- Adding a null remainder to a measurable portion of a rectifiable set preserves
rectifiability; no positive-measure part of the target is left uncovered. -/
theorem CountablyRectifiable.of_sdiff_null (hs : CountablyRectifiable k s)
    (ht : NullMeasurableSet t μH[(k : ℝ)]) (hnull : μH[(k : ℝ)] (t \ s) = 0) :
    CountablyRectifiable k t := by
  apply CountablyRectifiable.of_countable_cover (c := {s}) (countable_singleton s)
  · intro u hu
    rcases mem_singleton_iff.mp hu with rfl
    exact hs
  · exact ht
  · simpa using hnull

/-- A metric space is countably rectifiable in its intrinsic Hausdorff measure.
For a subset of a larger space, this means rectifiability of `univ` in the subtype.
The ambient measurable-set formulation requires a separate compatibility lemma. -/
def IsCountablyRectifiableSpace (k : ℕ) (X : Type*) [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] : Prop :=
  CountablyRectifiable k (univ : Set X)

end Metric
