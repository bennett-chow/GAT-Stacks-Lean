/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-! Finite truncation of an actual countable almost-everywhere cover. -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal
namespace MeasureTheory

/-- A countable measurable cover of a finite-measure set admits finite
subfamilies whose uncovered mass is arbitrarily small. -/
theorem exists_finset_measure_sdiff_lt
    {X ι : Type*} [MeasurableSpace X] [Countable ι]
    (μ : Measure X) {S : Set X} (hS : MeasurableSet S) (hfin : μ S ≠ ∞)
    (B : ι → Set X) (hB : ∀ j, MeasurableSet (B j))
    (hcover : μ (S \ ⋃ j, B j) = 0) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ q : Finset ι, μ (S \ ⋃ j ∈ q, B j) < ε := by
  classical
  let R (q : Finset ι) : Set X := S \ ⋃ j ∈ q, B j
  have hR : ∀ q, NullMeasurableSet (R q) μ := fun q =>
    (hS.diff (Finset.measurableSet_biUnion q fun j _ => hB j)).nullMeasurableSet
  have hanti : Antitone R := by
    intro q q' hqq'
    exact sdiff_subset_sdiff_right (biUnion_mono (fun j hj => hqq' hj) (fun _ _ => Subset.rfl))
  have hlim := tendsto_measure_iInter_atTop hR hanti
    (show ∃ q, μ (R q) ≠ ∞ from ⟨∅, by simpa [R] using hfin⟩)
  have hinter : (⋂ q, R q) = S \ ⋃ j, B j := by
    ext x
    simp only [R, mem_iInter, Set.mem_sdiff, mem_iUnion, not_exists, forall_and]
    constructor
    · rintro ⟨hx, hb⟩
      exact ⟨hx ∅, fun j => hb {j} j (Finset.mem_singleton_self j)⟩
    · rintro ⟨hx, hb⟩
      exact ⟨fun _ => hx, fun _ j _ => hb j⟩
  rw [hinter, hcover] at hlim
  exact (hlim.eventually (gt_mem_nhds hε)).exists
end MeasureTheory
