/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.Topology.Order.IsLUB

/-! A countable subfamily captures each member of a measurable family up to
measure zero in a finite measure space. The proof maximizes the measure of
countable unions; it does not assume that the full uncountable union is
measurable or covered modulo one common null set. -/

open Set MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace MeasureTheory
variable {X : Type*} [MeasurableSpace X]

/-- Every member of the original family has null difference from the union of
one countable subfamily. The null exceptional set may depend on the member. -/
theorem exists_countable_subfamily_ae_cover (μ : Measure X) [IsFiniteMeasure μ]
    (F : Set (Set X)) (hF : ∀ A ∈ F, MeasurableSet A) :
    ∃ C : Set (Set X), C ⊆ F ∧ C.Countable ∧ ∀ A ∈ F, μ (A \ ⋃₀ C) = 0 := by
  classical
  let V : Set ℝ≥0∞ := {v | ∃ C : Set (Set X), C ⊆ F ∧ C.Countable ∧ μ (⋃₀ C) = v}
  have hV : V.Nonempty := ⟨0, ∅, empty_subset _, countable_empty, by simp⟩
  obtain ⟨a, _, ha, haV⟩ := exists_seq_tendsto_sSup hV (OrderTop.bddAbove V)
  choose C hCF hCc hCμ using haV
  let D := ⋃ n, C n
  have hDF : D ⊆ F := iUnion_subset hCF
  have hDc : D.Countable := countable_iUnion hCc
  have hDm : MeasurableSet (⋃₀ D) := MeasurableSet.sUnion hDc (fun A hA => hF A (hDF hA))
  have hmax : μ (⋃₀ D) = sSup V := by
    apply le_antisymm
    · exact le_sSup ⟨D, hDF, hDc, rfl⟩
    · apply le_of_tendsto ha
      exact Eventually.of_forall (fun n => by
        rw [← hCμ n]
        exact measure_mono (sUnion_mono (subset_iUnion C n)))
  refine ⟨D, hDF, hDc, ?_⟩
  intro A hAF
  have hle : μ (A ∪ ⋃₀ D) ≤ μ (⋃₀ D) := by
    rw [hmax]
    apply le_sSup
    refine ⟨insert A D, insert_subset hAF hDF, hDc.insert A, ?_⟩
    simp only [sUnion_insert]
  rw [measure_sdiff' A hDm.nullMeasurableSet (measure_ne_top μ _)]
  exact tsub_eq_zero_of_le hle

end MeasureTheory

