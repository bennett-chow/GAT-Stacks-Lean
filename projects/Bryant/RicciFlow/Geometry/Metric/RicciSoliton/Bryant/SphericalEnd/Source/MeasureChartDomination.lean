/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Measure.Restrict

/-! # Global measure comparison from a countable full-measure chart cover -/
open Set Filter MeasureTheory
open scoped ENNReal
namespace BryantBlueprint.SphericalEnd

/-- Compare two measures by testing subsets in each chart. The exceptional
set need only be null for the measure on the left; no overlap factor occurs. -/
theorem measure_le_of_full_chart_cover {X : Type*} [MeasurableSpace X]
    (μ ν : Measure X) {ι : Type*} [Countable ι] (U : ι → Set X)
    (hU : ∀ i, MeasurableSet (U i)) (hfull : ∀ᵐ x ∂μ, x ∈ ⋃ i, U i)
    (hchart : ∀ i (A : Set X), MeasurableSet A → A ⊆ U i → μ A ≤ ν A) : μ ≤ ν := by
  classical
  rcases isEmpty_or_nonempty ι with hi | hi
  · have h := Measure.restrict_eq_self_of_ae_mem hfull
    simp only [iUnion_of_empty, Measure.restrict_empty] at h
    rw [← h]
    exact fun _ => by simp
  obtain ⟨i, hsurj⟩ := exists_surjective_nat ι
  apply Measure.le_iff.mpr
  intro A hA
  let V := fun n => A ∩ U (i n)
  have hV : ∀ n, MeasurableSet (V n) := fun n => hA.inter (hU _)
  have hsub : ∀ n, disjointed V n ⊆ V n := disjointed_subset V
  have heq : A =ᵐ[μ] ⋃ n, V n := by
    filter_upwards [hfull] with x hx
    apply propext
    constructor
    · intro hxA
      obtain ⟨j,hj⟩ := mem_iUnion.mp hx
      obtain ⟨n,rfl⟩ := hsurj j
      exact mem_iUnion.mpr ⟨n,hxA,hj⟩
    · intro hx'
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx'
      exact hn.1
  calc
    μ A = μ (⋃ n, disjointed V n) := by rw [iUnion_disjointed]; exact measure_congr heq
    _ = ∑' n, μ (disjointed V n) := measure_iUnion
      (disjoint_disjointed V) (MeasurableSet.disjointed hV)
    _ ≤ ∑' n, ν (disjointed V n) := ENNReal.tsum_le_tsum fun n =>
      hchart (i n) _ (MeasurableSet.disjointed hV n) (fun _ hx => (hsub n hx).2)
    _ = ν (⋃ n, disjointed V n) := (measure_iUnion (disjoint_disjointed V)
      (MeasurableSet.disjointed hV)).symm
    _ ≤ ν A := measure_mono (iUnion_subset fun n x hx => (hsub n hx).1)

end BryantBlueprint.SphericalEnd
