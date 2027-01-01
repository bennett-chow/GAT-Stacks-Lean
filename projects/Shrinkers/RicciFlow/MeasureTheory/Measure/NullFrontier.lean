/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Sets with null boundary
-/

open Set

namespace MeasureTheory

/-- The union of two sets with null boundary again has null boundary. -/
theorem null_frontier_union {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} {s t : Set X} (hs : μ (frontier s) = 0) (ht : μ (frontier t) = 0) :
    μ (frontier (s ∪ t)) = 0 := by
  apply measure_mono_null (t := frontier s ∪ frontier t)
    ((frontier_union_subset s t).trans (by grind))
  exact measure_union_null hs ht

open Classical in
/-- Piecewise assembly preserves null boundaries of all fibers. -/
theorem null_frontier_piecewise_fiber {X Y : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} {s : Set X} {f g : X → Y}
    (hs : μ (frontier s) = 0)
    (hf : ∀ y, μ (frontier (f ⁻¹' {y})) = 0)
    (hg : ∀ y, μ (frontier (g ⁻¹' {y})) = 0) :
    ∀ y, μ (frontier (s.piecewise f g ⁻¹' {y})) = 0 := by
  classical
  intro y
  have heq : s.piecewise f g ⁻¹' {y} =
      (s ∩ f ⁻¹' {y}) ∪ (sᶜ ∩ g ⁻¹' {y}) := by
    ext x
    by_cases hx : x ∈ s <;> simp [hx]
  rw [heq]
  exact null_frontier_union (null_frontier_inter hs (hf y))
    (null_frontier_inter (by simpa only [frontier_compl] using hs) (hg y))

/-- Finite unions preserve null boundaries. -/
theorem null_frontier_biUnion_finset {X ι : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} (t : Finset ι) (s : ι → Set X)
    (hs : ∀ i ∈ t, μ (frontier (s i)) = 0) :
    μ (frontier (⋃ i ∈ t, s i)) = 0 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
    exact null_frontier_union (hs i (Finset.mem_insert_self i t))
      (ih (fun j hj => hs j (Finset.mem_insert_of_mem hj)))

end MeasureTheory
