/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Function.SimpleFunc
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Finite quantizers on measurable covers

An actual simple function chooses one of finitely many nearby centers on a
measurable cover and a fixed default point outside it. Its range is controlled.
-/

open Set

namespace MeasureTheory
/-- Finite measurable covers with nearby centers give a measurable quantizer
with an explicit finite range and a specified value outside the cover. -/
theorem exists_simpleFunc_finite_quantizer
    {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    (x₀ : X) {ι : Type*} (t : Finset ι) (c : ι → X) (A : ι → Set X) {ε : ℝ}
    (hA : ∀ i ∈ t, MeasurableSet (A i))
    (hnear : ∀ i ∈ t, ∀ x ∈ A i, dist x (c i) ≤ ε) :
    ∃ f : SimpleFunc X X,
      (∀ x ∈ ⋃ i ∈ t, A i, dist x (f x) ≤ ε) ∧
      (∀ x ∉ ⋃ i ∈ t, A i, f x = x₀) ∧
      Set.range f ⊆ insert x₀ (c '' (t : Set ι)) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨SimpleFunc.const X x₀, ?_, ?_, ?_⟩
    · simp
    · simp
    · simp [Function.const]
  | @insert i t hi ih =>
    obtain ⟨f, hfnear, hfar, hrange⟩ := ih
      (fun j hj => hA j (Finset.mem_insert_of_mem hj))
      (fun j hj => hnear j (Finset.mem_insert_of_mem hj))
    let g := SimpleFunc.piecewise (A i) (hA i (Finset.mem_insert_self i t))
      (SimpleFunc.const X (c i)) f
    refine ⟨g, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left] at hx
      by_cases hs : x ∈ A i
      · simpa [g, SimpleFunc.piecewise_apply, hs] using hnear i (Finset.mem_insert_self i t) x hs
      · have ht : x ∈ ⋃ j ∈ t, A j := hx.resolve_left hs
        simpa [g, SimpleFunc.piecewise_apply, hs] using hfnear x ht
    · intro x hx
      have hs : x ∉ A i := by
        intro hs
        apply hx
        simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
        exact Or.inl hs
      have ht : x ∉ ⋃ j ∈ t, A j := by
        intro ht
        apply hx
        simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
        exact Or.inr ht
      simpa [g, SimpleFunc.piecewise_apply, hs] using hfar x ht
    · rintro y ⟨x, rfl⟩
      by_cases hx : x ∈ A i
      · simp [g, SimpleFunc.piecewise_apply, hx]
      · have hfx := hrange (mem_range_self x)
        simp only [mem_insert_iff, mem_image, Finset.mem_coe] at hfx ⊢
        rcases hfx with h | ⟨j, hj, hjx⟩
        · left
          simpa [g, SimpleFunc.piecewise_apply, hx] using h
        · right
          refine ⟨j, Finset.mem_insert_of_mem hj, ?_⟩
          simpa [g, SimpleFunc.piecewise_apply, hx] using hjx
end MeasureTheory
