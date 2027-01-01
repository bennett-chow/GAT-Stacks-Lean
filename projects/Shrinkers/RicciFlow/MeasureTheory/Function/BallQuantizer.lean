/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.NullFrontier
import Mathlib.MeasureTheory.Function.SimpleFunc

/-!
# Finite approximation on unions of balls
-/

open Set

namespace MeasureTheory

/-- A finite family of balls admits a finite-valued measurable approximation,
with displacement bounded by the largest radius and null boundaries of all fibers. -/
theorem exists_simpleFunc_ball_quantizer
    {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) (x₀ : X) {ι : Type*} (t : Finset ι)
    (c : ι → X) (r : ι → ℝ) (ε : ℝ)
    (hr : ∀ i ∈ t, r i ≤ ε)
    (hnull : ∀ i ∈ t, μ (frontier (Metric.ball (c i) (r i))) = 0) :
    ∃ f : SimpleFunc X X,
      (∀ x ∈ ⋃ i ∈ t, Metric.ball (c i) (r i), dist x (f x) ≤ ε) ∧
      (∀ x ∉ ⋃ i ∈ t, Metric.ball (c i) (r i), f x = x₀) ∧
      (∀ y, μ (frontier (f ⁻¹' {y})) = 0) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨SimpleFunc.const X x₀, ?_, ?_, ?_⟩
    · simp
    · simp
    · intro y
      by_cases hy : x₀ = y <;> simp [Function.const, Set.preimage, hy]
  | @insert i t hi ih =>
    obtain ⟨f, hnear, hfar, hfnull⟩ := ih
      (fun j hj => hr j (Finset.mem_insert_of_mem hj))
      (fun j hj => hnull j (Finset.mem_insert_of_mem hj))
    let s := Metric.ball (c i) (r i)
    let g := SimpleFunc.piecewise s Metric.isOpen_ball.measurableSet
      (SimpleFunc.const X (c i)) f
    refine ⟨g, ?_, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left] at hx
      by_cases hs : x ∈ s
      · simpa [g, SimpleFunc.piecewise_apply, hs] using
          (Metric.mem_ball.mp hs).le.trans (hr i (Finset.mem_insert_self i t))
      · have ht : x ∈ ⋃ j ∈ t, Metric.ball (c j) (r j) := by simpa [s] using hx.resolve_left hs
        simpa [g, SimpleFunc.piecewise_apply, hs] using hnear x ht
    · intro x hx
      have hs : x ∉ s := by
        intro hs
        apply hx
        simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
        exact Or.inl hs
      have ht : x ∉ ⋃ j ∈ t, Metric.ball (c j) (r j) := by
        intro ht
        apply hx
        simp only [Finset.mem_insert, iUnion_iUnion_eq_or_left]
        exact Or.inr ht
      simpa [g, SimpleFunc.piecewise_apply, hs] using hfar x ht
    · apply null_frontier_piecewise_fiber
        (hnull i (Finset.mem_insert_self i t))
      · intro y
        by_cases hy : c i = y <;> simp [Function.const, Set.preimage, hy]
      · exact hfnull

end MeasureTheory
