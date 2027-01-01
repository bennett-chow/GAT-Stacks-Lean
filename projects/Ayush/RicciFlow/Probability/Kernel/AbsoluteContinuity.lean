/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Probability.Kernel.Composition.MeasureComp

/-! # Absolute continuity of kernel mixtures -/
open ProbabilityTheory MeasureTheory
namespace MeasureTheory.Measure
/-- If every kernel row is absolutely continuous with respect to a measure, so is every
mixture. -/
theorem absolutelyContinuous_comp_of_forall_rows
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (κ : Kernel X Y) {ν : Measure Y}
    (h : ∀ x, κ x ≪ ν) : κ ∘ₘ μ ≪ ν := by
  apply AbsolutelyContinuous.mk
  intro A hA hνA
  rw [bind_apply hA κ.aemeasurable]
  simp only [fun x => h x hνA,lintegral_zero]
/-- A nonzero mixture dominates a measure that is absolutely continuous with respect to
every kernel row. -/
theorem absolutelyContinuous_comp_of_forall_dominating_rows {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) [NeZero μ] (κ : Kernel X Y) {ν : Measure Y}
    (h : ∀ x, ν ≪ κ x) : ν ≪ κ ∘ₘ μ := by
  apply AbsolutelyContinuous.mk
  intro A hA hcomp
  rw [bind_apply hA κ.aemeasurable] at hcomp
  obtain ⟨x,hx⟩ := ((lintegral_eq_zero_iff (κ.measurable_coe hA)).mp hcomp).exists
  exact h x hx
end MeasureTheory.Measure
