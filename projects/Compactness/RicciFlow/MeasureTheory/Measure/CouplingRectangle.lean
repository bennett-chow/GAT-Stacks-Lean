/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.Coupling
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
/-! # Rectangle mass from a separated coupling cost
A measurable source event has mass in a target event unless the coupling pays
a fixed positive cost on the complementary rectangle.
-/
open MeasureTheory Set
open scoped ENNReal
namespace MeasureTheory.Measure
/-- A positive cost on the complementary rectangle bounds the lost source mass. -/
theorem IsCoupling.measure_le_rectangle_add_cost
    {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {q : Measure (X × Y)}
    (hq : q.IsCoupling μ ν) {A : Set X} {B : Set Y}
    (hA : MeasurableSet A) (hB : MeasurableSet B)
    {f : X × Y → ℝ≥0∞} (hf : AEMeasurable f q)
    {a : ℝ≥0∞} (ha : a ≠ 0) (hat : a ≠ ∞)
    (hsep : ∀ p ∈ A ×ˢ Bᶜ, a ≤ f p) :
    μ A ≤ q (A ×ˢ B) + (∫⁻ p, f p ∂q) / a := by
  have heq : A ×ˢ (univ : Set Y) = (A ×ˢ B) ∪ (A ×ˢ Bᶜ) := by
    ext p
    simp only [mem_prod, mem_univ, and_true, mem_union, mem_compl_iff]
    tauto
  have hdis : Disjoint (A ×ˢ B) (A ×ˢ Bᶜ) := by
    rw [disjoint_left]
    intro p hp hpc
    exact hpc.2 hp.2
  have hmargin : q (A ×ˢ (univ : Set Y)) = μ A := by
    rw [← hq.fst_eq, Measure.fst, Measure.map_apply measurable_fst hA]
    congr 1
    ext p
    simp
  calc
    μ A = q (A ×ˢ B) + q (A ×ˢ Bᶜ) := by
      rw [← hmargin, heq, measure_union hdis (hA.prod hB.compl)]
    _ ≤ q (A ×ˢ B) + q {p | a ≤ f p} :=
      add_le_add le_rfl (measure_mono hsep)
    _ ≤ _ := add_le_add le_rfl (meas_ge_le_lintegral_div hf ha hat)
end MeasureTheory.Measure
