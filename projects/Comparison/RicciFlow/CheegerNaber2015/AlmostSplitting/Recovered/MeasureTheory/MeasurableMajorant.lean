/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Pointwise measurable majorants preserving almost-everywhere values. -/
open MeasureTheory Set Filter
open scoped ENNReal
namespace MeasureTheory

/-- An a.e. measurable extended nonnegative function has a pointwise measurable
majorant agreeing a.e. with it. This permits monotone geometric pullbacks without
assuming that a chosen curve avoids the exceptional set. -/
theorem AEMeasurable.exists_measurable_ge_ae_eq_ennreal
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ≥0∞}
    (hf : AEMeasurable f μ) :
    ∃ F : X → ℝ≥0∞, Measurable F ∧ (∀ x, f x ≤ F x) ∧ f =ᵐ[μ] F := by
  classical
  obtain ⟨N, hsub, hN, hμN⟩ := exists_measurable_superset_of_null hf.ae_eq_mk
  let F := N.piecewise (fun _ => (⊤ : ℝ≥0∞)) (hf.mk f)
  have houtside (x : X) (hx : x ∉ N) : f x = hf.mk f x := by
    rw [Set.compl_subset_comm] at hsub
    exact hsub hx
  refine ⟨F, measurable_const.piecewise hN hf.measurable_mk, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ N
    · simp only [F, piecewise_eq_of_mem N _ _ hx, le_top]
    · simp only [F, piecewise_eq_of_notMem N _ _ hx, houtside x hx, le_refl]
  · have hNae : ∀ᵐ x ∂μ, x ∉ N := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hμN
    filter_upwards [hNae] with x hx
    simpa only [F, piecewise_eq_of_notMem N _ _ hx] using houtside x hx
end MeasureTheory
