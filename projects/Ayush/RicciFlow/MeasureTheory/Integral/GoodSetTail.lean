/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.NormNum
/-! # An integral bound from a good set and an exceptional-set tail -/
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
universe u v
namespace MeasureTheory
/-- A uniform bound on a good set leaves only the stated tail contribution on its complement. -/
theorem lintegral_le_const_add_mul_setLIntegral
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {S : Set X} (hS : MeasurableSet S) (f g : X → ℝ≥0∞) (hg : Measurable g)
    {C k : ℝ≥0∞} (hgood : ∀ x ∈ S, f x ≤ C)
    (hglobal : ∀ x, f x ≤ C + k * g x) :
    (∫⁻ x, f x ∂μ) ≤ C + k * ∫⁻ x in Sᶜ, g x ∂μ := by
  calc
    _ ≤ ∫⁻ x, C + k * Sᶜ.indicator g x ∂μ := by
      apply lintegral_mono
      intro x
      by_cases hx : x ∈ S
      · simpa [hx] using hgood x hx
      · simpa [hx] using hglobal x
    _ = _ := by
      rw [lintegral_add_left measurable_const,
        lintegral_const_mul k (hg.indicator hS.compl), lintegral_indicator hS.compl]
      simp
end MeasureTheory
namespace MeasureTheory
/-- A probability set has mass at least one half if its complement has mass at most one half. -/
theorem half_le_measure_of_compl_le_half {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] {S : Set X} (hS : MeasurableSet S)
    (h : μ Sᶜ ≤ (1 / 2 : ℝ≥0∞)) : (1 / 2 : ℝ≥0∞) ≤ μ S := by
  have ht : μ S + μ Sᶜ = 1 := by simpa using measure_add_measure_compl (μ := μ) hS
  have hh : (1 : ℝ≥0∞) ≤ μ S + 1 / 2 := ht.symm.le.trans (add_le_add le_rfl h)
  have hx : (1 : ℝ≥0∞) - 1 / 2 ≤ μ S := tsub_le_iff_right.mpr hh
  norm_num at hx ⊢
  exact hx
end MeasureTheory
