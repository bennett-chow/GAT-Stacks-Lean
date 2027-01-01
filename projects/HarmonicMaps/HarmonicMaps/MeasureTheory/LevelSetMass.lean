/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Mass from a sublevel and its nonnegative integral

The direct Markov decomposition works on arbitrary carriers and never
cancels a fraction of an unknown infinite total mass.
-/

open Set MeasureTheory
open scoped ENNReal
noncomputable section

namespace MeasureTheory

/-- A sublevel bound and Markov's inequality control an arbitrary set. Neither
the set nor the sublevel is required to be measurable, and the measure may be
infinite. Measurability is needed only for the function on the restricted
measure. The threshold is finite and strictly positive. -/
theorem measure_le_sublevel_add_setLIntegral_div
    {X : Type*} [MeasurableSpace X] (μ : Measure X) (T : Set X)
    {f : X → ℝ≥0∞} (hf : AEMeasurable f (μ.restrict T))
    {ε : ℝ≥0∞} (hε : ε ≠ 0) (hεtop : ε ≠ ∞) :
    μ T ≤ μ (T ∩ {x | f x ≤ ε}) + (∫⁻ x in T, f x ∂μ) / ε := by
  have hbad : μ (T ∩ {x | ε < f x}) ≤ (∫⁻ x in T, f x ∂μ) / ε := by
    calc
      μ (T ∩ {x | ε < f x}) ≤ μ.restrict T {x | ε < f x} := by
        simpa only [inter_comm] using (Measure.le_restrict_apply (μ := μ) T {x | ε < f x})
      _ ≤ μ.restrict T {x | ε ≤ f x} := measure_mono
          (fun x hx => show ε ≤ f x from le_of_lt hx)
      _ ≤ (∫⁻ x in T, f x ∂μ) / ε := meas_ge_le_lintegral_div hf hε hεtop
  have hcover : T ⊆ (T ∩ {x | f x ≤ ε}) ∪ (T ∩ {x | ε < f x}) := by
    intro x hx
    by_cases hfx : f x ≤ ε
    · exact Or.inl ⟨hx, hfx⟩
    · exact Or.inr ⟨hx, lt_of_not_ge hfx⟩
  exact ((measure_mono hcover).trans (measure_union_le _ _)).trans
    (add_le_add le_rfl hbad)

end MeasureTheory
end
