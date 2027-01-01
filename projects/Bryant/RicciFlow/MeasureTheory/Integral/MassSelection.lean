/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Selecting a point in a set of controlled mass

The first-moment argument turns a pointwise comparison valid throughout a
positive-mass set into a comparison with an integral. This is the averaging
step in Bamler III `Prop_inheriting_bounds`.
-/

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- A set of mass at least `m > 0` contains a point whose nonnegative function
value is at most its full integral divided by `m`. No compactness is required. -/
theorem exists_mem_le_integral_div_of_mass_le {s : Set X} {m : ℝ}
    (hm : 0 < m) (hms : m ≤ μ.real s) {f : X → ℝ}
    (hf : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x) :
    ∃ x ∈ s, f x ≤ (∫ y, f y ∂μ) / m := by
  have hspos : 0 < μ.real s := hm.trans_le hms
  have hs0 : μ s ≠ 0 := by
    intro h
    simp only [measureReal_def, h, ENNReal.toReal_zero] at hspos
    exact hspos.false
  obtain ⟨x, hx, hfx⟩ := exists_le_setAverage hs0 (measure_ne_top _ _) hf.integrableOn
  rw [setAverage_eq, smul_eq_mul, ← div_eq_inv_mul] at hfx
  have hmul := (le_div_iff₀ hspos).mp hfx
  refine ⟨x, hx, (le_div_iff₀ hm).mpr ?_⟩
  calc
    f x * m ≤ f x * μ.real s := mul_le_mul_of_nonneg_left hms (hf0 x)
    _ ≤ ∫ y in s, f y ∂μ := hmul
    _ ≤ ∫ y, f y ∂μ := integral_mono_measure Measure.restrict_le_self
      (Filter.Eventually.of_forall hf0) hf

/-- A power bound valid at every point of a positive-mass set gives the
corresponding integral power bound. Integrability is explicit. -/
theorem le_mul_rpow_integral_of_forall_mem {s : Set X} {m C A l : ℝ}
    (hm : 0 < m) (hms : m ≤ μ.real s) (hC : 0 ≤ C) (hl : 0 ≤ l)
    {f : X → ℝ} (hf : Integrable f μ) (hf0 : ∀ x, 0 ≤ f x)
    (hbound : ∀ x ∈ s, A ≤ C * (f x) ^ l) :
    A ≤ C * ((∫ y, f y ∂μ) / m) ^ l := by
  obtain ⟨x, hx, hfx⟩ := exists_mem_le_integral_div_of_mass_le hm hms hf hf0
  exact (hbound x hx).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hf0 x) hfx hl) hC)

end MeasureTheory
