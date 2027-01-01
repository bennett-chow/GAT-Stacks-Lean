/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! # Retaining mass after imposing an integrated error bound -/

set_option autoImplicit false
open Set MeasureTheory

namespace MeasureTheory

/-- A nonnegative error integrable on a set discards at most its integral
divided by the desired pointwise threshold. The original set need not
itself be measurable; the error sublevel set is measurable. -/
theorem measureReal_inter_sublevel_ge_of_integrableOn
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {B : Set X} {f : X → ℝ} {c : ℝ}
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) (hfi : IntegrableOn f B μ) (hc : 0 < c) :
    μ.real B - (∫ x in B, f x ∂μ) / c ≤ μ.real (B ∩ {x | f x ≤ c}) := by
  have hgood : MeasurableSet {x | f x ≤ c} := measurableSet_le hf measurable_const
  have hge : MeasurableSet {x | c ≤ f x} := measurableSet_le measurable_const hf
  have hm := measureReal_inter_add_sdiff (μ := μ) (s := B) hgood
  have hbad : μ.real (B \ {x | f x ≤ c}) ≤ μ.real ({x | c ≤ f x} ∩ B) := by
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro x hx
    exact ⟨(lt_of_not_ge (show ¬ f x ≤ c from hx.2)).le, hx.1⟩
  rw [← measureReal_restrict_apply hge] at hbad
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall hf0) hfi c
  have hupper : (μ.restrict B).real {x | c ≤ f x} ≤ (∫ x in B, f x ∂μ) / c := by
    apply (le_div_iff₀ hc).mpr
    simpa only [mul_comm] using hmarkov
  have hh := hbad.trans hupper
  linarith only [hm, hh]

end MeasureTheory
