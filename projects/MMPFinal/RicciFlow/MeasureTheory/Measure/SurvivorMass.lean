/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.WeightedPushforward

/-!
# Retained mass from a nonnegative-integral loss budget

This interface converts the Tonelli loss estimate into a real-valued total-mass
bound, preserving the actual finite measure and its probability normalization.
-/

noncomputable section
open MeasureTheory
namespace MeasureTheory
/-- A nonnegative-integral loss budget yields real retained-mass bounds. -/
theorem map_withDensity_real_univ_bounds_of_lintegral_loss
    {A P : Type*} [MeasurableSpace A] [MeasurableSpace P]
    {μ : Measure A} [IsProbabilityMeasure μ] {γ : A → P} {w : A → ℝ} {ε : ℝ}
    (hγ : Measurable γ) (hw : AEStronglyMeasurable w μ)
    (hn : 0 ≤ᵐ[μ] w) (h1 : w ≤ᵐ[μ] 1) (hε : 0 ≤ ε)
    (hloss : (∫⁻ a, ENNReal.ofReal (1 - w a) ∂μ) ≤ ENNReal.ofReal ε) :
    let plan := Measure.map γ (μ.withDensity (fun a => ENNReal.ofReal (w a)))
    IsFiniteMeasure plan ∧ 1 - ε ≤ plan.real Set.univ ∧ plan.real Set.univ ≤ 1 := by
  have hi : Integrable w μ := (integrable_const (1 : ℝ)).mono' hw (by
    filter_upwards [hn, h1] with a hna h1a
    simpa only [Real.norm_eq_abs, abs_of_nonneg hna, Pi.one_apply] using h1a)
  have hni : 0 ≤ᵐ[μ] (fun a => 1 - w a) := by
    filter_upwards [h1] with a ha
    exact sub_nonneg.mpr ha
  have hfi : Integrable (fun a => 1 - w a) μ := (integrable_const (1 : ℝ)).sub hi
  rw [← ofReal_integral_eq_lintegral_ofReal hfi hni] at hloss
  exact map_withDensity_real_univ_bounds hγ hw hn h1 ((ENNReal.ofReal_le_ofReal_iff hε).mp hloss)
end MeasureTheory

