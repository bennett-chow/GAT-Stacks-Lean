/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The mass of a cutoff under two-sided chart volume distortion -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal
namespace MeasureTheory
variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {ν : Measure Y} [IsProbabilityMeasure ν] {μ : Measure X}

/-- A captured physical window on which the cutoff equals one gives a lower
bound for its integral, including the loss from the chart Jacobian. -/
theorem cutoff_mass_of_captured_window (e : X → Y) (he : Measurable e)
    (w : X → ℝ) (hw : Measurable w) (h₀ : ∀ᵐ x ∂μ, 0 ≤ w x) (h₁ : ∀ᵐ x ∂μ, w x ≤ 1)
    (T : Set Y) (hT : MeasurableSet T) (hwT : ∀ᵐ x ∂μ, e x ∈ T → w x = 1)
    {C D : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hup : μ.map e ≤ ENNReal.ofReal C • ν)
    (hlow : ν T ≤ ENNReal.ofReal D * μ.map e T) :
    ν.real T ≤ D * (∫ x, w x ∂μ) ∧ (∫ x, w x ∂μ) ≤ C := by
  have hmass : μ univ ≤ ENNReal.ofReal C := by simpa [he] using hup univ
  let : IsFiniteMeasure μ := ⟨hmass.trans_lt ENNReal.ofReal_lt_top⟩
  have hmu : μ.real univ ≤ C :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass).trans_eq (ENNReal.toReal_ofReal hC)
  have hi : Integrable w μ := Integrable.of_bound hw.aestronglyMeasurable 1
    ((h₀.and h₁).mono fun _ h => by simpa [abs_of_nonneg h.1] using h.2)
  have hub : (∫ x, w x ∂μ) ≤ C := by
    apply (integral_mono_ae hi (integrable_const (1 : ℝ)) h₁).trans
    simpa using hmu
  have hl : μ.real (e ⁻¹' T) ≤ ∫ x, w x ∂μ := by
    calc
      _ = ∫ x, (e ⁻¹' T).indicator (fun _ => (1 : ℝ)) x ∂μ := by simp [integral_indicator (he hT)]
      _ ≤ ∫ x, w x ∂μ := by
        apply integral_mono_ae ((integrable_const (1 : ℝ)).indicator (he hT)) hi
        filter_upwards [hwT,h₀] with x hx hx₀
        by_cases h : e x ∈ T
        · simp [indicator_of_mem (show x ∈ e ⁻¹' T from h), hx h]
        · simpa [indicator_of_notMem (show x ∉ e ⁻¹' T from h)] using hx₀
  rw [Measure.map_apply he hT] at hlow
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)) hlow
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD] at h
  exact ⟨h.trans (mul_le_mul_of_nonneg_left hl hD),hub⟩

end MeasureTheory
