/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith

/-!
# Cutoff entropy is bounded by missing mass

Integrate the scalar inequality `-h log h ≤ 1 - h`, with the continuous zero
convention. Measurability and the almost-everywhere range `[0,1]` imply both
needed integrability statements for a finite measure. A subprobability measure
gives the error bound `1 - ∫ h`.

The density version applies on an arbitrary measure space, including infinite
Riemannian volume. It uses only a nonnegative integrable density and proves the
integrability of both weighted cutoff terms before comparing their integrals.
No density normalization or positive lower bound for the cutoff is assumed.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory Set
namespace RicciFlow.Analysis.Entropy
variable {X : Type*} [MeasurableSpace X]

/-- A finite measure controls cutoff entropy by the mass lost by the cutoff. -/
theorem integral_cutoff_entropy_le_mass_sub_integral
    (μ : Measure X) [IsFiniteMeasure μ] {h : X → ℝ}
    (hh : AEMeasurable h μ) (hrange : ∀ᵐ x ∂μ, h x ∈ Icc (0 : ℝ) 1) :
    Integrable h μ ∧ Integrable (fun x => Real.negMulLog (h x)) μ ∧
      (∫ x, Real.negMulLog (h x) ∂μ) ≤ μ.real univ - ∫ x, h x ∂μ := by
  have hi : Integrable h μ := (integrable_const (1 : ℝ)).mono' hh.aestronglyMeasurable <| by
    filter_upwards [hrange] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg hx.1] using hx.2
  have he : Integrable (fun x => Real.negMulLog (h x)) μ :=
    (integrable_const (1 : ℝ)).mono'
      (Real.continuous_negMulLog.measurable.comp_aemeasurable hh).aestronglyMeasurable <| by
        filter_upwards [hrange] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.negMulLog_nonneg hx.1 hx.2)]
        exact (Real.negMulLog_le_one_sub_self hx.1).trans (sub_le_self _ hx.1)
  refine ⟨hi, he, ?_⟩
  have hb := integral_mono_ae he ((integrable_const (1 : ℝ)).sub hi)
    (hrange.mono (fun x hx => Real.negMulLog_le_one_sub_self hx.1))
  simpa only [Pi.sub_apply, integral_sub (integrable_const (1 : ℝ)) hi, integral_const,
    smul_eq_mul, mul_one] using hb

/-- For a subprobability measure the same error is at most one minus retained mass. -/
theorem integral_cutoff_entropy_le_one_sub_integral
    (μ : Measure X) (hμ : μ univ ≤ 1) {h : X → ℝ}
    (hh : AEMeasurable h μ) (hrange : ∀ᵐ x ∂μ, h x ∈ Icc (0 : ℝ) 1) :
    Integrable h μ ∧ Integrable (fun x => Real.negMulLog (h x)) μ ∧
      (∫ x, Real.negMulLog (h x) ∂μ) ≤ 1 - ∫ x, h x ∂μ := by
  let : IsFiniteMeasure μ := ⟨hμ.trans_lt (by simp)⟩
  obtain ⟨hi, he, hb⟩ := integral_cutoff_entropy_le_mass_sub_integral μ hh hrange
  have hm : μ.real univ ≤ 1 := by
    change (μ univ).toReal ≤ 1
    simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono (by simp) hμ
  exact ⟨hi, he, hb.trans (sub_le_sub_right hm _)⟩

/-- The weighted form needs integrability of the density, not finiteness of the base measure. -/
theorem integral_density_cutoff_entropy_le_missing_mass
    (μ : Measure X) {u h : X → ℝ} (hu : Integrable u μ)
    (hu0 : ∀ᵐ x ∂μ, 0 ≤ u x) (hh : AEMeasurable h μ)
    (hrange : ∀ᵐ x ∂μ, h x ∈ Icc (0 : ℝ) 1) :
    Integrable (fun x => u x * h x) μ ∧
    Integrable (fun x => u x * Real.negMulLog (h x)) μ ∧
    (∫ x, u x * Real.negMulLog (h x) ∂μ) ≤
      (∫ x, u x ∂μ) - ∫ x, u x * h x ∂μ := by
  have hi : Integrable (fun x => u x * h x) μ :=
    hu.mono' (hu.aestronglyMeasurable.mul hh.aestronglyMeasurable) <| by
      filter_upwards [hu0, hrange] with x hx hx'
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx hx'.1)]
      exact mul_le_of_le_one_right hx hx'.2
  have he : Integrable (fun x => u x * Real.negMulLog (h x)) μ :=
    hu.mono' (hu.aestronglyMeasurable.mul
      (Real.continuous_negMulLog.measurable.comp_aemeasurable hh).aestronglyMeasurable) <| by
      filter_upwards [hu0, hrange] with x hx hx'
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hx (Real.negMulLog_nonneg hx'.1 hx'.2))]
      exact mul_le_of_le_one_right hx
        ((Real.negMulLog_le_one_sub_self hx'.1).trans (sub_le_self _ hx'.1))
  refine ⟨hi, he, ?_⟩
  have hb := integral_mono_ae he (hu.sub hi) (by
    filter_upwards [hu0, hrange] with x hx hx'
    change u x * Real.negMulLog (h x) ≤ u x - u x * h x
    have hbound := mul_le_mul_of_nonneg_left (Real.negMulLog_le_one_sub_self hx'.1) hx
    nlinarith only [hbound])
  simpa only [Pi.sub_apply, integral_sub hu hi] using hb
end RicciFlow.Analysis.Entropy
