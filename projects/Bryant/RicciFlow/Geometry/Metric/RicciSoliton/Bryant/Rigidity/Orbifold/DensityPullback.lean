/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Integrable pullbacks under a positive coordinate density
The pointwise estimates are combined with change of variables even for functions
which admit only an almost-everywhere measurable representative. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal
namespace BryantOrbifold

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y} {χ : X → Y} {D : X → ℝ≥0∞}

/-- Null sets pull back to null sets when a positive density times the pullback of
every nonnegative integrand is bounded by its target integral. -/
theorem ae_pullback_of_pos_density (hχ : AEMeasurable χ μ) (hD : AEMeasurable D μ)
    (hpos : ∀ᵐ x ∂μ, D x ≠ 0)
    (harea : ∀ H : Y → ℝ≥0∞, ∫⁻ x, D x * H (χ x) ∂μ ≤ ∫⁻ y, H y ∂ν)
    {P : Y → Prop} (hP : ∀ᵐ y ∂ν, P y) : ∀ᵐ x ∂μ, P (χ x) := by
  classical
  obtain ⟨S, hsub, hS, hnull⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  let H := S.indicator (fun _ => (1 : ℝ≥0∞))
  have hm : Measurable H := measurable_const.indicator hS
  have hsum := harea H
  rw [show (∫⁻ y, H y ∂ν) = 0 by simp [H, lintegral_indicator hS, hnull]] at hsum
  have hzero := (lintegral_eq_zero_iff' (hD.mul (hm.comp_aemeasurable hχ))).mp
    (le_antisymm hsum bot_le)
  filter_upwards [hzero, hpos] with x hx hd
  by_contra h
  have hc := (mul_eq_zero.mp hx).resolve_left hd
  simp [H, hsub h] at hc

/-- A measurable majorant after pullback costs precisely the positive density.
An almost-everywhere identity specifies the desired real-valued pullback. -/
theorem integrable_of_density_pullback (hχ : AEMeasurable χ μ) (hD : AEMeasurable D μ)
    (hpos : ∀ᵐ x ∂μ, D x ≠ 0)
    (harea : ∀ H : Y → ℝ≥0∞, ∫⁻ x, D x * H (χ x) ∂μ ≤ ∫⁻ y, H y ∂ν)
    {F : Y → ℝ} (hF : Integrable F ν) {w Q : X → ℝ} (hw : AEMeasurable w μ)
    (heq : ∀ᵐ x ∂μ, Q x = w x * F (χ x))
    (hbound : ∀ᵐ x ∂μ, ‖Q x‖ₑ ≤ D x * ‖F (χ x)‖ₑ) : Integrable Q μ := by
  have hm := hF.aestronglyMeasurable
  have he := ae_pullback_of_pos_density hχ hD hpos harea hm.ae_eq_mk
  have hFm : AEMeasurable (fun x => F (χ x)) μ :=
    (hm.stronglyMeasurable_mk.measurable.comp_aemeasurable hχ).congr (he.mono fun _ h => h.symm)
  refine ⟨((hw.mul hFm).congr (heq.mono fun _ h => h.symm)).aestronglyMeasurable, ?_⟩
  exact (lintegral_mono_ae hbound).trans_lt
    ((harea (fun y => ‖F y‖ₑ)).trans_lt hF.hasFiniteIntegral)

end BryantOrbifold
