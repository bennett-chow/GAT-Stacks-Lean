/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Information.DensityEntropy
import Mathlib.MeasureTheory.Integral.IntegrableOn
/-!
# An explicit modulus for differential entropy under uniform density perturbations

For bounded nonnegative densities on a finite reference measure, the entropy
change is bounded by the measure's mass times an explicit `δ log δ` modulus.
The bound allows the reference mass to vary, as long as its product with the
modulus tends to zero. No probability normalization or positive lower density
bound is required.
-/

set_option autoImplicit false

namespace Real
private theorem negMulLog_sub_le_ordered {a b C : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hbC : b ≤ C) :
    negMulLog a - negMulLog b ≤ (b - a) * (1 + log C) := by
  rcases ha.eq_or_lt with h | ha
  · subst a
    rcases hab.eq_or_lt with h | hb
    · subst b
      simp
    have hm := mul_le_mul_of_nonneg_left (log_le_log hb hbC) hb.le
    simp only [sub_zero, negMulLog, neg_mul]
    nlinarith
  · have hb : 0 < b := ha.trans_le hab
    have hl := log_le_sub_one_of_pos (div_pos hb ha)
    rw [log_div (ne_of_gt hb) (ne_of_gt ha)] at hl
    have hm := mul_le_mul_of_nonneg_left hl ha.le
    have hcancel : a * (b / a - 1) = b - a := by
      field_simp
    rw [hcancel] at hm
    have hd := mul_le_mul_of_nonneg_left (log_le_log hb hbC) (sub_nonneg.mpr hab)
    simp only [negMulLog, neg_mul]
    nlinarith

private theorem negMulLog_le_small_bound {a δ : ℝ}
    (ha : 0 ≤ a) (haδ : a ≤ δ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    negMulLog a ≤ δ * (1 - log δ) := by
  have hid : negMulLog a = (a / δ) * negMulLog δ + δ * negMulLog (a / δ) := by
    calc
      negMulLog a = negMulLog (δ * (a / δ)) := by congr 1; field_simp
      _ = _ := negMulLog_mul _ _
  have hs := mul_le_mul_of_nonneg_left
    (negMulLog_le_one_sub_self (div_nonneg ha hδ.le)) hδ.le
  have heq : (a / δ) * negMulLog δ + δ * (1 - a / δ) =
      δ - a - a * log δ := by
    simp only [negMulLog]
    field_simp
    ring
  have hu : negMulLog a ≤ δ - a - a * log δ := by
    calc
      negMulLog a = _ := hid
      _ ≤ (a / δ) * negMulLog δ + δ * (1 - a / δ) := add_le_add (le_refl _) hs
      _ = _ := heq
  have hl := log_nonpos hδ.le hδ1
  have hm := mul_le_mul_of_nonpos_right haδ hl
  nlinarith

private theorem abs_negMulLog_sub_le_ordered {a b C δ : ℝ}
    (hC : 1 ≤ C) (ha : 0 ≤ a) (hab : a ≤ b) (hbC : b ≤ C)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hgap : b - a ≤ δ) :
    |negMulLog a - negMulLog b| ≤ δ * (1 + log C - log δ) := by
  have hlogC : 0 ≤ log C := log_nonneg hC
  have hlogδ : log δ ≤ 0 := log_nonpos hδ.le hδ1
  have h₁ := negMulLog_sub_le_ordered ha hab hbC
  have h₂ := negMulLog_add_le ha (sub_nonneg.mpr hab)
  have hsum : a + (b - a) = b := by ring
  rw [hsum] at h₂
  have h₃ := negMulLog_le_small_bound (sub_nonneg.mpr hab) hgap hδ hδ1
  have h₄ := mul_le_mul_of_nonneg_right hgap (by linarith : 0 ≤ 1 + log C)
  have h₅ := mul_nonneg hδ.le hlogC
  have h₆ := mul_nonpos_of_nonneg_of_nonpos hδ.le hlogδ
  apply abs_le.mpr
  constructor <;> nlinarith

/-- A uniform modulus for the entropy integrand on a bounded nonnegative interval. -/
theorem abs_negMulLog_sub_le {a b C δ : ℝ}
    (hC : 1 ≤ C) (ha : 0 ≤ a) (hb : 0 ≤ b) (haC : a ≤ C) (hbC : b ≤ C)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hgap : |a - b| ≤ δ) :
    |negMulLog a - negMulLog b| ≤ δ * (1 + log C - log δ) := by
  rcases le_total a b with hab | hba
  · apply abs_negMulLog_sub_le_ordered hC ha hab hbC hδ hδ1
    simpa only [abs_of_nonpos (sub_nonpos.mpr hab), neg_sub] using hgap
  · rw [abs_sub_comm]
    apply abs_negMulLog_sub_le_ordered hC hb hba haC hδ hδ1
    simpa only [abs_of_nonneg (sub_nonneg.mpr hba)] using hgap
end Real

namespace MeasureTheory
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
  {f g : α → ℝ}

/-- A bounded nonnegative measurable density has finite absolute entropy on a finite measure. -/
theorem integrable_negMulLog_of_bounded {C : ℝ}
    (hf : AEStronglyMeasurable f μ) (hf0 : 0 ≤ᵐ[μ] f)
    (hfC : f ≤ᵐ[μ] fun _ => C) : Integrable (fun x => Real.negMulLog (f x)) μ := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := C)).exists_bound_of_continuousOn
    Real.continuous_negMulLog.continuousOn
  apply Integrable.of_bound (Real.continuous_negMulLog.comp_aestronglyMeasurable hf) B
  filter_upwards [hf0, hfC] with x hx0 hxC
  exact hB (f x) ⟨hx0, hxC⟩

/-- Uniformly close bounded nonnegative densities have close differential entropies,
with the finite reference mass retained explicitly. No normalization is assumed. -/
theorem abs_integral_negMulLog_sub_le {C δ : ℝ} (hC : 1 ≤ C)
    (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hf : AEStronglyMeasurable f μ) (hg : AEStronglyMeasurable g μ)
    (hf0 : 0 ≤ᵐ[μ] f) (hg0 : 0 ≤ᵐ[μ] g)
    (hfC : f ≤ᵐ[μ] fun _ => C) (hgC : g ≤ᵐ[μ] fun _ => C)
    (hgap : ∀ᵐ x ∂μ, |f x - g x| ≤ δ) :
    |(∫ x, Real.negMulLog (f x) ∂μ) - ∫ x, Real.negMulLog (g x) ∂μ| ≤
      μ.real Set.univ * (δ * (1 + Real.log C - Real.log δ)) := by
  have hIf := integrable_negMulLog_of_bounded hf hf0 hfC
  have hIg := integrable_negMulLog_of_bounded hg hg0 hgC
  rw [← integral_sub hIf hIg]
  calc
    |∫ x, Real.negMulLog (f x) - Real.negMulLog (g x) ∂μ| ≤
        ∫ x, |Real.negMulLog (f x) - Real.negMulLog (g x)| ∂μ := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun x => Real.negMulLog (f x) - Real.negMulLog (g x))
    _ ≤ ∫ _, δ * (1 + Real.log C - Real.log δ) ∂μ := by
      apply integral_mono_ae (hIf.sub hIg).abs (integrable_const _)
      filter_upwards [hf0, hg0, hfC, hgC, hgap] with x hx0 hy0 hxC hyC hxy
      exact Real.abs_negMulLog_sub_le hC hx0 hy0 hxC hyC hδ hδ1 hxy
    _ = _ := by simp only [integral_const, smul_eq_mul]
end MeasureTheory
