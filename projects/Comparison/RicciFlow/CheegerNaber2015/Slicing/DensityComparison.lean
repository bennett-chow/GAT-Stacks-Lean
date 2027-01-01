/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Restricting the mean error of a nonnegative density to a measurable subset. -/

noncomputable section

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace MeasureTheory

/-- If the deviation from the density one has small mean on the outer set,
the weighted mass on an inner set differs from its ordinary mass by at most
that mean times the outer mass. -/
theorem abs_integral_sub_measureReal_le_of_cond_error
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {S T : Set X}
    (hST : S ⊆ T) (hT0 : μ T ≠ 0) (hTfin : μ T ≠ ⊤) {f : X → ℝ}
    (hi : Integrable f μ[|T]) {η : ℝ} (he : (∫ x, |f x - 1| ∂μ[|T]) ≤ η) :
    |(∫ x in S, f x ∂μ) - μ.real S| ≤ η * μ.real T := by
  have hiT : IntegrableOn f T μ := (integrable_inv_smul_measure hT0 hTfin).mp hi
  have hiS := hiT.mono_set hST
  have hcT : IntegrableOn (fun _ : X => (1 : ℝ)) T μ := integrableOn_const hTfin
  have hcS := hcT.mono_set hST
  have hpos : 0 < μ.real T := ENNReal.toReal_pos hT0 hTfin
  have houter : (∫ x in T, |f x - 1| ∂μ) ≤ η * μ.real T := by
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul] at he
    apply (div_le_iff₀ hpos).mp
    simpa only [div_eq_inv_mul, measureReal_def] using he
  have hmono := setIntegral_mono_set (hiT.sub hcT).abs
    (Eventually.of_forall fun x => abs_nonneg (f x - 1)) (Eventually.of_forall hST)
  calc
    _ = |∫ x in S, (f x - 1) ∂μ| := by
      rw [integral_sub hiS hcS, setIntegral_const, smul_eq_mul, mul_one]
    _ ≤ ∫ x in S, |f x - 1| ∂μ := abs_integral_le_integral_abs
    _ ≤ _ := hmono.trans houter

/-- A mean error small relative to the inner-to-outer volume ratio places
the inner weighted mass between one half and three halves of ordinary mass. -/
theorem withDensity_apply_bounds_of_cond_error
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {S T : Set X}
    (hS : MeasurableSet S) (hST : S ⊆ T) (hT0 : μ T ≠ 0) (hTfin : μ T ≠ ⊤)
    {f : X → ℝ} (hf : ∀ x ∈ S, 0 ≤ f x) (hi : Integrable f μ[|T]) {η : ℝ}
    (he : (∫ x, |f x - 1| ∂μ[|T]) ≤ η) (hsmall : η * μ.real T ≤ μ.real S / 2) :
    ENNReal.ofReal (1 / 2) * μ S ≤ μ.withDensity (fun x => ENNReal.ofReal (f x)) S ∧
      μ.withDensity (fun x => ENNReal.ofReal (f x)) S ≤ ENNReal.ofReal (3 / 2) * μ S := by
  have herr := abs_le.mp ((abs_integral_sub_measureReal_le_of_cond_error hST hT0 hTfin hi he).trans
    hsmall)
  have hiT : IntegrableOn f T μ := (integrable_inv_smul_measure hT0 hTfin).mp hi
  have hnn : 0 ≤ᵐ[μ.restrict S] f := (ae_restrict_mem hS).mono hf
  have hm : μ S ≠ ⊤ := (measure_mono hST).trans_lt hTfin.lt_top |>.ne
  rw [withDensity_apply _ hS, ← ofReal_integral_eq_lintegral_ofReal (hiT.mono_set hST) hnn]
  have h1 : 1 / 2 * μ.real S ≤ ∫ x in S, f x ∂μ := by linarith [herr.1]
  have h2 : (∫ x in S, f x ∂μ) ≤ 3 / 2 * μ.real S := by linarith [herr.2]
  simpa only [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3 / 2), measureReal_def,
    ENNReal.ofReal_toReal hm] using And.intro (ENNReal.ofReal_le_ofReal h1)
      (ENNReal.ofReal_le_ofReal h2)

end MeasureTheory
