/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Laplacian.MeasureTheory.MeanOscillation
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! Nonnegative mean-square and conditional-variance estimates. -/
noncomputable section
open Set MeasureTheory
open scoped ENNReal ProbabilityTheory
namespace MeasureTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Cauchy--Schwarz for a nonnegative probability integral, including infinite
values and requiring only almost-everywhere measurability. -/
theorem sq_lintegral_le_lintegral_sq [IsProbabilityMeasure μ]
    {f : X → ℝ≥0∞} (hf : AEMeasurable f μ) :
    (∫⁻ x, f x ∂μ) ^ 2 ≤ ∫⁻ x, f x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    hf (aemeasurable_const (b := (1 : ℝ≥0∞)))
  norm_num only [Pi.mul_apply, ENNReal.rpow_two, one_pow, lintegral_one,
    measure_univ, ENNReal.one_rpow, mul_one] at h
  have hc (a : ℝ≥0∞) : (a ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = a := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  simpa only [hc] using pow_le_pow_left' h 2

/-- Squared distance from a probability mean is bounded by mean squared distance. -/
theorem enorm_sub_integral_sq_le_lintegral_enorm_sub_sq [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : Integrable f μ) (c : ℝ) :
    ‖c - ∫ x, f x ∂μ‖ₑ ^ 2 ≤ ∫⁻ x, ‖c - f x‖ₑ ^ 2 ∂μ := by
  apply (pow_le_pow_left' (enorm_sub_integral_le_lintegral_enorm_sub hf c) 2).trans
  exact sq_lintegral_le_lintegral_sq (aemeasurable_const.sub hf.aemeasurable).enorm

/-- The conditional variance is controlled by the actual pairwise squared
oscillation, without requiring square-integrability. -/
theorem lintegral_enorm_sub_cond_sq_le_pair_integral [SFinite μ]
    {A : Set X} (hA0 : μ A ≠ 0) (hAfin : μ A ≠ ∞)
    {f : X → ℝ} (hf : IntegrableOn f A μ) :
    (∫⁻ x in A, ‖f x - ∫ y, f y ∂μ[|A]‖ₑ ^ 2 ∂μ) ≤
      (μ A)⁻¹ * ∫⁻ xy in A ×ˢ A, ‖f xy.1 - f xy.2‖ₑ ^ 2 ∂μ.prod μ := by
  let : IsProbabilityMeasure μ[|A] :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hA0 hAfin
  let : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.mpr hAfin
  have hfn : Integrable f μ[|A] := hf.smul_measure (ENNReal.inv_ne_top.mpr hA0)
  have hpair : AEMeasurable (fun xy : X × X => ‖f xy.1 - f xy.2‖ₑ ^ 2)
      ((μ.prod μ).restrict (A ×ˢ A)) := by
    rw [← Measure.prod_restrict]
    exact (hf.aemeasurable.comp_fst.sub hf.aemeasurable.comp_snd).enorm.pow_const 2
  calc
    _ ≤ ∫⁻ x in A, ∫⁻ y, ‖f x - f y‖ₑ ^ 2 ∂μ[|A] ∂μ :=
      lintegral_mono (fun x => enorm_sub_integral_sq_le_lintegral_enorm_sub_sq hfn (f x))
    _ = ∫⁻ x in A, (μ A)⁻¹ * ∫⁻ y in A, ‖f x - f y‖ₑ ^ 2 ∂μ ∂μ := by
      simp only [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
    _ = (μ A)⁻¹ * ∫⁻ x in A, ∫⁻ y in A, ‖f x - f y‖ₑ ^ 2 ∂μ ∂μ :=
      lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hA0)
    _ = _ := by rw [setLIntegral_prod _ hpair]
end MeasureTheory
