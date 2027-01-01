/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/

import RicciFlow.CheegerNaber2015.Laplacian.MeasureTheory.ConditionalAverage
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Conditional mean oscillation controlled by actual pairwise differences. -/
open Set MeasureTheory
open scoped ENNReal ProbabilityTheory

namespace MeasureTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The distance from a probability mean is bounded by the average distance. -/
theorem enorm_sub_integral_le_lintegral_enorm_sub [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : Integrable f μ) (c : ℝ) :
    ‖c - ∫ x, f x ∂μ‖ₑ ≤ ∫⁻ x, ‖c - f x‖ₑ ∂μ := by
  have h : (∫ x, c - f x ∂μ) = c - ∫ x, f x ∂μ := by
    rw [integral_sub (integrable_const c) hf]
    simp
  rw [← h]
  exact enorm_integral_le_lintegral_enorm _

/-- Mean oscillation on a positive finite-mass set is controlled by its
pair-difference integral divided by its mass. -/
theorem lintegral_enorm_sub_cond_le_pair_integral [SFinite μ]
    {A : Set X} (hA0 : μ A ≠ 0) (hAfin : μ A ≠ ∞)
    {f : X → ℝ} (hf : IntegrableOn f A μ) :
    (∫⁻ x in A, ‖f x - ∫ y, f y ∂μ[|A]‖ₑ ∂μ) ≤
      (μ A)⁻¹ * ∫⁻ xy in A ×ˢ A, ‖f xy.1 - f xy.2‖ₑ ∂μ.prod μ := by
  let : IsProbabilityMeasure μ[|A] :=
    ProbabilityTheory.cond_isProbabilityMeasure_of_finite hA0 hAfin
  let : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.mpr hAfin
  have hfn : Integrable f μ[|A] := hf.smul_measure (ENNReal.inv_ne_top.mpr hA0)
  have hpair : AEMeasurable (fun xy : X × X => ‖f xy.1 - f xy.2‖ₑ)
      ((μ.prod μ).restrict (A ×ˢ A)) := by
    rw [← Measure.prod_restrict]
    exact (hf.aemeasurable.comp_fst.sub hf.aemeasurable.comp_snd).enorm
  calc
    _ ≤ ∫⁻ x in A, ∫⁻ y, ‖f x - f y‖ₑ ∂μ[|A] ∂μ :=
      lintegral_mono (fun x => enorm_sub_integral_le_lintegral_enorm_sub hfn (f x))
    _ = ∫⁻ x in A, (μ A)⁻¹ * ∫⁻ y in A, ‖f x - f y‖ₑ ∂μ ∂μ := by
      simp only [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
    _ = (μ A)⁻¹ * ∫⁻ x in A, ∫⁻ y in A, ‖f x - f y‖ₑ ∂μ ∂μ :=
      lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hA0)
    _ = _ := by rw [setLIntegral_prod _ hpair]
/-- A set-integral estimate and a relative mass bound yield a normalized
estimate, without any absolute noncollapse or integrability assumption. -/
theorem lintegral_cond_le_of_setLIntegral_le_of_mass_le
    {A B : Set X} (hA0 : μ A ≠ 0) (hAfin : μ A ≠ ∞)
    (hB0 : μ B ≠ 0) (hBfin : μ B ≠ ∞) {C D : ℝ≥0∞}
    {f g : X → ℝ≥0∞} (hmass : μ B ≤ D * μ A)
    (hfg : (∫⁻ x in A, f x ∂μ) ≤ C * ∫⁻ x in B, g x ∂μ) :
    (∫⁻ x, f x ∂μ[|A]) ≤ C * D * ∫⁻ x, g x ∂μ[|B] := by
  have hscaled : (μ A)⁻¹ * μ B ≤ D := by
    calc
      _ ≤ (μ A)⁻¹ * (D * μ A) := mul_le_mul' le_rfl hmass
      _ = D := by rw [mul_left_comm, ENNReal.inv_mul_cancel hA0 hAfin, mul_one]
  have hrecover : (∫⁻ x in B, g x ∂μ) = μ B * ∫⁻ x, g x ∂μ[|B] := by
    simp only [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
    rw [← mul_assoc, ENNReal.mul_inv_cancel hB0 hBfin, one_mul]
  calc
    _ = (μ A)⁻¹ * ∫⁻ x in A, f x ∂μ := by
      simp only [ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul]
    _ ≤ (μ A)⁻¹ * (C * ∫⁻ x in B, g x ∂μ) := mul_le_mul' le_rfl hfg
    _ = C * ((μ A)⁻¹ * μ B) * ∫⁻ x, g x ∂μ[|B] := by rw [hrecover]; ac_rfl
    _ ≤ _ := mul_le_mul' (mul_le_mul' le_rfl hscaled) le_rfl
end MeasureTheory
