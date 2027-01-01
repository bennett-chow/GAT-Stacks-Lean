/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Relative-volume comparison for conditional probability measures. -/
open Set MeasureTheory
open scoped ENNReal ProbabilityTheory
namespace ProbabilityTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Nested normalized restrictions are controlled by the relative mass ratio.
No absolute lower bound on either mass occurs. -/
theorem cond_le_smul_cond_of_mass_le {A B : Set X} (hAB : A ⊆ B)
    (hA0 : μ A ≠ 0) (hAfin : μ A ≠ ∞) (hBfin : μ B ≠ ∞)
    {D : ℝ≥0∞} (hmass : μ B ≤ D * μ A) : μ[|A] ≤ D • μ[|B] := by
  have hB0 : μ B ≠ 0 := ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hA0) (measure_mono hAB))
  have hscale : (μ A)⁻¹ ≤ D * (μ B)⁻¹ := by
    apply (ENNReal.le_div_iff_mul_le (Or.inl hB0) (Or.inl hBfin)).mpr
    calc
      (μ A)⁻¹ * μ B ≤ (μ A)⁻¹ * (D * μ A) := by gcongr
      _ = D := by
        rw [← mul_assoc, mul_comm (μ A)⁻¹ D, mul_assoc,
          ENNReal.inv_mul_cancel hA0 hAfin, mul_one]
  unfold cond
  rw [smul_smul]
  calc
    (μ A)⁻¹ • μ.restrict A ≤ (μ A)⁻¹ • μ.restrict B := by
      gcongr
    _ ≤ (D * (μ B)⁻¹) • μ.restrict B := by gcongr

/-- Relative doubling transfers a normalized nonnegative error bound to a
smaller set, independently of collapse. Extended integrals need no measurability. -/
theorem lintegral_cond_le_of_mass_le {A B : Set X} (hAB : A ⊆ B)
    (hA0 : μ A ≠ 0) (hAfin : μ A ≠ ∞) (hBfin : μ B ≠ ∞)
    {D η : ℝ≥0∞} (hmass : μ B ≤ D * μ A) (f : X → ℝ≥0∞)
    (hf : (∫⁻ x, f x ∂μ[|B]) ≤ η) : (∫⁻ x, f x ∂μ[|A]) ≤ D * η := by
  calc
    (∫⁻ x, f x ∂μ[|A]) ≤ ∫⁻ x, f x ∂(D • μ[|B]) :=
      lintegral_mono' (cond_le_smul_cond_of_mass_le hAB hA0 hAfin hBfin hmass) le_rfl
    _ = D * ∫⁻ x, f x ∂μ[|B] := lintegral_smul_measure D f
    _ ≤ D * η := by gcongr
end ProbabilityTheory

namespace ProbabilityTheory
open Set MeasureTheory
open scoped ENNReal ProbabilityTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The real-integral version of relative conditional averaging, suitable for
nonnegative Gram errors and Hessian energies. -/
theorem integral_cond_le_of_mass_le {A B : Set X} (hAB : A ⊆ B)
    (hA0 : μ A ≠ 0) (hAfin : μ A ≠ ∞) (hBfin : μ B ≠ ∞)
    {D η : ℝ} (hD : 0 ≤ D) (hmass : μ B ≤ ENNReal.ofReal D * μ A)
    (f : X → ℝ) (hnonneg : ∀ x, 0 ≤ f x) (hf : Integrable f μ[|B])
    (hbound : (∫ x, f x ∂μ[|B]) ≤ η) : (∫ x, f x ∂μ[|A]) ≤ D * η := by
  have hfi : Integrable f (ENNReal.ofReal D • μ[|B]) := hf.smul_measure (by simp)
  calc
    (∫ x, f x ∂μ[|A]) ≤ ∫ x, f x ∂(ENNReal.ofReal D • μ[|B]) :=
      integral_mono_measure (cond_le_smul_cond_of_mass_le hAB hA0 hAfin hBfin hmass)
        (Filter.Eventually.of_forall hnonneg) hfi
    _ = D * ∫ x, f x ∂μ[|B] := by
      rw [integral_smul_measure, ENNReal.toReal_ofReal hD, smul_eq_mul]
    _ ≤ D * η := mul_le_mul_of_nonneg_left hbound hD
end ProbabilityTheory
