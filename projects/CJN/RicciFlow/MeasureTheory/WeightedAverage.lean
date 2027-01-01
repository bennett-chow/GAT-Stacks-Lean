/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Transfer from an actual weighted integral to a normalized spatial average.
Both real integrals are justified, and the averaging mass is positive finite. -/

noncomputable section
open Set MeasureTheory Filter
open scoped ProbabilityTheory ENNReal

namespace RicciFlow.MeasureTheory

/-- A positive lower weight on the averaging set controls its normalized real
integral by the global weighted energy. -/
theorem integral_cond_le_weightedIntegral {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {S : Set X} (hS : MeasurableSet S) (hS0 : μ S ≠ 0)
    (hSfin : μ S ≠ ∞) {F w : X → ℝ}
    (hF : IntegrableOn F S μ) (hFw : Integrable (fun y => F y * w y) μ)
    (hF0 : ∀ y, 0 ≤ F y) (hw0 : ∀ y, 0 ≤ w y) {L : ℝ} (hL : 0 < L)
    (hlower : ∀ y ∈ S, L ≤ w y) :
    (∫ y, F y ∂μ[|S]) ≤ (L * μ.real S)⁻¹ * ∫ y, F y * w y ∂μ := by
  have hmass : 0 < μ.real S := ENNReal.toReal_pos hS0 hSfin
  have hcomp : (∫ y in S, L * F y ∂μ) ≤ ∫ y in S, F y * w y ∂μ := by
    apply setIntegral_mono_on (hF.const_mul L) hFw.integrableOn hS
    intro y hy
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hlower y hy) (hF0 y)
  have hb : L * (∫ y in S, F y ∂μ) ≤ ∫ y, F y * w y ∂μ := by
    rw [integral_const_mul] at hcomp
    exact hcomp.trans (setIntegral_le_integral hFw
      (Eventually.of_forall (fun y => mul_nonneg (hF0 y) (hw0 y))))
  have hav : (∫ y, F y ∂μ[|S]) = (μ.real S)⁻¹ * ∫ y in S, F y ∂μ := by
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    rfl
  rw [hav]
  simp only [inv_mul_eq_div]
  apply (le_div_iff₀ (mul_pos hL hmass)).mpr
  convert hb using 1
  field_simp

/-- A budget for the weighted integral transfers with the same explicit
normalization constant, without an unproved comparison of probability laws. -/
theorem integral_cond_le_of_weighted_budget {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {S : Set X} (hS : MeasurableSet S) (hS0 : μ S ≠ 0)
    (hSfin : μ S ≠ ∞) {F w : X → ℝ}
    (hF : IntegrableOn F S μ) (hFw : Integrable (fun y => F y * w y) μ)
    (hF0 : ∀ y, 0 ≤ F y) (hw0 : ∀ y, 0 ≤ w y) {L η : ℝ} (hL : 0 < L)
    (hlower : ∀ y ∈ S, L ≤ w y) (hbudget : (∫ y, F y * w y ∂μ) ≤ η) :
    (∫ y, F y ∂μ[|S]) ≤ (L * μ.real S)⁻¹ * η :=
  (integral_cond_le_weightedIntegral μ hS hS0 hSfin hF hFw hF0 hw0 hL hlower).trans
    (mul_le_mul_of_nonneg_left hbudget (by positivity))

end RicciFlow.MeasureTheory
