/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Probability.ConditionalProbability
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Normalize an integral comparison between different functions and regions. -/

noncomputable section
open Set MeasureTheory
open scoped ProbabilityTheory
namespace ProbabilityTheory

/-- Normalize a real integral comparison without losing its relative mass factor.
The caller supplies the integral bound; geometric consumers prove integrability. -/
theorem integral_cond_le_of_integral_le_of_volume_ratio
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {A B : Set X} {f g : X → ℝ}
    (hB : 0 < μ.real B) {C D : ℝ} (hC : 0 ≤ C)
    (hG : 0 ≤ ∫ x in B, g x ∂μ) (hvolume : μ.real B / μ.real A ≤ D)
    (hbound : (∫ x in A, f x ∂μ) ≤ C * ∫ x in B, g x ∂μ) :
    (∫ x, f x ∂μ[|A]) ≤ (D * C) * ∫ x, g x ∂μ[|B] := by
  have hA0 : 0 ≤ (μ.real A)⁻¹ := inv_nonneg.mpr measureReal_nonneg
  have hG0 : 0 ≤ C * ((μ.real B)⁻¹ * ∫ x in B, g x ∂μ) := by positivity
  simp only [cond, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
  change (μ.real A)⁻¹ * (∫ x in A, f x ∂μ) ≤
    (D * C) * ((μ.real B)⁻¹ * ∫ x in B, g x ∂μ)
  calc
    _ ≤ (μ.real A)⁻¹ * (C * ∫ x in B, g x ∂μ) :=
      mul_le_mul_of_nonneg_left hbound hA0
    _ = (μ.real B / μ.real A) * (C * ((μ.real B)⁻¹ * ∫ x in B, g x ∂μ)) := by
      field_simp
    _ ≤ D * (C * ((μ.real B)⁻¹ * ∫ x in B, g x ∂μ)) :=
      mul_le_mul_of_nonneg_right hvolume hG0
    _ = _ := by ring

end ProbabilityTheory
