/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Integral bounds for signed coefficients supported on a measurable region. -/

noncomputable section
open Set MeasureTheory Filter

namespace MeasureTheory

/-- A signed supported weight bounded above controls its integral against a
nonnegative function. All required integrability is explicit. -/
theorem integral_mul_le_of_support_bound
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {a b : X → ℝ} {K : Set X}
    (hK : MeasurableSet K) (hsupp : Function.support a ⊆ K)
    (hab : Integrable (fun x => a x * b x) μ) (hb : IntegrableOn b K μ)
    (hb0 : ∀ x ∈ K, 0 ≤ b x) {C : ℝ} (ha : ∀ x ∈ K, a x ≤ C) :
    (∫ x, a x * b x ∂μ) ≤ C * ∫ x in K, b x ∂μ := by
  have heq : (∫ x in K, a x * b x ∂μ) = ∫ x, a x * b x ∂μ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hz : a x = 0 := by by_contra hn; exact hx (hsupp hn)
    rw [hz, zero_mul]
  rw [← heq, ← integral_const_mul]
  apply setIntegral_mono_on hab.integrableOn (hb.const_mul C) hK
  intro x hx
  exact mul_le_mul_of_nonneg_right (ha x hx) (hb0 x hx)

end MeasureTheory
