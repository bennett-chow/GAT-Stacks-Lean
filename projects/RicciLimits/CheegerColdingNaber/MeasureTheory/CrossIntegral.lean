/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! Cross-multiplied pointwise comparison integrates without division or
positive-mass assumptions, including zero and infinite masses. -/

noncomputable section
namespace MeasureTheory
open Set
open scoped ENNReal

/-- Integrate pointwise cross inequalities over two measurable sets. -/
theorem setLIntegral_mul_setLIntegral_le_of_cross
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {A B : Set X} (hA : MeasurableSet A) (hB : MeasurableSet B)
    (f g : X → ℝ≥0∞) (hf : Measurable f) (hg : Measurable g)
    (hcross : ∀ s ∈ B, ∀ t ∈ A, f s * g t ≤ f t * g s) :
    (∫⁻ s in B, f s ∂μ) * (∫⁻ t in A, g t ∂μ) ≤
      (∫⁻ s in B, g s ∂μ) * (∫⁻ t in A, f t ∂μ) := by
  rw [← lintegral_mul_const _ hf, ← lintegral_mul_const _ hg]
  apply setLIntegral_mono' hB
  intro s hs
  rw [← lintegral_const_mul _ hg, ← lintegral_const_mul _ hf]
  apply setLIntegral_mono' hA
  intro t ht
  simpa only [mul_comm (g s) (f t)] using hcross s hs t ht
end MeasureTheory
