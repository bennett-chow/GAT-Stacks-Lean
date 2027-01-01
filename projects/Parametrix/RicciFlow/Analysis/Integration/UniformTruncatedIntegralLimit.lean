/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.TruncatedIntegralLimit

/-! # Uniform signed integral limits from uniform cutoffs and absolute tails -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.Analysis.Integration

/-- Uniform cutoff limits and ordered absolute tails recover a uniform
whole-integral limit. The measures, cutoffs, functions and limits may depend
on arbitrary parameters; there is no topology assumption on those parameters. -/
theorem uniform_integral_limit_of_truncated_limits
    {ι P X : Type*} [MeasurableSpace X] {l : Filter ι} {C : Set P}
    (μ : ι → P → Measure X) (f : ι → P → X → ℝ) (S : ℝ → ι → P → Set X)
    (hS : ∀ A > (0 : ℝ), ∀ i, ∀ p ∈ C, MeasurableSet (S A i p))
    (hi : ∀ᶠ i in l, ∀ p ∈ C, Integrable (f i p) (μ i p))
    (g : ℝ → P → ℝ) (L : P → ℝ)
    (hlocal : ∀ A > (0 : ℝ), ∀ ε > 0, ∀ᶠ i in l, ∀ p ∈ C,
      |(∫ x in S A i p, f i p x ∂μ i p) - g A p| < ε)
    (hg : ∀ ε > 0, ∀ᶠ A in atTop, ∀ p ∈ C, |g A p - L p| < ε)
    (htail : ∀ ε > (0 : ℝ), ∃ A₀ > (0 : ℝ), ∀ A, A₀ ≤ A →
      ∀ᶠ i in l, ∀ p ∈ C, (∫ x in (S A i p)ᶜ, |f i p x| ∂μ i p) ≤ ε) :
    ∀ ε > 0, ∀ᶠ i in l, ∀ p ∈ C, |(∫ x, f i p x ∂μ i p) - L p| < ε := by
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨A₀, hA₀, ht⟩ := htail (ε / 3) hε3
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hg (ε / 3) hε3)
  let A := max A₀ R
  have hAA : A₀ ≤ A := le_max_left _ _
  have hA : 0 < A := hA₀.trans_le hAA
  filter_upwards [hi, ht A hAA, hlocal A hA (ε / 3) hε3] with i hfi hti hli p hp
  have htarget := hR A (le_max_right _ _) p hp
  have hlocali := hli p hp
  have hsplit := integral_add_compl (hS A hA i p hp) (hfi p hp)
  have habs : |∫ x in (S A i p)ᶜ, f i p x ∂μ i p| ≤ ε / 3 := by
    have h := norm_integral_le_integral_norm (f := f i p) (μ := (μ i p).restrict (S A i p)ᶜ)
    simp only [Real.norm_eq_abs] at h
    exact h.trans (hti p hp)
  rw [← hsplit]
  calc
    _ = |(∫ x in (S A i p)ᶜ, f i p x ∂μ i p) +
        ((∫ x in S A i p, f i p x ∂μ i p) - g A p) + (g A p - L p)| := by congr 1; ring
    _ ≤ |∫ x in (S A i p)ᶜ, f i p x ∂μ i p| +
        |(∫ x in S A i p, f i p x ∂μ i p) - g A p| + |g A p - L p| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε := by linarith

end RicciFlow.Analysis.Integration
