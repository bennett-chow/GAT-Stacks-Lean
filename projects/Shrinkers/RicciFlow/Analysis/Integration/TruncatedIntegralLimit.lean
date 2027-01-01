/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Recovering a signed integral limit from local cutoffs and absolute tails

The measures, functions and cutoff sets may all vary. Convergence on each
fixed cutoff, convergence of the cutoff target values, and ordered small
absolute tails suffice for the full integral limit.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.Analysis.Integration

/-- Local cutoff limits and ordered absolute tails determine the whole signed
integral limit, even when the underlying measures vary. -/
theorem tendsto_integral_of_truncated_limits
    {ι X : Type*} [MeasurableSpace X] {l : Filter ι}
    (μ : ι → Measure X) (f : ι → X → ℝ) (S : ℝ → ι → Set X)
    (hS : ∀ A > (0 : ℝ), ∀ i, MeasurableSet (S A i))
    (hi : ∀ᶠ i in l, Integrable (f i) (μ i))
    (g : ℝ → ℝ) {L : ℝ}
    (hlocal : ∀ A > (0 : ℝ), Tendsto (fun i => ∫ x in S A i, f i x ∂μ i) l (𝓝 (g A)))
    (hg : Tendsto g atTop (𝓝 L))
    (htail : ∀ ε > (0 : ℝ), ∃ A₀ > (0 : ℝ), ∀ A, A₀ ≤ A →
      ∀ᶠ i in l, (∫ x in (S A i)ᶜ, |f i x| ∂μ i) ≤ ε) :
    Tendsto (fun i => ∫ x, f i x ∂μ i) l (𝓝 L) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε3 : 0 < ε / 3 := by positivity
  obtain ⟨A₀, hA₀, ht⟩ := htail (ε / 3) hε3
  obtain ⟨R, hR⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hg) (ε / 3) hε3)
  let A := max A₀ R
  have hAA : A₀ ≤ A := le_max_left _ _
  have hA : 0 < A := hA₀.trans_le hAA
  have htarget : |g A - L| < ε / 3 := by
    simpa only [Real.dist_eq] using hR A (le_max_right _ _)
  filter_upwards [hi, ht A hAA,
    (Metric.tendsto_nhds.mp (hlocal A hA)) (ε / 3) hε3] with i hfi htaili hli
  have hlocali : |(∫ x in S A i, f i x ∂μ i) - g A| < ε / 3 := by
    simpa only [Real.dist_eq] using hli
  have hsplit := integral_add_compl (hS A hA i) hfi
  have habs : |∫ x in (S A i)ᶜ, f i x ∂μ i| ≤ ε / 3 := by
    have h := norm_integral_le_integral_norm (f := f i) (μ := (μ i).restrict (S A i)ᶜ)
    simp only [Real.norm_eq_abs] at h
    exact h.trans htaili
  rw [Real.dist_eq, ← hsplit]
  calc
    _ = |(∫ x in (S A i)ᶜ, f i x ∂μ i) +
        ((∫ x in S A i, f i x ∂μ i) - g A) + (g A - L)| := by congr 1; ring
    _ ≤ |∫ x in (S A i)ᶜ, f i x ∂μ i| +
        |(∫ x in S A i, f i x ∂μ i) - g A| + |g A - L| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ < ε := by linarith

end RicciFlow.Analysis.Integration
