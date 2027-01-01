/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.DirichletComparison

/-! # Converting the compact ordinary comparison into the nonnegative terms -/
noncomputable section
open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace RicciFlow.VolumeDichotomy

/-- Only the compact comparison's own integrability is used here. The
untruncated initial data and source acquire integrability after the Fatou
passages, rather than being premises of this conversion. -/
theorem positiveSourceSaturation_compact_lintegral_of_integral_bound
    {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (ν : ℝ → Measure X) (τ : Measure ℝ) (a : X → ℝ) (q : ℝ → X → ℝ)
    (ha : Integrable a μ) (hq : ∀ᵐ t ∂τ, Integrable (q t) (ν t))
    (ht : Integrable (fun t => ∫ x, q t x ∂ν t) τ)
    (ha0 : ∀ x, 0 ≤ a x) (hq0 : ∀ᵐ t ∂τ, ∀ x, 0 ≤ q t x) {C : ℝ}
    (hbound : (∫ x, a x ∂μ) + (∫ t, ∫ x, q t x ∂ν t ∂τ) ≤ C) :
    (∫⁻ x, ENNReal.ofReal (a x) ∂μ) +
      (∫⁻ t, ∫⁻ x, ENNReal.ofReal (q t x) ∂ν t ∂τ) ≤ ENNReal.ofReal C := by
  have heq : ∀ᵐ t ∂τ, ENNReal.ofReal (∫ x, q t x ∂ν t) =
      ∫⁻ x, ENNReal.ofReal (q t x) ∂ν t := by
    filter_upwards [hq,hq0] with t hi hp
    exact ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp)
  have ht0 : ∀ᵐ t ∂τ, 0 ≤ ∫ x, q t x ∂ν t :=
    hq0.mono (fun _ h => integral_nonneg h)
  rw [← ofReal_integral_eq_lintegral_ofReal ha (ae_of_all _ ha0),
    ← lintegral_congr_ae heq,
    ← ofReal_integral_eq_lintegral_ofReal ht ht0,
    ← ENNReal.ofReal_add (integral_nonneg ha0) (integral_nonneg_of_ae ht0)]
  exact ENNReal.ofReal_le_ofReal hbound

end RicciFlow.VolumeDichotomy
