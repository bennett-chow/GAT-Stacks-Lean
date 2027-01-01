/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
/-! # Absolute integrability and Fubini for actual moving densities

A fixed reference measure is used on the product space. Nonnegative actual
densities represent the varying measures; time endpoints may be singular.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory
namespace MeasureTheory
/-- Genuine product-space L1 follows from absolute iterated integrability for
an actual nonnegative density representation. Only the open physical interval
is used; endpoint values may be singular. -/
theorem integrable_density_prod_of_absolute_time_integrable
    {Ω : Type*} [TopologicalSpace Ω] [SecondCountableTopology Ω]
    [MeasurableSpace Ω] [BorelSpace Ω]
    (μ : Measure Ω) [SFinite μ] (ν : ℝ → Measure Ω)
    (ρ f : ℝ → Ω → ℝ) {s t : ℝ}
    (hρ : ContinuousOn (Function.uncurry ρ) (Ioo s t ×ˢ univ))
    (hf : ContinuousOn (Function.uncurry f) (Ioo s t ×ˢ univ))
    (hρ0 : ∀ r ∈ Ioo s t, ∀ y, 0 ≤ ρ r y)
    (hν : ∀ r ∈ Ioo s t, ν r = μ.withDensity (fun y => ENNReal.ofReal (ρ r y)))
    (hi : ∀ r ∈ Ioo s t, Integrable (f r) (ν r))
    (ht : IntervalIntegrable (fun r => ∫ y, |f r y| ∂ν r) volume s t) :
    Integrable (fun p : ℝ × Ω => ρ p.1 p.2 * f p.1 p.2)
      ((volume.restrict (Ioo s t)).prod μ) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × Ω => ρ p.1 p.2 * f p.1 p.2)
      ((volume.restrict (Ioo s t)).prod μ) := by
    rw [← (Measure.restrict_univ (μ := μ)), Measure.prod_restrict]
    exact (hρ.mul hf).aestronglyMeasurable (measurableSet_Ioo.prod MeasurableSet.univ)
  apply (integrable_prod_iff hm).mpr
  have hρm (r : ℝ) (hr : r ∈ Ioo s t) : Measurable (fun y => ENNReal.ofReal (ρ r y)) :=
    (hρ.comp_continuous (continuous_const.prodMk continuous_id)
      (fun y => ⟨hr, mem_univ y⟩)).measurable.ennreal_ofReal
  constructor
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hh := hi r hr
    rw [hν r hr] at hh
    have hh' := (integrable_withDensity_iff_integrable_smul' (hρm r hr)
      (Filter.Eventually.of_forall (fun y => ENNReal.ofReal_lt_top))).mp hh
    simpa only [ENNReal.toReal_ofReal (hρ0 r hr _), smul_eq_mul] using hh'
  · have ht' : IntegrableOn (fun r => ∫ y, |f r y| ∂ν r) (Ioo s t) volume :=
      ht.1.mono Ioo_subset_Ioc_self le_rfl
    apply ht'.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    rw [hν r hr, integral_withDensity_eq_integral_toReal_smul (hρm r hr) (by simp)]
    apply integral_congr_ae
    filter_upwards with y
    simp only [ENNReal.toReal_ofReal (hρ0 r hr y), smul_eq_mul, Real.norm_eq_abs,
      abs_mul, abs_of_nonneg (hρ0 r hr y)]
end MeasureTheory
namespace MeasureTheory
/-- Fubini's identity for the same actual density, with null time endpoints
removed only in the product measure. -/
theorem integral_density_prod_eq_interval_integral
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ]
    (ν : ℝ → Measure Ω) (ρ f : ℝ → Ω → ℝ) {s t : ℝ} (hst : s ≤ t)
    (hρ : ∀ r ∈ Ioo s t, Measurable (fun y => ENNReal.ofReal (ρ r y)))
    (hρ0 : ∀ r ∈ Ioo s t, ∀ y, 0 ≤ ρ r y)
    (hν : ∀ r ∈ Ioo s t, ν r = μ.withDensity (fun y => ENNReal.ofReal (ρ r y)))
    (hi : Integrable (fun p : ℝ × Ω => ρ p.1 p.2 * f p.1 p.2)
      ((volume.restrict (Ioo s t)).prod μ)) :
    (∫ p : ℝ × Ω, ρ p.1 p.2 * f p.1 p.2 ∂((volume.restrict (Ioo s t)).prod μ)) =
      ∫ r in s..t, ∫ y, f r y ∂ν r := by
  rw [intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo, integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [hν r hr, integral_withDensity_eq_integral_toReal_smul (hρ r hr) (by simp)]
  apply integral_congr_ae
  filter_upwards with y
  simp only [ENNReal.toReal_ofReal (hρ0 r hr y), smul_eq_mul]
end MeasureTheory
