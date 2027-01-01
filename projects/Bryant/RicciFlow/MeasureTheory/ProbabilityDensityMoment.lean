/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Mass and real first moment of a nonnegative probability density -/
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal
namespace MeasureTheory.Measure
variable {X : Type*} [MeasurableSpace X]

/-- Convert the normalization and a nonnegative observable's first-moment bound for
a probability into ordinary integrals against its reference measure. -/
theorem weighted_firstMoment_of_probability (μ P : Measure X) [IsProbabilityMeasure P]
    {u φ : X → ℝ} (hu : Measurable u) (hp : ∀ x, 0 ≤ u x)
    (hφ : Measurable φ) (hφp : ∀ x, 0 ≤ φ x)
    (hP : P = μ.withDensity (fun x => ENNReal.ofReal (u x))) {c : ℝ} (hc : 0 ≤ c)
    (h : ∫⁻ x, ENNReal.ofReal (φ x) ∂P ≤ ENNReal.ofReal c) :
    Integrable u μ ∧ (∫ x, u x ∂μ) = 1 ∧ Integrable (fun x => u x * φ x) μ ∧
      (∫ x, u x * φ x ∂μ) ≤ c := by
  have he : (∫⁻ x, ENNReal.ofReal (u x) ∂μ) = 1 := by
    simpa only [hP,withDensity_apply _ MeasurableSet.univ,restrict_univ] using
      (measure_univ (μ := P))
  have hu' : 0 ≤ᵐ[μ] u := Eventually.of_forall hp
  have hui : Integrable u μ :=
    ⟨hu.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hu').mpr (he ▸ ENNReal.one_lt_top)⟩
  have hmass : (∫ x, u x ∂μ) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae hu' hu.aestronglyMeasurable,he,ENNReal.toReal_one]
  have hm : (∫⁻ x, ENNReal.ofReal (u x * φ x) ∂μ) ≤ ENNReal.ofReal c := by
    have m₁ : Measurable (fun x => ENNReal.ofReal (u x)) := ENNReal.measurable_ofReal.comp hu
    have m₂ : Measurable (fun x => ENNReal.ofReal (φ x)) := ENNReal.measurable_ofReal.comp hφ
    rw [hP,lintegral_withDensity_eq_lintegral_mul μ m₁ m₂] at h
    simpa only [Pi.mul_apply,ENNReal.ofReal_mul (hp _)] using h
  have hn : 0 ≤ᵐ[μ] fun x => u x * φ x := Eventually.of_forall fun x => mul_nonneg (hp x) (hφp x)
  have hme := (hu.mul hφ).aestronglyMeasurable (μ := μ)
  have hi : Integrable (fun x => u x * φ x) μ :=
    ⟨hme,(hasFiniteIntegral_iff_ofReal hn).mpr (hm.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hui,hmass,hi,?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hn hme]
  simpa only [ENNReal.toReal_ofReal hc] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hm

end MeasureTheory.Measure
