/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Relative entropy under exponential tilting

The actual Mathlib exponential tilt is used throughout. Finite original
relative entropy and the two actual integrability domains give an exact
change of reference and entropy duality. Saturation then forces both
scalar budgets to converge and the extended relative entropy to the tilt
to tend to zero, on probability sources that may vary with the index.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal Topology
namespace InformationTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {f : Ω → ℝ}
/-- Finite relative entropy transforms exactly under exponential tilting of its reference. -/
theorem klDiv_tilted_right_eq
    (hkl : klDiv μ ν ≠ ∞) (hf : Integrable f μ)
    (he : Integrable (fun x => Real.exp (f x)) ν) :
    klDiv μ (ν.tilted f) = ENNReal.ofReal
      ((klDiv μ ν).toReal - (∫ x, f x ∂μ) + Real.log (∫ x, Real.exp (f x) ∂ν)) := by
  obtain ⟨hac, hi⟩ := klDiv_ne_top_iff.mp hkl
  let : IsProbabilityMeasure (ν.tilted f) := isProbabilityMeasure_tilted he
  rw [klDiv_of_ac_of_integrable (hac.trans (absolutelyContinuous_tilted he))
    (integrable_llr_tilted_right hac hf hi he),
    integral_llr_tilted_right hac hf he hi, toReal_klDiv hac hi]
  simp
/-- Entropy duality for an integrable test with a finite exponential moment. -/
theorem integral_le_klDiv_add_log_integral_exp
    (hkl : klDiv μ ν ≠ ∞) (hf : Integrable f μ)
    (he : Integrable (fun x => Real.exp (f x)) ν) :
    (∫ x, f x ∂μ) ≤ (klDiv μ ν).toReal + Real.log (∫ x, Real.exp (f x) ∂ν) := by
  obtain ⟨hac, hi⟩ := klDiv_ne_top_iff.mp hkl
  let : IsProbabilityMeasure (ν.tilted f) := isProbabilityMeasure_tilted he
  have h := integral_llr_add_sub_measure_univ_nonneg
    (hac.trans (absolutelyContinuous_tilted he))
    (integrable_llr_tilted_right hac hf hi he)
  rw [integral_llr_tilted_right hac hf he hi] at h
  rw [toReal_klDiv hac hi]
  simp only [probReal_univ, add_sub_cancel_right] at h ⊢
  linarith
end InformationTheory

namespace InformationTheory
/-- Saturating entropy duality forces convergence to the actual exponential tilt. -/
theorem tendsto_klDiv_tilted_of_saturation
    {ι : Type*} {l : Filter ι} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (μ ν : ∀ i, Measure (Ω i))
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (f : ∀ i, Ω i → ℝ)
    (hkl : ∀ i, klDiv (μ i) (ν i) ≠ ∞)
    (hf : ∀ i, Integrable (f i) (μ i))
    (he : ∀ i, Integrable (fun x => Real.exp (f i x)) (ν i))
    {A B : ℝ}
    (hA : ∀ᶠ i in l, (klDiv (μ i) (ν i)).toReal ≤ A)
    (hB : ∀ᶠ i in l, Real.log (∫ x, Real.exp (f i x) ∂ν i) ≤ B)
    (hsat : Tendsto (fun i => ∫ x, f i x ∂μ i) l (𝓝 (A + B))) :
    Tendsto (fun i => (klDiv (μ i) (ν i)).toReal) l (𝓝 A) ∧
    Tendsto (fun i => Real.log (∫ x, Real.exp (f i x) ∂ν i)) l (𝓝 B) ∧
    Tendsto (fun i => klDiv (μ i) ((ν i).tilted (f i))) l (𝓝 0) := by
  have hdual (i : ι) := integral_le_klDiv_add_log_integral_exp (hkl i) (hf i) (he i)
  have hKA : Tendsto (fun i => (klDiv (μ i) (ν i)).toReal) l (𝓝 A) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using hsat.sub_const B) tendsto_const_nhds _ hA
    filter_upwards [hB] with i hi
    linarith [hdual i]
  have hZB : Tendsto (fun i => Real.log (∫ x, Real.exp (f i x) ∂ν i)) l (𝓝 B) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (by simpa using hsat.sub_const A) tendsto_const_nhds _ hB
    filter_upwards [hA] with i hi
    linarith [hdual i]
  refine ⟨hKA, hZB, ?_⟩
  have hzero : Tendsto (fun i => (klDiv (μ i) (ν i)).toReal -
      (∫ x, f i x ∂μ i) + Real.log (∫ x, Real.exp (f i x) ∂ν i)) l (𝓝 0) := by
    have hlim : A - (A + B) + B = 0 := by ring
    simpa only [hlim] using (hKA.sub hsat).add hZB
  have hout := ENNReal.tendsto_ofReal hzero
  simpa only [← klDiv_tilted_right_eq (hkl _) (hf _) (he _), ENNReal.ofReal_zero] using hout
end InformationTheory

