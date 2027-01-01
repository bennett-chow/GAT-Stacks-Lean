/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.InformationTheory.KullbackLeibler.Basic
import RicciFlow.MeasureTheory.Measure.BoundedRNDeriv
import RicciFlow.MeasureTheory.Measure.NormalizedDensity
import RicciFlow.MeasureTheory.Information.DensityEntropyContinuity

/-!
# Finite relative entropy of dominated probabilities

Constant measure domination produces actual log-likelihood integrability
and the logarithmic entropy bound. A bounded nonnegative normalized
profile supplies both its probability structure and this domination,
without requiring a positive lower profile bound.
-/

noncomputable section
open MeasureTheory Filter
open scoped ENNReal NNReal Topology
namespace InformationTheory
/-- A dominated probability has finite relative entropy bounded by the log domination constant. -/
theorem klDiv_ne_top_and_toReal_le_log_of_le_smul
    {Ω : Type*} [MeasurableSpace Ω] {μ ν : Measure Ω}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {C : ℝ≥0} (h : μ ≤ (C : ℝ≥0∞) • ν) :
    klDiv μ ν ≠ ∞ ∧ (klDiv μ ν).toReal ≤ Real.log C := by
  have hac := Measure.absolutelyContinuous_of_le_smul h
  have hr := Measure.rnDeriv_le_const_of_le_smul h
  have hreal : ∀ᵐ x ∂ν, (μ.rnDeriv ν x).toReal ≤ (C : ℝ) := by
    filter_upwards [hr] with x hx
    simpa only [ENNReal.coe_toReal] using ENNReal.toReal_mono (by simp) hx
  have hmeas : AEStronglyMeasurable (fun x => (μ.rnDeriv ν x).toReal) ν :=
    (μ.measurable_rnDeriv ν).ennreal_toReal.aestronglyMeasurable
  have hentropy := integrable_negMulLog_of_bounded hmeas
    (Eventually.of_forall fun x => (show 0 ≤ (μ.rnDeriv ν x).toReal
      from ENNReal.toReal_nonneg)) hreal
  have hprod : Integrable (fun x =>
      (μ.rnDeriv ν x).toReal * Real.log (μ.rnDeriv ν x).toReal) ν := by
    convert hentropy.neg using 1
    funext x
    simp only [Pi.neg_apply, Real.negMulLog, neg_mul, neg_neg]
  have hi : Integrable (llr μ ν) μ := (integrable_rnDeriv_mul_log_iff hac).1 hprod
  have hlog : ∀ᵐ x ∂μ, llr μ ν x ≤ Real.log C := by
    filter_upwards [Measure.rnDeriv_pos hac,
      hac.ae_le (Measure.rnDeriv_lt_top μ ν), hac.ae_le hreal] with x hx ht hb
    exact Real.log_le_log (ENNReal.toReal_pos hx.ne' ht.ne) hb
  refine ⟨klDiv_ne_top hac hi, ?_⟩
  rw [toReal_klDiv hac hi]
  simpa only [integral_const, probReal_univ, smul_eq_mul, one_mul, add_sub_cancel_right] using
    integral_mono_ae hi (integrable_const (Real.log C)) hlog
end InformationTheory

namespace InformationTheory
/-- A bounded normalized profile has actual finite relative entropy with its logarithmic bound. -/
theorem klDiv_normalized_profile_ne_top_and_toReal_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Ω → ℝ} (hF : AEStronglyMeasurable F μ)
    {K : ℝ} (hF0 : ∀ᵐ x ∂μ, 0 ≤ F x) (hFK : ∀ᵐ x ∂μ, F x ≤ K)
    (hN : 0 < ∫ x, F x ∂μ) :
    let β := μ.withDensity (fun x => ENNReal.ofReal (F x / (∫ y, F y ∂μ)))
    klDiv β μ ≠ ∞ ∧ (klDiv β μ).toReal ≤ Real.log (K / (∫ x, F x ∂μ)) := by
  let N := ∫ x, F x ∂μ
  let β := μ.withDensity (fun x => ENNReal.ofReal (F x / N))
  have habs : ∀ᵐ x ∂μ, |F x| ≤ K := by
    filter_upwards [hF0, hFK] with x hx hk
    simpa only [abs_of_nonneg hx] using hk
  have hi : Integrable F μ := (integrable_const K).mono' hF
    (by simpa only [Real.norm_eq_abs] using habs)
  have hNK : N ≤ K := by simpa using integral_mono_ae hi (integrable_const K) hFK
  have hK0 : 0 ≤ K := (hN.trans_le hNK).le
  let C : ℝ≥0 := ⟨K / N, div_nonneg hK0 hN.le⟩
  let : IsProbabilityMeasure β := isProbabilityMeasure_withDensity_normalized hi hF0 hN
  have hdom : β ≤ (C : ℝ≥0∞) • μ := by
    rw [← withDensity_const]
    apply withDensity_mono
    filter_upwards [hFK] with x hx
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hx hN.le)
  exact klDiv_ne_top_and_toReal_le_log_of_le_smul hdom
end InformationTheory

