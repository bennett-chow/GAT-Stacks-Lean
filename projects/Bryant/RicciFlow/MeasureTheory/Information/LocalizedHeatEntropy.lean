/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Information.ExponentialVolume

/-! # A localized Gaussian comparison for the mean of a heat potential -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal
namespace MeasureTheory
variable {X : Type*} [MeasurableSpace X] {μ ν : Measure X} [IsProbabilityMeasure ν]
  {f h : X → ℝ} {c : ℝ} {K : Set X}

/-- The conditional Gibbs estimate on a positive-probability window. Only the comparison
weight on the window needs finite reference integral. -/
theorem setIntegral_potential_sub_le_log_partition (hc : 0 < c) (hfm : Measurable f)
    (hν : ν = μ.withDensity (fun x => ENNReal.ofReal (c * exp (-f x))))
    (hK : MeasurableSet K) (hp : 0 < ν.real K) (hf : IntegrableOn f K ν)
    (hh : IntegrableOn h K ν) (hg : IntegrableOn (fun x => exp (-h x)) K μ) :
    ((∫ x in K, f x ∂ν) - ∫ x in K, h x ∂ν) / ν.real K ≤
      log ((c * ∫ x in K, exp (-h x) ∂μ) / ν.real K) := by
  have hcancel (x : X) :
      c * exp (-f x) * exp (f x - h x) = c * exp (-h x) := by
    rw [mul_assoc, ← exp_add]
    congr 2
    ring
  have hm : Measurable (fun x => c * exp (-f x)) := by fun_prop
  have hn : ∀ x, 0 ≤ c * exp (-f x) := fun x => mul_nonneg hc.le (exp_pos _).le
  have he : IntegrableOn (fun x => exp (f x - h x)) K ν := by
    rw [hν, IntegrableOn, restrict_withDensity hK, integrable_withDensity_ofReal_iff
      (hm.aemeasurable) (Eventually.of_forall hn)]
    simpa only [hcancel] using hg.const_mul c
  have hZ : (∫ x in K, exp (f x - h x) ∂ν) = c * ∫ x in K, exp (-h x) ∂μ := by
    rw [hν, restrict_withDensity hK, integral_withDensity_ofReal hm.aemeasurable
      (Eventually.of_forall hn)]
    simp only [hcancel, integral_const_mul]
  have hj := mul_exp_setIntegral_div_le_setIntegral_exp (hf.sub hh) he hp
  rw [show (∫ x in K, (f - h) x ∂ν) = (∫ x in K, f x ∂ν) - ∫ x in K, h x ∂ν from
    integral_sub hf hh] at hj
  simp only [Pi.sub_apply, hZ] at hj
  have hd := (le_div_iff₀ hp).mpr (by simpa only [mul_comm (ν.real K)] using hj)
  simpa only [log_exp] using log_le_log (exp_pos _) hd

/-- Recover the global mean from a compact window using the actual potential variance.
The comparison term may be the squared radius divided by four times backward time.
The reference measure may have infinite total volume. -/
theorem mean_potential_le_local_partition (hc : 0 < c) (hfm : Measurable f)
    (hν : ν = μ.withDensity (fun x => ENNReal.ofReal (c * exp (-f x))))
    (hK : MeasurableSet K) (hp : 0 < ν.real K) (hf : MemLp f 2 ν)
    (hh : IntegrableOn h K ν) (hg : IntegrableOn (fun x => exp (-h x)) K μ) :
    (∫ x, f x ∂ν) ≤ (∫ x in K, h x ∂ν) / ν.real K +
      log ((c * ∫ x in K, exp (-h x) ∂μ) / ν.real K) +
      sqrt ((1 - ν.real K) / ν.real K * variance f ν) := by
  have h₁ := setIntegral_potential_sub_le_log_partition hc hfm hν hK hp
    (hf.integrable (by norm_num)).integrableOn hh hg
  rw [sub_div] at h₁
  have h₂ := (abs_le.mp (abs_setIntegral_div_sub_integral_le_sqrt_variance hf hK hp)).1
  linarith only [h₁, h₂]

end MeasureTheory
