/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.ConditionalMean
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # A captured heat-potential mean with an almost unit chart weight -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal
namespace ProbabilityTheory
variable {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]

/-- A weight bounded between zero and `C` and having mean `m` has variance at most
`m (C − m)`. This includes the compensated chart cutoff obtained by dividing by a Jacobian. -/
theorem variance_le_mean_mul_bound_sub {a : X → ℝ} {C : ℝ} (ha : MemLp a 2 ν)
    (h₀ : ∀ᵐ x ∂ν, 0 ≤ a x) (hC : ∀ᵐ x ∂ν, a x ≤ C) :
    let m := ∫ x, a x ∂ν
    variance a ν ≤ m * (C - m) := by
  intro m
  have he : (∫ x, a x ^ 2 ∂ν) ≤ C * m := by
    rw [← integral_const_mul]
    apply integral_mono_ae ha.integrable_sq ((ha.integrable (by norm_num)).const_mul C)
    filter_upwards [h₀, hC] with x hx hbound
    simpa only [sq] using mul_le_mul_of_nonneg_right hbound hx
  rw [variance_eq_sub ha]
  change (∫ x, a x ^ 2 ∂ν) - m ^ 2 ≤ m * (C - m)
  linarith

/-- Replacing a heat probability by a cutoff times that probability changes its
centered mean by at most the product of standard deviations. Only the variance
of the untruncated heat potential is needed. -/
theorem abs_cutoff_mean_error_le {f a : X → ℝ} {C d : ℝ} (hf : MemLp f 2 ν)
    (ha : MemLp a 2 ν) (h₀ : ∀ᵐ x ∂ν, 0 ≤ a x) (hC : ∀ᵐ x ∂ν, a x ≤ C) :
    let m := ∫ x, a x ∂ν
    |(∫ x, a x * (f x - d) ∂ν) - m * ((∫ x, f x ∂ν) - d)| ≤
      sqrt (variance f ν * (m * (C - m))) := by
  intro m
  have hvar := variance_le_mean_mul_bound_sub ha h₀ hC
  have hcov := covariance_sq_le_variance_mul_variance hf ha
  have hcmp := mul_le_mul_of_nonneg_left hvar (variance_nonneg f ν)
  have hid : (∫ x, a x * (f x - d) ∂ν) - m * ((∫ x, f x ∂ν) - d) =
      covariance f a ν := by
    rw [covariance_eq_sub hf ha]
    have hpair : (∫ x, a x * (f x - d) ∂ν) = (∫ x, f x * a x ∂ν) - d * m := by
      rw [← integral_const_mul]
      change _ = (∫ x, (f * a) x ∂ν) - (∫ x, d * a x ∂ν)
      rw [← integral_sub (hf.integrable_mul ha)
        ((ha.integrable (by norm_num)).const_mul d)]
      apply integral_congr_ae (ae_of_all _ (fun x => ?_))
      change a x * (f x - d) = f x * a x - d * a x
      ring
    rw [hpair]
    change _ = (∫ x, f x * a x ∂ν) - (∫ x, f x ∂ν) * m
    ring
  rw [hid]
  exact abs_le_sqrt (hcov.trans hcmp)

/-- A dominated chart measure has the same centered estimate without having to
select a chart inverse or extend the chart Jacobian to the entire manifold. -/
theorem abs_dominated_measure_mean_error_le {μ : Measure X} [IsFiniteMeasure μ]
    {f : X → ℝ} {C d : ℝ} (hC : 0 ≤ C) (hμ : μ ≤ ENNReal.ofReal C • ν)
    (hf : MemLp f 2 ν) :
    let m := μ.real univ
    |(∫ x, f x - d ∂μ) - m * ((∫ x, f x ∂ν) - d)| ≤
      sqrt (variance f ν * (m * (C - m))) := by
  have hac : μ ≪ ν := Measure.absolutelyContinuous_of_le_smul hμ
  let a := fun x => (μ.rnDeriv ν x).toReal
  have hbound : ∀ᵐ x ∂ν, μ.rnDeriv ν x ≤ ENNReal.ofReal C := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ.measurable_rnDeriv ν)
    intro s _ _
    simpa only [lintegral_const, Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul]
      using (Measure.setLIntegral_rnDeriv_le s).trans (hμ s)
  have h₀ : ∀ᵐ x ∂ν, 0 ≤ a x := ae_of_all _ fun _ => ENNReal.toReal_nonneg
  have hle : ∀ᵐ x ∂ν, a x ≤ C := hbound.mono fun _ hx =>
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hx).trans_eq (ENNReal.toReal_ofReal hC)
  have ha : MemLp a 2 ν := memLp_of_bounded (h₀.and hle)
    (μ.measurable_rnDeriv ν).ennreal_toReal.aestronglyMeasurable 2
  have H := abs_cutoff_mean_error_le (d := d) hf ha h₀ hle
  dsimp only [a] at H
  rw [integral_toReal_rnDeriv_mul hac, Measure.integral_toReal_rnDeriv hac] at H
  exact H

end ProbabilityTheory
