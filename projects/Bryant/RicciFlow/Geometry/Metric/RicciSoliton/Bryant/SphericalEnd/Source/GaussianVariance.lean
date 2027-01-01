/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # Lower second moments from a quadratic error in the characteristic function -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace BryantBlueprint.SphericalEnd

/-- A quadratic error in the characteristic function gives twice that error in
the second moment. This argument requires only the global one-sided Taylor
bound for cosine and uses the frequency parameter solely at the end. -/
theorem secondMoment_lower_of_gaussian_phase
    {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (Y : X → ℝ)
    (hm : Measurable Y) (hi : Integrable (fun x => (Y x) ^ 2) μ) {D C : ℝ} (hD : 0 ≤ D)
    (hphase : ∀ a : ℝ, ‖(∫ x, Complex.exp ((a * Y x : ℝ) * Complex.I) ∂μ) -
      (Real.exp (-(a ^ 2 * D)) : ℂ)‖ ≤ C * a ^ 2) :
    2 * D - 2 * C ≤ ∫ x, (Y x) ^ 2 ∂μ := by
  let V := ∫ x, (Y x) ^ 2 ∂μ
  have hcos (a : ℝ) : 1 - a ^ 2 / 2 * V ≤ Real.exp (-(a ^ 2 * D)) + C * a ^ 2 := by
    let φ := fun x => Complex.exp ((a * Y x : ℝ) * Complex.I)
    have hme : Measurable (fun x => a * Y x) := hm.const_mul a
    have hφ : Integrable φ μ := Integrable.of_bound
      (Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp hme).mul_const Complex.I)).aestronglyMeasurable
      1 (Eventually.of_forall fun x => (Complex.norm_exp_ofReal_mul_I _).le)
    have hic : Integrable (fun x => Real.cos (a * Y x)) μ := Integrable.of_bound
      (Real.continuous_cos.measurable.comp hme).aestronglyMeasurable 1
      (Eventually.of_forall fun x => Real.abs_cos_le_one _)
    have hco : 1 - a ^ 2 / 2 * V ≤ ∫ x, Real.cos (a * Y x) ∂μ := by
      have h := integral_mono ((integrable_const (1 : ℝ)).sub (hi.const_mul (a ^ 2 / 2))) hic
        (fun x => show 1 - a ^ 2 / 2 * (Y x) ^ 2 ≤ Real.cos (a * Y x) by
          convert Real.one_sub_sq_div_two_le_cos (x := a * Y x) using 1
          ring)
      change (∫ x, 1 - a ^ 2 / 2 * (Y x) ^ 2 ∂μ) ≤ _ at h
      simpa only [integral_sub (integrable_const _) (hi.const_mul _), integral_const_mul,
        integral_const, probReal_univ, smul_eq_mul, one_mul, V] using h
    let Z := (∫ x, φ x ∂μ) - (Real.exp (-(a ^ 2 * D)) : ℂ)
    have hr : Z.re = (∫ x, Real.cos (a * Y x) ∂μ) - Real.exp (-(a ^ 2 * D)) := by
      change (∫ x, φ x ∂μ).re - _ = _
      rw [← show (∫ x, (φ x).re ∂μ) = (∫ x, φ x ∂μ).re from integral_re hφ]
      simp only [φ, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re]
    have h := (Complex.re_le_norm Z).trans (hphase a)
    rw [hr] at h
    linarith
  have hdiv (u : ℝ) (hu : 0 < u) : D / (1 + u * D) ≤ V / 2 + C := by
    have h := hcos (Real.sqrt u)
    rw [Real.sq_sqrt hu.le] at h
    have hden : 0 < 1 + u * D := by positivity
    have he : Real.exp (-(u * D)) ≤ 1 / (1 + u * D) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ hden (by simpa only [add_comm] using Real.add_one_le_exp (u * D))
    have hh : 1 - u / 2 * V ≤ 1 / (1 + u * D) + C * u := h.trans (add_le_add_left he _)
    have hh' : (1 - u / 2 * V - C * u) * (1 + u * D) ≤ 1 :=
      (le_div_iff₀ hden).mp (by linarith only [hh])
    apply (div_le_iff₀ hden).mpr
    apply (le_of_mul_le_mul_left (a := u) _ hu)
    nlinarith only [hh']
  have hcont : ContinuousAt (fun u : ℝ => D / (1 + u * D)) 0 :=
    continuousAt_const.div (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
      (by simp)
  have ht : Tendsto (fun u : ℝ => D / (1 + u * D)) (𝓝[>] 0) (𝓝 D) := by
    simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hh := le_of_tendsto ht (mem_of_superset self_mem_nhdsWithin (fun u hu => hdiv u hu))
  change 2 * D - 2 * C ≤ V
  linarith

end BryantBlueprint.SphericalEnd
