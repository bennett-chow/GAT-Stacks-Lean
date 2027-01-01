/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.MeasureTheory.Integral.SqrtProducts
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # A quadratic lower bound for a positive kernel superlevel set

This Cauchy--Schwarz form of the superlevel estimate permits a coarse Gaussian
bootstrap using the actual entropy-normalized kernel-column second moment.
-/
noncomputable section
open Set MeasureTheory
namespace RicciFlow.VolumeDichotomy

/-- A nonnegative integrable function on a probability space has a quantitative
superlevel mass. The zero-mean case is included without cancellation. -/
theorem sq_mean_le_four_second_moment_mul_superlevel_mass
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} (hf : Integrable f μ) (hf₂ : Integrable (fun x => (f x) ^ 2) μ)
    (hf₀ : ∀ x, 0 ≤ f x) {a L : ℝ} (ha : 0 ≤ a)
    (hmean : a ≤ ∫ x, f x ∂μ) (hsecond : (∫ x, (f x) ^ 2 ∂μ) ≤ L)
    (hmeas : MeasurableSet {x | a / 2 ≤ f x}) :
    a ^ 2 ≤ 4 * L * μ.real {x | a / 2 ≤ f x} := by
  let V := {x | a / 2 ≤ f x}
  have hcomp : (∫ x in Vᶜ, f x ∂μ) ≤ a / 2 := by
    calc
      _ ≤ ∫ _x in Vᶜ, a / 2 ∂μ := by
        apply setIntegral_mono_on hf.integrableOn (integrable_const _).integrableOn hmeas.compl
        intro x hx
        have hx' : ¬a / 2 ≤ f x := hx
        exact (lt_of_not_ge hx').le
      _ = μ.real Vᶜ * (a / 2) := by simp
      _ ≤ a / 2 := by
        nlinarith [measureReal_le_one (μ := μ) (s := Vᶜ)]
  have hpart : a / 2 ≤ ∫ x in V, f x ∂μ := by
    have hh := integral_add_compl hmeas hf
    change (∫ x in V, f x ∂μ) + (∫ x in Vᶜ, f x ∂μ) = _ at hh
    linarith
  have hcs := integral_sqrt_mul_sqrt_le (μ := μ.restrict V)
    hf₂.integrableOn (integrable_const (1 : ℝ)) (fun x => sq_nonneg (f x))
    (fun _ => by norm_num : ∀ _x : X, 0 ≤ (1 : ℝ))
  have hcs' : (∫ x in V, f x ∂μ) ≤
      Real.sqrt (∫ x in V, (f x) ^ 2 ∂μ) * Real.sqrt (μ.real V) := by
    simpa only [Real.sqrt_sq (hf₀ _), Real.sqrt_one, mul_one, integral_const,
      measureReal_restrict_apply_univ, smul_eq_mul] using hcs
  have hVL : (∫ x in V, (f x) ^ 2 ∂μ) ≤ L :=
    (setIntegral_le_integral hf₂ (Filter.Eventually.of_forall fun x => sq_nonneg (f x))).trans
      hsecond
  have hL : 0 ≤ L := (integral_nonneg fun x => sq_nonneg (f x)).trans hsecond
  have hcs'' : (∫ x in V, f x ∂μ) ≤ Real.sqrt L * Real.sqrt (μ.real V) :=
    hcs'.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hVL) (Real.sqrt_nonneg _))
  have hprod : 0 ≤ Real.sqrt L * Real.sqrt (μ.real V) := by positivity
  have hsq : (Real.sqrt L * Real.sqrt (μ.real V)) ^ 2 = L * μ.real V := by
    rw [mul_pow, Real.sq_sqrt hL, Real.sq_sqrt measureReal_nonneg]
  have hs := (sq_le_sq₀ (div_nonneg ha (by norm_num)) hprod).mpr (hpart.trans hcs'')
  rw [hsq] at hs
  nlinarith only [hs]

end RicciFlow.VolumeDichotomy
