/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.SqrtProducts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# A localized positive weight controls the first metric moment

The actual independent squared-distance cost is retained, including zero
variance. The weight may be nonbinary; every integral is finite by compactness.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace MeasureTheory
variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X] [CompactSpace X]
/-- A positive continuous weight localized near O controls the actual first
distance moment by the independent squared-distance moment. -/
theorem integral_dist_le_of_localized_weight
    (μ : ProbabilityMeasure X) (O : X) (f : X → ℝ) (hf : Continuous f)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    {R c : ℝ} (hc : 0 < c) (hmass : c ≤ ∫ x, f x ∂(μ : Measure X))
    (hsupport : ∀ x, f x ≠ 0 → dist O x ≤ R) :
    (∫ y, dist O y ∂(μ : Measure X)) ≤ R +
      Real.sqrt ((∫ p : X × X, dist p.1 p.2 ^ 2 ∂(μ : Measure X).prod (μ : Measure X)) / c) := by
  let ρ := (μ : Measure X).prod (μ : Measure X)
  let m := ∫ x, f x ∂(μ : Measure X)
  let V := ∫ p : X × X, dist p.1 p.2 ^ 2 ∂ρ
  have hm : 0 < m := hc.trans_le hmass
  have hV : 0 ≤ V := integral_nonneg (fun _ => sq_nonneg _)
  have hi (F : X × X → ℝ) (hF : Continuous F) : Integrable F ρ :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F)
  have hfprod : (∫ p : X × X, f p.1 ∂ρ) = m := by
    simpa [ρ,m] using
      (integral_prod_mul (μ := (μ : Measure X)) (ν := (μ : Measure X)) f (fun _ => (1:ℝ)))
  have hfsq : (∫ p : X × X, (f p.1)^2 ∂ρ) ≤ m := by
    rw [← hfprod]
    apply integral_mono (hi _ (by fun_prop)) (hi _ (hf.comp continuous_fst))
    intro p
    change (f p.1)^2 ≤ f p.1
    nlinarith [hf0 p.1,hf1 p.1]
  have hcs := integral_sqrt_mul_sqrt_le
    (hi (fun p => (f p.1)^2) (by fun_prop))
    (hi (fun p => dist p.1 p.2 ^ 2) (by fun_prop))
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  simp only [Real.sqrt_sq_eq_abs,abs_of_nonneg (hf0 _),abs_of_nonneg dist_nonneg] at hcs
  have hbound : (∫ p : X × X, f p.1 * dist p.1 p.2 ∂ρ) ≤
      Real.sqrt m * Real.sqrt V :=
    hcs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hfsq) (Real.sqrt_nonneg _))
  have htriangle : m * (∫ y, dist O y ∂(μ : Measure X)) ≤
      m*R + Real.sqrt m * Real.sqrt V := by
    calc
      _ = ∫ p : X × X, f p.1 * dist O p.2 ∂ρ :=
        (integral_prod_mul f (fun y => dist O y)).symm
      _ ≤ ∫ p : X × X, f p.1*R + f p.1*dist p.1 p.2 ∂ρ := by
        apply integral_mono (hi _ (by fun_prop)) (hi _ (by fun_prop))
        intro p
        by_cases hz : f p.1 = 0
        · simp only [hz,zero_mul,add_zero,le_refl]
        · have hdist : dist O p.2 ≤ R + dist p.1 p.2 := by
            linarith [dist_triangle O p.1 p.2,hsupport p.1 hz]
          nlinarith [mul_le_mul_of_nonneg_left hdist (hf0 p.1)]
      _ = m*R + ∫ p : X × X, f p.1*dist p.1 p.2 ∂ρ := by
        rw [integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),integral_mul_const,hfprod]
      _ ≤ _ := by linarith [hbound]
  have hratio : (Real.sqrt m * Real.sqrt V) / m = Real.sqrt (V/m) := by
    rw [Real.sqrt_div hV]
    have hs := Real.sq_sqrt hm.le
    have hsm := (Real.sqrt_pos.mpr hm).ne'
    field_simp
    rw [hs]
    ring
  have hfirst : (∫ y, dist O y ∂(μ : Measure X)) ≤ R + Real.sqrt (V/m) := by
    have h := (le_div_iff₀ hm).mpr
      (show (∫ y, dist O y ∂(μ : Measure X)) * m ≤ m*R + Real.sqrt m * Real.sqrt V by
        nlinarith [htriangle])
    rwa [add_div,mul_div_cancel_left₀ R hm.ne',hratio] at h
  have hh := Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hV hc hmass)
  exact hfirst.trans (by linarith [hh])
end MeasureTheory
