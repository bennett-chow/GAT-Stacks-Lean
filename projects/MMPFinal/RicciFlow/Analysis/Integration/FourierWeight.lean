/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Ring

/-!
# Integrable Fourier weights and Stein error budgets

Multiplication by a real phase has unit modulus. An actual first-order
Green identity therefore bounds the Fourier--Stein defect by the weighted
score error and directional derivative error. Constant terms require a
finite measure; no probability normalization is needed for this budget.
-/

noncomputable section
open MeasureTheory Complex
namespace MeasureTheory
/-- An integrable real weight remains integrable after multiplying by a unit phase. -/
theorem Integrable.mul_exp_ofReal_mul_I
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {w θ : Ω → ℝ} (hw : Integrable w μ) (hθ : AEMeasurable θ μ) (s : ℝ) :
    Integrable (fun x => (w x : ℂ) * exp ((s * θ x : ℝ) * I)) μ := by
  have hphase : Continuous (fun u : ℝ => exp ((s * u : ℝ) * I)) := by fun_prop
  have hm : AEStronglyMeasurable (fun x => exp ((s * θ x : ℝ) * I)) μ :=
    (hphase.measurable.comp_aemeasurable hθ).aestronglyMeasurable
  exact hw.ofReal.mul_bdd hm
    (Filter.Eventually.of_forall fun x => (norm_exp_ofReal_mul_I (s * θ x)).le)

/-- The Fourier-weighted integral is bounded by the absolute integral of the weight. -/
theorem norm_integral_mul_exp_ofReal_mul_I_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (w θ : Ω → ℝ) (s : ℝ) :
    ‖∫ x, (w x : ℂ) * exp ((s * θ x : ℝ) * I) ∂μ‖ ≤ ∫ x, |w x| ∂μ := by
  simpa only [norm_mul, norm_real, Real.norm_eq_abs, norm_exp_ofReal_mul_I, mul_one] using
    norm_integral_le_integral_norm (μ := μ)
      (fun x => (w x : ℂ) * exp ((s * θ x : ℝ) * I))

end MeasureTheory

noncomputable section
open MeasureTheory Complex
namespace MeasureTheory
/-- A supplied first-order Green identity controls both Fourier--Stein errors. -/
theorem fourierStein_defect_le_of_green_identity
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {d k θ : Ω → ℝ} (hd : Integrable d μ) (hk : Integrable k μ)
    (hθ : Integrable θ μ) (a s : ℝ)
    (hgreen : (∫ x, (d x : ℂ) * exp ((s * θ x : ℝ) * I) ∂μ) =
      -((s : ℂ) * I * ∫ x, (k x : ℂ) * exp ((s * θ x : ℝ) * I) ∂μ)) :
    ‖∫ x, ((θ x : ℂ) - (2 * a * s : ℝ) * I) *
      exp ((s * θ x : ℝ) * I) ∂μ‖ ≤
      2 * ∫ x, |d x + θ x / 2| ∂μ + 2 * |s| * ∫ x, |k x - a| ∂μ := by
  let p : Ω → ℂ := fun x => exp ((s * θ x : ℝ) * I)
  have hmeas := hθ.aestronglyMeasurable.aemeasurable
  have hde := hd.mul_exp_ofReal_mul_I hmeas s
  have hke := hk.mul_exp_ofReal_mul_I hmeas s
  have hte := hθ.mul_exp_ofReal_mul_I hmeas s
  have he : Integrable p μ := by
    simpa only [ofReal_one, one_mul] using
      (integrable_const (μ := μ) (1 : ℝ)).mul_exp_ofReal_mul_I hmeas s
  have hscore : (∫ x, ((d x + θ x / 2 : ℝ) : ℂ) * p x ∂μ) =
      (∫ x, (d x : ℂ) * p x ∂μ) + (∫ x, (θ x : ℂ) * p x ∂μ) / 2 := by
    simp_rw [ofReal_add, ofReal_div, ofReal_ofNat, add_mul, div_mul_eq_mul_div]
    rw [integral_add hde (hte.div_const 2), integral_div]
  have herror : (∫ x, ((k x - a : ℝ) : ℂ) * p x ∂μ) =
      (∫ x, (k x : ℂ) * p x ∂μ) - (a : ℂ) * ∫ x, p x ∂μ := by
    simp_rw [ofReal_sub, sub_mul]
    rw [integral_sub hke (he.const_mul _), integral_const_mul]
  have hdelta : (∫ x, ((θ x : ℂ) - (2 * a * s : ℝ) * I) * p x ∂μ) =
      (∫ x, (θ x : ℂ) * p x ∂μ) - ((2 * a * s : ℝ) : ℂ) * I * ∫ x, p x ∂μ := by
    simp_rw [sub_mul]
    rw [integral_sub hte (he.const_mul _), integral_const_mul]
  have hid : (∫ x, ((θ x : ℂ) - (2 * a * s : ℝ) * I) * p x ∂μ) =
      2 * (∫ x, ((d x + θ x / 2 : ℝ) : ℂ) * p x ∂μ) +
        (2 * (s : ℂ) * I) * ∫ x, ((k x - a : ℝ) : ℂ) * p x ∂μ := by
    have hg : (∫ x, (d x : ℂ) * p x ∂μ) =
        -((s : ℂ) * I * ∫ x, (k x : ℂ) * p x ∂μ) := hgreen
    rw [hdelta, hscore, herror, hg]
    simp only [ofReal_mul, ofReal_ofNat]
    ring
  change ‖∫ x, ((θ x : ℂ) - (2 * a * s : ℝ) * I) * p x ∂μ‖ ≤ _
  rw [hid]
  calc
    _ ≤ ‖2 * (∫ x, ((d x + θ x / 2 : ℝ) : ℂ) * p x ∂μ)‖ +
        ‖(2 * (s : ℂ) * I) * ∫ x, ((k x - a : ℝ) : ℂ) * p x ∂μ‖ := norm_add_le _ _
    _ = 2 * ‖∫ x, ((d x + θ x / 2 : ℝ) : ℂ) * p x ∂μ‖ +
        2 * |s| * ‖∫ x, ((k x - a : ℝ) : ℂ) * p x ∂μ‖ := by
      simp only [norm_mul, norm_ofNat, norm_real, Real.norm_eq_abs, norm_I, mul_one]
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left
        (norm_integral_mul_exp_ofReal_mul_I_le (fun x => d x + θ x / 2) θ s) (by norm_num))
      (mul_le_mul_of_nonneg_left
        (norm_integral_mul_exp_ofReal_mul_I_le (fun x => k x - a) θ s)
        (mul_nonneg (by norm_num) (abs_nonneg s)))
end MeasureTheory
