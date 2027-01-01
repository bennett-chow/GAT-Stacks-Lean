/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.WeightedInterpolation
import Mathlib.Probability.Moments.Variance

/-! # Weighted errors from first, second, and fourth moments

The measure is arbitrary, so these estimates preserve time-integrated
hypotheses when applied to spacetime errors.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace MeasureTheory

/-- Small first moment and bounded second/fourth moments control a weighted
error. Product integrability is derived; no finiteness of the measure or
pointwise bound on the weight is required. -/
theorem integrable_mul_abs_and_integral_le_sqrt_moments
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f w : X → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun x => f x ^ 2) μ)
    (hw4 : Integrable (fun x => w x ^ 4) μ) (hw : AEStronglyMeasurable w μ)
    (hf0 : ∀ x, 0 ≤ f x) :
    Integrable (fun x => f x * |w x|) μ ∧
      (∫ x, f x * |w x| ∂μ) ≤ Real.sqrt (∫ x, f x ∂μ) *
        Real.sqrt (((∫ x, f x ^ 2 ∂μ) + ∫ x, w x ^ 4 ∂μ) / 2) := by
  have hfm : MemLp f 2 μ := (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mpr hf2
  have hww : Integrable (fun x => (w x ^ 2) ^ 2) μ := by
    simpa only [← pow_mul, Nat.reduceMul] using hw4
  have hwm : MemLp (fun x => w x ^ 2) 2 μ :=
    (memLp_two_iff_integrable_sq (hw.pow 2)).mpr hww
  have hfw : Integrable (fun x => f x * w x ^ 2) μ := hfm.integrable_mul hwm
  have hfwabs : Integrable (fun x => f x * |w x| ^ 2) μ := by
    simpa only [sq_abs] using hfw
  obtain ⟨hi, hh⟩ := integrable_mul_and_integral_le_sqrt hf hfwabs hf0 (fun x => abs_nonneg _)
  simp only [sq_abs] at hh
  have hp (x : X) : f x * w x ^ 2 ≤ (f x ^ 2 + w x ^ 4) / 2 := by
    nlinarith only [sq_nonneg (f x - w x ^ 2)]
  have hb := integral_mono hfw ((hf2.add hw4).div_const 2) hp
  simp only [Pi.add_apply] at hb
  rw [integral_div, integral_add hf2 hw4] at hb
  exact ⟨hi, hh.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hb) (Real.sqrt_nonneg _))⟩

/-- A weighted mean fluctuation is controlled by its unweighted first
moment, the observable's second moment, and the weight's fourth moment.
The second centered moment is bounded using the actual variance. -/
theorem integrable_abs_sub_mean_mul_abs_and_integral_le_sqrt_moments
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {q w : X → ℝ} (hq : MemLp q 2 μ)
    (hw4 : Integrable (fun x => w x ^ 4) μ) (hw : AEStronglyMeasurable w μ) :
    let m := ∫ x, q x ∂μ
    Integrable (fun x => |q x - m| * |w x|) μ ∧
      (∫ x, |q x - m| * |w x| ∂μ) ≤ Real.sqrt (∫ x, |q x - m| ∂μ) *
        Real.sqrt (((∫ x, q x ^ 2 ∂μ) + ∫ x, w x ^ 4 ∂μ) / 2) := by
  let m := ∫ x, q x ∂μ
  have hc : MemLp (fun x => q x - m) 2 μ := hq.sub (memLp_const m)
  have hci : Integrable (fun x => |q x - m|) μ := (hc.integrable (by norm_num)).abs
  have hc2 : Integrable (fun x => |q x - m| ^ 2) μ := by
    simpa only [sq_abs] using hc.integrable_sq
  obtain ⟨hi, hh⟩ := integrable_mul_abs_and_integral_le_sqrt_moments hci hc2 hw4 hw
    (fun x => abs_nonneg _)
  have hv : (∫ x, |q x - m| ^ 2 ∂μ) ≤ ∫ x, q x ^ 2 ∂μ := by
    simp only [sq_abs]
    rw [← ProbabilityTheory.variance_eq_integral hq.aemeasurable]
    simpa only [Pi.pow_def] using
      ProbabilityTheory.variance_le_expectation_sq hq.aestronglyMeasurable
  refine ⟨hi, hh.trans ?_⟩
  gcongr

end MeasureTheory
