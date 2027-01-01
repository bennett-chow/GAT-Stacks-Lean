/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Integral.SqrtProducts
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Interpolation between unweighted and squared-weight energies -/

set_option autoImplicit false
noncomputable section
open MeasureTheory

namespace MeasureTheory

/-- Finite unweighted and squared-weight energies imply integrability of
the intermediate weight and the geometric-mean bound. -/
theorem integrable_mul_and_integral_le_sqrt
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f w : X → ℝ}
    (hf : Integrable f μ) (hfw : Integrable (fun x => f x * (w x) ^ 2) μ)
    (hf0 : ∀ x, 0 ≤ f x) (hw0 : ∀ x, 0 ≤ w x) :
    Integrable (fun x => f x * w x) μ ∧
      (∫ x, f x * w x ∂μ) ≤
        Real.sqrt (∫ x, f x ∂μ) * Real.sqrt (∫ x, f x * (w x) ^ 2 ∂μ) := by
  have hfm : MemLp (fun x => Real.sqrt (f x)) 2 μ := by
    apply (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)).mpr
    simpa only [Real.sq_sqrt (hf0 _)] using hf
  have hfw0 (x : X) : 0 ≤ f x * (w x) ^ 2 := mul_nonneg (hf0 x) (sq_nonneg _)
  have hwm : MemLp (fun x => Real.sqrt (f x * (w x) ^ 2)) 2 μ := by
    apply (memLp_two_iff_integrable_sq
      (Real.continuous_sqrt.comp_aestronglyMeasurable hfw.aestronglyMeasurable)).mpr
    simpa only [Real.sq_sqrt (hfw0 _)] using hfw
  have heq (x : X) : Real.sqrt (f x) * Real.sqrt (f x * (w x) ^ 2) = f x * w x := by
    rw [Real.sqrt_mul (hf0 x), Real.sqrt_sq (hw0 x), ← mul_assoc,
      Real.mul_self_sqrt (hf0 x)]
  refine ⟨(hfm.integrable_mul hwm).congr (Filter.Eventually.of_forall heq), ?_⟩
  have hs := integral_sqrt_mul_sqrt_le hf hfw hf0 hfw0
  simpa only [heq] using hs

/-- The doubled-exponent estimate and unweighted energy control the
intermediate exponential weight, for any real exponent and potential. -/
theorem integrable_exp_weight_and_integral_le_sqrt
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f v : X → ℝ} (α : ℝ)
    (hf : Integrable f μ) (hfw : Integrable (fun x => f x * Real.exp (2 * α * v x)) μ)
    (hf0 : ∀ x, 0 ≤ f x) :
    Integrable (fun x => f x * Real.exp (α * v x)) μ ∧
      (∫ x, f x * Real.exp (α * v x) ∂μ) ≤
        Real.sqrt (∫ x, f x ∂μ) * Real.sqrt (∫ x, f x * Real.exp (2 * α * v x) ∂μ) := by
  have heq (x : X) : (Real.exp (α * v x)) ^ 2 = Real.exp (2 * α * v x) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  have hsq : Integrable (fun x => f x * (Real.exp (α * v x)) ^ 2) μ := by
    simpa only [heq] using hfw
  have hh := integrable_mul_and_integral_le_sqrt hf hsq hf0 (fun x => (Real.exp_pos _).le)
  simpa only [heq] using hh

/-- A tunable Young bound for the intermediate exponential energy. Its
integrability follows from the same unweighted and doubled-weight inputs. -/
theorem integrable_exp_weight_and_integral_le_young
    {X : Type*} [MeasurableSpace X] {μ : Measure X} {f v : X → ℝ} (α : ℝ)
    (hf : Integrable f μ) (hfw : Integrable (fun x => f x * Real.exp (2 * α * v x)) μ)
    (hf0 : ∀ x, 0 ≤ f x) {b : ℝ} (hb : 0 < b) :
    Integrable (fun x => f x * Real.exp (α * v x)) μ ∧
      (∫ x, f x * Real.exp (α * v x) ∂μ) ≤
        b * (∫ x, f x * Real.exp (2 * α * v x) ∂μ) + (∫ x, f x ∂μ) / (4 * b) := by
  obtain ⟨hi, hh⟩ := integrable_exp_weight_and_integral_le_sqrt α hf hfw hf0
  have hu : 0 ≤ ∫ x, f x ∂μ := integral_nonneg hf0
  have hv : 0 ≤ ∫ x, f x * Real.exp (2 * α * v x) ∂μ := integral_nonneg
    (fun x => mul_nonneg (hf0 x) (Real.exp_pos (2 * α * v x)).le)
  refine ⟨hi, hh.trans ?_⟩
  have h4b : 0 < 4 * b := mul_pos (by norm_num) hb
  apply (mul_le_mul_iff_right₀ h4b).mp
  have hcancel : 4 * b * ((∫ x, f x ∂μ) / (4 * b)) = ∫ x, f x ∂μ := by
    field_simp [hb.ne']
  rw [mul_add, hcancel]
  have hs := sq_nonneg (Real.sqrt (∫ x, f x ∂μ) -
    2 * b * Real.sqrt (∫ x, f x * Real.exp (2 * α * v x) ∂μ))
  simp only [sub_sq, mul_pow, Real.sq_sqrt hu, Real.sq_sqrt hv] at hs
  nlinarith only [hs]

end MeasureTheory
