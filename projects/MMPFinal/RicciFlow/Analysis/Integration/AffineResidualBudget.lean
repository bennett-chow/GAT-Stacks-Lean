/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Finite absolute residual budgets under affine normalization

This real-integral companion to NegativePartBudget supplies the actual L1
domain and controls the full absolute residual, hence also its negative part.
-/

noncomputable section
open MeasureTheory
namespace MeasureTheory
/-- An integrable affine residual has the normalized sum of its two absolute-value budgets. -/
theorem integrable_affine_residual_and_integral_abs_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {r d : Ω → ℝ}
    (hr : Integrable r μ) (hd : Integrable d μ)
    {ε c : ℝ} (hε : 0 ≤ ε) (hc : 0 < c) :
    Integrable (fun x => (r x + ε * d x) / c) μ ∧
    (∫ x, |(r x + ε * d x) / c| ∂μ) ≤
      ((∫ x, |r x| ∂μ) + ε * (∫ x, |d x| ∂μ)) / c := by
  have hi := (hr.add (hd.const_mul ε)).div_const c
  refine ⟨hi, ?_⟩
  have hb : (∫ x, |(r x + ε * d x) / c| ∂μ) ≤
      ∫ x, (|r x| + ε * |d x|) / c ∂μ := by
    apply integral_mono hi.abs ((hr.abs.add (hd.abs.const_mul ε)).div_const c)
    intro x
    dsimp only [Pi.add_apply]
    rw [abs_div, abs_of_pos hc]
    apply div_le_div_of_nonneg_right _ hc.le
    simpa only [abs_mul, abs_of_nonneg hε] using abs_add_le (r x) (ε * d x)
  rwa [integral_div, integral_add hr.abs (hd.abs.const_mul ε), integral_const_mul] at hb
end MeasureTheory

