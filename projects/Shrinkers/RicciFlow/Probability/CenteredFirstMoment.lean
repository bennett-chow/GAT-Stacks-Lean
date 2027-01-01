/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # L1 stability of centered first moments

Centering costs at most twice the original L1 difference under a probability.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal

namespace MeasureTheory

/-- The centered first moment changes by at most twice the L1 function error. -/
theorem integral_abs_sub_integral_le_add_two_mul_integral_abs_sub
    {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f g : X → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) :
    (∫ x, |f x-∫ y, f y ∂μ| ∂μ) ≤ (∫ x, |g x-∫ y, g y ∂μ| ∂μ) +
      2*(∫ x, |f x-g x| ∂μ) := by
  have hpt (x : X) : |f x-∫ y, f y ∂μ| ≤
      |g x-∫ y, g y ∂μ|+|f x-g x|+|∫ y, f y ∂μ-∫ y, g y ∂μ| := by
    calc
      _ = |(g x-∫ y, g y ∂μ)+(f x-g x)-(∫ y, f y ∂μ-∫ y, g y ∂μ)| := by congr 1; ring
      _ ≤ |(g x-∫ y, g y ∂μ)+(f x-g x)|+|∫ y, f y ∂μ-∫ y, g y ∂μ| := abs_sub _ _
      _ ≤ _ := add_le_add_left (abs_add_le _ _) _
  have hgi := (hg.sub (integrable_const (∫ y, g y ∂μ))).abs
  have hdi := (hf.sub hg).abs
  have hc : Integrable (fun _ : X => |∫ y, f y ∂μ-∫ y, g y ∂μ|) μ := integrable_const _
  have hm := integral_mono (hf.sub (integrable_const (∫ y, f y ∂μ))).abs
    ((hgi.add hdi).add hc) hpt
  simp only [Pi.add_apply, Pi.sub_apply] at hm hgi hdi
  have hsum : Integrable (fun x => |g x-∫ y, g y ∂μ|+|f x-g x|) μ := hgi.add hdi
  rw [integral_add hsum hc, integral_add hgi hdi] at hm
  have hmean : |∫ y, f y ∂μ-∫ y, g y ∂μ| ≤ ∫ y, |f y-g y| ∂μ := by
    rw [← integral_sub hf hg]
    exact abs_integral_le_integral_abs
  simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hm
  linarith

end MeasureTheory
