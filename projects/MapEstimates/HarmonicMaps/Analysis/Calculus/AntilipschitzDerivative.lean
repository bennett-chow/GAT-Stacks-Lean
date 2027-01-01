/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# Lower Lipschitz bounds for derivatives

A lower distance bound survives differentiation with the same constant.
The proof passes to the directional derivative along real affine lines.
-/
open Filter
open scoped NNReal

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Differentiating an antilipschitz map preserves its lower distance bound.
No positivity of the constant or finite-dimensional hypothesis is needed. -/
theorem HasFDerivAt.antilipschitz {f : E → F} {f' : E →L[ℝ] F} {x : E} {K : ℝ≥0}
    (hf : HasFDerivAt f f' x) (h : AntilipschitzWith K f) : AntilipschitzWith K f' := by
  apply f'.antilipschitz_of_bound
  intro v
  apply ge_of_tendsto ((hf.lim_real v).norm.const_mul (K : ℝ))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with c hc
  have hb := h.le_mul_dist (x + c⁻¹ • v) x
  rw [dist_eq_norm, add_sub_cancel_left, dist_eq_norm] at hb
  calc
    ‖v‖ = c * ‖c⁻¹ • v‖ := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hc.le]
      field_simp
    _ ≤ c * ((K : ℝ) * ‖f (x + c⁻¹ • v) - f x‖) :=
      mul_le_mul_of_nonneg_left hb hc.le
    _ = (K : ℝ) * ‖c • (f (x + c⁻¹ • v) - f x)‖ := by
      rw [norm_smul, Real.norm_of_nonneg hc.le]
      ring
