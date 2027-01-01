/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Spatial test profiles under translations and dilations

The gradient identity holds even at nondifferentiable points, using the actual
Fréchet derivative and its zero convention. Positive dilations transport compact
support inside the corresponding ball.
-/
open Set
noncomputable section

section Gradient
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Translation and scalar dilation give the exact gradient chain rule, without a smoothness
assumption on the profile. -/
theorem gradient_comp_smul_sub (φ : E → ℝ) (a x : E) (c : ℝ) :
    gradient (fun y => φ (c • (y - a))) x = c • gradient φ (c • (x - a)) := by
  unfold gradient
  rw [fderiv_comp_sub (f := fun z : E => φ (c • z)) a,
    fderiv_comp_smul c, map_smul]
end Gradient

section Support
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A profile supported in the unit ball gives a rescaled profile supported in its radius ball. -/
theorem tsupport_comp_inv_smul_sub_subset_ball {φ : E → ℝ}
    (hφs : tsupport φ ⊆ Metric.ball 0 1) (a : E) {r : ℝ} (hr : 0 < r) :
    tsupport (fun y => φ (r⁻¹ • (y - a))) ⊆ Metric.ball a r := by
  intro y hy
  have hy' := hφs (tsupport_comp_subset_preimage φ (by fun_prop :
    Continuous (fun y : E => r⁻¹ • (y - a))) hy)
  rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
    inv_mul_lt_iff₀ hr, mul_one] at hy'
  simpa only [Metric.mem_ball, dist_eq_norm] using hy'

/-- A nonzero inverse dilation and a translation preserve compact support. -/
theorem HasCompactSupport.comp_inv_smul_sub {φ : E → ℝ} (hφc : HasCompactSupport φ)
    (a : E) {r : ℝ} (hr : r ≠ 0) :
    HasCompactSupport (fun y => φ (r⁻¹ • (y - a))) := by
  have hh := hφc.comp_homeomorph
    ((Homeomorph.addRight (-a)).trans (Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr)))
  change HasCompactSupport (fun y => φ (r⁻¹ • (y + -a))) at hh
  simpa only [sub_eq_add_neg] using hh
end Support
