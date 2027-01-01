/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convolution
import RicciFlow.Analysis.Integration.Integral.SqrtProduct

/-! # Differentiation and relative estimates for compact weighted translates -/
noncomputable section
open MeasureTheory Filter Set
open scoped Topology
namespace RicciFlow.Analysis.Cutoff

/-- A continuous compact weight integrates every continuous translated scalar field. -/
theorem integrable_weighted_translate {w f : ℝ → ℝ}
    (hw : Continuous w) (hc : HasCompactSupport w) (hf : Continuous f) (x : ℝ) :
    Integrable (fun y => w y * f (x - y)) := by
  exact (hw.mul (hf.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    hc.mul_right

/-- A global derivative bound justifies differentiation of a compact weighted translate. -/
theorem hasDerivAt_weighted_translate {w f df : ℝ → ℝ}
    (hw : Continuous w) (hc : HasCompactSupport w) (hf : Continuous f)
    (hdf : Continuous df) (hd : ∀ x, HasDerivAt f (df x) x)
    {C : ℝ} (hC : ∀ x, ‖df x‖ ≤ C) (x : ℝ) :
    HasDerivAt (fun z => ∫ y, w y * f (z - y)) (∫ y, w y * df (x - y)) x := by
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z y => w y * f (z - y))
    (F' := fun z y => w y * df (z - y)) (x₀ := x)
    (s := univ) (bound := fun y => ‖w y‖ * C) (Filter.univ_mem) ?_
    (integrable_weighted_translate hw hc hf x) ?_ ?_
    (hw.integrable_of_hasCompactSupport hc |>.norm.mul_const C) ?_).2
  · exact Eventually.of_forall fun z =>
      (hw.mul (hf.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · exact (hw.mul (hdf.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · exact Eventually.of_forall fun y z _ => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hC (z - y)) (norm_nonneg _)
  · exact Eventually.of_forall fun y z _ => by
      simpa using ((hd (z - y)).comp z ((hasDerivAt_id z).sub_const y)).const_mul (w y)

/-- Averaging preserves a relative squared bound, including where the weight vanishes. -/
theorem weighted_translate_square_le {w f g : ℝ → ℝ}
    (hw : Continuous w) (hc : HasCompactSupport w) (hw0 : ∀ y, 0 ≤ w y)
    (hw1 : ∫ y, w y = 1) (hf : Continuous f) (hg : Continuous g)
    (hf0 : ∀ y, 0 ≤ f y) {C : ℝ} (hC : 0 ≤ C)
    (hgf : ∀ y, g y ^ 2 ≤ C * f y) (x : ℝ) :
    (∫ y, w y * g (x - y)) ^ 2 ≤ C * ∫ y, w y * f (x - y) := by
  have hi := integrable_weighted_translate hw hc hf x
  have hb : Integrable (fun y => C * (w y * f (x - y))) := hi.const_mul C
  have hcs := Integration.Integral.integrable_and_abs_integral_le_of_sq_le_mul
    (c := fun y => w y * g (x - y))
    (hw.integrable_of_hasCompactSupport hc) hb
    (Eventually.of_forall hw0)
    (Eventually.of_forall fun y => mul_nonneg hC (mul_nonneg (hw0 y) (hf0 _)))
    (show Continuous (fun y => w y * g (x - y)) by fun_prop).aestronglyMeasurable
    (Eventually.of_forall fun y => by
      nlinarith only [mul_le_mul_of_nonneg_left (hgf (x - y)) (sq_nonneg (w y))])
  rw [hw1, Real.sqrt_one, one_mul, integral_const_mul] at hcs
  have hpos : 0 ≤ C * ∫ y, w y * f (x - y) :=
    mul_nonneg hC (integral_nonneg fun y => mul_nonneg (hw0 y) (hf0 _))
  have hs := sq_le_sq₀ (abs_nonneg _) (Real.sqrt_nonneg _) |>.mpr hcs.2
  simpa only [sq_abs, Real.sq_sqrt hpos] using hs

end RicciFlow.Analysis.Cutoff
