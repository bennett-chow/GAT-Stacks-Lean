/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.PoissonHessian.ChartHessian
import RicciFlow.CheegerNaber2015.PoissonHessian.UniformHarmonicHessian

/-! # Hessian and Hölder scaling under a coordinate similarity -/

noncomputable section
open Set Metric Filter
open scoped ENNReal NNReal
namespace DifferentialGeometry.PoissonHessian
open HarmonicRadius

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem fderiv_affine_rescale (u : E → F) (d c : ℝ) (a y : E) :
    fderiv ℝ (fun z => d • u (c • z + a)) y =
      (d * c) • fderiv ℝ u (c • y + a) := by
  change fderiv ℝ (d • (fun z : E => u (c • z + a))) y = _
  rw [fderiv_const_smul_field]
  change d • fderiv ℝ ((fun z => u (z + a)) <| c • ·) y = _
  rw [fderiv_comp_smul (f := fun z => u (z+a)) (x := y) c,
    fderiv_comp_add_right (f := u) a,smul_smul]

/-- Quadratic height normalization exactly cancels the two coordinate derivative factors. -/
theorem hessian_quadratic_rescale (u : E → F) {c : ℝ} (hc : c ≠ 0) (a y : E) :
    fderiv ℝ (fderiv ℝ (fun z => c⁻¹ ^ 2 • u (c • z + a))) y =
      fderiv ℝ (fderiv ℝ u) (c • y + a) := by
  have he := funext (fderiv_affine_rescale u (c⁻¹ ^ 2) c a)
  rw [he,fderiv_affine_rescale]
  rw [show c⁻¹^2*c*c = 1 by field_simp,one_smul]

/-- A Hölder estimate in the normalized comparison coordinates gives decay across a ratio of
radii for the second derivative back in the original chart. -/
theorem hessian_holder_from_rescale (u : E → F) (a : E) {c t : ℝ} (hc : 0 < c) (ht : 0 ≤ t)
    {K α : ℝ≥0} (h : HolderOnWith K α
      (fderiv ℝ (fderiv ℝ (fun z => c⁻¹ ^ 2 • u (c • z + a)))) (closedBall 0 t))
    {x : E} (hx : x ∈ closedBall a (t * c)) :
    ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ u) a‖ ≤ K * (‖x - a‖ / c) ^ (α : ℝ) := by
  let y := c⁻¹ • (x-a)
  have hnorm : ‖y‖ = ‖x-a‖/c := by
    rw [show y = _ from rfl,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hc),div_eq_inv_mul]
  have hy : y ∈ closedBall 0 t := by
    rw [mem_closedBall_zero_iff,hnorm,div_le_iff₀ hc]
    exact mem_closedBall_iff_norm.mp hx
  have he := h.edist_le hy (mem_closedBall_self ht)
  rw [hessian_quadratic_rescale u hc.ne',hessian_quadratic_rescale u hc.ne',
    show c • y + a = x by
      dsimp only [y]; rw [smul_smul,mul_inv_cancel₀ hc.ne',one_smul,sub_add_cancel],
    smul_zero,zero_add] at he
  have H := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top
    (ENNReal.rpow_ne_top_of_nonneg α.coe_nonneg (edist_ne_top y 0))) he
  simpa only [ENNReal.toReal_mul,ENNReal.coe_toReal,← ENNReal.toReal_rpow,edist_dist,
    dist_eq_norm,sub_zero,ENNReal.toReal_ofReal (norm_nonneg _),hnorm,
    ENNReal.toReal_ofReal (div_nonneg (norm_nonneg _) hc.le)] using H

end DifferentialGeometry.PoissonHessian
