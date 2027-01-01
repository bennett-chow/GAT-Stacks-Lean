/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.Reference

/-! # Derivative of the reference profile as a function of scalar curvature

This is the open-interval profile function `P(y) = B′(B⁻¹(y))` from the manuscript
(Lemma "Profile derivatives"). Its derivative with respect to scalar curvature vanishes
in the limit at the low-curvature end.
-/

noncomputable section
open Set Filter Topology
namespace BryantBlueprint

/-- The slope of the reference curvature at a specified curvature value. -/
def slopeAtScalar (B : ℝ → ℝ) (y : ℝ) : ℝ := deriv B (Function.invFunOn B (Ioi 0) y)

namespace ReferenceScalar
variable {B : ℝ → ℝ} (h : ReferenceScalar B)

include h

/-- A positive curvature value approaching zero parametrizes arbitrarily large potential. -/
theorem inverse_at_zero :
    Tendsto (Function.invFunOn B (Ioi 0)) (𝓝[>] 0) atTop := by
  apply tendsto_atTop.mpr
  intro K
  let T := max K 1
  have hT : 0 < T := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [Ioo_mem_nhdsGT (h.range_pos hT).1] with y hy
  have hm : y ∈ Ioo 0 1 := ⟨hy.1, hy.2.trans (h.range_pos hT).2⟩
  have ht : T ≤ Function.invFunOn B (Ioi 0) y := by
    by_contra! hx
    have hh := h.strictAnti (h.inverse_pos hm) hT hx
    rw [h.value_inverse hm] at hh
    exact hy.2.not_gt hh
  exact (le_max_left ..).trans ht

/-- Both sharp reference estimates in the scalar-curvature variable. -/
theorem slope_at_scalar_limits :
    Tendsto (fun y => slopeAtScalar B y / y ^ 2) (𝓝[>] 0) (𝓝 (-(2 / 3 : ℝ))) ∧
    Tendsto (deriv (slopeAtScalar B)) (𝓝[>] 0) (𝓝 0) := by
  let z := Function.invFunOn B (Ioi 0)
  have h0 : Tendsto z (𝓝[>] 0) atTop := h.inverse_at_zero
  obtain ⟨hp, hw⟩ := h.weighted_derivative_limits
  constructor
  · have hh := (hp.comp h0).div ((h.leading.comp h0).pow 2) (by norm_num)
    norm_num at hh
    apply hh.congr'
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
    change (z y ^ 2 * deriv B (z y)) / (z y * B (z y)) ^ 2 = _
    have hr := h.inverse_pos hy
    change 0 < z y at hr
    rw [h.value_inverse hy, mul_pow]
    exact mul_div_mul_left _ _ (pow_ne_zero _ hr.ne')
  · have hh := (hw.comp h0).div (hp.comp h0) (by norm_num)
    rw [zero_div] at hh
    apply hh.congr'
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
    have hP := (h.hasDeriv_slope (h.inverse_pos hy)).comp y (h.hasDeriv_inverse hy)
    change (z y ^ 2 * deriv (deriv B) (z y)) / (z y ^ 2 * deriv B (z y)) =
      deriv (slopeAtScalar B) y
    rw [mul_div_mul_left _ _ (pow_ne_zero _ (h.inverse_pos hy).ne')]
    exact hP.deriv.symm

end ReferenceScalar
end BryantBlueprint
