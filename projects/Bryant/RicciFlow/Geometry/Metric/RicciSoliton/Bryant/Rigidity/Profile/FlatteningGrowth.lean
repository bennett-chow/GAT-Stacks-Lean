/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.FlatteningCoordinate
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.TipSlope

/-! # Growth of the flat radius on the Bryant end

In potential coordinates, the logarithmic derivative is asymptotic to
`1/(2√s)` and the logarithm of the flattened radius is asymptotic to `√s`.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace BryantBlueprint

namespace RadialModel
open Flattening

/-- The flattened radial coordinate in potential, extended by zero at the tip. -/
def flatRadius (A f : ℝ → ℝ) (s : ℝ) : ℝ :=
  if 0 < s then radius A (inverseRadius f s) else 0

variable {A b f : ℝ → ℝ} (h : RadialModel b f)
  (hA : ContDiff ℝ ∞ A) (hA0 : A 0 = 1) (hAp : ∀ t, 0 < A t)
  (hb : ∀ r > 0, b r = r * A (r ^ 2))

include h

/-- The coefficient of the positive warping radius itself is two. -/
theorem warp_div_sqrt : Tendsto (fun r => b r / √r) atTop (𝓝 2) := by
  have hh := h.warp_sq_div_radius.sqrt
  rw [show √(4 : ℝ) = 2 by norm_num] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (h.warp_pos _ hr).le]

include hA hA0 hAp hb

/-- The logarithm of the flattened radius in the distance variable has unit leading coefficient
relative to the square root of distance. -/
theorem log_radius_div_sqrt : Tendsto (fun r => Real.log (radius A r) / √r) atTop (𝓝 1) := by
  have hsq : Tendsto (fun x : ℝ => x ^ 2) atTop atTop := tendsto_pow_atTop (by decide)
  have hwarp := h.warp_div_sqrt.comp hsq
  have hh := (tendsto_const_nhds (x := (2 : ℝ))).div hwarp (by norm_num)
  rw [div_self (by norm_num : (2 : ℝ) ≠ 0)] at hh
  have hlim : Tendsto (fun x : ℝ => 2 * x / b (x ^ 2)) atTop (𝓝 1) := by
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    change 2 / (b (x ^ 2) / √(x ^ 2)) = _
    rw [Real.sqrt_sq hx.le]
    field_simp
  have hder : ∀ᶠ x : ℝ in atTop, HasDerivAt (fun t => Real.log (radius A (t ^ 2)))
      (2 * x / b (x ^ 2)) x := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hsqpos := sq_pos_of_pos hx
    apply ((hasDeriv_log_radius hA hA0 hAp hsqpos).comp
      (h := fun t : ℝ => t ^ 2) x ((hasDerivAt_id x).pow 2)).congr_deriv
    rw [hb _ hsqpos]
    dsimp
    ring
  have hprim := (tendsto_div_argument_of_derivative hder hlim).comp Real.tendsto_sqrt_atTop
  apply hprim.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  change Real.log (radius A (√r ^ 2)) / √r = _
  rw [Real.sq_sqrt hr]

/-- The flat radius reaches infinity. -/
theorem radius_atTop : Tendsto (radius A) atTop atTop := by
  have hlim := (h.log_radius_div_sqrt hA hA0 hAp hb).pos_mul_atTop
    (by norm_num : 0 < (1 : ℝ)) Real.tendsto_sqrt_atTop
  have hlog : Tendsto (fun r => Real.log (radius A r)) atTop atTop := by
    apply hlim.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    change Real.log (radius A r) / √r * √r = _
    exact div_mul_cancel₀ _ (Real.sqrt_pos.mpr hr).ne'
  apply (Real.tendsto_exp_atTop.comp hlog).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr using
    Real.exp_log (mul_pos hr (scale_pos _ _))

/-- The squared change of radii reaches infinity. -/
theorem radiusSq_atTop : Tendsto (radiusSq A) atTop atTop := by
  have hh := (tendsto_pow_atTop (by decide : 2 ≠ 0) (α := ℝ)).comp
    ((h.radius_atTop hA hA0 hAp hb).comp Real.tendsto_sqrt_atTop)
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  change (√s * scale A (√s ^ 2)) ^ 2 = s * scale A s ^ 2
  rw [mul_pow, Real.sq_sqrt hs]

omit hA hA0 hAp hb in
/-- Flat radius agrees pointwise with the distance-coordinate radius. -/
theorem flatRadius_potential {r : ℝ} (hr : 0 ≤ r) : flatRadius A f (f r) = radius A r := by
  rcases hr.eq_or_lt with hr | hr
  · subst r
    simp [flatRadius, h.potential_tip]
  · simp [flatRadius, h.potential_pos hr, h.inverseRadius_potential hr]

/-- The main zero-mass change of scale in the potential variable. -/
theorem log_flatRadius_div_sqrt :
    Tendsto (fun s => Real.log (flatRadius A f s) / √s) atTop (𝓝 1) := by
  have hf := h.potential_div_radius.sqrt
  rw [Real.sqrt_one] at hf
  have hquot := (h.log_radius_div_sqrt hA hA0 hAp hb).div hf one_ne_zero
  rw [div_one] at hquot
  apply (hquot.comp h.inverseRadius_atTop).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  obtain ⟨r, hr, rfl⟩ := h.potential_onto hs
  have hpos : 0 < r := hr
  change (Real.log (radius A (inverseRadius f (f r))) / √(inverseRadius f (f r))) /
    √(f (inverseRadius f (f r)) / inverseRadius f (f r)) = _
  rw [h.inverseRadius_potential hpos, h.flatRadius_potential hpos.le,
    Real.sqrt_div (h.potential_pos hpos).le]
  field_simp [(Real.sqrt_pos.mpr hpos).ne']

omit hb in
/-- At positive potential, the derivative of the flat radius is `u / √(1-R)`. -/
theorem hasDeriv_flatRadius {B : ℝ → ℝ} (hB : ∀ r > 0, B (f r) = radialScalar f r)
    {s : ℝ} (hs : 0 < s) :
    HasDerivAt (flatRadius A f) (factor A ((inverseRadius f s) ^ 2) / √(1 - B s)) s := by
  obtain ⟨r, hr, rfl⟩ := h.potential_onto hs
  have hpos : 0 < r := hr
  have hf := (h.smooth_potential.differentiable (by simp) r).hasDerivAt
  have hi : HasDerivAt (inverseRadius f) (deriv f r)⁻¹ (f r) := by
    apply HasDerivAt.of_local_left_inverse (f := f)
      (((h.smooth_inverseRadius _ hs).contDiffAt (Ioi_mem_nhds hs)).continuousAt)
    · simpa only [h.inverseRadius_potential hr] using hf
    · exact (h.potential_slope_pos hr).ne'
    · filter_upwards [Ioi_mem_nhds hs] with s hs using h.potential_onto.rightInvOn_invFunOn hs
  have hd := hasDeriv_radius hA hA0 hAp r
  have hd' : HasDerivAt (radius A) (factor A (r ^ 2)) (inverseRadius f (f r)) := by
    rwa [h.inverseRadius_potential hr]
  apply ((hd'.comp (f r) hi).congr_deriv ?_).congr_of_eventuallyEq
  · filter_upwards [Ioi_mem_nhds hs] with z hz using ite_eq_left hz
  · rw [h.inverseRadius_potential hr, hB _ hr]
    simp [radialScalar, Real.sqrt_sq (h.potential_slope_pos hr).le, div_eq_mul_inv]

/-- The radial differential operator in the Euclidean coordinate uses the coefficient
`b √(1-R)`. Its leading order is `2√s`. -/
theorem log_flatRadius_derivative {B : ℝ → ℝ} (hB : ∀ r > 0, B (f r) = radialScalar f r) :
    Tendsto (fun s => √s * deriv (fun t => Real.log (flatRadius A f t)) s) atTop (𝓝 (1 / 2)) := by
  have hf := h.potential_div_radius.sqrt
  rw [Real.sqrt_one] at hf
  have hlim := hf.div (h.warp_div_sqrt.mul h.potential_slope_one) (by norm_num)
  norm_num at hlim
  apply (hlim.comp h.inverseRadius_atTop).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  obtain ⟨r, hr, rfl⟩ := h.potential_onto hs
  have hpos : 0 < r := hr
  have hn : 0 < flatRadius A f (f r) := by
    rw [h.flatRadius_potential hpos.le]
    exact mul_pos hpos (scale_pos _ _)
  have hd := ((h.hasDeriv_flatRadius hA hA0 hAp hB hs).log hn.ne').deriv
  change √(f (inverseRadius f (f r)) / inverseRadius f (f r)) /
    ((b (inverseRadius f (f r)) / √(inverseRadius f (f r))) * deriv f (inverseRadius f (f r))) = _
  rw [h.inverseRadius_potential hr, Real.sqrt_div (h.potential_pos hr).le, hd,
    h.inverseRadius_potential hr, h.flatRadius_potential hpos.le, hB _ hr, hb _ hr]
  simp only [radialScalar, sub_sub_cancel, Real.sqrt_sq (h.potential_slope_pos hr).le,
    factor, radius]
  field_simp [(Real.sqrt_pos.mpr hpos).ne', hpos.ne', (scale_pos A _).ne', (hAp _).ne',
    (h.potential_slope_pos hpos).ne']

end RadialModel
end BryantBlueprint
