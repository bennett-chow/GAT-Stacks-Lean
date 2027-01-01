/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.RadialModel

/-! # Leading constants for the four-dimensional Bryant model

The tangential soliton equation determines the constant in the growth of the warping
radius. Hamilton normalization determines the constant in the growth of the potential.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace BryantBlueprint

private theorem tends_zero_of_bound {u d : ℝ → ℝ} {C : ℝ} (hd : Tendsto d atTop atTop)
    (hu : ∀ᶠ r in atTop, |u r| ≤ C / d r) : Tendsto u atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (by simpa only [Real.norm_eq_abs] using hu)
  simpa only [mul_zero, div_eq_mul_inv, Function.comp_apply] using
    ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hd).const_mul C

namespace RadialModel
variable {b f : ℝ → ℝ} (h : RadialModel b f)

include h

/-- Elementary consequences of the standard warping estimates in distance. -/
theorem warping_limits :
    Tendsto b atTop atTop ∧ Tendsto (deriv b) atTop (𝓝 0) ∧
    Tendsto (fun r => r * deriv (deriv b) r) atTop (𝓝 0) ∧
    Tendsto (fun r => b r * deriv (deriv b) r) atTop (𝓝 0) := by
  obtain ⟨c, hc, C, hC, hb⟩ := h.tail
  refine ⟨tendsto_atTop_mono' atTop (hb.mono fun _ hr => hr.1)
    (Real.tendsto_sqrt_atTop.const_mul_atTop hc), ?_, ?_, ?_⟩
  · exact tends_zero_of_bound Real.tendsto_sqrt_atTop (hb.mono fun _ hr => hr.2.2.1)
  · apply tends_zero_of_bound (C := C) Real.tendsto_sqrt_atTop
    filter_upwards [hb, eventually_gt_atTop (0 : ℝ)] with r hr hp
    rw [abs_mul, abs_of_pos hp]
    calc
      r * |deriv (deriv b) r| ≤ r * (C / (r * √r)) := by gcongr; exact hr.2.2.2
      _ = C / √r := by field_simp
  · apply tends_zero_of_bound (C := C ^ 2) tendsto_id
    filter_upwards [hb, eventually_gt_atTop (0 : ℝ)] with r hr hp
    rw [abs_mul, abs_of_pos (h.warp_pos _ hp)]
    calc
      b r * |deriv (deriv b) r| ≤ (C * √r) * (C / (r * √r)) := by
        gcongr
        · exact hr.2.1
        · exact hr.2.2.2
      _ = C ^ 2 / r := by field_simp

/-- The radial Hessian eigenvalue has smaller order than inverse distance. -/
theorem weighted_potential_second :
    Tendsto (fun r => r * deriv (deriv f) r) atTop (𝓝 0) := by
  obtain ⟨hb, _, hwb, _⟩ := h.warping_limits
  have hh := (hwb.mul ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hb)).const_mul (-3)
  simp only [mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [h.radial r hr]
  dsimp
  ring

/-- Distance-coordinate scalar tends to zero. -/
theorem scalar_zero : Tendsto (radialScalar f) atTop (𝓝 0) := by
  have hw := tendsto_zero_of_mul_argument h.weighted_potential_second
  obtain ⟨hb, hb', _, _⟩ := h.warping_limits
  have hk := (hb'.mul ((tendsto_inv_atTop_zero (𝕜 := ℝ)).comp hb)).const_mul 3
  have hsum := hw.add hk
  simp only [mul_zero, add_zero] at hsum
  refine squeeze_zero' (Eventually.mono (eventually_gt_atTop (0 : ℝ))
    (fun _ hr => (h.scalar_range hr).1.le)) ?_ hsum
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  change 1 - deriv f r ^ 2 ≤ deriv (deriv f) r + 3 * (deriv b r * (b r)⁻¹)
  rw [h.hamilton r hr, div_eq_mul_inv]
  have hkpos : 0 ≤ deriv b r * (b r)⁻¹ :=
    mul_nonneg (h.warp_slope_pos _ hr).le (inv_nonneg.mpr (h.warp_pos _ hr).le)
  nlinarith [mul_nonneg (sub_nonneg.mpr (h.potential_slope_lt_one hr).le) hkpos]

/-- At positive infinity, the outward potential slope tends to one. -/
theorem potential_slope_one : Tendsto (deriv f) atTop (𝓝 1) := by
  have hsq := (tendsto_const_nhds (x := (1 : ℝ))).sub h.scalar_zero
  rw [sub_zero] at hsq
  have hh := hsq.sqrt
  rw [Real.sqrt_one] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  change √(1 - (1 - deriv f r ^ 2)) = _
  rw [sub_sub_cancel, Real.sqrt_sq (h.potential_slope_pos hr).le]

/-- The potential itself has unit leading coefficient in distance. -/
theorem potential_div_radius : Tendsto (fun r => f r / r) atTop (𝓝 1) :=
  tendsto_div_argument_of_derivative (Eventually.of_forall
    (fun r => (h.smooth_potential.differentiable (by simp) r).hasDerivAt)) h.potential_slope_one

/-- The normalized potential tends to positive infinity in distance. -/
theorem potential_atTop : Tendsto f atTop atTop := by
  have hh := h.potential_div_radius.pos_mul_atTop (by norm_num : 0 < (1 : ℝ)) tendsto_id
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  change f r / r * r = _
  field_simp

/-- The tangential soliton equation fixes the limit of `b b′`. -/
theorem warp_mul_slope : Tendsto (fun r => b r * deriv b r) atTop (𝓝 2) := by
  obtain ⟨_, hb', _, hbb⟩ := h.warping_limits
  have hnum := (((tendsto_const_nhds (x := (1 : ℝ))).sub (hb'.pow 2)).const_mul 2).sub hbb
  have hh := hnum.div h.potential_slope_one one_ne_zero
  norm_num at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  change (2 * (1 - deriv b r ^ 2) - b r * deriv (deriv b) r) / deriv f r = _
  rw [div_eq_iff (h.potential_slope_pos hr).ne', ← h.tangential _ hr]
  ring

/-- The pure leading factor of the squared radius in distance. -/
theorem warp_sq_div_radius : Tendsto (fun r => b r ^ 2 / r) atTop (𝓝 4) := by
  apply tendsto_div_argument_of_derivative (v := fun r => 2 * (b r * deriv b r))
  · filter_upwards with r
    convert ((h.smooth_warp.differentiable (by simp) r).hasDerivAt.pow 2) using 1
    ring
  · convert h.warp_mul_slope.const_mul 2 using 1
    norm_num

/-- The scalar curvature in potential times the distance-coordinate potential tends to `3/2`. -/
theorem leading_scalar : Tendsto (fun r => f r * radialScalar f r) atTop (𝓝 (3 / 2)) := by
  have hk := h.warp_mul_slope.div h.warp_sq_div_radius (by norm_num)
  have hsum := h.weighted_potential_second.add ((h.potential_slope_one.mul hk).const_mul 3)
  have hh := h.potential_div_radius.mul hsum
  norm_num at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  dsimp [radialScalar]
  rw [h.hamilton _ hr]
  field_simp [(h.warp_pos _ hr).ne']

end RadialModel
end BryantBlueprint
