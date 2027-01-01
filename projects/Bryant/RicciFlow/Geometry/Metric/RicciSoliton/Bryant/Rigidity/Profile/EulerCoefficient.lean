/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.PolarData
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.ProfileJets

/-! # The Euclidean radial differential operator on the model

If `t = ρ_B(s)`, then `t ∂ₜ = K(s) ∂ₛ` with `K = b_B √(1-B)`. The smooth
logarithmic derivative of this coefficient in the scalar state bounds all its derivatives.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace BryantBlueprint

/-- The function `(b_B)′/b_B` in the three scalar state variables. -/
def sphereLogSlope (y : ℝ × ℝ × ℝ) : ℝ := (2 * y.1 + y.2.1) * y.2.2 / 6

/-- The function `K′/K` in the three scalar state variables. -/
def eulerLogSlope (y : ℝ × ℝ × ℝ) : ℝ := (y.1 - y.2.1) * y.2.2 / 3

/-- Coefficient converting Euclidean log-radius differentiation to potential differentiation. -/
def eulerCoefficient (B a : ℝ → ℝ) (s : ℝ) : ℝ := a s * √(1 - B s)

namespace RadialModel
variable {b f B : ℝ → ℝ} (h : RadialModel b f) (hB : ∀ r > 0, B (f r) = radialScalar f r)

include h hB

/-- Exact first-order equation for the warping radius in potential coordinates. -/
theorem sphereRadius_derivative {z : ℝ} (hz : 0 < z) :
    HasDerivAt (sphereRadius b f)
      (sphereLogSlope (scalarState B z) * sphereRadius b f z) z := by
  obtain ⟨r, hr, rfl⟩ := h.potential_onto hz
  have hpos : 0 < r := hr
  let I := inverseRadius f
  have hb : HasDerivAt b (deriv b r) (I (f r)) := by
    simpa [I, h.inverseRadius_potential hpos] using
      (h.smooth_warp.differentiable (by simp) r).hasDerivAt
  apply ((hb.comp (f r) (h.hasDeriv_inverseRadius hpos)).congr_deriv ?_).congr_of_eventuallyEq
  · filter_upwards [Ioi_mem_nhds hz] with z hz using ite_eq_left hz
  · rw [h.sphereRadius_potential hpos.le]
    dsimp [sphereLogSlope, scalarState]
    have he := h.log_radius_coefficient hB hpos
    have hB1 : 1 - B (f r) ≠ 0 := (sub_pos.mpr ((h.referenceScalar hB).range_pos hz).2).ne'
    field_simp [hB1, (h.warp_pos _ hpos).ne', (h.potential_slope_pos hpos).ne'] at he ⊢
    linarith

/-- Exact first-order equation for the Euler differential coefficient. -/
theorem eulerCoefficient_derivative {z : ℝ} (hz : 0 < z) :
    HasDerivAt (eulerCoefficient B (sphereRadius b f))
      (eulerLogSlope (scalarState B z) * eulerCoefficient B (sphereRadius b f) z) z := by
  have href := h.referenceScalar hB
  have hpos : 0 < 1 - B z := sub_pos.mpr (href.range_pos hz).2
  have hh := ((href.hasDeriv hz).const_sub 1).sqrt hpos.ne'
  apply ((h.sphereRadius_derivative hB hz).mul hh).congr_deriv
  dsimp [sphereLogSlope, scalarState, eulerLogSlope, eulerCoefficient]
  have he := Real.sq_sqrt hpos.le
  field_simp [hpos.ne', (Real.sqrt_pos.mpr hpos).ne']
  linear_combination (sphereRadius b f z * deriv B z * 18) * he

omit hB in
/-- Sharp leading growth of the angular radius in potential. -/
theorem sphereRadius_div_sqrt :
    Tendsto (fun s => sphereRadius b f s / √s) atTop (𝓝 2) := by
  have hh := h.sphereRadius_sq_div_potential.sqrt
  rw [show √(4 : ℝ) = 2 by norm_num] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
  have hp : 0 < sphereRadius b f s := by
    simp only [sphereRadius, ite_eq_left hs]
    exact h.warp_pos _ (h.potential_onto.mapsTo_invFunOn hs)
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hp.le]

/-- The Euler coefficient has leading coefficient two with respect to square root of potential. -/
theorem eulerCoefficient_div_sqrt :
    Tendsto (fun s => eulerCoefficient B (sphereRadius b f) s / √s) atTop (𝓝 2) := by
  have h0 := tendsto_zero_of_mul_argument (h.referenceScalar hB).leading
  have hl := h.sphereRadius_div_sqrt.mul (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).sqrt)
  simp only [sub_zero, Real.sqrt_one, mul_one] at hl
  apply hl.congr (fun s => ?_)
  dsimp [eulerCoefficient]
  ring

/-- All fixed derivatives of the Euler coefficient are bounded by a multiple of `√s`. -/
theorem eulerCoefficient_jet_le (n : ℕ) :
    ∃ c > 0, ∀ᶠ s in atTop, |iteratedDeriv n (eulerCoefficient B (sphereRadius b f)) s| ≤
      c * √s := by
  obtain ⟨c, hc, hjet⟩ := (h.referenceScalar hB).derivatives_le_of_log_slope eulerLogSlope
    (by unfold eulerLogSlope; fun_prop) (fun _ hs => h.eulerCoefficient_derivative hB hs) n
  have hlim := (h.eulerCoefficient_div_sqrt hB).abs.eventually
    (gt_mem_nhds (by norm_num : |(2 : ℝ)| < 3))
  refine ⟨c * 3, mul_pos hc (by norm_num), ?_⟩
  filter_upwards [hjet, hlim, eventually_gt_atTop (0 : ℝ)] with s hj hs hp
  change |eulerCoefficient B (sphereRadius b f) s / √s| < 3 at hs
  rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), div_lt_iff₀ (Real.sqrt_pos.mpr hp)] at hs
  exact hj.trans ((mul_le_mul_of_nonneg_left hs.le hc.le).trans_eq (mul_assoc ..).symm)

end RadialModel
end BryantBlueprint
