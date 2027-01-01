/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Curvature.WarpedProduct
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Smooth rotational metrics with a prescribed cone at infinity

The same warping function yields a flat cone off the vertex in dimension two
and a nonflat cone in dimension three. We compute its two derivatives and the
limits of the radial and tangential sectional-curvature coefficients at infinity.
-/

noncomputable section

open Filter DifferentialGeometry.Geometry.Curvature
open scoped Topology

namespace RicciFlow.RotationalConeModel

/-- Reciprocal of the smoothing length. -/
def u (r : ℝ) : ℝ := (Real.sqrt (1 + r ^ 2))⁻¹

/-- Slope factor of the orbit radius relative to Euclidean radius. -/
def w (c r : ℝ) : ℝ := c + (1 - c) * u r

/-- The radius of a spherical orbit at distance `r` from the pole. -/
def f (c r : ℝ) : ℝ := r * w c r

private theorem root_pos (r : ℝ) : 0 < Real.sqrt (1 + r ^ 2) := by positivity

private theorem u_pos (r : ℝ) : 0 < u r := inv_pos.2 (root_pos r)

private theorem u_identity (r : ℝ) : (1 + r ^ 2) * u r ^ 2 = 1 := by
  rw [u, inv_pow, Real.sq_sqrt (by positivity), mul_inv_cancel₀ (by positivity)]

private theorem deriv_u (r : ℝ) : HasDerivAt u (-r * u r ^ 3) r := by
  have hq : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * r) r := by
    apply (((hasDerivAt_id r).fun_pow 2).const_add 1).congr_deriv
    simp
  have hroot := hq.sqrt (by positivity : 1 + r ^ 2 ≠ 0)
  have hi := hroot.inv (root_pos r).ne'
  apply hi.congr_deriv
  dsimp only [u]
  field_simp [(root_pos r).ne']

/-- Differentiate the orbit radius twice, with the removable pole included. -/
theorem orbit_radius_derivatives (c r : ℝ) :
    HasDerivAt (f c) (c + (1 - c) * u r ^ 3) r ∧
    HasDerivAt (fun t => c + (1 - c) * u t ^ 3) (-3 * (1 - c) * r * u r ^ 5) r := by
  have h := deriv_u r
  have hid := u_identity r
  constructor
  · have hw := (HasDerivAt.const_mul (1 - c) h).const_add c
    apply ((hasDerivAt_id r).mul hw).congr_deriv
    change 1 * (c + (1 - c) * u r) + r * ((1 - c) * (-r * u r ^ 3)) = _
    nlinarith only [congrArg (fun t : ℝ => (1 - c) * u r * t) hid]
  · apply ((hasDerivAt_const r c).add (HasDerivAt.const_mul (1 - c) (h.fun_pow 3))).congr_deriv
    ring

/-- Positive radial coordinate is changed by at most `(1-c)/L` on the entire
scaled space, including its pole. -/
theorem uniform_orbit_radius_error {c L ρ : ℝ} (hc : c ≤ 1) (hL : 0 < L) (hρ : 0 ≤ ρ) :
    0 ≤ f c (L * ρ) / L - c * ρ ∧ f c (L * ρ) / L - c * ρ ≤ (1 - c) / L := by
  let r := L * ρ
  have hr : 0 ≤ r := mul_nonneg hL.le hρ
  have hroot := Real.sq_sqrt (show 0 ≤ 1 + r ^ 2 by positivity)
  have hrle : r ≤ Real.sqrt (1 + r ^ 2) := by nlinarith [root_pos r]
  have hru : r * u r ≤ 1 := by
    rw [u, ← div_eq_mul_inv, div_le_one (root_pos r)]
    exact hrle
  have heq : f c (L * ρ) / L - c * ρ = (1 - c) * (r * u r) / L := by
    dsimp only [f, w, r]
    field_simp [hL.ne']
    ring
  rw [heq]
  exact ⟨div_nonneg (mul_nonneg (sub_nonneg.mpr hc) (mul_nonneg hr (u_pos r).le)) hL.le,
    div_le_div_of_nonneg_right (by simpa using mul_le_mul_of_nonneg_left hru (sub_nonneg.mpr hc))
      hL.le⟩

/-- The coefficients of `r²` times the two sectional curvatures are expressed
without a singular quotient at infinity. -/
theorem scaled_warped_curvatures {c r : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) (hr : 0 < r) :
    r ^ 2 * warpedRadialCurvature (f c r) (-3 * (1 - c) * r * u r ^ 5) =
      3 * (1 - c) * (1 - u r ^ 2) * u r ^ 3 / w c r ∧
    r ^ 2 * warpedTangentialCurvature (f c r) (c + (1 - c) * u r ^ 3) =
      (1 - (c + (1 - c) * u r ^ 3) ^ 2) / w c r ^ 2 := by
  have hw : 0 < w c r := add_pos_of_pos_of_nonneg hc
    (mul_nonneg (sub_nonneg.mpr hc1) (u_pos r).le)
  have hcancel : r ^ 2 * u r ^ 2 = 1 - u r ^ 2 := by linarith only [u_identity r]
  constructor
  · unfold warpedRadialCurvature f
    field_simp [hr.ne', hw.ne']
    linear_combination (1 - c) * u r ^ 3 * hcancel
  · unfold warpedTangentialCurvature f
    field_simp [hr.ne', hw.ne']

/-- The smoothings have scalar-curvature ratio zero in dimension two and
`2 (1-c²)/c²` in dimension three. -/
theorem dimension_dependent_ascr {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) :
    let Kr := fun r => warpedRadialCurvature (f c r) (-3 * (1 - c) * r * u r ^ 5)
    let Kt := fun r => warpedTangentialCurvature (f c r) (c + (1 - c) * u r ^ 3)
    Tendsto (fun r => r ^ 2 * (2 * Kr r)) atTop (𝓝 0) ∧
      Tendsto (fun r => r ^ 2 * (4 * Kr r + 2 * Kt r)) atTop
        (𝓝 (2 * (1 - c ^ 2) / c ^ 2)) := by
  intro Kr Kt
  have hat : Tendsto (fun r : ℝ => 1 + r ^ 2) atTop atTop :=
    tendsto_const_nhds.add_atTop (tendsto_pow_atTop (by norm_num))
  have hu : Tendsto u atTop (𝓝 0) := tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hat)
  have hw : Tendsto (w c) atTop (𝓝 c) := by
    change Tendsto (fun r => c + (1 - c) * u r) atTop (𝓝 c)
    simpa only [mul_zero, add_zero] using (tendsto_const_nhds (x := c)).add
      ((tendsto_const_nhds (x := 1-c)).mul hu)
  have hrad : Tendsto (fun r => r ^ 2 * Kr r) atTop (𝓝 0) := by
    have h := (((tendsto_const_nhds (x := 3 * (1 - c))).mul
      ((tendsto_const_nhds (x := 1)).sub (hu.pow 2))).mul (hu.pow 3)).div hw hc.ne'
    simp only [zero_pow (by decide : 2 ≠ 0), sub_zero, zero_pow (by decide : 3 ≠ 0),
      mul_zero, zero_div] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact (scaled_warped_curvatures hc hc1 hr).1.symm
  have htan : Tendsto (fun r => r ^ 2 * Kt r) atTop (𝓝 ((1 - c ^ 2) / c ^ 2)) := by
    have h := ((tendsto_const_nhds (x := 1)).sub (((tendsto_const_nhds (x := c)).add
      ((tendsto_const_nhds (x := 1 - c)).mul (hu.pow 3))).pow 2)).div (hw.pow 2)
      (pow_ne_zero 2 hc.ne')
    simp only [zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero] at h
    apply h.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact (scaled_warped_curvatures hc hc1 hr).2.symm
  constructor
  · simpa only [mul_zero, mul_left_comm] using (tendsto_const_nhds (x := 2)).mul hrad
  · convert! (((tendsto_const_nhds (x := 4)).mul hrad).add
      ((tendsto_const_nhds (x := 2)).mul htan)) using 1
    · funext r
      ring
    · ring_nf

end RicciFlow.RotationalConeModel
