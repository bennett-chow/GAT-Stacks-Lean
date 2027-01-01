/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.PotentialCoordinates
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.Tracking

/-! # Scalar tracking from the standard distance-coordinate model

These statements attach the comparison scalar to the actual potential and scalar curvature
through the identity `B (f r) = 1 - f′(r)²` for `r > 0`. No derivative, scalar ODE or
asymptotic of the function in potential coordinates is required as an extra input.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace BryantBlueprint.RadialModel

variable {b f B : ℝ → ℝ} (h : RadialModel b f)
variable (hB : ∀ r > 0, B (f r) = radialScalar f r)

include h hB

/-- The normalized reference scalar is onto the open interval between its limiting values. -/
theorem scalar_onto : SurjOn B (Ioi 0) (Ioo 0 1) := by
  intro y hy
  have hsmall := h.scalar_zero.eventually (gt_mem_nhds hy.1)
  obtain ⟨t, ht, hty⟩ := ((eventually_gt_atTop (0 : ℝ)).and hsmall).exists
  have hR : ContDiff ℝ ∞ (radialScalar f) :=
    contDiff_const.sub ((h.smooth_potential.deriv' (n := ∞)).pow 2)
  have htip : radialScalar f 0 = 1 := by simp [radialScalar, h.potential_slope_tip]
  have hy' : y ∈ Ioo (radialScalar f t) (radialScalar f 0) := ⟨hty, htip ▸ hy.2⟩
  obtain ⟨r, hr, hr'⟩ := intermediate_value_Ioo' ht.le hR.continuous.continuousOn hy'
  exact ⟨f r, h.potential_pos hr.1, (hB r hr.1).trans hr'⟩

/-- All hypotheses of the scalar ODE comparison follow from the attached radial model. -/
theorem referenceScalar : ReferenceScalar B where
  smooth := (h.smooth_scalar hB).of_le (by simp)
  range_pos := by
    intro z hz
    obtain ⟨r, hr, rfl⟩ := h.potential_onto hz
    rw [hB r hr]
    exact h.scalar_range hr
  onto := h.scalar_onto hB
  slope_neg := by
    intro z hz
    obtain ⟨r, hr, rfl⟩ := h.potential_onto hz
    rw [h.slope_scalar hB hr]
    exact mul_neg_of_neg_of_pos (by norm_num) (h.potential_convex hr)
  leading := by
    apply (h.leading_scalar.comp h.inverseRadius_atTop).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    obtain ⟨r, hr, rfl⟩ := h.potential_onto hz
    simp [Function.comp_apply, h.inverseRadius_potential hr, hB r hr]
  slope_zero := by
    have hh := (tendsto_zero_of_mul_argument h.weighted_potential_second).comp h.inverseRadius_atTop
    have hh' := hh.const_mul (-2 : ℝ)
    rw [mul_zero] at hh'
    apply hh'.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    obtain ⟨r, hr, rfl⟩ := h.potential_onto hz
    simp [Function.comp_apply, h.inverseRadius_potential hr, h.slope_scalar hB hr]
  equation := fun _ hz => h.scalar_equation hB hz

/-- Scalar tracking, with the reference identified by its potential and warping equations. -/
theorem scalarTracking : ScalarTracking B := (h.referenceScalar hB).scalarTracking

/-- The potential-coordinate angular coefficient governs the derivative of the transported
logarithmic squared warping radius. -/
theorem hasDerivAt_log_radius_sq {a : ℝ → ℝ} (ha : ∀ r > 0, a (f r) = b r)
    {z : ℝ} (hz : 0 < z) :
    HasDerivAt (fun s => Real.log (a s ^ 2))
      ((2 * B z + deriv B z) / (3 * (1 - B z))) z := by
  obtain ⟨r, hr, rfl⟩ := h.potential_onto hz
  let I := inverseRadius f
  have hI := ((h.smooth_inverseRadius _ hz).contDiffAt (Ioi_mem_nhds hz)).continuousAt
  have hf := (h.smooth_potential.differentiable (by simp) r).hasDerivAt
  have hdi : HasDerivAt I (deriv f r)⁻¹ (f r) := by
    apply HasDerivAt.of_local_left_inverse (f := f) hI
    · simpa [I, h.inverseRadius_potential hr] using hf
    · exact (h.potential_slope_pos hr).ne'
    · filter_upwards [Ioi_mem_nhds hz] with z hz using h.potential_onto.rightInvOn_invFunOn hz
  have hwarp := (h.smooth_warp.differentiable (by simp) r).hasDerivAt
  have hcomp : HasDerivAt a (deriv b r * (deriv f r)⁻¹) (f r) := by
    have hbI : HasDerivAt b (deriv b r) (I (f r)) := by
      simpa only [I, h.inverseRadius_potential hr] using hwarp
    apply (hbI.comp (f r) hdi).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds hz] with y hy
    obtain ⟨t, ht, rfl⟩ := h.potential_onto hy
    simp only [Function.comp_apply, I, h.inverseRadius_potential ht, ha _ ht]
  apply ((hcomp.pow 2).log (pow_ne_zero _ ((ha r hr) ▸ (h.warp_pos _ hr).ne'))).congr_deriv
  simp only [Pi.pow_apply, ha r hr, ← h.log_radius_coefficient hB hr, Nat.cast_ofNat]
  field_simp [(h.warp_pos _ hr).ne', (h.potential_slope_pos hr).ne']
  ring

end BryantBlueprint.RadialModel
