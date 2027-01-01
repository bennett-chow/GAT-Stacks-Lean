/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.PolarChart

/-! # The Bryant reference in the four-dimensional rigidity contract

The punctured chart, its scalar, and its two metric coefficients are realized on the
globally smooth normal-coordinate model `radialOriginMetric`. All three are attached
to the same distance-potential change.
-/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature
namespace BryantBlueprint

namespace RadialModel
variable {b f : ℝ → ℝ} (h : RadialModel b f)

/-- Angular warping radius written in potential, with its continuous tip value. -/
def sphereRadius (b f : ℝ → ℝ) (z : ℝ) : ℝ :=
  if 0 < z then b (inverseRadius f z) else 0

include h

/-- Derivative of the inverse radial coordinate, including its precise positive branch. -/
theorem hasDeriv_inverseRadius {r : ℝ} (hr : 0 < r) :
    HasDerivAt (inverseRadius f) (deriv f r)⁻¹ (f r) := by
  have hr' := h.potential_pos hr
  apply HasDerivAt.of_local_left_inverse (f := f)
    (((h.smooth_inverseRadius _ hr').contDiffAt (Ioi_mem_nhds hr')).continuousAt)
  · simpa only [h.inverseRadius_potential hr] using
      (h.smooth_potential.differentiable (by simp) r).hasDerivAt
  · exact (h.potential_slope_pos hr).ne'
  · filter_upwards [Ioi_mem_nhds hr'] with z hz using h.potential_onto.rightInvOn_invFunOn hz

/-- Warping on physical spheres agrees at every potential level including zero. -/
theorem sphereRadius_potential {r : ℝ} (hr : 0 ≤ r) : sphereRadius b f (f r) = b r := by
  rcases hr.eq_or_lt with rfl | hr
  · simp [sphereRadius, h.warp_tip, h.potential_tip]
  · simp [sphereRadius, h.potential_pos hr, h.inverseRadius_potential hr]

/-- The actual spherical radii of the model have the derived leading squared coefficient. -/
theorem sphereRadius_sq_div_potential :
    Tendsto (fun z => sphereRadius b f z ^ 2 / z) atTop (𝓝 4) := by
  have hh := h.warp_sq_div_radius.div h.potential_div_radius one_ne_zero
  rw [div_one] at hh
  apply (hh.comp h.inverseRadius_atTop).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  obtain ⟨r, hr, rfl⟩ := h.potential_onto hz
  have hr' : 0 < r := hr
  change (b (inverseRadius f (f r)) ^ 2 / inverseRadius f (f r)) /
    (f (inverseRadius f (f r)) / inverseRadius f (f r)) = _
  rw [h.inverseRadius_potential hr', h.sphereRadius_potential hr'.le]
  field_simp [hr'.ne']

end RadialModel

namespace SmoothModelProfiles
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {A V b f : ℝ → ℝ} (P : SmoothModelProfiles A f) (h : RadialModel b f)

private theorem warped_pullback (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1) (hp : ∀ t, 0 < A t)
    (hb : ∀ r > 0, b r = r * A (r ^ 2)) (x : Euc 4) (hx : 0 < ‖x‖) (v w : Euc 4) :
    let g := radialOriginMetric A hA h0 (fun s _ => (hp s).ne')
    chartForm g h.polarChart x v w = shellForm P.scalar (RadialModel.sphereRadius b f) 0 x v w := by
  let s := ‖x‖
  let r := RadialModel.inverseRadius f s
  have hr : 0 < r := h.potential_onto.mapsTo_invFunOn hx
  have hfs : f r = s := h.potential_onto.rightInvOn_invFunOn hx
  have hd := h.hasDeriv_inverseRadius hr
  rw [hfs] at hd
  have hq : (deriv f r)⁻¹ ^ 2 = (1 - P.scalar s)⁻¹ := by
    rw [← hfs, P.scalar_value r hr.le]
    simp [RadialModel.radialScalar]
  change (radialOriginMetric A hA h0 _).inner (changeRadius (RadialModel.inverseRadius f) x)
    (mfderiv I₄ I₄ (changeRadius (RadialModel.inverseRadius f)) x v)
    (mfderiv I₄ I₄ (changeRadius (RadialModel.inverseRadius f)) x w) = _
  rw [mfderiv_eq_fderiv]
  change (radialOriginMetric A hA h0 _).inner (changeRadius (RadialModel.inverseRadius f) x)
    (fderiv ℝ (changeRadius (RadialModel.inverseRadius f)) x v)
    (fderiv ℝ (changeRadius (RadialModel.inverseRadius f)) x w) = _
  rw [radialOriginMetric_inner A hA h0 _ (changeRadius (RadialModel.inverseRadius f) x)
    ((fderiv ℝ (changeRadius (RadialModel.inverseRadius f)) x) v)
    ((fderiv ℝ (changeRadius (RadialModel.inverseRadius f)) x) w),
    radial_gram_changeRadius h0 hx hr hd]
  change (deriv f r)⁻¹ ^ 2 * _ + (r * A (r ^ 2) / s) ^ 2 * _ = _
  rw [hq, ← hb r hr]
  simp [shellForm, RadialModel.sphereRadius, s, r, hx]

/-- Concrete `PolarData` for the normalized four-dimensional normal-coordinate model. -/
def polarData (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1) (hp : ∀ t, 0 < A t)
    (hV : ContDiff ℝ ∞ V) (hf : ∀ r, f r = V (r ^ 2))
    (hb : ∀ r > 0, b r = r * A (r ^ 2))
    (hs : NormalizedSmoothSoliton (radialOriginMetric (E := Euc 4) A hA h0 (fun t _ => (hp t).ne'))
      (radialOriginPotential V hV)) :
    PolarData (radialOriginMetric (E := Euc 4) A hA h0 (fun t _ => (hp t).ne'))
      (radialOriginPotential V hV) where
  scalar := P.scalar
  radius := RadialModel.sphereRadius b f
  tip := 0
  tip_potential := by
    change V (‖(0 : Euc 4)‖ ^ 2) = 0
    rw [norm_zero, ← hf, h.potential_tip]
  tip_scalar := by
    have hh := P.metric_scalar hA h0 hp hV hf hs (0 : Euc 4)
    have hz : V 0 = 0 := by simpa [hf] using h.potential_tip
    simpa [radialOriginPotential_apply, hz] using hh.symm
  tip_radius := by simp [RadialModel.sphereRadius]
  radius_pos := fun z hz => by
    rw [RadialModel.sphereRadius, ite_eq_left hz]
    exact h.warp_pos _ (h.potential_onto.mapsTo_invFunOn hz)
  chart := h.polarChart
  source_eq := rfl
  target_eq := rfl
  potential_eq := fun x hx => by
    have hs : 0 < ‖x‖ := hx
    have hr : 0 < RadialModel.inverseRadius f ‖x‖ := h.potential_onto.mapsTo_invFunOn hs
    change V (‖changeRadius (RadialModel.inverseRadius f) x‖ ^ 2) = _
    rw [norm_changeRadius hs hr, ← hf]
    exact h.potential_onto.rightInvOn_invFunOn hs
  scalar_eq := fun x hx => by
    have hs' : 0 < ‖x‖ := hx
    have hr : 0 < RadialModel.inverseRadius f ‖x‖ := h.potential_onto.mapsTo_invFunOn hs'
    rw [P.metric_scalar hA h0 hp hV hf hs]
    change P.scalar (V (‖changeRadius (RadialModel.inverseRadius f) x‖ ^ 2)) = _
    rw [norm_changeRadius hs' hr, ← hf]
    exact congrArg P.scalar (h.potential_onto.rightInvOn_invFunOn hs')
  metric_eq := fun x hx v w => P.warped_pullback h hA h0 hp hb x hx v w

end SmoothModelProfiles
end BryantBlueprint
