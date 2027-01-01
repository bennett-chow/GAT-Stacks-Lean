/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.SmoothModelProfiles
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Conformal.Scalar
import RicciFlow.Geometry.Metric.RicciSoliton.RadialOrigin
import RicciFlow.Analysis.Calculus.RadialProfile

/-! # Gradient and conformal exponent of the normalized reference

The radial gradient calculation realizes the Hamilton scalar in the actual smooth
normal-coordinate metric. Strict radial concavity gives a strictly increasing conformal
exponent and thus the lower conformal bound needed for completeness.
-/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
namespace BryantBlueprint
open Flattening

namespace RadialModel
variable {b f : ℝ → ℝ} (h : RadialModel b f)
include h

/-- Strict radial concavity and unit slope at the origin bound the warping slope by one. -/
theorem warp_slope_lt_one {r : ℝ} (hr : 0 < r) : deriv b r < 1 := by
  have hh := strictAntiOn_of_deriv_neg (convex_Ici 0)
    (h.smooth_warp.deriv' (n := ∞)).continuous.continuousOn
    (fun x hx => h.warp_concave x (by simpa using hx))
  simpa only [h.warp_slope_tip] using hh (show 0 ≤ (0 : ℝ) from le_rfl) hr.le hr

end RadialModel

namespace SmoothModelProfiles
variable {A V b f : ℝ → ℝ} (P : SmoothModelProfiles A f) (h : RadialModel b f)

include h in
/-- The conformal exponent increases globally on the physical half-line, giving a
positive lower bound for every fixed nonnegative shift. -/
theorem logFactor_strictMono (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1) (hp : ∀ t, 0 < A t)
    (hb : ∀ r > 0, b r = r * A (r ^ 2)) : StrictMonoOn P.logFactor (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) P.logFactor_smooth.continuous.continuousOn
  intro z hz
  obtain ⟨r, hr, rfl⟩ := h.potential_onto (show 0 < z by simpa using hz)
  have hpos : 0 < r := hr
  have he : P.logFactor ∘ f =ᶠ[𝓝 r] fun x => Real.log (radius A x) - Real.log (b x) := by
    filter_upwards [Ioi_mem_nhds hpos] with x hx
    have hx' : 0 < x := hx
    change P.logFactor (f x) = _
    rw [P.logFactor_value x hx'.le, hb _ hx']
    have hfac : factor A (x ^ 2) = radius A x / (x * A (x ^ 2)) := by
      dsimp [radius, factor]
      field_simp [hx'.ne', (hp _).ne']
    rw [hfac]
    exact Real.log_div (show 0 < radius A x from mul_pos hx' (scale_pos _ _)).ne'
      (mul_pos hx' (hp _)).ne'
  have hd := (P.logFactor_smooth.differentiable (by simp) (f r)).hasDerivAt.comp r
    ((h.smooth_potential.differentiable (by simp) r).hasDerivAt)
  have hs := (hasDeriv_log_radius hA h0 hp hpos).sub
    ((h.smooth_warp.differentiable (by simp) r).hasDerivAt.log (h.warp_pos _ hpos).ne')
  have hh := hd.unique (hs.congr_of_eventuallyEq he)
  rw [← hb _ hpos, ← sub_div] at hh
  exact pos_of_mul_pos_left
    (hh ▸ div_pos (sub_pos.mpr (h.warp_slope_lt_one hpos)) (h.warp_pos _ hpos))
    (h.potential_slope_pos hpos).le

local notation "I₄" => 𝓘(ℝ, Euc 4)

/-- Squared norm of the actual gradient for a squared-distance potential in a smooth
rotational metric, including the origin. -/
theorem radial_gradient_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1) (hp : ∀ t, 0 < A t)
    (hV : ContDiff ℝ ∞ V) (x : E) :
    let g := radialOriginMetric (E := E) A hA h0 (fun t _ => (hp t).ne')
    let F := radialOriginPotential (E := E) V hV
    g.inner x (gradFun g F x) (gradFun g F x) = (2 * ‖x‖ * deriv V (‖x‖ ^ 2)) ^ 2 := by
  let g := radialOriginMetric (E := E) A hA h0 (fun t _ => (hp t).ne')
  let F := radialOriginPotential (E := E) V hV
  let c := 2 * deriv V (‖x‖ ^ 2)
  have hgrad : gradFun g F x = c • x := by
    apply Connection.SmoothRiemannianMetric.eq_of_inner_eq g
    intro v
    rw [inner_gradFun, radialOriginMetric_inner A hA h0 _ x (c • x) (v : E)]
    change (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (fun y : E => V (‖y‖ ^ 2)) x) v =
      radialOriginBilinearField A x (c • x) (v : E)
    rw [map_smul]
    change _ = c * radialOriginBilinearField A x x (v : E)
    rw [mfderiv_eq_fderiv, fderiv_comp_norm_sq x (hV.differentiable (by simp) _),
      radialOriginBilinearField_radial h0 x (v : E)]
    change deriv V (‖x‖ ^ 2) * (2 * inner ℝ x (v : E)) = c * inner ℝ x (v : E)
    dsimp [c]
    ring
  change g.inner x (gradFun g F x) (gradFun g F x) = _
  rw [hgrad, radialOriginMetric_inner A hA h0 _ x (c • x) (c • x)]
  have hg : radialOriginBilinearField A x (c • x) (c • x) =
      c * (c * (radialOriginBilinearField A x x x)) := by
    simp only [map_smul, smul_apply, smul_eq_mul]
  rw [hg, radialOriginBilinearField_radial h0, real_inner_self_eq_norm_sq]
  dsimp [c]
  ring

/-- The reference scalar profile is the actual scalar curvature of the normalized model metric. -/
theorem metric_scalar (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1) (hp : ∀ t, 0 < A t)
    (hV : ContDiff ℝ ∞ V) (hf : ∀ r, f r = V (r ^ 2)) :
    let g := radialOriginMetric (E := Euc 4) A hA h0 (fun t _ => (hp t).ne')
    let F := radialOriginPotential (E := Euc 4) V hV
    NormalizedSmoothSoliton g F → ∀ x, metricScalarAt g x = P.scalar (F x) := by
  intro g F hs x
  have hham := (hs.2.2.2.2.2.2.2 x).2
  have hgrad := radial_gradient_norm hA h0 hp hV x
  change g.inner x (gradFun g F x) (gradFun g F x) = _ at hgrad
  rw [hgrad] at hham
  change _ = P.scalar (V (‖x‖ ^ 2))
  rw [← hf, P.scalar_value _ (norm_nonneg x)]
  dsimp [RadialModel.radialScalar]
  rw [RadialModel.radial_slope_squared hV hf]
  linarith

end SmoothModelProfiles
end BryantBlueprint
