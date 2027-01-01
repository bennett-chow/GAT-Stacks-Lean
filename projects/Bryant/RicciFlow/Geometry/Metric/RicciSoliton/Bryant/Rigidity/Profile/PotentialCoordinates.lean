/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.RadialAsymptotics
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # The normalized model in potential coordinates

The invertible change of radial variable `z = f(r)` on the punctured model yields the
scalar ODE and the angular scaling ODE. At the tip the radial variable has a critical
point and only positive-potential levels enter this change of variables.
-/

noncomputable section
open Set Filter Topology
open scoped ContDiff
namespace BryantBlueprint.RadialModel

variable {b f : ℝ → ℝ} (h : RadialModel b f)

include h

/-- The positive radial coordinate and positive potential coordinate parametrize each other. -/
theorem potential_mono : StrictMonoOn f (Ici 0) :=
  strictMonoOn_of_deriv_pos (convex_Ici _) h.smooth_potential.continuous.continuousOn
    (fun _ hx => h.potential_slope_pos (by simpa using hx))

/-- The potential takes every positive value at some strictly positive radius. -/
theorem potential_onto : SurjOn f (Ioi 0) (Ioi 0) := by
  have hh := h.smooth_potential.continuous.continuousOn.image_Ioi_of_strictMonoOn
    h.potential_mono h.potential_atTop
  simp [SurjOn, hh, h.potential_tip]

/-- The potential is positive at strictly positive radius. -/
theorem potential_pos {r : ℝ} (hr : 0 < r) : 0 < f r := by
  simpa only [h.potential_tip] using h.potential_mono (show 0 ≤ (0 : ℝ) from le_rfl) hr.le hr

/-- The inverse radius corresponding to a potential value. -/
def inverseRadius (f : ℝ → ℝ) : ℝ → ℝ := Function.invFunOn f (Ioi 0)

/-- The restricted inverse recovers each positive radius. -/
theorem inverseRadius_potential {r : ℝ} (hr : 0 < r) : inverseRadius f (f r) = r :=
  (h.potential_mono.mono Ioi_subset_Ici_self).injOn.leftInvOn_invFunOn hr

/-- The restricted inverse tends to infinity with potential. -/
theorem inverseRadius_atTop : Tendsto (inverseRadius f) atTop atTop := by
  apply tendsto_atTop.mpr
  intro K
  let T := max K 1
  have hT : 0 < T := zero_lt_one.trans_le (le_max_right _ _)
  filter_upwards [eventually_gt_atTop (f T), eventually_gt_atTop (0 : ℝ)] with z hz hp
  have ht : T ≤ inverseRadius f z := by
    by_contra! hh
    have hr : 0 < inverseRadius f z := h.potential_onto.mapsTo_invFunOn hp
    have h' := h.potential_mono hr.le hT.le hh
    change f (Function.invFunOn f (Ioi 0) z) < f T at h'
    rw [h.potential_onto.rightInvOn_invFunOn hp] at h'
    exact hz.not_gt h'
  exact (le_max_left ..).trans ht

/-- The inverse is smooth at positive potential levels by the ordinary inverse function theorem. -/
theorem smooth_inverseRadius : ContDiffOn ℝ ∞ (inverseRadius f) (Ioi 0) := by
  intro z hz
  obtain ⟨r, hr, rfl⟩ := h.potential_onto hz
  have hd := (h.smooth_potential.differentiable (by simp) r).hasDerivAt.hasFDerivAt_equiv
    (h.potential_slope_pos hr).ne'
  have hc := h.smooth_potential.contDiffAt (x := r)
  have hl := hc.to_localInverse hd (by simp)
  have he : ∀ᶠ t in 𝓝 r, inverseRadius f (f t) = t := by
    filter_upwards [Ioi_mem_nhds (show 0 < r from hr)] with t ht using h.inverseRadius_potential ht
  exact (hl.congr_of_eventuallyEq ((hc.hasStrictFDerivAt' hd (by simp)).localInverse_unique he))
    |>.contDiffWithinAt

/-- Smoothness of a model scalar attached to the distance-coordinate scalar on all positive
levels follows from the change of variables. -/
theorem smooth_scalar {B : ℝ → ℝ} (hB : ∀ r > 0, B (f r) = radialScalar f r) :
    ContDiffOn ℝ ∞ B (Ioi 0) := by
  have hR : ContDiff ℝ ∞ (radialScalar f) :=
    contDiff_const.sub ((h.smooth_potential.deriv' (n := ∞)).pow 2)
  refine (hR.comp_contDiffOn h.smooth_inverseRadius).congr ?_
  intro z hz
  obtain ⟨r, hr, rfl⟩ := h.potential_onto hz
  simpa only [Function.comp_apply, h.inverseRadius_potential hr] using hB r hr

/-- Cancelling the nonzero radial derivative of the potential yields the derivative of the
model scalar with respect to potential. -/
theorem slope_scalar {B : ℝ → ℝ} (hB : ∀ r > 0, B (f r) = radialScalar f r)
    {r : ℝ} (hr : 0 < r) : deriv B (f r) = -2 * deriv (deriv f) r := by
  have hreg := ((h.smooth_scalar hB) _ (h.potential_pos hr)).contDiffAt
    (Ioi_mem_nhds (h.potential_pos hr))
  have hd := (hreg.differentiableAt (by simp)).hasDerivAt.comp r
    ((h.smooth_potential.differentiable (by simp) r).hasDerivAt)
  have hdq := ((h.smooth_potential.deriv' (n := ∞)).differentiable (by simp) r).hasDerivAt
  have he : B ∘ f =ᶠ[𝓝 r] radialScalar f := by
    filter_upwards [Ioi_mem_nhds hr] with x hx using hB x hx
  have hid := hd.unique (((hasDerivAt_const r (1 : ℝ)).sub (hdq.pow 2)).congr_of_eventuallyEq he)
  apply mul_right_cancel₀ (h.potential_slope_pos hr).ne'
  dsimp at hid
  linarith

/-- The exact model scalar equation in positive potential. It follows by differentiating
the Hamilton trace identity and substituting the radial soliton equation. -/
theorem scalar_equation {B : ℝ → ℝ} (hB : ∀ r > 0, B (f r) = radialScalar f r)
    {z : ℝ} (hz : 0 < z) : scalarResidual (B z) (deriv B z) (deriv (deriv B) z) = 0 := by
  obtain ⟨r, hr, rfl⟩ := h.potential_onto hz
  let q := deriv f
  let w := deriv q
  let k := fun x => deriv b x / b x
  have hd (x : ℝ) : HasDerivAt f (q x) x :=
    (h.smooth_potential.differentiable (by simp) x).hasDerivAt
  have hq (x : ℝ) : HasDerivAt q (w x) x :=
    ((h.smooth_potential.deriv' (n := ∞)).differentiable (by simp) x).hasDerivAt
  have hw (x : ℝ) : HasDerivAt w (deriv w x) x :=
    (((h.smooth_potential.deriv' (n := ∞)).deriv' (n := ∞)).differentiable (by simp) x).hasDerivAt
  have hb := (h.smooth_warp.differentiable (by simp) r).hasDerivAt
  have hb' := ((h.smooth_warp.deriv' (n := ∞)).differentiable (by simp) r).hasDerivAt
  have hk : HasDerivAt k (-w r / 3 - k r ^ 2) r := by
    apply (hb'.div hb (h.warp_pos r hr).ne').congr_deriv
    change _ = -deriv (deriv f) r / 3 - (deriv b r / b r) ^ 2
    rw [h.radial _ hr]
    field_simp
  have R (x : ℝ) (hx : 0 < x) : 1 - q x ^ 2 = w x + 3 * q x * k x := by
    simpa only [q, w, k, div_eq_mul_inv, mul_assoc] using h.hamilton _ hx
  have hR : (fun x => 1 - q x ^ 2) =ᶠ[𝓝 r] (fun x => w x + 3 * q x * k x) := by
    filter_upwards [Ioi_mem_nhds (show 0 < r from hr)] with x hx using R x hx
  have hdR := ((hasDerivAt_const r (1 : ℝ)).sub ((hq r).pow 2)).unique
    (((hw r).add (((hq r).const_mul 3).mul hk)).congr_of_eventuallyEq hR)
  have hsmooth : ContDiffOn ℝ 1 (deriv B) (Ioi 0) :=
    (h.smooth_scalar hB).deriv_of_isOpen isOpen_Ioi (by simp)
  have hs := ((hsmooth _ (h.potential_pos hr)).contDiffAt (Ioi_mem_nhds (h.potential_pos hr)))
    |>.differentiableAt (by decide)
  have he : deriv B ∘ f =ᶠ[𝓝 r] (fun x => -2 * w x) := by
    filter_upwards [Ioi_mem_nhds (show 0 < r from hr)] with x hx using h.slope_scalar hB hx
  have hB'' := (hs.hasDerivAt.comp r (hd r)).unique
    (((hw r).const_mul (-2)).congr_of_eventuallyEq he)
  rw [hB _ hr, h.slope_scalar hB hr]
  change (1 - (1 - q r ^ 2)) * deriv (deriv B) (f r) + (-2 * w r) +
    (2 / 3) * ((1 - q r ^ 2) ^ 2 + (1 - q r ^ 2) * (-2 * w r) + (-2 * w r) ^ 2) = 0
  have hh := R r hr
  dsimp only [one_mul, pow_one, Nat.cast_ofNat] at hdR
  linear_combination q r * hB'' + 2 * q r * hdR +
    (2 / 3 * (1 - q r ^ 2) + 2 * q r * k r - 8 / 3 * w r) * hh

/-- Exact log-radius coefficient on positive levels in the radial variable. -/
theorem log_radius_coefficient {B : ℝ → ℝ} (hB : ∀ r > 0, B (f r) = radialScalar f r)
    {r : ℝ} (hr : 0 < r) :
    2 * deriv b r / b r / deriv f r =
      (2 * B (f r) + deriv B (f r)) / (3 * (1 - B (f r))) := by
  rw [h.slope_scalar hB hr, hB _ hr]
  change _ = (2 * (1 - deriv f r ^ 2) + _) / (3 * (1 - (1 - deriv f r ^ 2)))
  rw [sub_sub_cancel, h.hamilton _ hr]
  field_simp [(h.warp_pos _ hr).ne', (h.potential_slope_pos hr).ne']
  ring

end BryantBlueprint.RadialModel
