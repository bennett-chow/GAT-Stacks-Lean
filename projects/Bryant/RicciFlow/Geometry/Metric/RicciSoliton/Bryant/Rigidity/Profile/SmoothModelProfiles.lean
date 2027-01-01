/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.FlatteningDiffeomorph
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.Rigidity.Profile.SquaredPotential

/-! # Scalar and conformal profiles smooth through zero potential

The scalar is `1 - 4s V′(s)²` and the conformal exponent is `log(H(s)/A(s))` in squared
distance `s`. Composing these functions with a smooth extension of the inverse of the
squared-distance potential makes both profiles smooth in potential.
-/

noncomputable section
open Set Filter Topology Manifold
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian
namespace BryantBlueprint
open Flattening

/-- Actual smooth extensions of the scalar and conformal exponent, with their values
prescribed in distance at every physical point including the tip. -/
structure SmoothModelProfiles (A f : ℝ → ℝ) where
  scalar : ℝ → ℝ
  logFactor : ℝ → ℝ
  scalar_smooth : ContDiff ℝ ∞ scalar
  logFactor_smooth : ContDiff ℝ ∞ logFactor
  scalar_value : ∀ r ≥ 0, scalar (f r) = RadialModel.radialScalar f r
  logFactor_value : ∀ r ≥ 0, logFactor (f r) = Real.log (factor A (r ^ 2))

namespace RadialModel
variable {A b f V : ℝ → ℝ} (h : RadialModel b f)

include h

/-- Smooth globally defined real profiles of the normalized model, using its ordinary
squared-distance representation in normal coordinates. -/
def smoothModelProfiles (hA : ContDiff ℝ ∞ A) (hp : ∀ t, 0 < A t)
    (hV : ContDiff ℝ ∞ V) (hf : ∀ r, f r = V (r ^ 2)) : SmoothModelProfiles A f :=
  let hJ := h.exists_smooth_squared_inverse hV hf
  let J := hJ.choose
  let hjs : ContDiff ℝ ∞ J := hJ.choose_spec.1
  let hj : ∀ r, J (f r) = r ^ 2 := hJ.choose_spec.2
  { scalar := fun z => 1 - 4 * J z * (deriv V (J z)) ^ 2
    logFactor := fun z => Real.log (factor A (J z))
    scalar_smooth := contDiff_const.sub ((contDiff_const.mul hjs).mul
      (((hV.deriv' (n := ∞)).comp hjs).pow 2))
    logFactor_smooth := ((smooth_factor hA hp).comp hjs).log fun _ => (factor_pos hp _).ne'
    scalar_value := fun r _ => by
      change 1 - 4 * J (f r) * deriv V (J (f r)) ^ 2 = 1 - deriv f r ^ 2
      rw [hj, radial_slope_squared hV hf]
      ring
    logFactor_value := fun r _ => by rw [hj] }

/-- The flattened potential radius is strictly positive at every positive potential. -/
theorem flatRadius_pos {s : ℝ} (hs : 0 < s) : 0 < flatRadius A f s := by
  obtain ⟨r, hr, rfl⟩ := h.potential_onto hs
  have hp : 0 < r := hr
  rw [h.flatRadius_potential hp.le]
  exact mul_pos hp (scale_pos _ _)

/-- Smoothness of the flattening radius away from the critical value. -/
theorem flatRadius_smooth (hA : ContDiff ℝ ∞ A) (hp : ∀ t, 0 < A t) :
    ContDiffOn ℝ ∞ (flatRadius A f) (Ioi 0) := by
  have hs : ContDiff ℝ ∞ (radius A) := contDiff_id.mul
    ((smooth_scale hA hp).comp (contDiff_id.pow 2))
  refine (hs.comp_contDiffOn h.smooth_inverseRadius).congr (fun s hs => ?_)
  exact ite_eq_left hs

/-- The potential radius extends continuously to the tip, where it vanishes. -/
theorem flatRadius_continuous (hA : ContDiff ℝ ∞ A) (hp : ∀ t, 0 < A t) :
    ContinuousOn (flatRadius A f) (Ici 0) := by
  intro s hs
  rcases (show 0 ≤ s from hs).eq_or_lt with rfl | hs
  · apply continuousWithinAt_Ioi_iff_Ici.mp
    change Tendsto (flatRadius A f) (𝓝[>] 0) (𝓝 (flatRadius A f 0))
    have hrad : Continuous (radius A) := continuous_id.mul
      ((smooth_scale hA hp).continuous.comp (continuous_id.pow 2))
    have hh := hrad.continuousAt.tendsto.comp h.inverseRadius_at_zero
    rw [radius_zero] at hh
    rw [show flatRadius A f 0 = 0 by simp [flatRadius]]
    apply hh.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs using (ite_eq_left hs).symm
  · exact ((h.flatRadius_smooth hA hp).continuousOn.continuousAt
      (Ioi_mem_nhds hs)).continuousWithinAt

/-- The physical flat radius is injective as a function of nonnegative potential. -/
theorem flatRadius_strictMono (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1) (hp : ∀ t, 0 < A t)
    (P : SmoothModelProfiles A f) : StrictMonoOn (flatRadius A f) (Ici 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (h.flatRadius_continuous hA hp)
  intro s hs
  have hs' : 0 < s := by simpa using hs
  rw [(h.hasDeriv_flatRadius hA h0 hp (fun r hr => P.scalar_value r hr.le) hs').deriv]
  exact div_pos (factor_pos hp _) (Real.sqrt_pos.mpr (sub_pos.mpr
    ((h.referenceScalar (fun r hr => P.scalar_value r hr.le)).range_pos hs').2))

end RadialModel

namespace SmoothModelProfiles
variable {A b f : ℝ → ℝ} (P : SmoothModelProfiles A f) (h : RadialModel b f)

include h

/-- The smooth extension has the normalized scalar and slope at the tip. -/
theorem tip_scalar : P.scalar 0 = 1 := by
  simpa [h.potential_tip, RadialModel.radialScalar, h.potential_slope_tip] using
    P.scalar_value 0 le_rfl

/-- The actual derivative of the globally smooth scalar extension is `-1/2` at the tip. -/
theorem tip_scalar_deriv : HasDerivAt P.scalar (-(1 / 2)) 0 :=
  ((P.scalar_smooth.differentiable (by simp) 0).hasDerivAt).congr_deriv
    (h.scalar_deriv_tip (fun r hr => P.scalar_value r hr.le) (P.tip_scalar h)
      (P.scalar_smooth.differentiable (by simp) 0))

/-- The eikonal derivative written using the same globally smooth conformal exponent. -/
theorem flatRadius_derivative (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1) (hp : ∀ t, 0 < A t)
    {z : ℝ} (hz : 0 < z) : HasDerivAt (RadialModel.flatRadius A f)
      (Real.exp (P.logFactor z) / √(1 - P.scalar z)) z := by
  obtain ⟨r, hr, rfl⟩ := h.potential_onto hz
  have hpos : 0 < r := hr
  have hd := h.hasDeriv_flatRadius hA h0 hp (fun x hx => P.scalar_value x hx.le) hz
  simpa only [P.logFactor_value r hpos.le, Real.exp_log (factor_pos hp _),
    h.inverseRadius_potential hr] using hd

/-- The actual model pullback in the conformal notation used in the rigidity theorem. -/
theorem model_pullback {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {V : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1)
    (hp : ∀ t, 0 < A t) (hV : ContDiff ℝ ∞ V) (hf : ∀ r, f r = V (r ^ 2))
    (hb : ∀ r > 0, b r = r * A (r ^ 2)) :
    let D : E ≃ₘ[ℝ] E := diffeomorph hA h0 hp (h.radiusSq_atTop hA h0 hp hb)
    let g := radialOriginMetric (E := E) A hA h0 (fun t _ => (hp t).ne')
    let fB := fun x : E => V (‖x‖ ^ 2)
    Diffeomorph.pullbackMetricCross (euclideanMetric (E := E)) D =
      conformalMetricOfContDiff g (P.logFactor ∘ fB)
        ((P.logFactor_smooth.comp (hV.comp (contDiff_norm_sq ℝ))).contMDiff) ∧
    ∀ x : E, RadialModel.flatRadius A f (fB x) = ‖D x‖ := by
  constructor
  · apply pullback_euclidean hA h0 hp _ (P.logFactor_smooth.comp (hV.comp (contDiff_norm_sq ℝ)))
    intro x
    change P.logFactor (V (‖x‖ ^ 2)) = _
    rw [← hf, P.logFactor_value _ (norm_nonneg x)]
  · intro x
    change RadialModel.flatRadius A f (V (‖x‖ ^ 2)) = ‖cartesian A x‖
    rw [← hf, h.flatRadius_potential (norm_nonneg x), norm_cartesian]

end SmoothModelProfiles
end BryantBlueprint
