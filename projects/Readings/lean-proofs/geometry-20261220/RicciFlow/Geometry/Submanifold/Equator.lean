/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Circles of latitude on the unit sphere: minimal is not minimizing

On the unit sphere `S² ⊂ ℝ³` the circle of latitude `t` is the curve

  `γ_t(θ) = (cos t cos θ, cos t sin θ, sin t)`,   `0 ≤ θ ≤ 2π`.

At `t = 0` it is the equator. Its length is `L(t) = ∫₀^{2π} |γ_t'(θ)| dθ`.

We prove the example of the source:

* `latitudeLength_eq` : `L(t) = 2π |cos t|`, so `L(t) = 2π cos t` for `|t| ≤ π/2`;
* `hasDerivAt_latitudeLength_zero` : `L'(0) = 0` (the equator is stationary for this
  variation);
* `latitudeLength_lt` : `L(t) < L(0)` for `0 < |t| < π/2` (moving the equator shortens it, so
  the equator is not length minimizing among nearby curves on the sphere).

**Why.** Differentiate in `θ`: `γ_t'(θ) = cos t · (-sin θ, cos θ, 0)`. Its Euclidean length is
`|cos t| √(sin² θ + cos² θ) = |cos t|`, a constant, so `L(t) = 2π |cos t|`. Near `t = 0`,
`cos t > 0`, so `L = 2π cos` there and `L'(0) = -2π sin 0 = 0`. For `0 < |t| < π/2`,
`0 < cos t < 1 = cos 0`.

The geodesic property of the equator (its acceleration `-γ₀` is normal to the sphere) is
recorded as `hasDerivAt_latitudeVelocity_zero`.
-/

namespace RicciFlow.Geometry.Submanifold

open Real

/-- The point at longitude `θ` on the circle of latitude `t` of the unit sphere in `ℝ³`:
`(cos t cos θ, cos t sin θ, sin t)`, written in the standard basis `e₀, e₁, e₂`. -/
noncomputable def latitude (t θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (cos t * cos θ) • EuclideanSpace.single 0 1 + (cos t * sin θ) • EuclideanSpace.single 1 1 +
    sin t • EuclideanSpace.single 2 1

/-- The velocity `∂_θ γ_t(θ) = cos t · (-sin θ, cos θ, 0)` of the circle of latitude `t`. -/
noncomputable def latitudeVelocity (t θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (cos t * -sin θ) • EuclideanSpace.single 0 1 + (cos t * cos θ) • EuclideanSpace.single 1 1

/-- The length `L(t) = ∫₀^{2π} |∂_θ γ_t(θ)| dθ` of the circle of latitude `t`. -/
noncomputable def latitudeLength (t : ℝ) : ℝ :=
  ∫ θ in (0 : ℝ)..2 * π, ‖deriv (latitude t) θ‖

/-- Euclidean norm of a vector in `ℝ³` given in the standard basis. -/
lemma norm_single_three (a b c : ℝ) :
    ‖a • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) + b • EuclideanSpace.single 1 1 +
        c • EuclideanSpace.single 2 1‖ = √(a ^ 2 + b ^ 2 + c ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp [Fin.sum_univ_three]

/-- Every circle of latitude lies on the unit sphere. -/
theorem latitude_mem_sphere (t θ : ℝ) :
    latitude t θ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  rw [mem_sphere_zero_iff_norm, latitude, norm_single_three]
  have h : (cos t * cos θ) ^ 2 + (cos t * sin θ) ^ 2 + sin t ^ 2 = 1 := by
    have h1 := sin_sq_add_cos_sq θ
    have h2 := sin_sq_add_cos_sq t
    nlinarith [h1, h2]
  rw [h, sqrt_one]

/-- `∂_θ γ_t(θ) = cos t · (-sin θ, cos θ, 0)`. -/
theorem hasDerivAt_latitude (t θ : ℝ) :
    HasDerivAt (latitude t) (latitudeVelocity t θ) θ := by
  have h0 := ((hasDerivAt_cos θ).const_mul (cos t)).smul_const
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have h1 := ((hasDerivAt_sin θ).const_mul (cos t)).smul_const
    (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  have h2 := (h0.add h1).add
    (hasDerivAt_const θ (sin t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  convert h2 using 1
  · funext θ'; rfl
  · simp [latitudeVelocity]

/-- The circle of latitude `t` has constant speed `|cos t|`. -/
theorem norm_latitudeVelocity (t θ : ℝ) : ‖latitudeVelocity t θ‖ = |cos t| := by
  have : latitudeVelocity t θ =
      (cos t * -sin θ) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        (cos t * cos θ) • EuclideanSpace.single 1 1 +
          (0 : ℝ) • EuclideanSpace.single 2 1 := by
    simp [latitudeVelocity]
  rw [this, norm_single_three]
  have h : (cos t * -sin θ) ^ 2 + (cos t * cos θ) ^ 2 + (0 : ℝ) ^ 2 = cos t ^ 2 := by
    have h1 := sin_sq_add_cos_sq θ
    linear_combination (cos t ^ 2) * h1
  rw [h, sqrt_sq_eq_abs]

/-- The length of the circle of latitude `t` is `2π |cos t|`. -/
theorem latitudeLength_eq (t : ℝ) : latitudeLength t = 2 * π * |cos t| := by
  have h : ∀ θ, ‖deriv (latitude t) θ‖ = |cos t| := fun θ => by
    rw [(hasDerivAt_latitude t θ).deriv, norm_latitudeVelocity]
  simp only [latitudeLength, h, intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- For `|t| ≤ π/2` the length of the circle of latitude `t` is `2π cos t`. -/
theorem latitudeLength_eq_of_abs_le {t : ℝ} (ht : |t| ≤ π / 2) :
    latitudeLength t = 2 * π * cos t := by
  rw [latitudeLength_eq, abs_of_nonneg]
  exact cos_nonneg_of_mem_Icc ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩

/-- The equator is stationary: `L'(0) = 0`. -/
theorem hasDerivAt_latitudeLength_zero : HasDerivAt latitudeLength 0 0 := by
  have hc : HasDerivAt (fun t => 2 * π * cos t) (2 * π * -sin 0) 0 :=
    (hasDerivAt_cos 0).const_mul (2 * π)
  rw [sin_zero, neg_zero, mul_zero] at hc
  refine hc.congr_of_eventuallyEq ?_
  have hU : Set.Ioo (-(π / 2)) (π / 2) ∈ nhds (0 : ℝ) :=
    Ioo_mem_nhds (by linarith [pi_pos]) (by linarith [pi_pos])
  filter_upwards [hU] with t ht
  rw [latitudeLength_eq, abs_of_pos (cos_pos_of_mem_Ioo ht)]

/-- Moving the equator to latitude `t`, `0 < |t| < π/2`, strictly shortens it. -/
theorem latitudeLength_lt {t : ℝ} (h0 : t ≠ 0) (h1 : |t| < π / 2) :
    latitudeLength t < latitudeLength 0 := by
  rw [latitudeLength_eq, latitudeLength_eq, cos_zero, abs_one, mul_one]
  have hpos : 0 < cos t :=
    cos_pos_of_mem_Ioo ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  have hlt : cos t < 1 := by
    rcases lt_or_eq_of_le (cos_le_one t) with h | h
    · exact h
    · exfalso
      have := (cos_eq_one_iff_of_lt_of_lt (x := t) (by linarith [neg_abs_le t, pi_pos])
        (by linarith [le_abs_self t, pi_pos])).1 h
      exact h0 this
  rw [abs_of_pos hpos]
  have := pi_pos
  nlinarith

/-- The equator is a geodesic of the sphere: it has unit speed and its acceleration is
`-γ₀(θ)`, which is normal to the sphere at `γ₀(θ)`. -/
theorem hasDerivAt_latitudeVelocity_zero (θ : ℝ) :
    HasDerivAt (latitudeVelocity 0) (-latitude 0 θ) θ := by
  have h0 := ((hasDerivAt_sin θ).neg.const_mul (cos 0)).smul_const
    (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  have h1 := ((hasDerivAt_cos θ).const_mul (cos 0)).smul_const
    (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  convert h0.add h1 using 1
  · ext θ'; simp [latitudeVelocity]
  · simp only [latitude, sin_zero, cos_zero, zero_smul, add_zero, one_mul, neg_add]
    module

end RicciFlow.Geometry.Submanifold
