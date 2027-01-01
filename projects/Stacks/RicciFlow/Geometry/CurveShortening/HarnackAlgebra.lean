/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hamilton's Harnack inequality for curve shortening: the pointwise algebra

Source: DG Stacks, *Curve shortening flow · Hamilton's differential Harnack inequality*
(`mean-curvature-flow/curve-shortening-flow/harnack.html`).

For a curve shortening flow with signed curvature `κ`, arclength `s`, tangent angle `θ`
(`θ_s = κ`) and material time derivative `κ_t`, the page considers
`κ_t + 2Vκ_s + κV² + κ/(2(t - a)) ≥ 0`, the quantity `Q = κ_t - κ_s²/κ`, the logarithmic rate
`u = Q/κ` and the time-weighted quantity `P = r²Q + rκ/2`. At one point the derivatives are real
numbers, and we check:

* `harnack_square`: for `κ > 0`, `κ_t + 2Vκ_s + κV² = Q + κ(V + κ_s/κ)²`, so the minimum over
  `V` is `Q`, attained at `V = -κ_s/κ`;
* `fixed_angle_equation`: with `κ_s = κ κ_θ`, `κ_ss = κ²κ_θθ + κ_s κ_θ` and `κ_t = κ_ss + κ³`,
  `Q = κ²(κ_θθ + κ)`;
* `log_rate_reaction`: the material form `Lu = 2(κ_s/κ)u_s + 2u²` of the logarithmic rate gives
  `LQ = κ²Q + 2Q²/κ` for `Q = κu`, given `Lκ = κ³` and the product rule as hypotheses;
* `weighted_reaction`: for `P = r²Q + rκ/2`, `LP - κ²P = (2/κ)(rQ + κ/2)² ≥ 0`;
* `ode_barrier`: `y = -1/(2(t - a))` solves `y' = 2y²` for `t ≠ a`;
* `sqrt_time_derivative`: `d/dt(√(t - a) κ) = √(t - a)(κ̇ + κ/(2(t - a)))` for `t > a`;
* `circle_rate`, `cos_angle_equation`: the shrinking circle `κ = (R₀² - 2t)^{-1/2}`, of radius
  `R = √(R₀² - 2t)`, has `κ_t = κ³ = 1/R³`; and `κ = cos θ` satisfies `κ_θθ + κ = 0`.
  `grim_reaper_angle` only checks that `-sin` has derivative `-cos`; its second conjunct is a
  tautology, which is why `cos_angle_equation` was added.

Not proved here: the inequality itself, the integrated (path) inequality, the ancient-flow
corollary, the logarithmic form, the fixed-angle equation for `u̇`, the coordinate changes
(derivative at fixed angle, commuting partials, the product rule supplied as `hLQ`), the maximum
principle, and the passage to complete curves.
-/

namespace RicciFlow.Geometry.CurveShortening.HarnackAlgebra

/-- Completing the square in `V`: the `V`-dependent part of the Harnack expression is minimized
at `V = -κs/κ`. -/
theorem harnack_square {κ κt κs V : ℝ} (hκ : 0 < κ) :
    κt + 2 * V * κs + κ * V ^ 2 = (κt - κs ^ 2 / κ) + κ * (V + κs / κ) ^ 2 ∧
      κt - κs ^ 2 / κ ≤ κt + 2 * V * κs + κ * V ^ 2 ∧
      κt + 2 * (-κs / κ) * κs + κ * (-κs / κ) ^ 2 = κt - κs ^ 2 / κ := by
  have h1 : κt + 2 * V * κs + κ * V ^ 2 = (κt - κs ^ 2 / κ) + κ * (V + κs / κ) ^ 2 := by
    field_simp
    ring
  refine ⟨h1, ?_, ?_⟩
  · rw [h1]
    have : 0 ≤ κ * (V + κs / κ) ^ 2 := by positivity
    linarith
  · field_simp
    ring

/-- At fixed angle, the Harnack quantity is `κ²(κ_θθ + κ)`. -/
theorem fixed_angle_equation {κ κt κs κss κθ κθθ : ℝ} (hκ : κ ≠ 0) (hs : κs = κ * κθ)
    (hss : κss = κ ^ 2 * κθθ + κs * κθ) (ht : κt = κss + κ ^ 3) :
    κt - κs ^ 2 / κ = κ ^ 2 * (κθθ + κ) := by
  subst ht hss hs
  field_simp
  ring

/-- Given `Lu = 2(κ_s/κ)u_s + 2u²`, `Lκ = κ³` and the product rule as hypothesis `hLQ`,
`Q = κu` satisfies `LQ = κ²Q + 2Q²/κ`. -/
theorem log_rate_reaction {κ κs u us Lu Lκ LQ : ℝ} (hκ : κ ≠ 0)
    (hLu : Lu = 2 * (κs / κ) * us + 2 * u ^ 2) (hLκ : Lκ = κ ^ 3)
    (hLQ : LQ = κ * Lu + u * Lκ - 2 * κs * us) :
    LQ = κ ^ 2 * (κ * u) + 2 * (κ * u) ^ 2 / κ := by
  subst hLQ hLu hLκ
  field_simp
  ring

/-- The time-weighted quantity `P` satisfies `LP - κ²P = (2/κ)(rQ + κ/2)² ≥ 0`. -/
theorem weighted_reaction {κ Q r LQ Lκ LP : ℝ} (hκ : 0 < κ)
    (hLQ : LQ = κ ^ 2 * Q + 2 * Q ^ 2 / κ) (hLκ : Lκ = κ ^ 3)
    (hLP : LP = 2 * r * Q + r ^ 2 * LQ + κ / 2 + r / 2 * Lκ) :
    LP - κ ^ 2 * (r ^ 2 * Q + r * κ / 2) = 2 / κ * (r * Q + κ / 2) ^ 2 ∧
      0 ≤ LP - κ ^ 2 * (r ^ 2 * Q + r * κ / 2) := by
  subst hLP hLQ hLκ
  have h1 : 2 * r * Q + r ^ 2 * (κ ^ 2 * Q + 2 * Q ^ 2 / κ) + κ / 2 + r / 2 * κ ^ 3 -
      κ ^ 2 * (r ^ 2 * Q + r * κ / 2) = 2 / κ * (r * Q + κ / 2) ^ 2 := by
    field_simp
    ring
  exact ⟨h1, h1 ▸ by positivity⟩

/-- The barrier `y = -1/(2(t - a))` solves `y' = 2y²` for `t ≠ a`. -/
theorem ode_barrier {a t : ℝ} (ht : t ≠ a) :
    HasDerivAt (fun τ : ℝ => -1 / (2 * (τ - a))) (2 * (-1 / (2 * (t - a))) ^ 2) t := by
  have hne : 2 * (t - a) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr ht)
  have h := (hasDerivAt_const t (-1 : ℝ)).div
    (((hasDerivAt_id t).sub_const a).const_mul 2) hne
  convert h using 1
  · rfl
  · simp only [id]
    field_simp
    ring

/-- Time derivative of `√(t - a) κ` for `t > a`. -/
theorem sqrt_time_derivative {a t : ℝ} {κ : ℝ → ℝ} {κdot : ℝ} (ht : a < t)
    (hκ : HasDerivAt κ κdot t) :
    HasDerivAt (fun τ : ℝ => Real.sqrt (τ - a) * κ τ)
      (Real.sqrt (t - a) * (κdot + κ t / (2 * (t - a)))) t := by
  have hx : 0 < t - a := sub_pos.mpr ht
  have h := (((hasDerivAt_id t).sub_const a).sqrt hx.ne').mul hκ
  convert h using 1
  · rfl
  have hs : 0 < Real.sqrt (t - a) := Real.sqrt_pos.mpr hx
  have hsq : Real.sqrt (t - a) ^ 2 = t - a := Real.sq_sqrt hx.le
  simp only [id]
  generalize Real.sqrt (t - a) = x at hs hsq ⊢
  rw [← hsq]
  field_simp
  ring

/-- The shrinking circle curvature `(R₀² - 2t)^{-1/2}` has time derivative its cube. -/
theorem circle_rate {R₀ t : ℝ} (ht : 2 * t < R₀ ^ 2) :
    HasDerivAt (fun τ : ℝ => 1 / Real.sqrt (R₀ ^ 2 - 2 * τ))
      ((1 / Real.sqrt (R₀ ^ 2 - 2 * t)) ^ 3) t := by
  have hx : 0 < R₀ ^ 2 - 2 * t := by linarith
  have hs : 0 < Real.sqrt (R₀ ^ 2 - 2 * t) := Real.sqrt_pos.mpr hx
  have h := (hasDerivAt_const t (1 : ℝ)).div
    ((((hasDerivAt_id t).const_mul 2).const_sub (R₀ ^ 2)).sqrt hx.ne') hs.ne'
  convert h using 1
  · rfl
  · simp only [id]
    generalize Real.sqrt (R₀ ^ 2 - 2 * t) = x at hs ⊢
    field_simp
    ring

/-- The derivative of `-sin` is `-cos`. With `κ = cos θ` and `κ_θ = -sin θ`, this gives the second
derivative behind `κ_θθ + κ = 0`; the second conjunct is a tautology. The equation itself is
`cos_angle_equation`. -/
theorem grim_reaper_angle (θ : ℝ) :
    HasDerivAt (fun φ : ℝ => -Real.sin φ) (-Real.cos θ) θ ∧
      -Real.cos θ + Real.cos θ = 0 := by
  exact ⟨(Real.hasDerivAt_sin θ).neg, by ring⟩

/-- The grim reaper's curvature `κ = cos θ` satisfies `κ_θθ + κ = 0`, so `κ̇ = κ²(κ_θθ + κ) = 0`. -/
theorem cos_angle_equation (θ : ℝ) : iteratedDeriv 2 Real.cos θ + Real.cos θ = 0 := by
  simp [iteratedDeriv_succ, Real.deriv_cos', Real.deriv_sin]

end RicciFlow.Geometry.CurveShortening.HarnackAlgebra
