/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-! # Two planar heat pulses and their logarithmic profile

Source: "The logarithmic Hessian of two heat kernels",
<https://ricciflow.org/threetheorems/geometric-analysis/harmonic-functions/pulses.html>,
sections "What is the solid curve?", "What does the square measure?", "What happens at the
transition where the second derivative is zero?" and "Which directions can have a local minimum
at the midpoint?".

Place equal heat sources of age `t > 0` at `(a, 0)` and `(-a, 0)` in the plane. The planar heat
kernel is `gauss t p = exp(-|p|² / (4t)) / (4πt)`, and `twoPulse t a` is the sum of the two
translates. Along the line through the midpoint in the unit direction `(cos θ, sin θ)`, the
squared distances to the sources are `s² + a² ∓ 2as cos θ`. Dividing by the midpoint value
cancels `e^{-a²/(4t)}` and the normalization, and the opposite linear terms combine into a
hyperbolic cosine. With `b = a cos θ / (2t)` the log temperature relative to the midpoint is
`L(s) = -s²/(4t) + log cosh(bs)`, which is `logProfile t b s`.

The page's own Lean starts from `logProfile` and computes its second derivative. This file
supplies the reduction and the behaviour at the transition:

* `two_pulse_ratio`, `log_two_pulse_ratio`: the ratio to the midpoint value is
  `exp(-s²/(4t)) cosh(bs)`, so its logarithm is `logProfile t b s`;
* `midpoint_convex_iff`: the expression `-1/(2t) + b²`, which the page's own Lean proves is the
  midpoint second derivative of `logProfile` (not repeated here), is positive exactly when
  `2t < a² cos² θ`;
* `critical_strict_max`: at the transition `b² = 1/(2t)` the midpoint is a strict global
  maximum along the line, since `log cosh z < z²/2` for `z ≠ 0`
  (`cosh_lt_exp_half_sq`, a strict form of `Real.cosh_le_exp_half_sq` from the power series).
  This is stronger than the page's local claim, read off from the quartic term `-b⁴s⁴/12`;
* `weights_sum`, `weights_variance`: the weights `e^{±bs} / (2 cosh bs)` sum to one, and their
  product times the squared slope difference `(2b)²` is `(b / cosh bs)²`.
-/

namespace RicciFlow.Analysis.TwoPulses

/-- The planar heat kernel of age `t` at `p`, normalized for `∂ₜu = Δu`:
`exp(-|p|²/(4t))/(4πt)`. -/
noncomputable def gauss (t : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-(p.1 ^ 2 + p.2 ^ 2) / (4 * t)) / (4 * Real.pi * t)
/-- Two equal heat sources of age `t` at `(a, 0)` and `(-a, 0)`. -/
noncomputable def twoPulse (t a : ℝ) (p : ℝ × ℝ) : ℝ :=
  gauss t (p.1 - a, p.2) + gauss t (p.1 + a, p.2)
/-- The log temperature relative to the midpoint along a line. -/
noncomputable def logProfile (t b s : ℝ) : ℝ :=
  -(s ^ 2) / (4 * t) + Real.log (Real.cosh (b * s))

/-- The exponential of the log profile is `exp(-s²/(4t)) cosh(bs)`. -/
theorem exp_logProfile (t b s : ℝ) :
    Real.exp (logProfile t b s) = Real.exp (-(s ^ 2) / (4 * t)) * Real.cosh (b * s) := by
  rw [logProfile, Real.exp_add, Real.exp_log (Real.cosh_pos _)]

/-- Along the line in direction `(cos θ, sin θ)`, the two-pulse temperature divided by its
midpoint value is `exp(L(s))` with `b = a cos θ / (2t)`. -/
theorem two_pulse_ratio : ∀ t a θ s : ℝ, 0 < t →
    RicciFlow.Analysis.TwoPulses.twoPulse t a (s * Real.cos θ, s * Real.sin θ) /
      RicciFlow.Analysis.TwoPulses.twoPulse t a (0, 0) =
    Real.exp (RicciFlow.Analysis.TwoPulses.logProfile t (a * Real.cos θ / (2 * t)) s) := by
  intro t a θ s ht
  have hcs := Real.sin_sq_add_cos_sq θ
  set z := a * Real.cos θ / (2 * t) * s with hz
  clear_value z
  have h1 : -((s * Real.cos θ - a) ^ 2 + (s * Real.sin θ) ^ 2) / (4 * t) =
      -(a ^ 2) / (4 * t) + (-(s ^ 2) / (4 * t) + z) := by
    rw [hz]; field_simp; linear_combination (-2 * s ^ 2) * hcs
  have h2 : -((s * Real.cos θ + a) ^ 2 + (s * Real.sin θ) ^ 2) / (4 * t) =
      -(a ^ 2) / (4 * t) + (-(s ^ 2) / (4 * t) + -z) := by
    rw [hz]; field_simp; linear_combination (-2 * s ^ 2) * hcs
  have h0 : -((0 - a) ^ 2 + 0 ^ 2) / (4 * t) = -(a ^ 2) / (4 * t) := by ring
  have h0' : -((0 + a) ^ 2 + 0 ^ 2) / (4 * t) = -(a ^ 2) / (4 * t) := by ring
  simp only [twoPulse, gauss]
  rw [h1, h2, h0, h0', exp_logProfile, ← hz, Real.cosh_eq, Real.exp_add, Real.exp_add,
    Real.exp_add, Real.exp_add]
  have := Real.pi_pos
  have := Real.exp_pos (-(a ^ 2) / (4 * t))
  field_simp
  ring

/-- The logarithm of the ratio to the midpoint value is the log profile. -/
theorem log_two_pulse_ratio : ∀ t a θ s : ℝ, 0 < t →
    Real.log (RicciFlow.Analysis.TwoPulses.twoPulse t a (s * Real.cos θ, s * Real.sin θ) /
      RicciFlow.Analysis.TwoPulses.twoPulse t a (0, 0)) =
    RicciFlow.Analysis.TwoPulses.logProfile t (a * Real.cos θ / (2 * t)) s := by
  intro t a θ s ht
  rw [two_pulse_ratio t a θ s ht, Real.log_exp]

/-- The expression `-1/(2t) + b²` with `b = a cos θ/(2t)` (the page's midpoint second
derivative of `logProfile`, proved there, not in this file) is positive iff
`2t < a² cos² θ`. -/
theorem midpoint_convex_iff : ∀ t a θ : ℝ, 0 < t →
    (0 < -(1 / (2 * t)) + (a * Real.cos θ / (2 * t)) ^ 2 ↔ 2 * t < a ^ 2 * Real.cos θ ^ 2) := by
  intro t a θ ht
  have e : -(1 / (2 * t)) + (a * Real.cos θ / (2 * t)) ^ 2 =
      (a ^ 2 * Real.cos θ ^ 2 - 2 * t) / (4 * t ^ 2) := by
    field_simp; ring
  rw [e, div_pos_iff_of_pos_right (by positivity), sub_pos]

/-- The two weights `e^{±bs} / (2 cosh bs)` sum to one. -/
theorem weights_sum : ∀ b s : ℝ, Real.exp (b * s) / (2 * Real.cosh (b * s)) +
    Real.exp (-(b * s)) / (2 * Real.cosh (b * s)) = 1 := by
  intro b s
  have := Real.cosh_pos (b * s)
  rw [← add_div, div_eq_one_iff_eq (by positivity), Real.cosh_eq]
  ring

/-- The product of the weights times the squared slope difference `(2b)²` is
`(b / cosh bs)²`, the extra term in the second derivative. -/
theorem weights_variance : ∀ b s : ℝ, Real.exp (b * s) / (2 * Real.cosh (b * s)) *
    (Real.exp (-(b * s)) / (2 * Real.cosh (b * s))) * (2 * b) ^ 2 =
    (b / Real.cosh (b * s)) ^ 2 := by
  intro b s
  have := Real.cosh_pos (b * s)
  have he : Real.exp (b * s) * Real.exp (-(b * s)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  field_simp
  linear_combination b ^ 2 * he

/-- Strict form of `Real.cosh_le_exp_half_sq`: for `x ≠ 0` the fourth-order coefficients
`1/24 < 1/8` already differ. -/
theorem cosh_lt_exp_half_sq {x : ℝ} (hx : x ≠ 0) : Real.cosh x < Real.exp (x ^ 2 / 2) := by
  have hg := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (x ^ 2 / 2)
  rw [← Real.exp_eq_exp_ℝ] at hg
  refine hasSum_lt (i := 2) (fun i ↦ ?_) ?_ x.hasSum_cosh hg
  · simp only [div_pow, pow_mul]
    rw [div_div]
    gcongr
    norm_cast
    exact Nat.two_pow_mul_factorial_le_factorial_two_mul _
  · have : 0 < x ^ 4 := by positivity
    norm_num [Nat.factorial]
    nlinarith

/-- At the transition `b² = 1/(2t)` the midpoint is a strict maximum of the log profile. -/
theorem critical_strict_max : ∀ t b : ℝ, 0 < t → b ^ 2 = 1 / (2 * t) → ∀ s : ℝ, s ≠ 0 →
    RicciFlow.Analysis.TwoPulses.logProfile t b s <
      RicciFlow.Analysis.TwoPulses.logProfile t b 0 := by
  intro t b ht hb s hs
  have hb0 : b ≠ 0 := by
    rintro rfl
    have : (0 : ℝ) < 1 / (2 * t) := by positivity
    simp_all
  have hlt := (Real.log_lt_iff_lt_exp (Real.cosh_pos (b * s))).2
    (cosh_lt_exp_half_sq (mul_ne_zero hb0 hs))
  have e : (b * s) ^ 2 / 2 = s ^ 2 / (4 * t) := by
    rw [mul_pow, hb]; field_simp; ring
  simp only [logProfile, mul_zero, Real.cosh_zero, Real.log_one, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, neg_zero, zero_div, add_zero]
  rw [e] at hlt
  have : -(s ^ 2) / (4 * t) = -(s ^ 2 / (4 * t)) := by ring
  linarith
end RicciFlow.Analysis.TwoPulses
