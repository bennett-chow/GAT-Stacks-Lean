/-
Copyright (c) 2026 Differential Geometry Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Differential Geometry Stacks Project contributors
-/
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Explicit calculations for the local constancy estimate

Source: Geometric Measure Theory, Chapter 11, §11, "When a count is almost constant"
(`geometric-measure-theory/local-constancy.html`). The local constancy estimate itself (the
`#theorem` item: nonnegative counts `u_j` converging weakly to a constant `θ`, with error measures
tending to zero, satisfy `∫_{D_1} |u_j - θ| → 0`) is **not proved here**. This file proves the
explicit one-variable calculations the page uses along the way.

* Circle averages (`#idea` section, `#harmonic-circle` figure, `#circles` fold-out). On the
  circle `(1/2 + r cos t, r sin t)` the harmonic polynomial `x₁² - x₂²` equals
  `1/4 + r cos t + r² cos 2t` (`circle_value`); its integral over `[0, 2π]` is `π/2`, so its
  average is the central value `1/4` for every radius `r` (`circle_integral`, `circle_average`).
  The same value follows from Mathlib's mean value property
  `InnerProductSpace.HarmonicOnNhd.circleAverage_eq` applied to `z ↦ (z²).re`
  (`circleAverage_sq_re`). The two pure second derivatives are `2` and `-2`
  (`second_partials`, `laplacian_sq_sub_sq`).
* The fundamental solution (`#potential` section, `#flux` fold-out). For `m ≠ 2` and a constant
  `σ` (the area `σ_m` of the unit sphere) the radial profile `Γ(r) = r^{2-m} / ((2 - m) σ)`
  (an integer power) has `Γ'(r) = r^{1-m} / σ` and `Γ''(r) = (1 - m) r^{-m} / σ` for `r > 0`
  (`hasDerivAt_fundamental`, `hasDerivAt_radialSlope`), hence zero radial Laplacian
  `Γ'' + (m - 1) Γ' / r = 0` (`radial_laplacian_fundamental`) and, for `m ≥ 1` and `σ ≠ 0`,
  unit flux `σ r^{m-1} Γ'(r) = 1` through every centered sphere (`unit_flux`). In dimension one
  (`σ₁ = 2`) the formula is `|x| / 2`, with slopes `1/2` and `-1/2` on the two sides
  (`fundamental_dim_one`, `hasDerivAt_abs_half_of_pos`, `hasDerivAt_abs_half_of_neg`): the
  derivative jumps up by one. For `m = 2` only the scalar flux identity
  `r · (1 / (2π r)) · 2π = 1` is proved here (`flux_dim_two`); the harmonicity of `log |x|`
  away from zero and its radial flux `2π` are in Ziyang Qin's `DifferentialGeometry` library
  (`DifferentialGeometry.Analysis.harmonicAt_log_norm_complex`,
  `DifferentialGeometry.Analysis.disk_log_circle_radial_flux`, revision `260d78b`), cited and
  not restated.
* The gradient kernel integral (`#potential`). In polar coordinates the integral of
  `|DΓ| = 1 / (σ r^{m-1})` over `D_4` is `∫₀⁴ σ r^{m-1} · (σ r^{m-1})⁻¹ dr = 4`
  (`integral_gradient_kernel`; the polar-coordinate reduction itself is not proved here); in
  dimension one it is `∫_{-4}^4 1/2 = 4` (`integral_gradient_kernel_dim_one`). If a sum of `K > 0`
  reals exceeds `λ` in absolute value, some term exceeds `λ / K` (`exists_lt_abs_of_lt_abs_sum`;
  the page uses `K = m² + m`).
* Absolute error (`#strong` section). `|s - θ| = s - θ + 2 (θ - s)₊`
  (`abs_sub_eq_add_two_deficit`); for `s, θ ≥ 0` the deficit `(θ - s)₊` is at most `θ`
  (`deficit_le`); for `s ≥ 0` and `ε ≥ 0` it is at most `θ` times the indicator of
  `{(θ - s)₊ > ε}` plus `ε` (`deficit_le_indicator`), the pointwise form of the page's split.
* Cancellation (`#cancellation` fold-out inside `#strong`). The function `cancelling j`, equal to
  `j` on `(0, 1/j)`, to `-j` on `(-1/j, 0)` and to zero elsewhere, has `∫_{-1}^1 |u_j| = 2` for
  every `j ≥ 1` (`integral_abs_cancelling`), while for continuous `f`,
  `∫_{-1}^1 f u_j = j ∫_0^{1/j} (f(t) - f(-t)) dt` (`integral_mul_cancelling`), which is bounded
  by any bound for `|f(t) - f(-t)|` on `[0, 1/j]` (`abs_integral_mul_cancelling_le`) and tends to
  zero (`tendsto_integral_mul_cancelling`). Without the sign condition `u_j ≥ 0`, weak convergence
  to zero does not give `L¹` convergence.
-/

namespace RicciFlow.MeasureTheory.HarmonicCircleMean

open _root_.MeasureTheory

/-! ## Circle averages of `x₁² - x₂²` -/

/-- On the circle `(1/2 + r cos t, r sin t)` of radius `r` about `(1/2, 0)`, the harmonic
polynomial `x₁² - x₂²` equals `1/4 + r cos t + r² cos 2t` (page `#harmonic-circle` figure). The
constant `1/4` is its value at the center; the proof uses `cos 2t = 2 cos² t - 1` and
`sin² t + cos² t = 1`. -/
theorem circle_value (r t : ℝ) :
    (1 / 2 + r * Real.cos t) ^ 2 - (r * Real.sin t) ^ 2 =
      1 / 4 + r * Real.cos t + r ^ 2 * Real.cos (2 * t) := by
  rw [Real.cos_two_mul]
  linear_combination (-(r ^ 2)) * Real.sin_sq_add_cos_sq t

/-- Both cosine terms of `circle_value` integrate to zero over a full period, so the integral of
`1/4 + r cos t + r² cos 2t` over `[0, 2π]` is `2π · 1/4 = π/2`, for every real `r`. Proved by the
fundamental theorem of calculus with the antiderivative `t/4 + r sin t + r² sin(2t)/2`. -/
theorem circle_integral (r : ℝ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), (1 / 4 + r * Real.cos t + r ^ 2 * Real.cos (2 * t))) =
      Real.pi / 2 := by
  have hd (x : ℝ) : HasDerivAt
      (fun t : ℝ => t / 4 + r * Real.sin t + r ^ 2 * (Real.sin (2 * t) / 2))
      (1 / 4 + r * Real.cos x + r ^ 2 * Real.cos (2 * x)) x := by
    have h2 : HasDerivAt (fun t : ℝ => Real.sin (2 * t)) (Real.cos (2 * x) * (2 * 1)) x :=
      (Real.hasDerivAt_sin (2 * x)).comp x ((hasDerivAt_id' x).const_mul 2)
    have h := (((hasDerivAt_id' x).div_const 4).add ((Real.hasDerivAt_sin x).const_mul r)).add
      ((h2.div_const 2).const_mul (r ^ 2))
    convert h using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (by apply Continuous.intervalIntegrable; fun_prop)]
  have h4 : Real.sin (2 * (2 * Real.pi)) = 0 := by
    rw [Real.sin_two_mul, Real.sin_two_pi]; ring
  simp only [h4, Real.sin_two_pi, mul_zero, Real.sin_zero]
  ring

/-- **The circle average is the central value.** For every radius `r`, the average of
`x₁² - x₂²` over the circle `(1/2 + r cos t, r sin t)`, `0 ≤ t ≤ 2π`, is `1/4`, its value at the
center `(1/2, 0)` (page `#harmonic-circle` figure). Combines `circle_value` and
`circle_integral`. -/
theorem circle_average (r : ℝ) :
    (∫ t in (0 : ℝ)..(2 * Real.pi),
        ((1 / 2 + r * Real.cos t) ^ 2 - (r * Real.sin t) ^ 2)) / (2 * Real.pi) = 1 / 4 := by
  simp only [circle_value]
  rw [circle_integral]
  have := Real.pi_pos
  field_simp
  ring

/-- The same average from Mathlib's mean value property for harmonic functions
(`InnerProductSpace.HarmonicOnNhd.circleAverage_eq`, cited, not reproved): `z ↦ (z²).re`, which is
`x₁² - x₂²` for `z = x₁ + i x₂`, is the real part of an entire function, hence harmonic
(`AnalyticAt.harmonicAt_re`), so its `Real.circleAverage` about `1/2` with any radius `r` equals
its value `1/4` at the center. -/
theorem circleAverage_sq_re (r : ℝ) :
    Real.circleAverage (fun z : ℂ => (z ^ 2).re) (1 / 2) r = 1 / 4 := by
  have h : InnerProductSpace.HarmonicOnNhd (fun z : ℂ => (z ^ 2).re)
      (Metric.closedBall (1 / 2) |r|) :=
    fun x _ => (show AnalyticAt ℂ (fun z : ℂ => z ^ 2) x by fun_prop).harmonicAt_re
  rw [h.circleAverage_eq]
  norm_num

/-- The pure second derivatives of `x₁² - x₂²` are `∂₁² = 2` and `∂₂² = -2` (page `#circles`
fold-out). Each is the second derivative of a one-variable function with the other coordinate
held fixed. -/
theorem second_partials (x₁ x₂ : ℝ) :
    deriv (deriv fun s : ℝ => s ^ 2 - x₂ ^ 2) x₁ = 2 ∧
      deriv (deriv fun s : ℝ => x₁ ^ 2 - s ^ 2) x₂ = -2 := by
  have h1 : deriv (fun s : ℝ => s ^ 2 - x₂ ^ 2) = fun s => 2 * s := by
    funext s
    exact ((hasDerivAt_pow 2 s).sub_const _).deriv.trans (by norm_num)
  have h2 : deriv (fun s : ℝ => x₁ ^ 2 - s ^ 2) = fun s => -2 * s := by
    funext s
    exact ((hasDerivAt_pow 2 s).const_sub _).deriv.trans (by norm_num)
  rw [h1, h2]
  exact ⟨((hasDerivAt_id' x₁).const_mul 2).deriv.trans (mul_one 2),
    ((hasDerivAt_id' x₂).const_mul (-2)).deriv.trans (mul_one (-2))⟩

/-- The Laplacian of `x₁² - x₂²` vanishes: `∂₁² + ∂₂² = 2 + (-2) = 0` (page `#circles`
fold-out), from `second_partials`. -/
theorem laplacian_sq_sub_sq (x₁ x₂ : ℝ) :
    deriv (deriv fun s : ℝ => s ^ 2 - x₂ ^ 2) x₁ +
      deriv (deriv fun s : ℝ => x₁ ^ 2 - s ^ 2) x₂ = 0 := by
  rw [(second_partials x₁ x₂).1, (second_partials x₁ x₂).2]
  norm_num

/-! ## The radial fundamental solution -/

/-- **Radial derivative of the fundamental solution.** For `m ≠ 2` and any real constant `σ`
(on the page `σ = σ_m`, the area of the unit sphere in `ℝ^m`), the radial profile
`Γ(r) = r^{2-m} / ((2 - m) σ)`, written with an integer power, has derivative `r^{1-m} / σ` at
every `r > 0` (page `#flux` fold-out: the radial derivative is `1 / (σ_m r^{m-1})`). The hypothesis
`m ≠ 2` makes `2 - m ≠ 0`, which cancels against the exponent; `r > 0` makes the integer power
differentiable. If `σ = 0` both sides are `0` by Lean's convention `x / 0 = 0`. -/
theorem hasDerivAt_fundamental {m : ℕ} (hm : m ≠ 2) (σ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r : ℝ => r ^ (2 - (m : ℤ)) / ((2 - (m : ℝ)) * σ))
      (r ^ (1 - (m : ℤ)) / σ) r := by
  have hm' : (2 - (m : ℝ)) ≠ 0 := by
    intro h
    apply hm
    exact_mod_cast (by linarith : (m : ℝ) = 2)
  have h := (hasDerivAt_zpow (2 - (m : ℤ)) r (Or.inl hr.ne')).div_const ((2 - (m : ℝ)) * σ)
  have e : (2 - (m : ℤ) - 1) = 1 - m := by ring
  rw [e] at h
  convert h using 1
  push_cast
  rw [mul_div_mul_left _ _ hm']

/-- The derivative of the radial slope `r^{1-m} / σ` is `(1 - m) r^{-m} / σ` at every `r > 0`;
this is `Γ''` for the profile of `hasDerivAt_fundamental`. No restriction on `m` is needed. -/
theorem hasDerivAt_radialSlope (m : ℕ) (σ : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun r : ℝ => r ^ (1 - (m : ℤ)) / σ)
      ((1 - (m : ℝ)) * r ^ (-(m : ℤ)) / σ) r := by
  have h := (hasDerivAt_zpow (1 - (m : ℤ)) r (Or.inl hr.ne')).div_const σ
  have e : (1 - (m : ℤ) - 1) = -m := by ring
  rw [e] at h
  convert h using 1
  push_cast
  ring

/-- **Zero radial Laplacian.** For `m ≠ 2`, any `σ` and `r > 0`, the profile
`Γ(r) = r^{2-m} / ((2 - m) σ)` satisfies `Γ''(r) + (m - 1) Γ'(r) / r = 0`. The page reads this ODE
as `ΔΓ = 0` away from the origin (`#flux` fold-out); the polar form of the Laplacian is not proved
here. Uses `Γ' = r^{1-m}/σ` near `r` (`hasDerivAt_fundamental`, valid on the open half-line `r > 0`)
and `Γ'' = (1 - m) r^{-m}/σ` (`hasDerivAt_radialSlope`). -/
theorem radial_laplacian_fundamental {m : ℕ} (hm : m ≠ 2) (σ : ℝ) {r : ℝ} (hr : 0 < r) :
    deriv (deriv fun r : ℝ => r ^ (2 - (m : ℤ)) / ((2 - (m : ℝ)) * σ)) r +
      ((m : ℝ) - 1) / r * deriv (fun r : ℝ => r ^ (2 - (m : ℤ)) / ((2 - (m : ℝ)) * σ)) r =
        0 := by
  have hev : deriv (fun r : ℝ => r ^ (2 - (m : ℤ)) / ((2 - (m : ℝ)) * σ)) =ᶠ[nhds r]
      fun r : ℝ => r ^ (1 - (m : ℤ)) / σ := by
    filter_upwards [lt_mem_nhds hr] with x hx using (hasDerivAt_fundamental hm σ hx).deriv
  rw [hev.deriv_eq, (hasDerivAt_radialSlope m σ hr).deriv,
    (hasDerivAt_fundamental hm σ hr).deriv]
  have e : r ^ (1 - (m : ℤ)) = r * r ^ (-(m : ℤ)) := by
    rw [show (1 - (m : ℤ)) = 1 + (-(m : ℤ)) by ring, zpow_add₀ hr.ne', zpow_one]
  rw [e]
  have := hr.ne'
  field_simp
  ring

/-- **Unit flux.** For `m ≥ 1`, `m ≠ 2`, `σ ≠ 0` and `r > 0`, this proves the product identity
`σ r^{m-1} · Γ'(r) = σ r^{m-1} · r^{1-m} / σ = 1`. On the page (`#flux` fold-out) `σ r^{m-1}` is
the area of the sphere of radius `r` and the product is the outward flux of `∇Γ`; those readings
are not proved here. The hypothesis
`1 ≤ m` makes the natural-number exponent `m - 1` honest; `σ ≠ 0` cancels `σ`. -/
theorem unit_flux {m : ℕ} (hm : 1 ≤ m) (hm2 : m ≠ 2) {σ : ℝ} (hσ : σ ≠ 0) {r : ℝ}
    (hr : 0 < r) :
    σ * r ^ (m - 1) * deriv (fun r : ℝ => r ^ (2 - (m : ℤ)) / ((2 - (m : ℝ)) * σ)) r = 1 := by
  rw [(hasDerivAt_fundamental hm2 σ hr).deriv, ← zpow_natCast, Nat.cast_sub hm, Nat.cast_one]
  calc σ * r ^ ((m : ℤ) - 1) * (r ^ (1 - (m : ℤ)) / σ)
      = (σ / σ) * (r ^ ((m : ℤ) - 1) * r ^ (1 - (m : ℤ))) := by ring
    _ = 1 := by
      rw [div_self hσ, ← zpow_add₀ hr.ne', show ((m : ℤ) - 1 + (1 - m)) = 0 by ring,
        zpow_zero, one_mul]

/-- In dimension one (`m = 1`, `σ₁ = 2`, the two endpoints of the unit interval) the formula
`|x|^{2-m} / ((2 - m) σ_m)` is `|x| / 2` (page `#flux` fold-out). -/
theorem fundamental_dim_one (x : ℝ) :
    |x| ^ (2 - ((1 : ℕ) : ℤ)) / ((2 - ((1 : ℕ) : ℝ)) * 2) = |x| / 2 := by
  norm_num

/-- In dimension one, `Γ(x) = |x| / 2` has slope `1/2` for `x > 0`. -/
theorem hasDerivAt_abs_half_of_pos {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun x : ℝ => |x| / 2) (1 / 2) x := by
  have h : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) x := (hasDerivAt_id' x).div_const 2
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with y hy
  rw [abs_of_pos hy]

/-- In dimension one, `Γ(x) = |x| / 2` has slope `-1/2` for `x < 0`; with
`hasDerivAt_abs_half_of_pos`, the derivative jumps up by `1/2 - (-1/2) = 1` at zero. The page
concludes `Γ'' = δ₀` (`#flux` fold-out); only the two one-sided slopes are proved here. -/
theorem hasDerivAt_abs_half_of_neg {x : ℝ} (hx : x < 0) :
    HasDerivAt (fun x : ℝ => |x| / 2) (-(1 / 2)) x := by
  have h : HasDerivAt (fun x : ℝ => -x / 2) (-(1 / 2)) x := by
    convert (hasDerivAt_id' x).neg.div_const 2 using 1
    ring
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [gt_mem_nhds hx] with y hy
  rw [abs_of_neg hy]

/-- In dimension two the page takes `Γ = log |x| / (2π)`, with radial derivative `1 / (2π r)`;
the flux through the circle of radius `r > 0` (length `2π r`) is
`r · (1 / (2π r)) · 2π = 1`. Only this scalar identity is proved here; the harmonicity of
`log |x|` away from zero and its radial flux are Ziyang Qin's
(`DifferentialGeometry.Analysis.harmonicAt_log_norm_complex`,
`DifferentialGeometry.Analysis.disk_log_circle_radial_flux`), cited and not restated. -/
theorem flux_dim_two {r : ℝ} (hr : 0 < r) :
    r * (1 / (2 * Real.pi * r)) * (2 * Real.pi) = 1 := by
  have := Real.pi_pos
  field_simp

/-! ## The gradient kernel and the counting step -/

/-- **The radial integral equals four.** In polar coordinates the page writes the integral of
`|DΓ| = 1 / (σ r^{m-1})` over the disk `D_4` is `∫₀⁴ σ r^{m-1} · (1 / (σ r^{m-1})) dr`, and the
integrand is `1` for every `0 < r ≤ 4`, so the value is `4` (page `#potential` section). Here
`σ > 0` is the sphere area; the reduction to polar coordinates is not proved here. For `m = 0`
the statement is the same harmless identity because `0 - 1 = 0` in `ℕ`. -/
theorem integral_gradient_kernel (m : ℕ) {σ : ℝ} (hσ : 0 < σ) :
    (∫ r in (0 : ℝ)..4, σ * r ^ (m - 1) * (1 / (σ * r ^ (m - 1)))) = 4 := by
  rw [intervalIntegral.integral_congr_ae (g := fun _ => (1 : ℝ)) ?_]
  · simp
  · refine Filter.Eventually.of_forall fun x hx => ?_
    rw [Set.uIoc_of_le (by norm_num)] at hx
    have hx0 : σ * x ^ (m - 1) ≠ 0 := mul_ne_zero hσ.ne' (pow_ne_zero _ hx.1.ne')
    rw [mul_one_div, div_self hx0]

/-- In dimension one the gradient kernel is the constant `1/2` (in absolute value), and its
integral over `D_4 = (-4, 4)` is `4` (page `#potential`: "In dimension one integrate `1/2` over
`(-4, 4)`"). -/
theorem integral_gradient_kernel_dim_one : (∫ _ in (-4 : ℝ)..4, (1 / 2 : ℝ)) = 4 := by
  norm_num

/-- **Counting step.** If a sum of `K > 0` real numbers exceeds `l` in absolute value, then some
term exceeds `l / K` in absolute value (page `#potential`, with `K = m² + m`): otherwise the
triangle inequality would give `|∑ aᵢ| ≤ K · (l / K) = l`. -/
theorem exists_lt_abs_of_lt_abs_sum {K : ℕ} (hK : 0 < K) (a : Fin K → ℝ) {l : ℝ}
    (h : l < |∑ i, a i|) : ∃ i, l / K < |a i| := by
  by_contra hcon
  have hle : ∀ i, |a i| ≤ l / K := fun i => not_lt.mp fun hi => hcon ⟨i, hi⟩
  have hK' : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  have hsum : |∑ i, a i| ≤ K * (l / K) := by
    calc |∑ i, a i| ≤ ∑ i, |a i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin K, l / K := Finset.sum_le_sum fun i _ => hle i
      _ = K * (l / K) := by simp
  have hKl : (K : ℝ) * (l / K) = l := by field_simp
  linarith

/-! ## The absolute error -/

/-- `|s - θ| = (s - θ) + 2 (θ - s)₊`: the absolute error is the signed error plus twice the
deficit, with `x₊ = max x 0` (page `#strong` section). -/
theorem abs_sub_eq_add_two_deficit (s θ : ℝ) : |s - θ| = s - θ + 2 * max (θ - s) 0 := by
  rcases le_total s θ with h | h
  · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
    ring

/-- For `s ≥ 0` and `θ ≥ 0`, the deficit `(θ - s)₊` is at most `θ` (page `#strong`: "Because
`u_j ≥ 0`, the deficit is bounded by `θ`"). -/
theorem deficit_le {s θ : ℝ} (hs : 0 ≤ s) (hθ : 0 ≤ θ) : max (θ - s) 0 ≤ θ :=
  max_le (by linarith) hθ

/-- Pointwise form of the page's split of the deficit (page `#strong`): for `s ≥ 0` and `ε ≥ 0`,
`(θ - s)₊ ≤ θ · 1{(θ - s)₊ > ε} + ε`. Where the deficit exceeds `ε` it is `θ - s ≤ θ` (this uses
`s ≥ 0`); elsewhere it is at most `ε`. Integrating gives the bound by `θ` times the volume of the
exceptional set plus `ε` times the volume of the disk (not proved here). -/
theorem deficit_le_indicator {s θ ε : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε) :
    max (θ - s) 0 ≤ θ * Set.indicator {y : ℝ | ε < y} (1 : ℝ → ℝ) (max (θ - s) 0) + ε := by
  rw [Set.indicator_apply]
  split_ifs with h
  · have h' : ε < max (θ - s) 0 := h
    have hθs : ε < θ - s := by
      by_contra hc
      have := max_le (not_lt.mp hc) hε
      linarith
    simp only [Pi.one_apply, mul_one]
    exact max_le (by linarith) (by linarith)
  · have h' : ¬ ε < max (θ - s) 0 := h
    simp only [mul_zero, zero_add]
    exact not_lt.mp h'

/-! ## The cancelling example -/

/-- The cancelling example of the page's `#cancellation` fold-out: `u_j` equals `j` on
`(0, 1/j)`, `-j` on `(-1/j, 0)` and `0` elsewhere. It is not of one sign. -/
noncomputable def cancelling (j : ℕ) : ℝ → ℝ :=
  (j : ℝ) • (Set.Ioo 0 (1 / (j : ℝ))).indicator 1 -
    (j : ℝ) • (Set.Ioo (-1 / (j : ℝ)) 0).indicator 1

/-- Pointwise: `f · u_j = j · 1_{(0,1/j)} f - j · 1_{(-1/j,0)} f`. -/
theorem mul_cancelling_eq (j : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    f x * cancelling j x = j * (Set.Ioo 0 (1 / (j : ℝ))).indicator f x -
      j * (Set.Ioo (-1 / (j : ℝ)) 0).indicator f x := by
  simp only [cancelling, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Set.indicator_apply,
    Pi.one_apply]
  split_ifs <;> ring

/-- Pointwise: `|u_j| = j · 1_{(0,1/j)} + j · 1_{(-1/j,0)}`; the two intervals are disjoint. -/
theorem abs_cancelling_eq (j : ℕ) (x : ℝ) :
    |cancelling j x| = j * (Set.Ioo 0 (1 / (j : ℝ))).indicator 1 x +
      j * (Set.Ioo (-1 / (j : ℝ)) 0).indicator 1 x := by
  simp only [cancelling, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Set.indicator_apply,
    Pi.one_apply]
  split_ifs with h1 h2
  · exact absurd (h1.1.trans h2.2) (lt_irrefl 0)
  · simp
  · simp
  · simp

/-- The indicator of a measurable set times a continuous function is interval integrable. -/
theorem intervalIntegrable_indicator {g : ℝ → ℝ} (hg : Continuous g) {s : Set ℝ}
    (hs : MeasurableSet s) (a b : ℝ) : IntervalIntegrable (s.indicator g) volume a b :=
  intervalIntegrable_iff.mpr ((intervalIntegrable_iff.mp (hg.intervalIntegrable a b)).indicator hs)

/-- For `j ≥ 1`, `∫_{-1}^1 1_{(0,1/j)} g = ∫_0^{1/j} g`, since `(0, 1/j) ⊆ (-1, 1]`. -/
theorem integral_indicator_Ioo_pos {j : ℕ} (hj : 1 ≤ j) (g : ℝ → ℝ) :
    (∫ x in (-1 : ℝ)..1, (Set.Ioo 0 (1 / (j : ℝ))).indicator g x) =
      ∫ t in (0 : ℝ)..(1 / (j : ℝ)), g t := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h1 : 0 < 1 / (j : ℝ) := one_div_pos.mpr (by linarith)
  have h2 : 1 / (j : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hj'
  have hsub : Set.Ioo 0 (1 / (j : ℝ)) ⊆ Set.Ioc (-1) 1 :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [intervalIntegral.integral_of_le (by norm_num), setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_right.mpr hsub, intervalIntegral.integral_of_le h1.le,
    integral_Ioc_eq_integral_Ioo]

/-- For `j ≥ 1`, `∫_{-1}^1 1_{(-1/j,0)} g = ∫_0^{1/j} g(-t) dt`, by `(-1/j, 0) ⊆ (-1, 1]` and the
substitution `t ↦ -t`. -/
theorem integral_indicator_Ioo_neg {j : ℕ} (hj : 1 ≤ j) (g : ℝ → ℝ) :
    (∫ x in (-1 : ℝ)..1, (Set.Ioo (-1 / (j : ℝ)) 0).indicator g x) =
      ∫ t in (0 : ℝ)..(1 / (j : ℝ)), g (-t) := by
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have h2 : 1 / (j : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr hj'
  have hle : -1 / (j : ℝ) ≤ 0 := by
    rw [neg_div]; exact neg_nonpos.mpr (one_div_pos.mpr (by linarith)).le
  have hsub : Set.Ioo (-1 / (j : ℝ)) 0 ⊆ Set.Ioc (-1) 1 := by
    intro x hx
    rw [neg_div] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  rw [intervalIntegral.integral_of_le (by norm_num), setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_right.mpr hsub, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hle, intervalIntegral.integral_comp_neg, neg_zero,
    neg_div]

/-- **The cancelling example has `L¹` norm two.** For every `j ≥ 1`,
`∫_{-1}^1 |u_j| = j · (1/j) + j · (1/j) = 2` (page `#cancellation` fold-out), although `u_j`
vanishes outside a set of length `2/j`. -/
theorem integral_abs_cancelling {j : ℕ} (hj : 1 ≤ j) :
    (∫ x in (-1 : ℝ)..1, |cancelling j x|) = 2 := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  simp_rw [abs_cancelling_eq]
  rw [intervalIntegral.integral_add
      ((intervalIntegrable_indicator continuous_one measurableSet_Ioo _ _).const_mul _)
      ((intervalIntegrable_indicator continuous_one measurableSet_Ioo _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_indicator_Ioo_pos hj, integral_indicator_Ioo_neg hj]
  simp only [Pi.one_apply, intervalIntegral.integral_const, smul_eq_mul, mul_one, sub_zero]
  field_simp
  ring

/-- **Testing the cancelling example.** For `j ≥ 1` and continuous `f`,
`∫_{-1}^1 f u_j = j ∫_0^{1/j} (f(t) - f(-t)) dt` (page `#cancellation` fold-out); continuity
gives the integrability used to split the integral. -/
theorem integral_mul_cancelling {j : ℕ} (hj : 1 ≤ j) {f : ℝ → ℝ} (hf : Continuous f) :
    (∫ x in (-1 : ℝ)..1, f x * cancelling j x) =
      j * ∫ t in (0 : ℝ)..(1 / (j : ℝ)), (f t - f (-t)) := by
  simp_rw [mul_cancelling_eq]
  rw [intervalIntegral.integral_sub
      ((intervalIntegrable_indicator hf measurableSet_Ioo _ _).const_mul _)
      ((intervalIntegrable_indicator hf measurableSet_Ioo _ _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_indicator_Ioo_pos hj, integral_indicator_Ioo_neg hj, ← mul_sub]
  congr 1
  exact (intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    ((hf.comp continuous_neg).intervalIntegrable _ _)).symm

/-- **Oscillation bound.** If `|f(t) - f(-t)| ≤ M` for `0 ≤ t ≤ 1/j`, then
`|∫_{-1}^1 f u_j| ≤ j · M · (1/j) = M` (page `#cancellation` fold-out, where `M` is the
oscillation of `f` on `[-1/j, 1/j]`). -/
theorem abs_integral_mul_cancelling_le {j : ℕ} (hj : 1 ≤ j) {f : ℝ → ℝ} (hf : Continuous f)
    {M : ℝ} (hM : ∀ t ∈ Set.Icc (0 : ℝ) (1 / (j : ℝ)), |f t - f (-t)| ≤ M) :
    |∫ x in (-1 : ℝ)..1, f x * cancelling j x| ≤ M := by
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have h1 : 0 < 1 / (j : ℝ) := one_div_pos.mpr hj'
  rw [integral_mul_cancelling hj hf, abs_mul, Nat.abs_cast]
  have hb : ‖∫ t in (0 : ℝ)..(1 / (j : ℝ)), (f t - f (-t))‖ ≤ M * |1 / (j : ℝ) - 0| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
      rw [Set.uIoc_of_le h1.le] at ht
      rw [Real.norm_eq_abs]
      exact hM t (Set.Ioc_subset_Icc_self ht)
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos h1] at hb
  have h := mul_le_mul_of_nonneg_left hb hj'.le
  rwa [show (j : ℝ) * (M * (1 / j)) = M by field_simp] at h

/-- **Weak convergence to zero.** For continuous `f`, `∫_{-1}^1 f u_j → 0` as `j → ∞` (page
`#cancellation` fold-out): `t ↦ f(t) - f(-t)` is continuous and vanishes at `0`, so its bound on
`[0, 1/j]` tends to zero. Together with `integral_abs_cancelling` this shows that without the sign
condition `u_j ≥ 0`, weak convergence to zero does not give `L¹` convergence. -/
theorem tendsto_integral_mul_cancelling {f : ℝ → ℝ} (hf : Continuous f) :
    Filter.Tendsto (fun j : ℕ => ∫ x in (-1 : ℝ)..1, f x * cancelling j x) Filter.atTop
      (nhds 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hg : Continuous (fun t => f t - f (-t)) := hf.sub (hf.comp continuous_neg)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hg 0 (ε / 2) (half_pos hε)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N + 1, fun j hj => ?_⟩
  have hj1 : 1 ≤ j := by omega
  rw [Real.dist_eq, sub_zero]
  refine lt_of_le_of_lt
    (abs_integral_mul_cancelling_le hj1 hf (M := ε / 2) fun t ht => ?_) (half_lt_self hε)
  have hNj : ((N : ℝ) + 1) ≤ j := by exact_mod_cast hj
  have ht' : dist t 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    calc t ≤ 1 / (j : ℝ) := ht.2
      _ ≤ 1 / ((N : ℝ) + 1) := one_div_le_one_div_of_le (by positivity) hNj
      _ < δ := hN
  have := hball t ht'
  rw [Real.dist_eq] at this
  simpa using this.le

end RicciFlow.MeasureTheory.HarmonicCircleMean
